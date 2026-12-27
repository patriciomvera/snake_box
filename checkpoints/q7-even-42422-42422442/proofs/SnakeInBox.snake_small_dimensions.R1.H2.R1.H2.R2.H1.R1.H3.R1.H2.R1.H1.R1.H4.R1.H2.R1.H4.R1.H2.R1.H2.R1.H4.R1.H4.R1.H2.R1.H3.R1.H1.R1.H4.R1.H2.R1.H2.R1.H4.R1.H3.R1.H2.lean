import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s24544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113260301500446) (lf 57349) (lf 57349)) (node (lf 102816619585683) (lf 8707628889501600137224) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595529) (lf 7231970454783723536440) (lf 132505178595529) (lf 132505178595529)) (lf 9445818464107210014928)) (node (node (lf 5435940873) (lf 123159530176596) (lf 5435940873) (lf 5435940873)) (node (lf 9224227824150620029082) (lf 747685509006147604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 679963) (lf 14093884494345342271550)) (node (node (lf 352291) (lf 7379562422871689527354) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 882803394237464626) (lf 141300197744825) (lf 141300197744825)) (lf 1990891) (lf 3473729)) (node (node (lf 130304007577771) (lf 950362886608748582) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 6936768498711723900970) (lf 13893214411) (lf 13893214411)) (lf 15772246187) (lf 3359103))) (node (node (node (lf 2617319431) (lf 100067101294636) (lf 2617319431) (lf 2617319431)) (node (lf 7852236821) (lf 8781478916191355863048) (lf 7852236821) (lf 7852236821)) (node (lf 1744981) (lf 8560226102284798001212) (lf 1744981) (lf 1744981)) (lf 16443662549)) (node (node (lf 14228299922) (lf 7600896314765679738910) (lf 14228299922) (lf 14228299922)) (node (lf 12685107373) (lf 6789194534027151147028) (lf 12685107373) (lf 12685107373)) (lf 1663131) (lf 17249067201)) (node (node (lf 100616656707719) (lf 7600959383852160712768) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 1044938478381236284) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3539279)) (node (node (lf 11879669903) (lf 950373883201585212) (lf 11879669903) (lf 11879669903)) (node (lf 14027432133) (lf 8707908131370195288106) (lf 14027432133) (lf 14027432133)) (lf 8855504637150434525356) (lf 13691805772))) (node (node (node (lf 4899282953) (lf 123157516910646) (lf 4899282953) (lf 4899282953)) (node (lf 9076626847213796245654) (lf 9002947931467330224136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 1153035866970128452) (lf 581655) (lf 581655)) (lf 17248985321)) (node (node (lf 10671579275) (lf 7527136365566029725736) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405471) (lf 828753601639153702) (lf 106115691405471) (lf 106115691405471)) (lf 778319) (lf 3326217)) (node (node (lf 12416524455) (lf 8265060189303468556360) (lf 12416524455) (lf 12416524455)) (node (lf 5302198343) (lf 1062977066146562152) (lf 5302198343) (lf 5302198343)) (lf 15503777959) (lf 3195235)) (node (node (lf 16040386703) (lf 140753059438696) (lf 16040386703) (lf 16040386703)) (node (lf 114912858267791) (lf 8707709976285125509168) (lf 114912858267791) (lf 114912858267791)) (lf 17114718443) (lf 918841537910636588))) (node (node (node (lf 1679499) (lf 131954281152576) (lf 1679499) (lf 1679499)) (node (lf 34638576115755) (lf 6936741461720796839950) (lf 34638576115755) (lf 34638576115755)) (lf 9076798002143725928598) (lf 17114816755)) (node (node (lf 10551960965571011592206) (lf 7527172396562072010796) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551833759) (lf 1098971778305130538) (lf 140200551833759) (lf 140200551833759)) (lf 141302345375905) (lf 3162411)) (node (node (lf 10994736881380184383522) (lf 1098994317085540366) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035271) (lf 1153018272770555942) (lf 128107132035271) (lf 128107132035271)) (lf 128108474212521) (lf 3342703)) (node (node (lf 7583834161) (lf 846764700003172360) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 1153049059767681072) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510795824) (lf 1008913531800387648)))) (node (node (node (node (lf 1138823) (lf 139648580960286) (lf 1138823) (lf 1138823)) (node (lf 133053390700723) (lf 7674638242969750470664) (lf 133053390700723) (lf 133053390700723)) (node (lf 132506252353741) (lf 9003074058645175894072) (lf 132506252353741) (lf 132506252353741)) (lf 9445818464106941382832)) (node (node (lf 149538950479886) (lf 139653010145376) (lf 149538950479886) (lf 149538950479886)) (node (lf 1548349) (lf 828750302298963988) (lf 1548349) (lf 1548349)) (lf 104576584825608356753915930) (lf 141304358953151)) (node (node (lf 15302230184) (lf 8855301948771138011194) (lf 15302230184) (lf 15302230184)) (node (lf 141300197728441) (lf 1098976176351641650) (lf 141300197728441) (lf 141300197728441)) (lf 1876069) (lf 3178821)) (node (node (lf 12684992683) (lf 950360687853895722) (lf 12684992683) (lf 12684992683)) (node (lf 8634004080183119200394) (lf 1153018273038991402) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584194605) (lf 3473791))) (node (node (node (lf 10134560903) (lf 112161729380396) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 7231970428395444469768) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 8781695117560772362300) (lf 134704470204565) (lf 134704470204565)) (lf 2023667)) (node (node (lf 12282159251) (lf 7527136360068471586846) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1153019371074240532) (lf 35738356244535) (lf 35738356244535)) (lf 6510321741) (lf 17248821441)) (node (node (lf 1384489) (lf 8265060184905422045248) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 936853186835775550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876165) (lf 3424599)) (node (node (lf 16040468647) (lf 1062965523153518652) (lf 16040468647) (lf 16040468647)) (node (lf 15906480325) (lf 6789203556619568693296) (lf 15906480325) (lf 15906480325)) (lf 1957999) (lf 16107044899))) (node (node (node (lf 13422895238) (lf 109963645616186) (lf 13422895238) (lf 13422895238)) (node (lf 3825655849) (lf 1153051256106614792) (lf 3825655849) (lf 3825655849)) (node (lf 1827033) (lf 8781695128555888640080) (lf 1827033) (lf 1827033)) (lf 17248886969)) (node (node (lf 10805797013) (lf 8855301938875533361192) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117047) (lf 1062940782262845478) (lf 140200686117047) (lf 140200686117047)) (lf 1827023) (lf 3522833)) (node (node (lf 12416589993) (lf 8855446071655795523656) (lf 12416589993) (lf 12416589993)) (node (lf 15503843527) (lf 1071986464424575084) (lf 15503843527) (lf 15503843527)) (lf 13282160193960349040712) (lf 3211625)) (node (node (lf 1071953479747289230) (lf 6272532570977943535624) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 8707718983484380266544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762366017742) (lf 1144021519279570988))) (node (node (node (lf 2080497671) (lf 116561655005256) (lf 2080497671) (lf 2080497671)) (node (lf 105016045559979) (lf 1153018271159943182) (lf 105016045559979) (lf 105016045559979)) (lf 6510288969) (lf 16846250171)) (node (node (lf 86441664369572064459407374) (lf 8265060173910305767468) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356260921) (lf 846773497706807344) (lf 35738356260921) (lf 35738356260921)) (lf 9445746397716005126304) (lf 3326251)) (node (node (lf 11611234443) (lf 122606687879206) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 7010609516003201613862) (lf 119310502109321) (lf 119310502109321)) (lf 15638012073) (lf 3482023)) (node (node (lf 16174686381) (lf 1071944681372106760) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1153052358302613552) (lf 5436448841) (lf 5436448841)) (lf 132507192107217) (lf 1080976073842098252)))) (node (node (node (node (lf 1597579) (lf 105564391079976) (lf 1597579) (lf 1597579)) (node (lf 3825623061) (lf 6936777487219280986120) (lf 3825623061) (lf 3825623061)) (node (lf 1080987069898670284) (lf 8707718990081450033212) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16846332147)) (node (node (lf 3422724115) (lf 6862963501421172195358) (lf 3422724115) (lf 3422724115)) (node (lf 499771) (lf 1044923084413141012) (lf 499771) (lf 499771)) (lf 2056413) (lf 140204310388927)) (node (node (lf 1368103) (lf 7600977394952135344186) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 882806692772347960) (lf 141300197630113) (lf 141300197630113)) (lf 7852630117) (lf 3342661)) (node (node (lf 12685025453) (lf 950367285326413872) (lf 12685025453) (lf 12685025453)) (node (lf 100344827939109294114947140) (lf 7231970447087142141994) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016382146554406048989228) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 131952938975276) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091763) (lf 8781496930589865377800) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 9003074060844199149628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 819742003734659206) (lf 9371810767442782191646) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 8707709960891962720276) (lf 69823350956087) (lf 69823350956087)) (lf 761933) (lf 3219847)) (node (node (lf 31338833174537) (lf 8265069192104676802624) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 1062957274937262148) (lf 125907840344261) (lf 125907840344261)) (lf 7449927719) (lf 3318163)) (node (node (lf 12819194023) (lf 140752455172156) (lf 12819194023) (lf 12819194023)) (node (lf 61028331806735) (lf 7674674293757002055728) (lf 61028331806735) (lf 61028331806735)) (lf 13503521126143666995278) (lf 878301993499017246))) (node (node (node (lf 2885804043) (lf 123157785346106) (lf 2885804043) (lf 2885804043)) (node (lf 12953526455) (lf 801728704132038670) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 1153052360450097232) (lf 1728711) (lf 1728711)) (lf 1153056760913395896)) (node (node (lf 12684894357) (lf 8855355982071061905448) (lf 12684894357) (lf 12684894357)) (node (lf 12819325111) (lf 801734202898137130) (lf 12819325111) (lf 12819325111)) (lf 12986944728738600517712) (lf 3473695)) (node (node (lf 15637881001) (lf 8855446074954330406990) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 6494019617145101828134) (lf 57729796874309) (lf 57729796874309)) (lf 13282160193960348811304) (lf 3178861)) (node (node (lf 1450033) (lf 720657313366704136) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 8707746005082144538672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946225) (lf 1144021519950659638))) (node (node (node (lf 113810124955787) (lf 113263388508236) (lf 113810124955787) (lf 113810124955787)) (node (lf 138001394393259) (lf 8707709957593427836942) (lf 138001394393259) (lf 138001394393259)) (lf 15101272265) (lf 1711434936395595836)) (node (node (lf 8191210140627843104910) (lf 7084387493895012302902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806208975238779568176) (lf 1044931881311469616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 106994141370981130044981282) (lf 3424567)) (node (node (lf 1053944578930204810) (lf 122607358967856) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443769540) (lf 8707709970787567370278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491) (lf 3187075)) (node (node (lf 132503030833321) (lf 6789149491433807593480) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 8560136024794692288562) (lf 62128917192777) (lf 62128917192777)) (lf 132507191877809) (lf 1144046259834699888)))) (node (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (node (lf 7852154901) (lf 7231952413996934955016) (lf 7852154901) (lf 7852154901)) (node (lf 1745107) (lf 8707746011679214305340) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138)) (node (node (lf 7748434236364146507923) (lf 9371765731446508404766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 6494019607249497178132) (lf 4362575917) (lf 4362575917)) (lf 1728715) (lf 9445881518900173848766)) (node (node (lf 10847144912192639614982) (lf 9371873833230728282170) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933327044768) (lf 1098979474886524984) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16443580645) (lf 3457357)) (node (node (lf 1941677) (lf 1062965522348212272) (lf 1941677) (lf 1941677)) (node (lf 114912724082885) (lf 9002857878166480322602) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823917) (lf 13087719478))) (node (node (node (lf 7305658333200028598407) (lf 109963377180726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091751) (lf 7674728314962298044424) (lf 105015777091751) (lf 105015777091751)) (node (lf 680007) (lf 7674728344649111994430) (lf 680007) (lf 680007)) (lf 16577781943)) (node (node (lf 1269907) (lf 9371864810638310735902) (lf 1269907) (lf 1269907)) (node (lf 69823216705567) (lf 9003074038853966594068) (lf 69823216705567) (lf 69823216705567)) (lf 14832804045) (lf 3178761)) (node (node (lf 57728186064937) (lf 9371900858127027437632) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026932878649893058) (lf 1062963872007028816) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16577847527) (lf 3473761)) (node (node (lf 16040583339) (lf 1062965524495695952) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929432590) (lf 7010609521500759752752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194343) (lf 1080971123556745246))) (node (node (node (lf 1663115) (lf 112163071557696) (lf 1663115) (lf 1663115)) (node (lf 1531963) (lf 1062937482520002574) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 1153052362060709992) (lf 2023647) (lf 2023647)) (lf 2056315)) (node (node (lf 1810581) (lf 6863008545114027376684) (lf 1810581) (lf 1810581)) (node (lf 17114325179) (lf 882798996190953514) (lf 17114325179) (lf 17114325179)) (lf 1585320401457315920) (lf 3211559)) (node (node (lf 8560118009301034123400) (lf 1004406080123928584) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 6789194543922755797030) (lf 57729796874249) (lf 57729796874249)) (lf 15638257833) (lf 3342701)) (node (node (lf 7583703085) (lf 765699906710355976) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 8781587024572645507120) (lf 62127843434573) (lf 62127843434573)) (lf 62129722695761) (lf 1008913531397734458))) (node (node (node (lf 13892706439) (lf 139651667968076) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 8781587005880947834894) (lf 102816351084699) (lf 102816351084699)) (lf 1007709) (lf 2089087)) (node (node (lf 15100813471) (lf 9371783759039157452854) (lf 15100813471) (lf 15100813471)) (node (lf 1441187619047669808) (lf 140749300826160) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1876163) (lf 3506491)) (node (node (lf 59927477723179) (lf 129756533358700) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 1153035864956862502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 3416479)) (node (node (lf 1466419) (lf 6494019600652427411464) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1153035865762168882) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347121) (lf 102265185058846))))) (node (node (node (node (node (lf 90119) (lf 116558836432926) (lf 90119) (lf 90119)) (node (lf 133603213631667) (lf 6789194527430081380360) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353743) (lf 8560136028093227171896) (lf 132506252353743) (lf 132506252353743)) (lf 9445818464107210014896)) (node (node (lf 5436219407) (lf 131955623329876) (lf 5436219407) (lf 5436219407)) (node (lf 9224227824150619963546) (lf 765699907515662356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1007691) (lf 115457101795695841518534718)) (node (node (lf 417827) (lf 7527136375461634375738) (lf 417827) (lf 417827)) (node (lf 106115691323553) (lf 936846589766008882) (lf 106115691323553) (lf 106115691323553)) (lf 1925315) (lf 3506497)) (node (node (lf 12684992683) (lf 1062965521677123622) (lf 12684992683) (lf 12684992683)) (node (lf 15772262603) (lf 8560081977201117233194) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3383707))) (node (node (node (lf 2617368583) (lf 102266124582956) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950966112276) (lf 9002839845076273135624) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 64327135043605) (lf 8707800054874742849596) (lf 64327135043605) (lf 64327135043605)) (lf 16443547861)) (node (node (lf 1237015) (lf 8855274911780210950174) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 6936768486617095995412) (lf 12953559213) (lf 12953559213)) (lf 2056347) (lf 141304358904033)) (node (node (lf 12282290311) (lf 8265042170506912530496) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 1062952876890751036) (lf 1663171) (lf 1663171)) (lf 1941733) (lf 3391829)) (node (node (lf 16040468651) (lf 1004417078730031164) (lf 16040468651) (lf 16040468651)) (node (lf 14832771277) (lf 1153049059365027882) (lf 14832771277) (lf 14832771277)) (lf 1080994218401956012) (lf 13826023502))) (node (node (node (lf 9740205152082650513412) (lf 131953610063926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651826838) (lf 1153035862943596552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 8707908145663846449220) (lf 974871) (lf 974871)) (lf 17248985273)) (node (node (lf 12550660251) (lf 7600923341861002149928) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 846768000148668454) (lf 140200686117051) (lf 140200686117051)) (lf 1040479) (lf 3293455)) (node (node (lf 11342766217) (lf 8855355999663247949896) (lf 11342766217) (lf 11342766217)) (node (lf 13893181639) (lf 1071984265401319528) (lf 13893181639) (lf 13893181639)) (lf 9076870068535266164902) (lf 3228003)) (node (node (lf 16040583311) (lf 1099008065611399276) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967695) (lf 8781496952580097933360) (lf 131405666967695) (lf 131405666967695)) (lf 17114718439) (lf 927848737165393964))) (node (node (node (lf 1679533) (lf 139650862661696) (lf 1679533) (lf 1679533)) (node (lf 34638576050203) (lf 6936768483318561112078) (lf 34638576050203) (lf 34638576050203)) (lf 1777753) (lf 17114816747)) (node (node (lf 10551960982613777399830) (lf 7600959372857044434988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 140748898172970) (lf 17114325151) (lf 17114325151)) (lf 9445746397716005191888) (lf 3195179)) (node (node (lf 10994736873683535806474) (lf 950352989795991572) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614601) (lf 6936777503711955402790) (lf 114912455614601) (lf 114912455614601)) (lf 16175145161) (lf 3375473)) (node (node (lf 11216124835161333661736) (lf 936836692550746120) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510223439) (lf 8781713125362212110384) (lf 6510223439) (lf 6510223439)) (lf 13577312605488242360368) (lf 1080971125838446656)))) (node (node (node (node (lf 1204359) (lf 94569274638376) (lf 1204359) (lf 1204359)) (node (lf 133053122240658) (lf 8560081958509419560968) (lf 133053122240658) (lf 133053122240658)) (node (lf 132506252353737) (lf 7231979464182001549372) (lf 132506252353737) (lf 132506252353737)) (lf 9445818463007429755056)) (node (node (lf 1225023082331226120) (lf 139654083887216) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362575931) (lf 846764700808478740) (lf 4362575931) (lf 4362575931)) (lf 1827037) (lf 141304358887615)) (node (node (lf 15302230184) (lf 9371810782835944980538) (lf 15302230184) (lf 15302230184)) (node (lf 106115288670369) (lf 140749435043890) (lf 106115288670369) (lf 106115288670369)) (lf 7315726437) (lf 3195205)) (node (node (lf 12685025453) (lf 950362886877184042) (lf 12685025453) (lf 12685025453)) (node (lf 1679437) (lf 8707664936990316838954) (lf 1679437) (lf 1679437)) (lf 62129722466349) (lf 3506559))) (node (node (node (lf 11208302727) (lf 113261241024556) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 7674692286165279014920) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 9003056046445689634876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089207)) (node (node (lf 10671546503) (lf 7600923336363444011038) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 8707691946493453205524) (lf 35738356244511) (lf 35738356244511)) (lf 794717) (lf 1157564758318907584)) (node (node (lf 31339370061863) (lf 8855355995265201438784) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 1062953976402378814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 3359067)) (node (node (lf 12819243151) (lf 1062972120223285308) (lf 12819243151) (lf 12819243151)) (node (lf 15906611405) (lf 6936777509209513541680) (lf 15906611405) (lf 15906611405)) (lf 69826572574823) (lf 16107044931))) (node (node (node (lf 109962438189190) (lf 112162668904506) (lf 109962438189190) (lf 109962438189190)) (node (lf 35737953558569) (lf 747685508603494414) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777863) (lf 1153049061915164752) (lf 1777863) (lf 1777863)) (lf 17248755897)) (node (node (lf 1319067) (lf 7527172394363048755240) (lf 1319067) (lf 1319067)) (node (lf 12953575583) (lf 1098969579281874982) (lf 12953575583) (lf 12953575583)) (lf 2089183) (lf 3359007)) (node (node (lf 11879653513) (lf 8265069198701746569292) (lf 11879653513) (lf 11879653513)) (node (lf 13893165191) (lf 1099008062188847212) (lf 13893165191) (lf 13893165191)) (lf 13282160193960349040680) (lf 3228009)) (node (node (lf 1071961176731369614) (lf 6789041405042750504968) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 1153025970023153712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1974385) (lf 878304194132918326))) (node (node (node (lf 5301854223) (lf 123158724870216) (lf 5301854223) (lf 5301854223)) (node (lf 138001528627387) (lf 7231970431693979353102) (lf 138001528627387) (lf 138001528627387)) (lf 15101272277) (lf 1144052310303654074)) (node (node (lf 105014166282383) (lf 8265069181109560524844) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260913) (lf 855780696961564720) (lf 35738356260913) (lf 35738356260913)) (lf 843877) (lf 3178801)) (node (node (lf 129205167038635) (lf 116009886548010) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 7231970444888118886438) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3506545)) (node (node (lf 12953460905) (lf 1098966279136378888) (lf 12953460905) (lf 12953460905)) (node (lf 62128917192781) (lf 1153055656837546032) (lf 62128917192781) (lf 62128917192781)) (lf 141303419363561) (lf 1144026468625399884)))) (node (node (node (node (lf 1597587) (lf 109962437656616) (lf 1597587) (lf 1597587)) (node (lf 7852204083) (lf 7674647250169005228040) (lf 7852204083) (lf 7852204083)) (node (lf 1080987069898670280) (lf 1153025970828460092) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443662515)) (node (node (lf 10134659219) (lf 6863008537417445982238) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 1062937482922655764) (lf 4094124077) (lf 4094124077)) (lf 1810587) (lf 9445881521099734106334)) (node (node (lf 10846928731713944436742) (lf 8265060181606887161914) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7121298999747529801888) (lf 936849888300892216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7315693637) (lf 3424585)) (node (node (lf 15906250925) (lf 950373882396278832) (lf 15906250925) (lf 15906250925)) (node (lf 12249124497688531386436) (lf 7674692304856976687146) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507057873101) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 139649520484396) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 9002857859474782650376) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 1153051259596275772) (lf 729159) (lf 729159)) (lf 16577880247)) (node (node (lf 1269787) (lf 8855337962174994251806) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 1153024868632461332) (lf 69823350956063) (lf 69823350956063)) (lf 15101305045) (lf 3252619)) (node (node (lf 57728185999399) (lf 8855365002464456196160) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 1071964474192019524) (lf 125908377215173) (lf 125908377215173)) (lf 6912794663) (lf 3375457)) (node (node (lf 11476983951) (lf 950373883335802942) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 8560118009296671146032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735787) (lf 878304192522305566))) (node (node (node (lf 1171595) (lf 131953878499386) (lf 1171595) (lf 1171595)) (node (lf 12416639145) (lf 846764700405825550) (lf 12416639145) (lf 12416639145)) (node (lf 2023635) (lf 1153055658985029712) (lf 2023635) (lf 2023635)) (lf 1108019664322756792)) (node (node (lf 1548449) (lf 8265069178910537269288) (lf 1548449) (lf 1548449)) (node (lf 105015911309471) (lf 828755800662409258) (lf 105015911309471) (lf 105015911309471)) (lf 12986944728738600517712) (lf 3490079)) (node (node (lf 15637749897) (lf 9372026976508780085344) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 6567806593440074252326) (lf 44535120437257) (lf 44535120437257)) (lf 13282160193960214593576) (lf 3195245)) (node (node (lf 3288703017) (lf 6936642379230459625480) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 1153029268558086192) (lf 1712209) (lf 1712209)) (lf 62129856913489) (lf 878307492936286266))) (node (node (node (lf 13892706443) (lf 116561923440716) (lf 13892706443) (lf 13892706443)) (node (lf 105015911276715) (lf 1153024868229808142) (lf 105015911276715) (lf 105015911276715)) (lf 1843417) (lf 1711434936395464764)) (node (node (lf 8191210140627843072142) (lf 7379535399074901999670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238779568176) (lf 1062946279820984368) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1892581) (lf 3506487)) (node (node (lf 1417261) (lf 116010826072120) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 8781496947082539794470) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 3219847)) (node (node (lf 132504104607917) (lf 6936723444023752441864) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223433) (lf 8707709977384637136946) (lf 6510223433) (lf 6510223433)) (lf 141303419347177) (lf 92369580261406)))) (node (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (node (lf 4094107669) (lf 7674674271766769500168) (lf 4094107669) (lf 4094107669)) (node (lf 1728707) (lf 8781532987974186729532) (lf 1728707) (lf 1728707)) (lf 2007157)) (node (node (lf 1220629) (lf 7084387480700872769566) (lf 1220629) (lf 1220629)) (node (lf 499757) (lf 6936741465019331723284) (lf 499757) (lf 499757)) (lf 2056403) (lf 9408965512754617893054)) (node (node (lf 12282306727) (lf 8855446063959214129210) (lf 12282306727) (lf 12282306727)) (node (lf 9445602263833815416992) (lf 855787294031331388) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15638241477) (lf 3490125)) (node (node (lf 15906349229) (lf 1062972119417978928) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323595) (lf 1153024870108856362) (lf 130306155323595) (lf 130306155323595)) (lf 132507057627309) (lf 13087752250))) (node (node (node (lf 1122313) (lf 112162400469046) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 8560226073697495678984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679959) (lf 8707800055974254477374) (lf 679959) (lf 679959)) (lf 17249001717)) (node (node (lf 1269899) (lf 9371873817837565493278) (lf 1269899) (lf 1269899)) (node (lf 69823216672799) (lf 765703206855852070) (lf 69823216672799) (lf 69823216672799)) (lf 1810645) (lf 3211529)) (node (node (lf 57727649128457) (lf 8855446067257749012544) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276696404162) (lf 1071971071261786192) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040911047) (lf 3490145)) (node (node (lf 16040419471) (lf 1062977069569114216) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 7231970450385677025328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203907735759) (lf 1144021518340046878))) (node (node (node (lf 11476787339) (lf 113262583201856) (lf 11476787339) (lf 11476787339)) (node (lf 34638710399027) (lf 1098966279539032078) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 1153055660595642472) (lf 2023623) (lf 2023623)) (lf 1040507)) (node (node (lf 1810621) (lf 7600878308063751618604) (lf 1810621) (lf 1810621)) (node (lf 140200551866527) (lf 936842191719497770) (lf 140200551866527) (lf 140200551866527)) (lf 141302345441489) (lf 3227943)) (node (node (lf 1400875) (lf 950373879711924232) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 6936768496512700645414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16175145189) (lf 3162479)) (node (node (lf 4362477609) (lf 792721504474628104) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 1153035865627951152) (lf 5436465229) (lf 5436465229)) (lf 62129722695729) (lf 1080971125435793466))) (node (node (node (lf 13892837519) (lf 123159127523406) (lf 13892837519) (lf 13892837519)) (node (lf 138001260109995) (lf 1153035863346249742) (lf 138001260109995) (lf 138001260109995)) (lf 761883) (lf 14093884496544902529118)) (node (node (lf 15101075617) (lf 7822284278442500816950) (lf 15101075617) (lf 15101075617)) (node (lf 1441187618913452080) (lf 828760198708920370) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1925351) (lf 3350935)) (node (node (lf 59927477755949) (lf 129757338665068) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 1153049059096592422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 3473789)) (node (node (lf 3959873587) (lf 6789167505832317108232) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 1153049059901898802) (lf 123709085573325) (lf 123709085573325)) (lf 132507057660081) (lf 105563719991326))))) (node (node (node (node (node (lf 548871) (lf 123155906297886) (lf 548871) (lf 548871)) (node (lf 133603213598867) (lf 6936768480020026228744) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085556937) (lf 8707709980683172020280) (lf 123709085556937) (lf 123709085556937)) (lf 8892402629997261095088)) (node (node (lf 5436219401) (lf 139652204838996) (lf 5436219401) (lf 5436219401)) (node (lf 9224218816401005428890) (lf 792721505279934484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 614427) (lf 141304358985975)) (node (node (lf 15369347241) (lf 7600923351756606799930) (lf 15369347241) (lf 15369347241)) (node (lf 141300197744801) (lf 1044932980823097394) (lf 141300197744801) (lf 141300197744801)) (lf 1990851) (lf 3522881)) (node (node (lf 1417387) (lf 1098994318696153126) (lf 1417387) (lf 1417387)) (node (lf 15772278987) (lf 8707655929791062081578) (lf 15772278987) (lf 15772278987)) (lf 7584194667) (lf 3408255))) (node (node (node (lf 4765048839) (lf 105564659515436) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 1153022668803866632) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1153035866433257532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615636)) (node (node (lf 3691241495) (lf 9371783745845017919518) (lf 3691241495) (lf 3691241495)) (node (lf 105565801365676) (lf 8707655917696434176020) (lf 105565801365676) (lf 105565801365676)) (lf 9224371956932425629850) (lf 17248952545)) (node (node (lf 15503646887) (lf 8855337980866691924032) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 1098981673909780540) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3473749)) (node (node (lf 12819243175) (lf 1044951124644003900) (lf 12819243175) (lf 12819243175)) (node (lf 15906513101) (lf 9003074050948594499626) (lf 15906513101) (lf 15906513101)) (lf 1067481769849749676) (lf 14228676692))) (node (node (node (lf 110512261111943) (lf 139650191573046) (lf 110512261111943) (lf 110512261111943)) (node (lf 1515577) (lf 8707908112678497615880) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 1153051260133146692) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443580601)) (node (node (lf 12550627475) (lf 7822284270745919422504) (lf 12550627475) (lf 12550627475)) (node (lf 12953575607) (lf 936839992696242214) (lf 12953575607) (lf 12953575607)) (lf 778271) (lf 3375377)) (node (node (lf 15637749927) (lf 8855365006862502707272) (lf 15637749927) (lf 15637749927)) (node (lf 15503794375) (lf 1099005863165591656) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 3342691)) (node (node (lf 855780697633505422) (lf 140753462091886) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405532717199) (lf 9002857881465015205936) (lf 131405532717199) (lf 131405532717199)) (lf 16040911055) (lf 1008913530458210348))) (node (node (node (lf 13691617418) (lf 112163608428616) (lf 13691617418) (lf 13691617418)) (node (lf 94905178124558541550665754) (lf 7674638246268285353998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510288981) (lf 17114816699)) (node (node (lf 10551960982613777399822) (lf 8265042159511796252716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9371810785588751548574) (lf 801737501433020464) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8302034753247350751392) (lf 3244331)) (node (node (lf 10994736881380117200906) (lf 950356288330924052) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035269) (lf 6936804525309719674918) (lf 128107132035269) (lf 128107132035269)) (lf 16175145129) (lf 3408241)) (node (node (lf 11879686313) (lf 1044923083607834632) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9003074054247129382960) (lf 7583965263) (lf 7583965263)) (lf 13577312604388730732592) (lf 1144021520621748288)))) (node (node (node (node (lf 1597575) (lf 100066832859176) (lf 1597575) (lf 1597575)) (node (lf 133053390676114) (lf 8707655911099364409352) (lf 133053390676114) (lf 133053390676114)) (node (lf 1008921229322191048) (lf 7674701321951836094524) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1990771)) (node (node (lf 149538950479880) (lf 7084306415907579953182) (lf 149538950479880) (lf 149538950479880)) (node (lf 35738222026797) (lf 855771900063236116) (lf 35738222026797) (lf 35738222026797)) (lf 1810643) (lf 140204578889967)) (node (node (lf 1867944) (lf 7822320309438543102010) (lf 1867944) (lf 1867944)) (node (lf 141300197695665) (lf 846777895753318456) (lf 141300197695665) (lf 141300197695665)) (lf 7852597349) (lf 3227973)) (node (node (lf 1450157) (lf 950362887279837232) (lf 1450157) (lf 1450157)) (node (lf 44535388921925) (lf 6936804527508742930474) (lf 44535388921925) (lf 44535388921925)) (lf 7315693645) (lf 3539327))) (node (node (node (lf 13355786375) (lf 116559775957036) (lf 13355786375) (lf 13355786375)) (node (lf 34638307680295) (lf 8560136001704948105224) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 1153049060572987452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023655)) (node (node (lf 12282224791) (lf 7822284265248361283614) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 7231970434992514236436) (lf 69823350956091) (lf 69823350956091)) (lf 6241820749) (lf 3162371)) (node (node (lf 26940786663433) (lf 9371864829330008408128) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 140750240350270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 3391835)) (node (node (lf 16040583345) (lf 140750105501756) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 8707664940288851722288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574799) (lf 16107724912))) (node (node (node (lf 13423149193) (lf 113262180548666) (lf 13423149193) (lf 13423149193)) (node (lf 4362543145) (lf 765699907113009166) (lf 4362543145) (lf 4362543145)) (node (lf 2023641) (lf 8781713142954398154832) (lf 2023641) (lf 2023641)) (lf 1153056760913527000)) (node (node (lf 1269909) (lf 7600977385056530694184) (lf 1269909) (lf 1269909)) (node (lf 17114341567) (lf 140748629737510) (lf 17114341567) (lf 17114341567)) (lf 1826975) (lf 3408159)) (node (node (lf 15637815465) (lf 8855365009061525962828) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 140753327358060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 108807456308923179341512744) (lf 3309929)) (node (node (lf 1071961176731336846) (lf 6936615357632695353352) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297806) (lf 7674728336952530599984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946281) (lf 878307492667850806))) (node (node (node (lf 9961593097067773902854) (lf 131954818023496) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103916399648939) (lf 7674692289463813898254) (lf 103916399648939) (lf 103916399648939)) (lf 14564368585) (lf 7852630077)) (node (node (lf 8191075032088930599054) (lf 8855446056262632734764) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 882802294725836848) (lf 35738356228145) (lf 35738356228145)) (lf 876647) (lf 3244337)) (node (node (lf 12550758539) (lf 122606956314666) (lf 12550758539) (lf 12550758539)) (node (lf 128107668971721) (lf 7674692302657953431590) (lf 128107668971721) (lf 128107668971721)) (lf 7449976939) (lf 3252619)) (node (node (lf 16174686377) (lf 140748226887688) (lf 16174686377) (lf 16174686377)) (node (lf 6510223437) (lf 8707691962986127622194) (lf 6510223437) (lf 6510223437)) (lf 132507192074449) (lf 1080987068958376032)))) (node (node (node (node (lf 106662426919046) (lf 112161460944936) (lf 106662426919046) (lf 106662426919046)) (node (lf 4094058517) (lf 6936804508817045258248) (lf 4094058517) (lf 4094058517)) (node (lf 1080987069898653896) (lf 7674728343549600366652) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577880243)) (node (node (lf 12013707411) (lf 7084369466302363254814) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 1098966279941685268) (lf 4362575917) (lf 4362575917)) (lf 1827019) (lf 9445881521099733975230)) (node (node (lf 10847144912192706764834) (lf 9371864826031473524794) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 9445602264933595545776) (lf 1044936279357980728) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7852564549) (lf 3375437)) (node (node (lf 1548461) (lf 1044951123838697520) (lf 1548461) (lf 1548461)) (node (lf 12249124504285802504266) (lf 8560136020396645777450) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507057873069) (lf 13087604776))) (node (node (node (lf 11208417415) (lf 102266795671606) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 1153024867827154952) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 1153052359107919932) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 3959676955) (lf 8265060166213724373022) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148511) (lf 7674701299961603538964) (lf 34638576148511) (lf 34638576148511)) (lf 15101305037) (lf 3293443)) (node (node (lf 57727112241161) (lf 9371873836529263165504) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 1098986071956291652) (lf 125908377247941) (lf 125908377247941)) (lf 16040927463) (lf 3408225)) (node (node (lf 16040419495) (lf 950373883738456132) (lf 16040419495) (lf 16040419495)) (node (lf 100948774286038799349235726) (lf 8707691961886615994416) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194347) (lf 878307491057238046))) (node (node (node (lf 1269899) (lf 139650460008506) (lf 1269899) (lf 1269899)) (node (lf 12953526441) (lf 936836692953399310) (lf 12953526441) (lf 12953526441)) (node (lf 1728663) (lf 8781713156148537688168) (lf 1728663) (lf 1728663)) (lf 1153056760108089528)) (node (node (lf 1810593) (lf 8855392010868080934952) (lf 1810593) (lf 1810593)) (node (lf 140200551866551) (lf 846770199171924010) (lf 140200551866551) (lf 140200551866551)) (lf 1585320401457348696) (lf 3522847)) (node (node (lf 101716705222793) (lf 122606285029384) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933166948361) (lf 6936741474914936373286) (lf 48933166948361) (lf 48933166948361)) (lf 16175145191) (lf 3244397)) (node (node (lf 4362477613) (lf 7674512142180183867400) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 8560226095687728234544) (lf 44535523156041) (lf 44535523156041)) (lf 62129856913457) (lf 900827140340645946))) (node (node (node (lf 10671480967) (lf 123158993305676) (lf 10671480967) (lf 10671480967)) (node (lf 105015911211163) (lf 1153025967741452302) (lf 105015911211163) (lf 105015911211163)) (lf 1777865) (lf 1711434935858593852)) (node (node (lf 8191210140077751713934) (lf 7527109351664846848054) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 1071953479075741744) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3359035)) (node (node (lf 33538393350187) (lf 116011094507580) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 9002857875967457067046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3375485)) (node (node (lf 132504104607913) (lf 7674593206973476683784) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965257) (lf 1153024870645727282) (lf 7583965257) (lf 7583965257)) (lf 132507057856689) (lf 94568603549726)))) (node (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (node (lf 7852236857) (lf 8560117987306438590472) (lf 7852236857) (lf 7852236857)) (node (lf 1990867) (lf 9002893916859104002108) (lf 1990867) (lf 1990867)) (lf 958579)) (node (node (lf 5704425491) (lf 7379535385880762466334) (lf 5704425491) (lf 5704425491)) (node (lf 106115557187757) (lf 8707628896098669903892) (lf 106115557187757) (lf 106115557187757)) (lf 1728667) (lf 17249067249)) (node (node (lf 11342766215) (lf 9371954898024021098554) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 882808891795603516) (lf 565315) (lf 565315)) (lf 1908965) (lf 3359055)) (node (node (lf 11879669927) (lf 1098994319367241776) (lf 11879669927) (lf 11879669927)) (node (lf 14027432139) (lf 8707718980185845383210) (lf 14027432139) (lf 14027432139)) (lf 1080994218402152652) (lf 13087801408))) (node (node (node (lf 4899020807) (lf 113261912113206) (lf 4899020807) (lf 4899020807)) (node (lf 9076653869361651925158) (lf 8707800026287440527368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778263) (lf 9002947961154144174142) (lf 778263) (lf 778263)) (lf 16577896633)) (node (node (lf 1532059) (lf 8855446048566051340318) (lf 1532059) (lf 1532059)) (node (lf 106115691405495) (lf 792724804620124198) (lf 106115691405495) (lf 106115691405495)) (lf 1810637) (lf 3227913)) (node (node (lf 57728185999369) (lf 9372026958916594040896) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276964839618) (lf 1098992669026058320) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040911015) (lf 3514795)) (node (node (lf 12819161231) (lf 1062977070374420584) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967755) (lf 7674692308155511570480) (lf 131405666967755) (lf 131405666967755)) (lf 17114734831) (lf 878301994438541356))) (node (node (node (lf 13624500363) (lf 116561118134336) (lf 13624500363) (lf 13624500363)) (node (lf 34638710399019) (lf 140748226936846) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 1153052362329145452) (lf 1630359) (lf 1630359)) (lf 1007675)) (node (node (lf 990895282853200020) (lf 8855256905078282829868) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819292319) (lf 1044928582776586282) (lf 12819292319) (lf 12819292319)) (lf 123709622460577) (lf 3309863)) (node (node (lf 32438613270539) (lf 950340894765252622) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912455614661) (lf 8560081975002093977638) (lf 114912455614661) (lf 114912455614661)) (lf 15638241481) (lf 3211631)) (node (node (lf 62126769446953) (lf 801728703729385480) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 8707908134668730171440) (lf 53331750412361) (lf 53331750412361)) (lf 62129722499121) (lf 1144021520219095098))) (node (node (node (lf 927828394254614662) (lf 131955220676686) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7010609527555859234970) (lf 1153049057485979662) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1007711) (lf 14093884496544902398014)) (node (node (lf 123158188531870) (lf 9371810780636921724982) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691389105) (lf 846774597218435122) (lf 106115691389105) (lf 106115691389105)) (lf 1990887) (lf 3375425)) (node (node (lf 11879686315) (lf 17181179987) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 1153051258119880742) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3506557)) (node (node (lf 7717969971) (lf 6936741458422261956616) (lf 7717969971) (lf 7717969971)) (node (lf 132505178595533) (lf 9003074055346641010738) (lf 132505178595533) (lf 132505178595533)) (lf 141303419314385) (lf 109961766567966))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131951999451166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266796662930) (lf 7231916385199915925512) (lf 102266796662930) (lf 102266796662930)) (node (lf 132505178579145) (lf 1153024871048380472) (lf 132505178579145) (lf 132505178579145)) (lf 9445818464107209818288)) (node (node (lf 149538950201352) (lf 131956428636256) (lf 149538950201352) (lf 149538950201352)) (node (lf 9224227823600260169882) (lf 801728704534691860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1007643) (lf 141304358985967)) (node (node (lf 1409192) (lf 7822284280641524072506) (lf 1409192) (lf 1409192)) (node (lf 106115557171361) (lf 1062947379332612146) (lf 106115557171361) (lf 106115557171361)) (lf 1089999768121016514) (lf 3547567)) (node (node (lf 15906218155) (lf 950357389318963242) (lf 15906218155) (lf 15906218155)) (node (lf 13893197963) (lf 9002803834970951778346) (lf 13893197963) (lf 13893197963)) (lf 7584194637) (lf 3441023))) (node (node (node (lf 9597689991) (lf 109962706092076) (lf 9597689991) (lf 9597689991)) (node (lf 34638441930791) (lf 7010609499510527197192) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 8707908141265799938108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800631)) (node (node (lf 10671546515) (lf 7379562407478526738462) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 8707664924895688933396) (lf 1564735) (lf 1564735)) (lf 6510321749) (lf 17248952513)) (node (node (lf 1035927981128999046) (lf 7600977398250670227520) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 46734412161093) (lf 140750106132540) (lf 46734412161093) (lf 46734412161093)) (lf 2007269) (lf 3490133)) (node (node (lf 11879637135) (lf 1044957721713770556) (lf 11879637135) (lf 11879637135)) (node (lf 14832738501) (lf 1153051258388316202) (lf 14832738501) (lf 14832738501)) (lf 1080994217999302828) (lf 15033983072))) (node (node (node (lf 11275411590) (lf 105565599039546) (lf 11275411590) (lf 11275411590)) (node (lf 4362543159) (lf 1153049057083326472) (lf 4362543159) (lf 4362543159)) (node (lf 1777875) (lf 8707908152260916215888) (lf 1777875) (lf 1777875)) (lf 16443449529)) (node (node (lf 12550627467) (lf 8265006128515753967656) (lf 12550627467) (lf 12550627467)) (node (lf 106115691372703) (lf 1044926383753330726) (lf 106115691372703) (lf 106115691372703)) (lf 1843423) (lf 3457297)) (node (node (lf 128105521160359) (lf 9371900862525073948744) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512007) (lf 140753058922600) (lf 13490512007) (lf 13490512007)) (lf 62129453998121) (lf 3178857)) (node (node (lf 1071961176731369638) (lf 720654014831771656) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405532684431) (lf 1153024870511509552) (lf 131405532684431) (lf 131405532684431)) (lf 17114718415) (lf 1080971124496269356))) (node (node (node (lf 1171471) (lf 113263120072776) (lf 1171471) (lf 1171471)) (node (lf 105016045559987) (lf 8707655914397899292686) (lf 105016045559987) (lf 105016045559987)) (lf 5973385289) (lf 16846315707)) (node (node (lf 10551960982613777367054) (lf 7600977387255553949740) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 828759099197292592) (lf 1581121) (lf 1581121)) (lf 9445746397716005191840) (lf 3309867)) (node (node (lf 12550774955) (lf 1062965520469164052) (lf 12550774955) (lf 12550774955)) (node (lf 114912455598217) (lf 8560118003799113007142) (lf 114912455598217) (lf 114912455598217)) (lf 132506789159081) (lf 3457393)) (node (node (lf 12953460909) (lf 1062937482117349384) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 1153051258790969392) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107241) (lf 1008918479804039244)))) (node (node (node (node (lf 1204363) (lf 102265856147496) (lf 1204363) (lf 1204363)) (node (lf 4094107699) (lf 1153018270757289992) (lf 4094107699) (lf 4094107699)) (node (lf 1080978823360118984) (lf 8560145037491505184828) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 7852679219)) (node (node (lf 1204243) (lf 6715389548831227346974) (lf 1204243) (lf 1204243)) (node (lf 4362575931) (lf 882793497827508244) (lf 4362575931) (lf 4362575931)) (lf 1810635) (lf 140204578824383)) (node (node (lf 1867948) (lf 9371846811632964010042) (lf 1867948) (lf 1867948)) (node (lf 141300197695649) (lf 855785095008075832) (lf 141300197695649) (lf 141300197695649)) (lf 7047258181) (lf 3293509)) (node (node (lf 15906250925) (lf 1004406082808283184) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162629) (lf 8707691958588081111082) (lf 59928820162629) (lf 59928820162629)) (lf 7315497005) (lf 10603487262))) (node (node (node (lf 10134610055) (lf 123156845821996) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 8707709954294892953608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 8781713131959281877052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023607)) (node (node (lf 12282159239) (lf 8855301933377975222302) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 8560136008302017871892) (lf 35738356211743) (lf 35738356211743)) (lf 761941) (lf 3187075)) (node (node (lf 57727649128487) (lf 7822347334334842257472) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 936856485370658884) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535) (lf 3490139)) (node (node (lf 16040468623) (lf 140751649865788) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 6936804530807277813808) (lf 1695823) (lf 1695823)) (lf 13503584177088541573222) (lf 17047249022))) (node (node (node (lf 1138699) (lf 116560715481146) (lf 1138699) (lf 1138699)) (node (lf 106115288719529) (lf 792721504877281294) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777815) (lf 1153051260938453072) (lf 1777815) (lf 1777815)) (lf 1153056760913526968)) (node (node (lf 1319061) (lf 8265060171711282511912) (lf 1319061) (lf 1319061)) (node (lf 140200686117023) (lf 792727003643379754) (lf 140200686117023) (lf 140200686117023)) (lf 1843297) (lf 3440927)) (node (node (lf 12416524425) (lf 8855446073854818779212) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 140753864228980) (lf 1646665) (lf 1646665)) (lf 13282128667113555558440) (lf 3342697)) (node (node (lf 1071961176328683662) (lf 7674485120582419595272) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125265038) (lf 8560172052492199690288) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946257) (lf 918841538581725238))) (node (node (node (lf 10671480971) (lf 139651399532616) (lf 10671480971) (lf 10671480971)) (node (lf 138001394393267) (lf 8560136005003482988558) (lf 138001394393267) (lf 138001394393267)) (lf 1777877) (lf 1711434936395595868)) (node (node (lf 8191210140627843104918) (lf 9372026947921477763116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222010417) (lf 936845490254381104) (lf 35738222010417) (lf 35738222010417)) (lf 876611) (lf 3522869)) (node (node (lf 15772115115) (lf 116010289201200) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035209) (lf 8560136018197622521894) (lf 128107132035209) (lf 128107132035209)) (lf 7315742763) (lf 3449251)) (node (node (lf 16174817457) (lf 6494001586253917896712) (lf 16174817457) (lf 16174817457)) (node (lf 7583965261) (lf 7231970451485188653106) (lf 7583965261) (lf 7583965261)) (lf 141303419363537) (lf 1144037463741677664)))) (node (node (node (node (lf 1409359877) (lf 113260972589096) (lf 1409359877) (lf 1409359877)) (node (lf 7852236851) (lf 7010591485112017682440) (lf 7852236851) (lf 7852236851)) (node (lf 696403) (lf 8560172059089269456956) (lf 696403) (lf 696403)) (lf 16846315699)) (node (node (lf 12013723795) (lf 7379517371482252951582) (lf 12013723795) (lf 12013723795)) (node (lf 532541) (lf 6936723450620822208532) (lf 532541) (lf 532541)) (lf 2056415) (lf 9445881521099197104318)) (node (node (lf 10847144904496058220550) (lf 8265069188806141919290) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9445602264933595480224) (lf 1062950677867495480) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906709733) (lf 3391821)) (node (node (lf 15906349229) (lf 1044957720908464176) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504260) (lf 8707709972986590625834) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507057823949) (lf 13087637548))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 7674701293364533772296) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 1153055657642852412) (lf 729111) (lf 729111)) (lf 17114783927)) (node (node (lf 1302683) (lf 8855355976573503766558) (lf 1302683) (lf 1302683)) (node (lf 69823216705591) (lf 1153049057888632852) (lf 69823216705591) (lf 69823216705591)) (lf 1843421) (lf 3350935)) (node (node (lf 31339370061833) (lf 8855392024062220468288) (lf 31339370061833) (lf 31339370061833)) (node (lf 954875284611965122) (lf 1044949473497514064) (lf 954875284611965122) (lf 954875284611965122)) (lf 15638257831) (lf 3440993)) (node (node (lf 12819193999) (lf 1044951125986181200) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 1153022671488221232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735783) (lf 918841536971112478))) (node (node (node (lf 1400971) (lf 109964048269376) (lf 1400971) (lf 1400971)) (node (lf 105565532897448) (lf 1044923084010487822) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827015) (lf 1153051262549065832) (lf 1827015) (lf 1827015)) (lf 1153055660596461752)) (node (node (lf 1548437) (lf 8855446054063609479208) (lf 1548437) (lf 1548437)) (node (lf 12819325087) (lf 855777398426681386) (lf 12819325087) (lf 12819325087)) (lf 1585320401457348688) (lf 3162407)) (node (node (lf 128104984289417) (lf 950362884595482632) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 6567833615037838524454) (lf 57729259970569) (lf 57729259970569)) (lf 15638257865) (lf 3309933)) (node (node (lf 62126769446957) (lf 747685508200841224) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 8707800048277673082928) (lf 53331750412365) (lf 53331750412365)) (lf 62129856716849) (lf 918841538850160698))) (node (node (node (lf 113810124955783) (lf 131955086458956) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528610987) (lf 8707800029585975410702) (lf 138001528610987) (lf 138001528610987)) (lf 761931) (lf 1711431637323710524)) (node (node (lf 12953329823) (lf 7822257256844736544822) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047702576) (lf 1098975076840013872) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990885) (lf 3391803)) (node (node (lf 59926672416811) (lf 127558315409512) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 1153024869840420902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3391869)) (node (node (lf 1080969475564863656) (lf 8560036922513145774088) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7584096337) (lf 8707718984583891894322) (lf 7584096337) (lf 7584096337)) (lf 141303419347153) (lf 100066161770526)))) (node (node (node (node (lf 1006706695) (lf 139649252048936) (lf 1006706695) (lf 1006706695)) (node (lf 7852204053) (lf 8707691939896383438856) (lf 7852204053) (lf 7852204053)) (node (lf 1728659) (lf 1153029269363392572) (lf 1728659) (lf 1728659)) (lf 958549)) (node (node (lf 14295408787) (lf 7527109338470707314718) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 6567833605142233874452) (lf 12953559227) (lf 12953559227)) (lf 2056395) (lf 17249067233)) (node (node (lf 15503532199) (lf 9372026955618059157562) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 936852087324147772) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3457359)) (node (node (lf 12819243179) (lf 140752455073840) (lf 12819243179) (lf 12819243179)) (node (lf 15906480331) (lf 1153035865225297962) (lf 15906480331) (lf 15906480331)) (lf 1080994218402152620) (lf 13423370312))) (node (node (node (lf 4899020805) (lf 116560447045686) (lf 4899020805) (lf 4899020805)) (node (lf 9076653869361651925142) (lf 8781587002582412951560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 1153051259730493502) (lf 974919) (lf 974919)) (lf 17249001657)) (node (node (lf 10671579283) (lf 9372026940224896368670) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 801732003874881574) (lf 12953575611) (lf 12953575611)) (lf 794719) (lf 3293449)) (node (node (lf 11879653543) (lf 7600977402648716738632) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 140751448309840) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3539297)) (node (node (lf 16040583335) (lf 1099005866588143720) (lf 16040583335) (lf 16040583335)) (node (lf 114912858300559) (lf 8560136023695180660784) (lf 114912858300559) (lf 114912858300559)) (lf 16175194319) (lf 900827139401121836))) (node (node (node (lf 1417355) (lf 123158187999296) (lf 1417355) (lf 1417355)) (node (lf 33539064487979) (lf 6936723447322287325198) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 1153055660864077932) (lf 2023575) (lf 2023575)) (lf 8523833403)) (node (node (lf 1302559) (lf 7379535393577343860780) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1062942981286101034) (lf 17114325175) (lf 17114325175)) (lf 141302345441441) (lf 3326247)) (node (node (lf 10994520700901422022666) (lf 950362884998135822) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 110514274869385) (lf 8707655927592038826022) (lf 110514274869385) (lf 110514274869385)) (lf 15638241449) (lf 3244399)) (node (node (lf 7583703081) (lf 828750301493657608) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 8781695110963702595632) (lf 5436465225) (lf 5436465225)) (lf 62129454063665) (lf 918841539252813888))) (node (node (node (lf 3288457225) (lf 139651802185806) (lf 3288457225) (lf 3288457225)) (node (lf 9224227824150620029098) (lf 1153051256509267982) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1007699) (lf 14093884496544365527102)) (node (node (lf 319523) (lf 8265060179407863906358) (lf 319523) (lf 319523)) (node (lf 106115691389089) (lf 855781796473192498) (lf 106115691389089) (lf 106115691389089)) (lf 1892547) (lf 3408193)) (node (node (lf 11879686315) (lf 1004399485067329574) (lf 11879686315) (lf 11879686315)) (node (lf 5302231115) (lf 6789194546121779052586) (lf 5302231115) (lf 5302231115)) (lf 16846250155) (lf 3539325)) (node (node (lf 7718002739) (lf 7674611221371986198536) (lf 7718002739) (lf 7718002739)) (node (lf 123709085573321) (lf 7010609525898806263864) (lf 123709085573321) (lf 123709085573321)) (lf 141303419117745) (lf 112160789856286))))))
set_option maxRecDepth 524288 in
private def p24544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28dc1188209040e184c04a8a41044227520cbc6e3142607f400282590db628f40cb8a2b043608744ea8a41012a32b236dc6e3142605cc36d8cd08dc706144ff81fd000a097c66846b78d6e1d6236dc1fd000a0a2c094825919662824371809513aa088410d8a411436184c0a08151041227d451d82250db51b8e0fe8005051604a412c8cb3141232b41038a41044a087450d814102a227d451d86db8a5e176c36d81e28daf1dc436b41fd81fe040408189f513fe284c371814114361d0c0c18a2b043608744ea8a41012a07f23a1c0ff13ea1b8c0a08a1b0206284c08089ff19be275404a810f09ee149c1068a4104da087451546e3820227fc133c22d020e099c52046af82e6041a002c0050d5e1ac6291819902111abe002822d1482041c51e8195199909a6294810c84cf060c51582170442284c4ea8095021a13dc0b3820c845b149c08641fd82ce32b2002c2671426001450d820f19a21b82002c26714261d140028187196628240a88a3b147a176c285814113ea14bc0948ca5196628240a88a3b147a176c285814113ea14bc094822d146e336c35786d7036e045c01189ce800b1d141348151147605044fa852f04ce284c09489ff19ae33540fe86e30d621b6408b8005197e28f42858742997f06643a24ca5822a28fe66e86d68e8b099c509810f0a4e290410b82191456035c4ea46db8dda0454359c6b30db51d0e665856f0dd213c435b874484d332cc504817304d233244ff426982e6054451d814113ea14bc1338a13025232cc50480570e8628fc08784f50a12148c294852702e228f451c8a4102f615b418e860f145613c41348741146e1ac41168cbe8e8705cc0a089f504ce284c09481bb0372273c51b8023045a044c36b86af0e8e043c0a88a3b028227d42978129196628242848523147a176c2a546e18426331a139c32100660f1c29d834c84cf32cc504827313aa02543a1810f09ee14742918527041a28ec51e8a410bb6099c370817702f632944ff46e18252078c37586af0dc2332c4ff826d199b19b45154ccb8ade0582133c27313aa1d0c08784f718c208942938a41012a08346598a09199a28ac136826713fe28dc66582ed1435333610e82eb143608c451b474384e6275404a812919ca27fc6738ccd143605040a88cd713ea28ec1128cd50a5e318437186e50a0a183430986670d621acc52086d90e86143408b8c9b000a00744e784f1002a15c42b780c7147e28f40cb81c3050533360cc8ccc99d71674674c5750aee1292666cce513fe335437086af0dd6339c66682a11455333651e8173025232cc504821d05de29040f185db199a28ea66ac17319a9339e672827313aa025465682071482089466b8a1b043a334266bc9ff02e604a466b4ce584e6275404a8183030e28ac51e8167195a19b45204ce183c61b5c3b886ea994302bc1214273825232cc5048ca113fe337c0b98183030e28ac51e821b0442286c520814102a227d451d852f0a16176c6708273146e0bac0f186ed19c71acc3a5854a99c3184c129820899bf043c27a84f70a4e29041108a2b04da334e106800f02e132866598a0919a63284664c177196a28f2650ccc9044a334c6518a41043e286c0a88a3b1966282408784f71942082c1c58cd9801e0192669c129196628240b98cd3143605040a889f5147614bc66c8a3d0ade142c2ed81610dc233763578cdb8e8e152a66cc197145608845208643148533260948cc902e6334c50d8cd7828205444fa8a3b0a5e045436c86b10dc633560b0856f033228f2669c21b19a306545154ccf869e1542666c641148533266658cc91435332e0948cb3141205040a889f5147614bc08a86d90d621b8c0878523147a15bc0bb8160996706346558a1b19662754664c21f198f328c5204cc58db2330e3b986e2998306340834cbf8db2045265ec31f0a520ce219dc31f0a520cea65dc0ff022932e628e8108996f1dc43704cb58a46043a659c18d1956286c087810709ee1474293813f14820874515821314260254630820d0c5e099c329844f048532c62368caf897610ba386c76d0e1932b6309820c995705240834ca98a52042a653c58100ba05c2652c26d1455328e293810e994314242918a3d0ade176c0b08c9f8b221b843b88750993b082427b810e8b4f12cc23584e48337066c2d1c5a309ea169a64dc1010046045a4a6c7830d95251622286cf0ede1ca249fc94d127e250c1ed8944927f0fbc1f2893e993302e405e820c929b0fd41f483df1299325e010852f022d325602e84a489bf131c26f84dd0d26127c1e44c93898e106423584609923131c23986a509cd323e26383fb07020f2a646c0b701d9322e2bd85c899130a141bdc6690cce141a1bac37b08960dd2214c31f0852149419e4c878a52043a2bdc57d0af61292642c0b901760052391c7350aa71de439145518aa613ac2a84c838ef21cd2640c14915d910f6221843d0cf931fe264834307020fe41e54c7d82ce07940e54c7b8686131c1ff83ca98f3199434b4c77899618dc332869b18eb06ec14149ef93de280c0998a0a98e719f413fc6d30e7a1e2a13ec27f094609f2638c52d0ae216c2637c0a7017e03d2636c0c301dd088e0fd828b044531ae1578c6498d312fc23284a709a9319e05b80ee98cb0294071405580aa01642524c6389ea043a630c0950415) (q (ReplayFast.packedGroup 6 0x26620f809889d3131c27444e7898e139a272c4c709c9138e26384e288631064218442d883210b21c4c32307110cde18f833686730c7c19c43cb89920f2a1a6c32106990f3626483cc879313241e443cf89920f3a1e8c4c907a11a6e265869a8d27132c349469789961a5a079c4cd01e5319e2668c6681db133407640ef899a03ba078c4cd01e11a5626586948d33132c34c4d9388e2364a6b5c2d31ad50b1e07b82c698df13346374d9b815a0b7407ac4cd01e936661f58587189d365e00580a09b2b13241a1846099bb132c3158cdc9b27131c25a840509c936463be871b8e7a1c6a6c7c7270ef9102626384089b1b14742b54d8b8c561a746c4c4cb19bb199466e44d5897e135268ec6fd05ed1c4e3b787128da71b4c68e82f09b0f0f5447447818f06130c3c0867c9b0b1e0c3c08d809b0707ec5d54d818cbe130c15b86270cf9337e66f8d7f886e10d46394c9d899a0b8464e4d7d811204dc043408d808202326bdc041141d358e2628d629af31d8c2f1435b86820d6a35ac62b0ca1001e00387310d69319626282bb18c932962658ca49a870d0c6a147278e7a1c9a364c7070d911c763c1871c9aef01044134d759a261d8a215c4190855150620c85409ae71cfc38282fa8ecf1da43b34b5d889e117c32849ef96ba04f44f74ccd898a3332664c2f5199233d26b8ccf70dfd35be16a80c318ee35aa6b6c2b918e7130c6394d078986341a6b5c4cd015a030c07a4d6983de0c526b3c3810949345625f84ab0cb6345211ec291164d08ee11d845f047931ce63980e29a1313346844d65851e0bd2652c2d51949358e0718cc905f1331e66382f69963106465846f78ef21bda6b0c417064e10922e0c5c11abf18c431a8506995f10646574d5d890e34326adc4c7081611c427147058e0e1c126acc7890e3f1da438f427f898a0aec13f4d158cfa345426a4c6d899a0b6c6364d53898e03e46a94d0b86f6342a6abc2bd053e0c4a163c0b7058d134623483f109a1355620e84a49a170b4414082830406342a676c4a70c3e33b26a9c0ad05ba319a693c62f0ca1102625a840909c509fe32d827f18c91cee23483f309a51b2e37e87030f061cf4365873b1a4e038a36ac7070da9354611786f18ede1bc26a7c62d0c52141a6a6c4731a9712dc69b427f84fe3432666cccd01c51dde3bc87770ce9352637e87030f061cf4365873b01c611ec26a4d478f0207843c18d469a0b0ac46828d10998f331c3c04d478dfa0bca6a2c4cd05ae31b26a1c5bb0791350626582cf01de128c34a4d3f89960b3c6334d3d8cc619842834d3b8da6347417b4d398996199416d869a885f106425c842e9a6f1064217442b865e10aa69ac4ab097e1bf4399877505ee135c2ee86749a67145c2cf4d31961e0bbc5754d2f883210aa696c73d0e7534ae04a82069a53132c17185bd0d31156e055834708c115562ad85549a4f10dc26a4d2583f62fd22e1c5c10b86141a691c65d051e19ca690c5b30b6e141a677c29719dd337e2618cde858f133416380ad01dd347e148867299bf135439987830d961e0466f4d018986340268ec73d0e05346e14b8cbe9a3311d42b1865499e7131c2398cf29a2f196c6348d0d1a2b1ccc689c7830f0134462618627056219f2687c3170c860c4a686c4c30c4e0aec33e4d0b82de141a684c2d3015a31b2679c0fb19e5341e33e8d058f021e0c37e82f49a070acc2628d01895632fc6738777086a1de439a84d499ff02d432e84c5014a07ec15a82650dee1de436680e299fb189c1588ce699f7131c25b84e699f3320c3394cf78ef21dda67ac4c5055602d40714cf3896e1aa42734cf18e4e1cf43be867299df19cc6418c6899db105c23284270e4631a2673c4c30cb632fc33e8ce58eee1de43c24cdf81c6110c33e4cdd85b21a52161c6650c56132c35082c30d29320e64187768aab18ac26585550a0e198c2d9869299b71064311857b0a0d335e12382f499ab186c3394cd18e7a1b4a666c2f519931b2c663c7830df932fe32d86728b4f131c2d34cb388de194263dc46d097610b22a0c4b9065e10b21c3c38718f514fe2a0853f08c132963328c9d8c6e1a5201bc541006d062602b818902e12906280859e947b15c451c4a3b805e118226fc44b089a137a51cc05102c528de31784750ad2194a509c613041527fe30b820a8e1f1cc438749f5868e00524eac31d08460caa4e7c00b04151d662e5859c8caf11b42304037806e049a327c64f089a195a3a5c76d0e951d162b9859e818b031c06280148dc7147408746e18dca1acc64d46ad8d5a001a36dc5230b3d1456296833d8baa152a196c31f07520cf2133c31d0a2a108c196424f8a3a04320ffc31f067907f601b8460832f065408341158a4e0422002c115021a065c08a81fd000a149c1338a4113fe0654515825f043a284c36d8a1a832f041c08ac1fd000a09640cb811514361b845098ca31482087c3714115832e328c0cb81fd000a290408a8a13049e28ac36d874513fd04560a88a3b0a1a05044fa852f032e04a40fe800503fe07ec08785230a5228f451c831d0e8a27fc2b7811509e21b643b987408e8b318c0fe800504b21d0e02b8170849f065c0fe800504b2093c64e46e393aa025408784f70419093e0cb81fd000a096412782a4832f07f4002818513fe1b8c50981971436334436dc25904ba) (ReplayFast.packedGroup 6 0x9f274ec49f0d2d36c60558db09d370afc18b4d41889a113c6a04de7892612441678de71d330b3c34a4e978b7a180a739c29d1ce53a5614485830ce93a4e2c3865d0ce93a460618e8f80f603c272ece5d01d13a3605c80dc9d1702f414f80dc8e3312b41938718891312243be4cf180fe296a213ccf1084d3a260b881bb1d0f198c34d4e858b1e19d2741c09301613a0600780a09cff11e426a4e7d8796070c1e44e7b8e2e0e5273cc6270f031e042694e778a4606640874e7580a2057a274c40309d139ce15f8e7182ce0a0a737c06b14e505ae0b585069cdb11c42734e6b87ee135a734c2af014a1d6c17a46b78d6e1642733c2510c5e34623c0c7810e65399623a856306e1349e1288d269cc701ec1e84e618b0e0e5272fc56908291b6e2bc86da882f209407d84168c13100c2df86089cbb374c1dc4e579aba1cca724c02b008d336666c820a9c830c8c2524e378b7a1a6264bc5bd18f1105e41280f71c6e325c416882f10621fd425386a7082e20cc68b88211c66094472b8822897f010404544178d4e129c31582c3104602d432e84171c82392441084750592209c34c83f30e7616a42dd873310561c741a0806b0771105e26584a7097e105c366894d0e521ccc1be8e530e760f8c413874f1055396e12881ef1c71396635382511caf0a7c72a4d198d4e346272ac1ef057e0c52729c4a709a5325e41280fb192d394630f8d1e9c83345c7018e411065393e16685c70d31393622f80f49c97048c00a4e498f2e1a8431582c31046380c41082c91b5f094434a86991b5e391e32a86630cc214d428c85069c8b19843124e439a7a1a4a379c6f30de23344632c78718c938fe4118e33816a0ae432f8cde992f325c4164daf8d421ad264bc8251c6612bc30f882f18d21cd467b8d1f104603dc3fa8e3f057a1e5c72188330cb618bc3378587105201840838c97023636ba721c4af0c3e31a439a8cf71a3e390616188229c7f12bc30f8c690e6a33dc68f88231042345c16188329a3f197468f45618ac20cc41b84dfd80d637f41db4e3d8ad219520b7c16f050538ee25e84a49c730b1418a4e37905a11944174e358b0e20a2719c255020d38c62b2864e9c5f148419c4e2d818201c4076434d869a11826a4c0a51a9138ae0358dbe8e33109438c83968e5719743954e059c0a0382714c34b00f2323a713c69f0d69389669684d49c4701ac52a4e218cca1a6a70fc45b06f138761a183c89c3734b426b4e1980d60392392c725084d385e07a8e1580de01d400a4db387fa0e046d94e13897a321406e4e118d3a18ac32a4e0f8c561a4a30cc2030c31383603d80f49c17189c6d6455f8abe141a704c52903fd381e38f87389c0b11041da4e03856a02d46cf4e018b5a37fe1dc83b7088237f624280e09bf7120c1ca4df9868610426fbcd130e3a37d632d85ad0cf610fc1dc45a18ae616826f9c7470e5a16ba6f8c45b07a137be17080ee9bdb185c6304deb896e32426f4c05300c9379e22f80ee9bcb102c25b847109c9378e05b8de1815a0b740774ddf872a120c337433388da188c1998d2e9bbb019c07a4ddb8ad2157c19c4d49816a35226ecc0270091375e1718dd58cca1a526e9c71f0da1374632d867a99430b746504dcf890619ea6e6c4870cf905b60b682829b9701540324d5d929a344c632cd5d18c937262b6850b0a9a1cc62c887310e91371e13d84a49b8b030c07a4db7857636dc6864dc380ca370600480489b7f0d041da4dbd8a9613c43a44dbb8a3e194a63dc32f019e31ea6dcc38309491db6057876c9b6f1e2c66880e69b6b11cc35284e29b6716fc1e647238e461092392c5530e6a135238cc7190e4936c605380149b5f1db41214dad8cb619f26d5c5870bc136a62278c8c9b4f28e41bb4da58a4a0ce26d1c3810791368623984b709c9352632f82b518e5350e1bf83b499df12141da4cdb814e0262665c51b0671328608d8242992f04846504c7786fe0eca51cc45b0ca51e0e24186748ef3046c11d47738c5e194a3b8c02d08c11dbe19a8d2e8edb02a400a47698c42336a3b0c4ab19dd1d6e25f8d488d9712fc36545558d3a15523a9c2d118ed088e12382228e9f10046a1473b897e1cea2adc4cd0ab51d0607f8a388e7b04d464b47078202332a072c4c501c9044e07f811289b312fc26c411781fe045a08cc0ff0231058e080816282bf04040af4161820205820b2c10102c90ca618e832886570c7419543b589820ed2213c417084d109620b842489af12fc26b467d898619f2074c4c501d1038626280e081cf1314073467f898619fa33dc4c30cf51a0e2618682877713041dd43b989820ee21d9c4c107650ede26083b68ddf1c1c37744898e7a122235ec76d0d7913c63b984f08e171dcc38547318ee61d4a38cc7690e311b1e3b486c6888b1dbc22247298ef21ca238bc7790e2d1cae3c1872a8deb1e0c37a46fb8df61d82397c6fb0e9d1c4637d87108d871cc436146bf8e621afa356c7710d591cb63b8875a89e31d0427844898e5e1222395c72b09111ca63968488888b1ca42224d6d8cbe02d46b644d1897e13426cfc0a501c7131407144d3897e134a6cec613012e08d4105442b88da12e4215468189861a02635c4c518d534fe07b8d3e98f7106463d42678036099a51ec101147928de1298a36991b13346464c79899631e230cc41d0c31))) (q (ReplayFast.packedGroup 6 0x3de407084390e521b327f1c6a31ab53f86192861b09653f7e31b82df0d313f7632d865d12153f667ec823a9f2712c47c94ccd85ea33343bbc6ff090e1dda7edc0070db93f6608d881a989314142818323189104260a58108830306042d14fd7831a3b8a7eac04110311bce2f48692845f1bcc15d822e9fa713d427b866a9fa302541064d4b88d6352c6d28ed09f9f033425243978546168a1c9c39308ee0e5a7e6c11d03912ea65d7821517510d961b28cca9f9709540f583129f930a8c2d18b4a9f8f27b452eca5d15f13f163368c569f2b079c7ca4fc38c2219aa7e0c347008a0dda7dfc06b07693ef601380469f772214193886e8213149c0c681089f7308ec12180a904193ede3b680151f6b048c1214fb382fe3e927d8c52503fd3ebe31b86989f5b064c2d14fab889212927d4c4cb194e015c252866302e13e9e14888508e5713143954ed987ae3b627d2c05700c93e8e2c7829b0ce13e1625d8c6599623e12367c6cf18c93e8625d84a49f3f059c0e54f9d82ce071a1e7c5bf079d01e603c80149f37320c68f46318c6238da7c9c65d1f253e662ca85069f2f0b3471b4f95858a0c4a0b4c1cd02d2072a7c9c2931d093e460f783169f1f163c1ca4f6388023d8a749c0b718ce03c40298e929bf30ddc6fc83749f1b019c1e84f8b8cb61e027c4c02b00951c8e1f383270e46134a779c3cd07a20d0c20a4e879de63a1c2ce4c958996199464a82829f0f079c18a4ddf99ee1c5c258858f1bbd3e1665e843091f311342278f3a91330abc15588f89127224c44c88a485e70bcc7c1cd710ce13e066b882f69eff2c6c2708c0c9efb076c0ea880a9ef713c43ae4f7986fe01ac0708dd307692ede5db8ae69eef0a540ea82fa9eeb3dac5914dfb88f237ea7b9c09f00293dc62c386709edf2ba47b6cbc709c22ef27b5cc3309c2308a5dbcbb109c22eda5fbc0a101b92fce16c8665173b02f41508e7097172e2c5ce8bf704be30425c5cbf3172e096c5c54bf384c209745f94f6998c605c27b3c321083611827b2c58b0bc12fe65dd8bc508462a8a44cc2ab1131146e28d81fe973f2e7c5fc825f18493d8e2df8e1c8e5702d439547b18f6200527b0c2d71d593d5623883ff09c93a4e05580930029226615482ad11313a262588e9280b7016c7444db7814a36da3b0c61f0ec1226e158889a9e7b196c6884e8380523a0a713c4731c4d37be0568dee8e9f132c3a74ed188d63cf2690c5ad1da219fa37cc65b0566337a37bc2650df21bdc66887851ea91a5e69d80e48c6b13441f887390ece1792318c6350c6234f469086968caf106432b4ef786fe3bda775c65f1dd534c61478e9285d734c417482eb15cd0c6e353831a884f187c2134f5f8962377a7aec46f1da53d6e7ad85870b1e1f1a7adc7e90b121f027acc2a7062512ce23584b31a5d1f0e3e187c90b5a1f1a624c66b0949311e6238bd50ba23122085c14b02153d5e0f38e389eab02d47a9c2b91ea319f47a7c44301c53d360fa831a84eb09d4252471987d21c6270cc2b91c31399618f83211cc93d2e0a68cb89e9311bc7a3c4bb08593d16237842c9e8702b41214f418d3a383a79fcef30b3a15d43494dab87de36aa79ec4b308593cee08d82d10485157e2ac855e9c8f11cc34f862b1c4e1a6472386948cef076479c46718ce211e433b4f398b12178279bc00900c90cb6290832c9e6b16e42da85068e7b03fc39e4f338ae20582798c5650d553cbe28e81530215227e156889e9e5b132c26385ff0d5514f629e81269e57213c3fc8d1710a93ca61bf865b1dd53c9e1b7804a9c9700ac01381c882d305a472548a7915a0c9c45348f1857223c2792c6e50a623c8e01186b302313c8601581269e3f15bc0b145918ada16426a4c6271a913c762ea81e29e3712ac719489385660ac4156889291370aec15b889a9e3300847834f17856a242a78ac22719753c4e02881629e2315c40b14f0f8baa3c36296854c9e17008c7834f098046045a783c531022d3c162e58ef29e07014c03e4f01804614bc08b4eff89ae136423b84330769394e2328e529dfb153477dc72f0dbd3be6013807c89db0d9c65e44eb89d613b42c84ef786820f741da4ef580f635aa779c5730b39369e23a8da68e33119c38c4ef18a2e147c3264eef88d20f742694eed88d21362775c3e10b5a3ba433d8435087e134c70383b29dd31e243c5871f1a5a0ecc21984d286d7146c1b5833896872d2457a85db16853b9e3b387389dcb1b2439f4ee38296041a770c4b308d6139a76fc3ed07ee21da76ec3b708ee134a76dc6970d3218d469e4ed98952134a03bc4a907d6134a038c07700e2005252ec07f14b93b5e2068ed58c160f0c3014ed3897634ba72bce5709a939ee73d873498f3171c63c4ed189060eca767c0f3094211741e84ecd8412185c30a86949d9728d4764c07f14e53ae675c8c669d8f124424982829d8b047c2a14ec385fe2be22a0c46d0a813b0623683789d7f026400a4ded850637b413e4ebd9abe1a6275dcc671d4e3ae605b80ab01e2014c00a4eb78cba19ca730c3ef1cc13ad60ec8af28b831a542e086969d670a7c18b4eb18cbe1e02757c49f07593ab606180f09d57113c22e83769a2b189c68a4cff852233fa392c4a70e493aa610b822e99b702fc66d4ea7814e319a752c0b701b93a8e1e184109d430dfc1db4e9f82ce) (q (ReplayFast.packedGroup 6 0x35f4845873519ee214c255865b20aa018c411430781be133c07e83070e6631a4212842f065e135421b84351ada2212217c425060e1ccc78d8cd4884b0c1c3998c6901be133c07e8d7d21160cbc427430781be133c07e894d085e0c1c7a98e03084a399c4224425884a31a483f8946884b1cd467b8885094e3942183c42f1afa24347b1830718d2213a183c4070e6a154c42a884f08ca037c26780fd1ad2345c18384750ac61a9c68c864f08b618bc30d8371084a23da486c42f1afa349c634907f1219349e6be80df099e03f42178d2707fa1cd467b8855109e129c3538d5d106a196c12882c503de16fc18a8e950c0d349e42a908b0e6a33dc4278d69121f129c144861f197d10be06f84cf01fa1a9c237832f085e3d4c66a890f07fa034c437829107e6309266ad07f10dd243e4a68e031ea61cd467b887f108a38141488d2709563352197c46f0d4e101c2b1832f06ea0dc422d802d0caa0954023442f81be133c07e8d7d085e0ff4069890f07e64232487c90f1aba396a846c6a7184a215414d8d5d104620d40f98e3984a238e272dc6a71cb623ca217cd7d085e422e83f8848885f35f442a80df099e03f439a8d6919ee0a24068842f0c3641226b4cd5d0d4e20d4426825121060a9c6b44f53816a344c4a6865f1ea531ce0528c72a0fb01ac1f1907d09b211ec23b843301ca374c7df40e1886e0382844c47b09ad038603580e1076d335e39f870519ad421e2e390769bfb01ac1f1907d09ae0a9c399869b129a1c742d48dfc8e4b119410d821d0e49405e80b873ea10b3574835508387c633ba840c0e501ce121c21e507f87e63bb283ec3e309ae33bc399507b9fc233bc37e4e69848e39a283cc46f08c141de16c8e209e730f8479c50758b7a3d02839c5650ca935f66be84cf01be0b0c07e4681929a344c33f8681090e3d3a837c6131cff149c312475b85661bf4381875b1a2634b473f843c9afb35f406f84cf05ce03f2834c65b052e419e1238d049afb35f406f84cf01f935f60678d7c8c6b151c31a5055853641526bed06900c6419c20b84ab1afa1cd467b906f110a222c838c61f0ce141be32d829b197e19d430f8589110535f66348d7d09ad41a60679068a0db12ac2328426a0d71ccc26b5069853e018c833841705361a9c5598ca3020e30dc12a821f180d419e03184bd0669419604a80a0a0c7147c312433599460cd408750618cde087433a505f8cb619d282ec41f083a082a819c2992065092e12582f89a431a0421f8d208d6b1a7431586b50c9a159412b505b9a5a1352212c3250849416663f81af2079415e14184a50342068c22883d098e7189c63950558b1219d2217c46f085d386e70d878a9afb0fdc4414bb183be31fc81e83f900ce06bc6be8bb09cab1a9c1288e5499df1c744a6806b01ce03942208cee847f091411f4e4188363902829c4ab0ce941461fb84d8a09f0a5c612504d87c62482825c3f307ee24925e2cc31173205dc5e246f38bee1bca824c4ab197d411e1c083cca08b197425584d5207f320c33a4425894e109280ec65d0b12407246ec1e103aa23726b3c4c91acd38161f1806b09071c744a68487090638127b1c3811ec538060358e0080f330943368c4e80e701cc03c4dfda07e37f2821c70b0e9137f61f18dfca08301ac6ff4f6583b23d9281fc441077140f61c083f91c393556283837b1aa940ee23d84d2a07318dc16486989dbb1b444a6871f0e663b7281bc20101313c5e08885a9039123f61a4846082db03140b6801491e323c478b88fca06b11dc1d94039824200e2819c1d705ed40c636582f6a05f1bec36f502d85de2b926d2c42d1b4a34da7cfc2d11f3d40ae7128702a053029415780e691330acc44c4ee79dce178a813c12d1e310ba617482ed15d132c67b98cb0a04b0bac58d502389221a52810c1cb0062049a390c5210a3e34ba070c7210daa038280fc589162d13ee27d859e8ce30a6c338501d852619d251dc0331475406e0138014a03333140b24d63855e02946b1443189f2005219ac33508613fbe7f787349ebf1c5c67b8f5ea02f1c1417b501583c20bda70cc0b51c313f8614c81d505ed34ee02a83888ce31624338439187223f8433740e39a76038a26fc4df0b76100c24784910792116c34950138d663c1a7c0c28f0cba3e04339469783c201ac34b501187f6139226ac4ab09a9403e1f283f510cd403643683df10f93ce60eb8f389bf7163c6fd8e84a01712c433a8483072140262df860283bb077417d4d4387ae350a803c1e11b554016052900386823fda478c2bb11e13fce1bf8ff2a0030a8406e44c5898a12927fbc06b06fe3fda46bc1db11ad3ffe0c28fa49f1b253405280b5056a1cac074837d1f190b5631b82d51c413ff61688b9c9d0b12c414c8e849ff7084c1324ff988e20ffc2714ff781ce374c7f947298c6e0b7c7f245819a4635c417a44c58cca3254141843b8b020e2221cc06b06fe12c426280b50556197407284390d9a10ec3944ff58b5238827f9c3db076938ae1f4837f1c5525ce4b984a49fe31a8c64bc2d9192d27d619089f49fdf33dc3384fed83ae0a5417d408b8d8a022a7f5c32507253fa6290851706e138de31b82df1c6d1b1e363808a9fcf017c3b64fe58d4638da7bcc5bf0c0913a61f7858b0729137e35185bb080613a426f84e2887313141bf806b07b6) (ReplayFast.packedGroup 6 0x2b3c2ed86af0252050c55d852f0a961d1c36b8f091bb22932873c1731dc543960148046a1c70e2c1944a3f8a5e008c51f50e1869e0e8419c471182e6328a360c7110d82010a86fc70b0e5e0ca42c5854ca1bb1afc02150db8a5e28fa86cc0d7150542d622d864ca1571b5c39e4f7f8a5e42aa6fac21f15a525e65a08357166125b682185508dab0d3c02440db9cee05cc36a896d12f625e456f81751646035c06d8a931b960194651800f16963dfc10c8b0692db05cc0bd817712da2b544b580d701b601946e5800f19463dfc6fa8ad09eff09bc30b820c9beb2a0c10c8ae08dab05cc5678af312e225bc0bc8ae901b601946e5800f01ae2a1436a810f194613dc57b820d21691e3610f8ae68dab035c542826f19462b9410c8af68497076c12546d19efe304a340c2b30d011b3636a878d0da21c7c0358df4887b1e14366865f087a33d286bc4750c5e094c71e50d59b621182869c2b31ea60a3c68e50d18b1e0e4a1dcc34107be0ee2867c65f0cfd3e3e1bf8f8e9dcb3b9425f4e9d8c561a742aa864c9b8f364433a427984f2371a212ce9d08494336315869f1bad40ee81d84d68afb2fcc35543898afa0e22865cd1f0eea1df44a68d2d19ea10dc26a4c7fa07a070c63f4d9588ea3652811c62b204637fa72dc50f1cb54326061866505b60a0a0b1c5310ae2058a51fca3f022d431e28b859c8c03155430050c585c601ec34d849f09460f4422e80f49e6332cc7988652a18741746308617094943062b786e0a17f02dc6f74fa39f4636447c750bd83be24aa85dcf7d104a074c0ec88c8a00302f480050b989623e3a85bc4cb0d0e01547e284a4a16b086457250b39a76129227dc4f309f5066e1d2819a9f8b15ec1de83889a4b0a4469240c1818203b262dcfc518b539761a083df00d63972858c3e5146d42be2f68554a15b005c286835708460cac855d0430a9d062e0c58ee2a15316b41f2865b1b561d8c63bc71d1a2631dc21f867aa02312d4808505ba0b61df27c8c2cb1f21429e16580f706251bde32f80b505721bda815d02b05ed389621a8e24847f1ccc4a680b5055633d4051823ea14b100c6da4d898c561a7c6c44db99b72141a823c3fb208d428e3528dcd896e03e427345558aaa19847a04d65848e35920eec24d03b933261458cc88eb71bf43ad86cb1a2610d46e65093815a3a52812c2dd2125349e6938f530e653936726869a8e83001c37346d385661a0468e4597848e1b4c6cf42eb8b2e141a174d02505d60ba45864171857e05c2370c6e10e8142863158698a13f427c5458b25043e2c3284fd09f1512087454a509f8436088458c4fd59faa21a284ec56f1e25426e56b8b1b04b6098456a4ad784b6097c56b509992460f7c49850978d861b9a374c6df0dd2058e08b800302c5425623884e29d1f0b2c74740bf817e03b2849c0ad00f6424605b80f4845f189c117508fa10237e420a508d946a0d5c60f508b868a0dda844c01100c9420623a8473082941f62ea85db18b9251615f8944a09712c473d504184d2043428e83769cf70dfc1eb85871cf6135a81dcee5011110c6218810ca03b184c1044e93819e3a4a7ddc50b0a5e0d642ec854c9f73143c39e83290e161b627cdc3e3176131d6061866518ea34e278ac12b1e293e5e2bf81709ec7133405b8e40847f1ccc39f86f50e0a099417a81f9047d3cee31782531e750eee38e8d13077536be16486370d4211bc6d74f4d88e612dc2714dcf9e8a189229fc0b701e10d3629f834c99ab07a479a8602928b079c14e83128ed712a41f684d68d071d8c3b5871d1a5a135c26c847708660eca23fcfbb10f1110620c841d0c490eee1dc83b7087e373a074c48708fe251407440e187c628dc399908901c1039607380e50882110c2428487077635643414c7b87c6420c63d873319a93b7625b80fb09cd3a5607c8c668d2719943494e5b86ae0ca2722c2551e993816825892307ea24ea700c2b1198e3cf26b2c2a91ac937fe239869f09cd35ce0f08d731cd537c6257861f084f109c21a8ce69aff0acc49a4d698c36347a698c24705e110be2178e528abb15742ab8d3c9a4f02d432f8d7f09b124d6689894d2101246648c82b9055624d248cc9050566246268bc90b0b5a242266ac0e701ca10dc81d4a378e3a253482044bf83b612fa197c4cf01be03f41838a3707c60fcc1fb8867065e21f251bcd7d146e213418384cf01be03f425584d709561cd467b855310fa4074031882a946f0c1c26780df01fa1a843158a370e662ec263dc6d11dba1c7c21983b881c3135c26c847701c12ec625584d6946f01ac4a6871d19de0a9c34c85a91bfd251e159890d87c62266677873320f9224e255901c8edf188c237876e8c67226444946198c66186237cc4ab0df123de2588d308ac319840d48fb8865f18ac35084751a32101c197856306160bfc326860b0d2a147c72245538c561a847cb44259be21a621fcc34907a10c1e18383f9084a3c6c44583f70ac222142a98c688ac310ac30d84ab1f36135a2a9c4a7085f1cd467b8e50884b0c1c1fc8f1b111621bc83f873519ee12ac80e806310650fe61838d7d084a215423a80df099e03f46be8c7b109e214c23284a718d20fdc72b87330e7e20d44a6871d0d920944700884d058a2ec463f903d06860fe440781c1146e158411d86130c4910966be830710aa)))) (q (q (ReplayFast.packedGroup 6 0x1bbe16583168d330f6c71144c181ee3e42244c65d09820dfc24445e3815a42422b5cb9b178e05dc6194223994612ca058c2230f3a33f431584cb01623d9c23787a31c7a0f8c34c40b18dde33f471e85e30c561a840588dcd089e19542d4800d00921a843d183e30f3e15ac2b28413000a07ac5ed8eed00fe1ccc38e83b88ad713fc27c85530ad5373600685e300921e8c71e83e319fa1bbc12a879f0f2a01046e645e399fa1a8431584cb08ea3d9c2f180b08d3310bc3d240b18026003481c8699059e02c22f1ccfd0c56132c23a8f670d423774190831f001a386c02383770a8a1e8c71e83e30b521eb43ca81df0d06178a70dc4751c3538f637787a69c37095471e4ddd88ea0c7c1908d190ac6095487283769b9b154c87b472388ca1c8a691c7a30a0613fc2e585ad0b9210446284ad796362b5c57f4cfd8f461bbc3d782590a06141433587a707c612ac7198793085e3d8c25d87a499af0a4474442cd859a3e1a635c3e3085d224e70d8d808f031a8485046ef844633cc3ce422384461bbc3c987a3051e02d415584390f42102434b87ac8447088c3d346ef84461bba37cc61f19f91bbe12c87a708e6133420d84b7016e373434f8c48847f335c7cd422384461e8c3c980b50cba0a3c25586f90f5e18ac1da8733047e25346358798876b3bbc37784d6847f0b7c11f42238f460ed426684ab04461e6405690f10f4a1e0439a8cf721ea224c3d64223895618ac11187a50f021cd467b889321e61eb2449c89311ee1e5c03187a08f033bbc72986ef8f3e0f4c1f08e650f59088e18f846f1eba12ec30d842d0136348c11186ef0efd0ed612c87a30a06141432e84ab0cd61ebc15680b71ec612ec25e87a50f4211941eb837f1db239e43c087330f3210fc16e871d0769102623986a508110ed61da80ad1bb90d36129834ca1ef104c00250f58c5643ce34e8d289c83131c25b80bd1c8143c6237862f1ecd43be05e82e4a1db196c3b050eb82a6093a874c62f099a02b47b350e38936125c23050df823607da86cc29f04f9247e155891e9f3316647cc4d3399d234ca00dc50d06ae006a856c4730d3e1932839c1b706293f6e0a7822c885f12ac2174f09845a1932783c4d5086a36b277ec5ad18ed372e252839d1b9539b631782531cd93bee317856504a61952351c4a107591576164863704a21a842ae869489bf1a8c26f4eb38c56388274cc2b1049538de34e8e369cdb11cc35290729a3b3d4c68e4de587ca3792690cd130e3a16b41f28d2099f711cc67d4e5b88de32ba6faccf31049379615980e48d9b0f642c3865b20be16b463b87748913122474440e58b5a1b3403580e4994332844134d8780f63d82650ccf31942364c4148825096e39b47aa882b03c242a434f8832998f331c33f4ca19bca20c21a6c0ad0c5e32820fec1fd069932ae00c8e5a96af003400980b11ecd2d4623786548abb18ac23a855d0ca9097e5a88b5b04be2d5a640c41f083212745fb4b1185be0b3412b4add81ee3aca569c0f705963aea472c0f301e2117c2518e9891c3208405287f487bb23841ee8d8691c323941eb88e08bcf3f6c78343658a2e179c2cf433587420d920c5cad303160cd41d38b1102e6328c59a80d7043e2a3a19ac18b066a05e40b98c8716392b6600b804295a7062c19a817702f205cc5698b1d15d205246544ad3821e065c2948c8095770d3c02649d58a5e2752542c52d0a9a42ac3a349d58a9a3bec64d418b866a05dc0b989d503162a1455d86e315e12aee0a48196950b062c4ea8a8301ae05cc6518b45162a087c5484a8382e61b8a3c6c72d0b61062e4ea833502ee2a0c1ab80d70316065c0a4814f13b5062e541835713aa0cd40bb878d13a2062c542478d95060d5c4ea833502ee1c4455d878d1576062c10f89de95772bdc0c589ea95072a0c0cb89d48a231c3c2884549826a1522541c9d5066a2a0c00c8ad89507275419a817702e62a0c2978ad3157a050455d4ad3950614bc4ea8173029204fc5608ca31596087c7844a838252275419a817702e62b745698a8319462bdc85680d715092b766558add0252144c0b9813f1496153c029874900ca1c2c8714cab825232ac289833519363bf43a4874d0e161afc194838b01b637d400f80429e13035c5404efd8252144c2a74df5829604fc4eb4cab8a261b6486f86de95bb04a42a489d5066a2b660bb8a8302962b4e0b9814f1577328c57380d715ee087c5424a8382e6276c0a489df1946035c4f5821f13a1275619a817702f22ba435781290296053409f89e116422b0c2a4c52f06ae00642898fb90e7a162c77e45118e9a152219ac173066a2b4c2888ad502f632ac5674511866a2b4c1d38ad902e6041c0a7814913b2144486c433582e6041c388833515062b5219ac129074e2b640b983350e223d2c0c5813f15c22b744ec8abb0a5e42b486c4335874e2b642898335069e04a40b98acf19462b84087851d15ba176c2a887490e16436400dc01b13a90e9e0b98c86866b0cd43578149074e2b5456987111507087457043a78e222b8406b8df515050cd60b98107159e05ec56a80d702e63c244ec8a830a222b6465e833b074e0cd2288c173159e328c570851121d21c3c3a68df5025205040a88abb15ba14bc1ab85db0a9943a600b817319462b8428889d506ae1b8c56e4f0982e63cbc56e850b21ce) (q (ReplayFast.packedGroup 6 0x14b4286813906791c3e09c8f1c883b107420c8e7e89d7053c023420d8fc20832142c70f0eae1d34275854c8463410c2a6420d9316127424d841d083e08341418285041608c44c48419083e028410d8962841b107420f820d130e262c20c82150142258a3f5c151049d1fa629386528fcb17b475147c586ae1f123f0c0d312d5106e20d841f00a6406a3efc4471f551f762988f0b0fb740bc2d847d9852e34023ebc9b506ae26da3eac3f307ee250a3e9c4191f411f462338d608f9f0fbc1fb89408d23116c34883c88f9b404c37247cb82263314383427584ee09d226cc4d9095640fa195c35706551f262f88ea28eb70acc3ad47c785b631d23e2c0191f711f0e1558d268d0712c434147c1859e23923dec6a71c891c8e25487228db705dc84e4187830e1b6a2b9c62b21590d962b98364887706347a5405d80ba10ea3b7c4b90edd1eee1f78f648f73403c806422f814a08ba063c0c719291ede2578e50877319ec6ac83b88f6b13cc27e862d0ab22d4431247b39dca1cea3d8c0b509560a3c81847a383c2358c17c847b0e0634b47354125824a090a30cc6670c3107fe25e84bb03fd1e2e19683a91d8238ba37cc6f90f1627bc09c813713ed1e2e37c89f116b204ec5b346f98df21e2c096812f14391e2e37c8a03026a2eca37cc12b026604c450546938a0213d431246859dbe221c1f788748d070f6c7c744ff968613fc2e885d5168113fe57985cd15e11096636845f1a7103c62e390c481670b8c2e3807b084a43143428e4c81630f843418f38802711c476e4011802203c43c94011802600443ce401399e6004a008c0b10f36004427f87ae802302c43cd86930566004c05980f10f460044006807d00d60b4453a86a50f591a4e6f287a2816702cc3cc40e587ca039227fcd89002502ce00980f1016213fc34987dd055e131c20d8f3d0f16334425b8c490166367a349c473098e18ac5ab44ff8026362483487ae877712bc1dd401380261e9a1ddc2970df103c600980f10f4d0c7e0c58af281e303e4078831f0f5e1a7c1719022863f19e423990e90f46140c27f83bb0b9617240f0800d21521e846c980490b5a07841f2831f166627a43cc879f05620d5c6908d78877719e417384b7192238ea078c0f119e60ed423990e901621e8c28184ff09f21f4c3e687e307ca03e472086590cca1f942e48e230b5a1e243b38677104a018c3ef859d0b0e2d221dac473214503c600987e101ee004c05887d905861fbc3d180f1076a16b434940f18162004c3ec82c1018603c4161850309fe17240d786a715b90ed616080c301e2019c68482c30fde0ed43e283bb0d271fb414f8e6487770f941dd8e78876b13fc00681e7128a3bbc7ce428780ce0eec83540139b9a02c43d18011001a0a1c03e83b50f6a004c2d4869301c21eca349c5a90f460f8c349862b0d3a37541538c7b0f6e3a847038f9a8d2716a43d183e301c21edc3dd865b0f61004e00987b90f661eec315869d0d251ee63de84ab07c624345d887350e2e1ee23dec7d71b161faa3dcc2a71f1e1ee43de82af0f821f2c71b87dc8f83362c3e487d10f7f07a47cf47bd8fa620945f987e48f7307bc2a981cb0fba059c3e4401389561ed41f1865b002622645d88db7054e0acc39987350e3a1c5c3dc8e2b0f7a07a40e581670faa1f2c73387d28f731ee43eb47bd9c563e3c3df87bd1cce20923dcc3e311320acc3e78e590fbd004e00987b28f6b0f8c03587b70f66362c3dd865b0f6216a4009d08903d2004a3d8c4a906fe3ba463b867b0e6610d4269401382ce004c008800d1f3e072c3d882a71c161e2c6968f9a8d331cfc3648086876b1a642678411001a004403e87a307c602c428184f90b3a0ed43e0862b0cca1ed453b87c30f721fa42548dfc8f870f8c3e1889901c20a9c7fa47c38b0e1eda3dac3e300d61edc3dc87b520ee07842d486831b551f0627c85030b3a133c208800d002201f43d183e31a461aac6cc8a7b00d61ee234cc4cf08220034008807d0f460f8c058850309fe0ed416185c90d3201ac3db87b91db21eea34cc4f90a0616741f18a7714f23d6c3e087b90fe21fa432d869914f636dc1888f9f10851f062e881e714c90ed627c85030b3a1f5c3d987db00d6161c53b42879b9a377427c8503076a167426784110f460f8c3e08d0916723d6c3e182870d562cfa143c0c3050d1f0e14e8b1f0cda251459f864316791f0607b87c1076a12ac3d187df1cf61f8a3e0c503076a133c20887a307c613fc1738f9b0e6a1ce438b8cf70ece1f046fd87c70b921aac62887c30542413a3e3c62b1a722fcc2d490070f8d1f063f48d230c5634e45f985a90cee1f02691c7e90d56348c3f543b59e521e743d180b10f3612ac1f18dd709ae1ccc38e8ef707693d9e23a83769def1e8c8748d6b08ea019c3d08ef70f3d3ca66ee829f01ee3992777c255024d3b662548f289cf31d8c33b4e658d4e3e4271ec29b20d937363d183e31bba37343d78e650f4a394c39a8cf71b9a1ebc3d2861f1c79399625e831f08de34bc30d84ab09ae1cd467b8e3da0920a6c03187969c77210c3f890690fc5388e2d686270cf53776058879a86b7151c1ad428782ce0b64332850500260a1a1dac3b50f321ebc3998d131e79375e315869d1bad17e62fc8b3e9b9b19942658323083602f471d4cfd88462ac2143c20b050d) (ReplayFast.packedGroup 6 0x1bf417a80cf0435044e17282250ba230d40e181bf037229cc5bb8b9b00461b6c37286b303be044a0c0c5851866168c0b985ab0302228c6094181986606045cd85a302e6074425b89ad03ca16ac6098263009a28d424487fb0d9a0ab46e346cd9ba62272244c90910c60ae442342639ff222bc455889f09621b3445d88a504c61222366c6cd055a228244fc89f117122ae45488b1215222aa457c8af12320dfc48289098566371a482c4b11fba19d43ba872b120a242a2c2c5851146304c72085aa9147228c484891f127916162c48584917f22fc2c387fe917f161c457ce79125a0aac48a48a3915e22fc15688a292130acc15c89088b570b940cf81ad035606941128b9b186a29cc5bb8f25147916162c385850ffe21e473c8c1305ca06b40d581a51cf6089461a8a7316ee1b942d58f229cf7067c0d58b9b1e2629ca73cc2b30572240a738ce631ccf03ec5934e639ca2398c2d18583164e079c5e38e6708fb168c4d789b100be03540658ceb1fa6145c2528c2d0baa177c61a847d1849399e4a9894f123622f463dc4b11ea631ea731ce51186623a40f38bc7110e17742ed81df0b0e30946168e5f119d396645e85871169394607e8b269c8b176c476c50b21b523a672288ed0b0e23a2520c4f7148115fe2bf866a914f229c4544d1791921de44214c7783162a4a482c909120a345c1ec8c769c9b062c5914e458b12163c4a746398e423582092c639024939062c4858f10ed38ee2c4858f12550e4642c839110b50c361868bc098e70aec6394d179a2e24120b5c37b02d53896186830b164d0e461ec83909c330b2c747807b1d9d385e1e181c49be707cc3538314863707cc18d4def8a62045c81785ae996b05cc65a4ddd823e23aa175c2eb075905ae0b582829bab010440f4dd38082203a3d8c2ab0f611ece1f987b28d9b12c4366448f8d3a123a6e6c5310b6111f624c847c8b23142c2c8432b8a1e0caa640c48d19012ece09a8fba80b706dc02d45b786422eca28cc45f0a3116ce2db85b30b7600442834dc98992415a542c4b11f45180609a8a84891f239c300447d891e3f12074c47d01d110f615c843c938f14b44e349f593ea0de26e3c855055620221d8c3b10fb936fe0338ff29b733db47ba85db1859367e643822281e318dc07843c18782118269cc37f1b3d2ece27c85051a71170e1908323176517062e185c09b57076c68e4121815e048412047a3855e1e8a6d1c3ed210934860b38d209b3f0f546df4d99a0d2210a319c2e50c66304a6c8c62b01e1235e0f088d69af316ec7a044b988321dbc25c837b1b7123f66b3866906f6353c47e4d6d8c5e11bc1298f309ac710643908cea8bc3161c2f04d6199d2167a6acc1b7182134761598d1c99ab3e6466a462d8c5a18a47cc4d3995420c8c73180109a4f40b457d4d2387f6368a380c0c305ae39c2363c6c70e0134868108f9c9a1b304c1768c069a0f18dc1708f4281e70b8c0798ea700223ae2079c2e301e201ec22f80f29a032af4578813513b533e61ce83a30949334e123884089ab33e426a4cd19a7a383a662c2a7175132765d78bb9044e2d6a2cbc2af0b2d325664e84a31bdd0bc637f82f08bc30fac2f047838c0a138430143b78bc21d8c3b2871d19ee1e0c1db4c7b8eea417a63ace2b1ba63862636c5db166d31463158c499de23cfa5facef30821128624f84a105010b3635082cc8623193c3148624860b09447ab4303860a2f1c1818c12860b0c1418843b98b5a0ee24c3c4ab0cba0a444c344359ea61ccc8288437086a35b25d4cba91cd5164e1fb889286230c445dc42eb8b260baa3f4c51d0fd12ece1e880108d3718ac34d4bab978e0c3c5744ba983c2405a045c06b19de022a40cc6831b223a12378c8191025017602e8274814b196c31380a5057634343c2878719ee1bc4337867520c23aa21c8c5ad0cb612c42c3837f18ee1c543ba8390896b12d46b34aa987ce3bb2472c811048e203210dc21b041e239210dcbf504362aa2475caa1038d239e190832307920042471c15119711f4622590b4895b12b43e843dd87ba23ac47383e711c52a862df80111e692a7e5d48a9f15412ea65d48a9f953e086c1088baa953f2a8c1078a9e96cf062c58b4b5d83162b7a5accf2f1946193a5abc143020d2d0e5a1810e96a3328c69742438c5e2d741214b4389ea13dc6694b3396822cc41a88b3895bb02f41414ad795ae2b745998afd043a08b45844b338426083c1168b2495bb2c3457d8217045a2c624ffc27d13fe0a0a468c3f707da234256bcad1045a427a568cfd109ee04324c5cad72136262c12e8ad090332054193881894f711cc272439587de161c1ca4a798956415253bc2f70dfa1c0c532cd131a5a3c1a4fbc5cf0bae2bca365c0b505561b2c17a49ef815a0b7470b49e988a615ec6a745918b9a16424e3c5cd1b9126fe4df8083010a271a4dfc9db0102293a243c4410c99121632d8db6872b12142438dc7072926de51389fd04c228422e1c6610cc6170c75e49b58a5e1b824c5d09b15f926266098bf504c22e6a4c3d03f09a525ae1f9842e92c7320c3374519889e14645ae4945894612442378cb30caa14d43b449438a1615b46f9854a8a33146432a48e584222aca44cc6231a991fc612382f28fdf3d3c6d647ed8cbe0ab417a8d071c4a1c0a3f0c66d137d1d5e0978f008a1b))) (q (q (ReplayFast.packedGroup 6 0x59c5cd817303da2f1c7f884b71ab604a412c82a708e63d342b28c2d004a30cc2f48c350a5a15c40b086e50e960cf42878cbd183d0096114802480bb0464089805d01f607ac74d405d80ba04a425b80bd04b226bc4d880e902e6059c5f981e517362f1c5938225045630cc3838cb70dd6078c2e885dd1b7230d461281450a6a385c645422582ce12dc12c835503ca2f1c5cd817302521c1c65b86eb03c6176c2e88c2d186a054c0e18eca81d320942d18e3b186501765938225178e017416882531a1901761128bc7096e02f44d789b100ba304c68681d5085a3fe418280e907b910b61128bc700ba304c0ea8d0d096e11f40748c7907bb23740f082b111dd03a612c8167085901761128bc7025212dc12c89af136203a41a78ff900ba2e6c2b48c2d0982168c619856b07b913065cd8bc7025212dc12c817306aa0f7638385db0dca1d2c2a840e9844a2f1c15a8129096e11f41d7847301d2168c61983dd0ad611fe0f0883087bb06dc0dc8a73186a17441ee40e984b2059c074842d84520d56619822b817a26bc4d8810519d508a65cd81730e0e1b940a08151029e1acc5bb8c2d0e7a28d2074c16705b20a9c05e8259135e26c40128c3319d2431c675851f0c9d00966038b9b02e62f1c0678105197a2acc21680250c9e19543148dce804b32f460f87070dca1af43598129028a054c5bb8a35004a008456c87cb06aa11fc2c28229045601fc0748db687bb06e40d88243986a2ddc2b687dc844b04a425b8259044a090c23e90d7136226bc05e830508fa304c0f285a3186604a42b48c2d07ba30d40d18c8b04fa13f466c43dd8b9a14b442182b112850c1633284c4848707942d18c331eb602f4182811b02923cec12187b50a32342a182c4b708e63d340a48c1303ca168c6198f5b017a301c1828a73077e069c0d78dc916ee30d43338669044e157c42185cd18590c160f280bd00ce0c146e486670cd2157c32a845b07a2068c66c827c860b0ebc094849f077a0a0c61a819d0ada2ddc3ee85cd029a30b2112c1ab035a06940cf8a73186a2ddc5cd85711e16014480c41ef829605342c0411983de04640898305058e217c112872907ba18bc2b18475022a19321eec2d30b6e35ac0b3827d04023852112cef505a608942e5812903da046c5e38b7709820f741a78567185a14bc65d86df0e5e153428785ab990e307a1eec40d184a07541ee44c183da1c047ce8667020a2a82182c1ef0232044c260830510bd14ce1a7840c860b0b5c6098c9710820ac444441ef8232044c1828ef503dd0c1608981190b5607bc05e82d700f6059c63789fe8233044c1828118804b14cc01281168e571d5c5bb43059ca2325c15f8c13100a395444482bb1081046608981191ca1072e46b893b03be231a08cc119057e0c5412a85ab060a16ac0b382bf062a43640e58bc71f7a28d43958ea30fcf0214612472b9a4214f6279810c83972f1c53981cb038a08cc39581410a791cae015807f146904662d581e71ca1044e08982b50226046439587e705ba304c260885f10a20ab444447e78e56044c3f3884110a2222432f8cd31a091f9e59380f710bd1d7e0b980648e57044c87a81188e53013440d872b146918ce0b981f68b03423461641198226046415ac0f9164d04660f781130232364415a893b1236254c1568c1305ba246c4a9865f1276419c42142b59b220464812885f10a221041548cd310a221044448d471b0107be2088c2503de253c1ed895083df104461283ef0fcd046607b8b268227044c0f78e51096e356c08c82b50b0218cc7a68e6d0806013451a87291baa01046e9881718ea2052394c86f109236ac4094633896e356c736804d146a16be42b80411021160625b8d5b1cda137e0268a35071b1ff402087f2856b04643948e5082330464319838d0569046672884b71ab62c9c2e5867909be16f40088c3508e6428415385810b5e04642aa8e9d1c221e0c30d82450b063e0c17a45af8b0216f485082a709be215c42c8837200a216a2c0c5bd21420a9c23984df0ff61fe400885bd0ffe12c42aa8e9d1c22186c122858082330a9c0e881ab033e069417b8a7317362ddc37e802300a215c4298894d0b5e1d7c3ae86b319860464701816483df2254089889b03de38e4679889d90a222246a48840913733cc40248958aa6044a395c04110d50e3617288f118250ad645882e5112a226c609418183522dda089cb27056a060408980fb117a22d472c838c856b060408982b5164d16ae2d188e918650ad607d8887056a244c2c3838d87de30cc612862b2102312215ac9ad056a12c42c38e8918661dd4395862b1e7e3bc42909081183e0e3461242b5856a16aa3f3c41112960f9461242b58fce18ac2ae8e1b11fe233c15a81df060516ae20a894107ea30922c2c7ff10060c9c3fe4181822639442c285ab100e1ffc0c08e508b5716ac36682ab10a51b364298c1319fe1b322d5c1810b5621da366c2df108516ae2d582a705560abc47a81e11f5e2f1c2e381af1cde24422d5cc13109602d40f0859705be20ea2c2ce5110b20604430447d927e103c61241818b0e30cc31584731891044e7388e63164e044c0c08807111621dc63d88528303044c619818108fa2f1a244c4b120bd098e85e88c08227044c45f88a2822706045e38c130226201c430888b0437214c37b8f5303f2) (ReplayFast.packedGroup 6 0x1fc53641138a621f6c78c410981aa032c25240078226051c084810b031e28d47a58c2d000e04d40c0400782260424003810b146a0e2c1d4843b0d62307c616813f03de143c6558f7f16ed04260a38113000e30cc08b8c2d031a08a40d18b9b0ade0e2c0be8a3503522ddc297818d029632a460f8109186e06a45bb81a317363ef40d68a7300a2326c36c8cc30e160594133825913122b44559417d831a0e2c0d48b77037e05f461241bf87160e843e28c1e82fb2ecc3a4870b195616aa0a3c113000e30d40a3810b146a05f461681bf16ee04d42968a3507160e941d48c25183e42342e9850f046232aa0dfc113028e04fc358417d8226051c0c78f4a828f044c0a381731dc6051c0b98c351866044c003838b146a10ec616850b0b9a06fc114817c837f10ec6168ca9074204fc6128b7706b218020beca35037e307a0a3cc351866044c003838b022e30b42c88751196e051c51a814b02fa2e6c51e8fbd14e505f60a5817d020d051e61a8007071616443aa870d0ea21b5c6558c1f028e1cf45bb4147822604fc0c68ca8822f10ec089c243184a0db461681470226001c5e385df07160ea43588c1f0252050c287835116ee0006297854d0e8e1d2436b870b022e0004194430582e60d92142d0431e1d090e1218147828e3094619836d185a142c5e385db000e0e2c142833d16ee04bc29783550ad606ec182435581060daa19ecc33178e070453981b5173615ac19e428586da051c3058c25178e30cc61685db022630d4473856d050a05cc2b5805716ae2ddc09783b114e6009c2758c07178e009c83981b7002a304c68682271086345c1008f68850b30cc61a856d028e0db46128bc7185a176c089800707160a142c887510e5a0d545bb812f1b9a0f7c4e3435582863ef20a3c36d0226001c6198c2d0a162f1c2ed838b07460d540a3856b036a06ec5bb8a7308fb04bc51f442d8a4e2a820a3c50b178e176c1c583dd16ee04bc2978361173606140a3814f1015051e0c281b9028d0d566198c2d0a162f1c2ed8c350c060f745bb835502e615ac216814f020d10b65e38b77185a04bc2168a3f14e510b66038057178e26bc4d88027036e41cc6098d0d0fc6089c64280151086345c6e582011f2d0d56097852d0a16176c1aa859087bb00ac0a1804686db43ac089404b804e012a074c36f01d10dae53981bb17360d862b786b70dd10d566718754867b15bc64f86da850b0c14612426392da32aa089c113178e28d43f38243874a001a089cc33178e044c0b9856b146a1f9c51a800707160e8460f8243186a06d45bb87c50dc630b2121cc1f0a2628d4003838b0dc630b409d81bfa11a32ac8218118822728d45e387e7186628d45e3800707160e8460f851302261b8c61685db027642341428caa828f2f1c68683151049044e031800681d317b407440079cee001a012c3af0a65001e0a38fd7028e001c5e3802521d630b4097813916ee301c01584ea804b30cc5e384cf022630942ee8fff173615ac2b78025069e06fc616860b0a1608ac468814316ed06fe6128c3306d6054c60f88d1071e181c1f185bf119900962678113184a0674305802502a60fcc4654113978e30cc2768c1f0a263ffc5cd856b02260d3c1b78263185a29cc2ed86db13aa1b9465b8b770e961bac0158f0f03c613ac61a81bf1a19044e6198415081a0ebc0898a732012172c0a98f270bda00ac1214305810629ca15ac72f0aa106761f687d4828f051c0c6819d045304a4083419d946a30cc21d8c2d031a3ecc0328b9b00a615bc539819d04522ddc2a485aa8453063409f8106833b202c09f89b516ed051e51a8007178e051c0948228828f051c0b98fa50ad5051e5e38a35099e051c3f38bc7146a06741a78ec904c730cc616850b178e176c0298065030a2e6c2b7822b16ee070461a86031e1e14b42088747075e1e32115c52f0a9a089639786e8833b2f1c51a8ec91dae10520a3cbc7146a30cc3f38bc7146a3b242678a35028e0db41b0834f066a307c00c87e5186a06745bb814520810676010902721ba1b720a3cec90a3a105420687e50b960ebc61a856d028e2ddc0a2810c828f409c8178dcc82331734786410b8a46063c0854113804e3b540a9804a81d314d40a98d8c80bb05cc2d14025984a30cc305838f1996307a009c23304ad001e08c84b7022600940098d5b00ba03a400385fb1e99001e02e84b71ab6013451a82591866051c1128b77034e06a40ce8a73186a2e6c00f80510ada04040b286e7195208b460f8223186e0c7400c8fd5000e108c04780a11565089609a843b1859051e4058cb9195230b4846858f119501760f48bc7096e356c0268a35197a307c114805c8027004c73381f721762f1a009c4b7031a004c05e89af1362148c6754013978e059c5cd8173096e096461987070dca1acc0a384710026138c112822b146a3ef4023836f14e600ac3958c2c84572f1c114c13b049e30b2112c22504c6161c464422583c220720a3c04d197a28d460f805d025a04ec5bb8c2d0a6e363202ecb27019e352c37840258232044c02e802503da12dc6ad80e9978e370c51a806500fe014c539402583da2f1c2e5812904b205cc0b38b9b004a078c3758cb70e0e0664619402582ce07b45e382b504b22c9c0128d0d173a08a43338c330b3223ac550811d028e31f43048f02804b)) (q (ReplayFast.packedGroup 6 0x20940ec858904ae0524579444f8b1207dc57943b98ff620dc42c83b789620292199c7fb057620da0c8c0d3032109ae3f4810e832307746798333054220940ec86a5096e29ec0c8826b017a131c1db85a3073625ca1dbcae7033e2d9a199ccf30fc90bc63fd885710b60bc4035844307710bc642387fb016a1fec42b885b0b5a39720c8ccf3096e077435284c7032202dc2278e9509b6115422f82f105420ccc41280f9203d0bc60c88cf303ba218c84980f9161e211c15b88368323034c0c8847305e2131c35284b7017a0a841cc81dd19e6120a178ccf3096e064453d81dd05e2218c15081d119e6077435284b90b06168c40087fb07a60a2442e885b095e16b403583b689730a84241d01f10490cce6998dbb1ac1064667982f103220a92178c33319e607741784399883218e2178c4b714f60a841788824866733cc0ee8863161e0bce42382b90ff50bc61e981d9176d075e0dd8eac81c716240eb903301c611ec3bb41dd8666018c19982a10d3e07743f384b505120bc443c888510aa161c6a9884503c2187c15487f085e30ccc15084b703ba03e434f8a7b07a61f9c25a82891aa60bc430d884510f221540f082470b0e0aa417942f19eba0c94422887910aa0784123858707320aa4178433385ce077407c869f08e61f9c25a82a50666404400880611b623512199c0f9096e0a24199887909060d3c7aa8ca1110a41c43be871b0d0621fa241c8850c3e120c6c78f708907187c256886e866703e417382a5096e29ec1e98473016e131c14487cf069e3d541998ca103ae162443c84831ee21df43bd871b0ece17942a28011150a43441be83250fa6422c1bd44838c36035c6a643998e2e33dc8054203a1621d8a0eec0d308e61a7c3f384b5096e131c1448a7b0972364c8088011101221bc43f81dd10aa371c05a869683bb0d041e98289017a0a84419858909063fb40ee8fe1048a091c40f82a7108a3cec3bc8455040609bc252838307360e642af859792f2279a241c06b0dfa1bfc38e848319ee1f8c7df44b98d3e1f9c25a8289097221e442a8dc7114112e634f87e7096a1a94150839590660a842d182e70512075c2c4880910f212c41ca859701ae211454984b9043e328c5a544b995e612e458b4801896e034c1fd8a7a8fcf12d4352869f111512e612981f6896b1f9c15086a5051212e425a47e388ee415225cc0f920d212e46848820897303e425c90691a12200441e86711ec21d8c03387e2900334242399011113e0a9c74844b99a12366225ac7e7115e22d415080bd051212e415984b50fea196c40085ad07ca19c43b187650e3a344c67b867b11624152338c5ad07ca19da25ac289017a0a8425c82b3054e196c25a87f48913161c24444b5817a11cc25b84c7051219c43be877f0e361c147bb81dd048a1fcc3bc8f3b04de115425a84a50ffe0df41f790b88ce341c43388e851006186c3ff8d4d01a2404225cc1e10cb60bdc66386fd0dfe16b44a68d1319ee12e4400865b0fde11ec82a882a8973078417b86ff19ee196c66385a911721fd426390710ce23a1430d861910061e4c3ff84b90692348a45cc1e105ee1bf46898dad08861bfc67b894d0cb6331c2d480e70fde019c23d904720aa38d482f48b585421a9414488b51172201c45d81d5106122ee36982f70b521bf437f894d1a2633dc6d687ef088611ec073905f00ce411c7208830916b22d445cc2b3100d22d640388b50dfa3f8441848b5929a344c6d6844301ce01ac43e48b1887e40d2457c2890d4a36642399069115e034c80888b1113f078483482f7113e20ea457d06903c222bc458c2b30fed22be834865b198e16b441e48ab80f614fa452cce50f6d226e2c3889b05ed228680a8d7111ed227e2c3889b8dfe33dc244489583c2434a3f3c2e70fcb065415247e387ca37da3edc9db15da0d5c57847d59d0a35c47f047cf81ae352a227c4b701f23a5422784e48e6312dc07c8da909c9183e0c589e68c13183c6de43e78c121cc21ebc05f190a033c75f43d592520f541f383d712410cae00c832a8f6b112c22d8ef08f1b0f6c1f689308ee32e4454d842317311d5604b82068ea333fc4294731984228ac1ab8c148e5b11bc310864c817f029c05f472b816e43ba348c3c90d220d2472143d592460f5449843299abe0ca21e8c02d07a11ca681e807c8b030fb4460418f831e2efc5d7813d1409045e08b858114090dbe0a2836f1f111c362b68dee8e0f29c40bb8a608de3142c5d9856f0e6116062c08bbc837f06fc574426386ae098a371c34f08291af601487708d470084476449389261a8a19dc46f08ea0cea346c57b0a721a342e446b787ea1f3a304c609182e0d64514460986a20d4c5164093812602822d5c41920f10d9625b8dff00c60d943478e4711c6328c2b94591819615ec1d845858a5e152a2c0c08114c5150e3108cb28a6b033c06a84411b9e18440844519899a4352262cdb1191913066d880f48763035469d8108822f045c5158083139906fe0df8a5286db3b841b5c0cf1a950d9603180cb1b9509063b6824086ab018c65c433d80c6041a19cc62f04ad0ca62a18e4284872dd45b58423152d08c60428b1e845303ac07e4163996e058a0f7cce1204d06fe03f89e0831f063c51681371805063e09d8139142906061a7840e82fb14b42988b6e828f0d3c19c4117810a) (ReplayFast.packedGroup 6 0xbfc6798887016e03dc2668cf304a23e9c34282b710ea3a2417e87751b0a222217fc29d01c2018c0e28cf31236244c1f7858703be03dc17f891d21520b2c455891685ff0b3c3508d410f821e046288ea3189d0a7612882a3038a0a7442188350522109215bc251108633cc41d867103be0a442c384bb08de358c1868c32853b03840318cf30d0a0a7425580f704a20a8c0e2824505fa0bfc44586271b020adc0fd8eb10f0e10dc6a842ff859603dc0e28ea7040e077c0f382a30522360a17ec2cf0d421f047668781062e06ec3e48b9e853b12ac05b806301ee0714429879b1096077c2c3863510920a7442a8ed91d1e213214ec475054603dc64080b70c560b3c3508de70ab63a9c02f80dd1ee62fda070c2fd06160bfc1878cf30546071412880e1108620d414883c281c3094418080e1053a077c5e382910ff20aec42a40e18c563b343c085a91a4a1fe442880e11c9e2132354c291000d0bf612881c505fa0c0442145e58bca349233dc8bd123635244a943018ea2201a17ec67b05fa0c04153829d83be0a7233dc2a3038a018c0f38cf304aa094468783170d42192c33d8697897609a469746539082194c3fb467b8ce21a1433d880510a23524444467b9e5610bc67f88028ce31a1441f8841085e20d2329c845086a20d22f2cd2b1d1a081a29ec3ed0bc910c667f87f28787077c5e3429d9d862f2a11bca81025e2a4211ac3450692103a0e2c29d057e059c13e8ec703ce0f0c12a80fb017a037404a8ded046a08dc119843117ee07140198c9287870a7415f8167173a4364763866707860b1c07b8c611d150f0e12883c28863059c0e2805308610f0e15f829d02ce3b1c5ce866721b2318402f8e8b061e02f403181f917e6079c12a824513fe002c02383c30fe62034117881e87870f0c29e81268787059c7ce81c500fa16fc1e1868517b600140968b788c7304bc4eb442583be10921dbc587076d18a667f88448bcb0fdc45b44fb857e13ea2a1c1df0a8505a6039816886b701041ad45e387e641322afc3e31265150e26883f10a8e3b9a2a0c5cd17b113ee14e8f8689d341dc0d190c8884b38945d541d7884a075c86443d987b23bf226ac3db20f507be09681ee87a3114c1e844b9805a3dd225ac02d1ed504662858118807302bc01c44ad8c521cb224bc6290a85121e1d48e2e88ef132447e444f892e25120b4c5c302d10f462238486877f11644f443b9805a1b421d9c02d1edd0e6e2af8652872b01ec0088e1482df19a40b742e185660b821c8c3e3124d0df60d581c30c090d7e3ba8a650ef90b8637e875b129a344c23d84791ea10996132843704260b821a0caa517a2108c5f242f189561352170c4ab20b63ada138ca370e65080e3b58c830ed60fb439a87171bf507760ea902a839f0b842f1419b8b8e3f7a0c8c0f91929055e0ed8a0e81a3076c6bd402d805a12dc0684155868238ac7fb871f08861e246d640d188e6034c273402d8d3e00b40aa86a905122164431844f09121dd43be877b1a261c6c3b380d1072212c40ab86a9005a055442c84b70322209406984e9039e1eea068c28902aa1aa4431802d10b2113c24487751a2603440abc2a10906354c0ee40d18d520554016885910ba0a24244877d0e4e187c256885707de12dc41280d31eaa066a016c69f04e203440c8815701be0554354844f040601246ec82f1005a323a138c15702aa1aa4144886310ba12bc30f8cbf0eea080c7a9884684071aa40aa844f02ae037c15088010405055e0aa86a90322055c3fd41cf9eaa0df42d480491bb20f42068c54101a2364a0abc0f91b2600320aac69f0d4a12d425b828904e2055444580d314f621544048dc703c202d417b86970dfe21fc67b83fb1d1221e20aac4b50d4a09c415080d311160e540c8803b096e12d43528271017a0a840698a7b07a6222c23984c7051220046c9804d1b82012477c802b1066202443f81e10b1201ac1af8a4f14b20a9c0aa81570732073a138c7e704e203e40c8800d1b2612d442a887911ee354c3bf88450e0a3592138c0f90322003407c84b71eaa004416b8eba839f13ec520839b20c6194c22984a5191609c40e7435f8d8e0bda179c5c51d8900a6014802d19250036179800d00910bce0248dc1004e1312137c35f0cad08ee0fc86f68323034c0c841dd908e08ec43141918d3e33cc0ee86a510c2077467982f3032209bc14482a1108e218c42c8e890eea344c6f1848284df077467986a510c2077467981910bca218c6c383b2832333cc0ee86a510c21a7c0c882f303ba33cc43181dd19e60a841448847047712e43fd419183ba33cc35288610d3e33cc35281dd032212dc1798a7b0406091415280bd0b46209471d84c710c60ee475a81f721be0b4479d823b08aa09b413784a5077a0efc0e742f380c633cc0ee86a510c233cc0ee869f08e640441798863076720941528d090cb6216c41b86711aea388a179c1dd19e61a7c23990110407080c412419b8cb616240cd86770ec61d9438e8d1319ee19ec82f843f08ee12bc1d9892e8407218c3fd885b0ce216b410142f190c60bcc43188470cbe0bc22f2ccf3054912e67a988590eea1222241c8471b0220da0c8c69f03ba33cc0c8844f8d4a21820cdc5ad10b506460ca819119e61a9425b81dd104a07640698a7b0336120c129844e8907034c25b8a7b0336))))) (q (q (q (ReplayFast.packedGroup 6 0x196c30f8077105212f47458e3e80ef1194253807682bf33b4027408d81160b1c3fa408b9042013c23284a71cae1fd4045808d0e66344c4108627053e37442d48e19105616b47328830811b31a4027408b90460c3446c804f094e38cc44780b71d1e31ac46d4069809e129c03484d10e6a33dc487815f10160234045804f094e01a426887331a2611940b78d811f960b2c72b889082df013c46c8435111e0b2c7e5415f811a022c02784a700d2134439b871307e211940af88d90a860d6c21a85a911b63864447415f809e129c26887331a263604411408d853e01a402784a709a20afc39f86c91f96202c0ef808c8117022c0af81d104a2355a0afc15f1016013c253806909a21cfc364808d809e0fc4046415f811609540f58d5681170b1c3fa804f094e38fa034c34f10621a9c02784a700d21ef412a81f51c620a2418c861b054e0d7c65f4069901601346bb89ec809f20bc6fa882f03220b64027831721a6208c05e808b10623794415879708e60acc32d84b7005a131c03483811c52057c0b7819f0b060eb40308015083e069423b8d5508ba171469141a5805a0cc4292882707ea30343368c3c833f00b405e816f070220c43cb84b7098e067c1fa8827068640f482c85c517923fa46aa419f896e139426389b31876358428f83990a4230f44168c39019e108c55a415f870202f43cb80df09860b4463f8e7d11c22084413845d067e114463986cf0c4e11dc24084450ede119c41640699062168c41483ef0b0e019614b84b8809f20bc0c882d901160acc173804f09c220c418b8de521a620ac1fd85a31052161c61f8be703ee06ac0d2819f035a04a453f8b7d174e317403487cd1ce9013e417819105b20c5c8698ca1069e022c15988311bca20ac1fd85a31b8620a40328fa50b0e013c56f89e716562bcc0af803d008206940d686e51592404c5a44317905e064416c847f011711cc15984b70d4a10246da84031ab60f4c18b8efb101620ac7be8d7701150c5e15980df11c220a44159003104d0b6641782d9052e1fd44178191062e0c6e75383950a7d0c5e25b8de30cb60a9c4108c911a22091c6a388308323064441942d981f21fd20c8c82f0d3e20bc25b802d05b2208c18b87f5032203e42f28820862f20bc16c8823062e209414b802d0556304c67f82df10410b6618b8825105e0a5c0168ca5219a20843fa82af05b2304a18bccf3105d0c4632f828b20cd0c364528d8086170a5c17b89350df90c1e07b81d6860712ac14786ca860312ac7c542ff8b9e0ee2166c6fd0e061c746968efe853b074414e82a2858b15ac0ba817b174d04ce099858485730f941ef8924856f0adc5ea8bdd0b9e2f7a15bc2b70bb2174c5f142b78a822f5a151cc470bae177462a429d8baa177c626427f8bc60f52104c31f02ea2d720f9cae70276277a0f3cc8716a1067623c8c7281f7067414e40e181c207cc0f382a301f63e520f9c1e703e6038415182c51be507ce10481e7058e20140f38209058e0a8c07084ab03e6018c29e82c51f2a201c40487ff1762196c39a871719ee122413f82910ff10a7635b894907d2253a104c2b703ce0a8c0708209058a3e546f98887053a21447d382b9058a0c0c37b81df03f23f6214ec1e7058a0a8c15b80e10f4e18bc14e420984120ade0f381f3054603841628f951be60c1c31784ab1dbe2ec439a871719ee0adc32d8e3304fe214c42585870cde186c30f884f08de033c657427f8c5e0a743d087ad019e161c13f866f0c3e1e9215bc7af10f2222c14e8cd710a90a7674f820100be3eda11ece33100d079e679830b03ce08f4420427f89760a7211ec1e703e608f413f429d9fd63d1211ec4ab053a210c353823d0fee38cc41a429d87ee2ec439a8cf70ca6196c25582a301c20afc0b380631076161c244866f017a37b4830822103322aaa13fc1e703e621120f3c30b03ce07cc13f86a71112201411e8d4910a109fe0f381f3053a018c402865b05460adc15f8e9f03f209fc6ae8875110e08bc23d87750b0e418215bc67b1a920edc489429d83ce08260f9888883cf079c14e82a301c20adc16686a71be60c6c15380f71a2a1fe42318208859b0c2c15b81e709560a743fc85930601079e14e82b7059a196c05e84ab054603840f390a7057e059c6f6880700c60fdc3ff8bb10b0e1cd438b8cf7072619bc192861f1e92200a15bc29d03e60a8c07081e7214e202214ec2ff03ce07cc15180e100c60a747ac82b685ff07cc15180bd00c608f415f8e730d4e124432c868502ce018c05e84ab1762421439a8879111633dc2c3866f0c3637b430f8c6511090a7617f829c83e70a8c0f9420984123492185c2a301c2079c85340778b0e258c03b42098412407430a8650850317645df416b86221952062c37b018a0054140820502d50bf624b862319a90b36353823d81c213ea0f9c0e10599071625484a710e5038615180e103e6071407b86a70ddd0716070823d0aa60bf415181c50ff21a9c35442fd99e609440e282fd05ff2274314830705720ada17eccf304a2071414ec89d060e0a7211ec0e10d4e07cc15181c500c60bf411e87f885fb1a9c18b82a719e609442a9889d056f12ac14e865d016a337c314429d8956215441a8da31095038612a80e1053a1e54569429d81c207141288255101a10c440740e181c2018c15181c5053a) (q (ReplayFast.packedGroup 6 0x76c17a805f103a09141088121076e2a2a314c0f9054a02b4646809f00a6324c019801483cf220c25d861901c211bc0f34619895619e426788610d560a5c0c8880701fa38cc1598b2d05a2214a0c8c861015a0d3416e9025103a424443e824d03b6064230ac2950a0905ce0b987428bcb05cc5a1416f82e61d12027c16f009d1306260804e82d305a402741e782e6079a062c0c5009d0bf617e804e81c3038402745e182e637a2135c17304d50f5e1eb804e8ba705cc79b45cf82e6367a2e1c7bf009d119e233804e8b8305cc6b045b78e02013a111c173044516ce0b98b568b4b05cc5ac45a382e642ea218c431009d16860b98dca8b3f05cc2d0411582e604522ced001009d05c60b981708b3705cc7cb45999f3a013a2cac1731f49164e0b98fa88b0b05cc7b4457d82e63cba2b5c173197115860b98cd88abb05cc654455b82e6329a2aac17318c506660cc804e821f05cc0874195832a013a0c2c185009d06360c6804e8327064c02741838306013a0bfc17f009d154e2ca804e83e307c402741e983d2013a2a1c59b009d15060b985a4820b0414027453f8b32013a29ec1730b3d149616b83c28a3333cc44342af81c20abc0274507872a11fa282cffd009d140e14a8d3089f70b447da4427895e187c159865b084d13e632d82971be10306060801489d32da45138c0b181e152460844d197f21dc40bb8cfd183113168558708898713142618bdc898b05d40bd8ba0898705e45c141638dae058a045c0d91f9d0046008808a80ef004403b44c180223f9a0b4c01102d1031600880c485fb004417e4073802201ca038c01100e10f5e00883d68653004419444a780221a421b2c01106c9125e0088eda8483004412044818022146223fc011098911e600884c088ef004466842eb80220baa233c0110c5911560088d4e889f00444f743bf80220efa222c0110c6110de00885c0886b0044227443180223e62212c0110ab910860088db0882f00446584403802215521f8c011215d05b6008816c87ab00446aa43c380223a4a1dbc0111ee50e6e008876c87330044709439780221da21c1c0111a790dee0088c8486b700441bd433180223222191c0110a0d0056008801482cf059c027424991ca0924126883686430184184c0111b62319a0c4c30901c2013c069818b01c2318c14f8188863f086458c410781c2041a184c0d3072e2d340708ca306110c662808f490c490c5e18b831917da086460443098612034c1cb8b1701ae034c1cb831f043e2a4a18fc0d31f910c6618b821f04222ff218bcab9154e084c555426f88de3d241378da4820f07ac083430d87ca0fbc1fb894a85cf336c1ca42db83162ce2031c063009d0b6614b82c9895635ca162c0f91bfd07960f2804e80bf017c02742a5896e00b407c8ea48543124475740658542013a008c2c50f260a943ce801100ca09443d382c90f5e0acc1708fe1009e018c3d0876b0e6635fc2df80670b850b260088065054a09443d384ab058a1e4c07e83230a0a0c8427c869d0e9e35e42d9897d0f3e19947ef907f0f361e647c68732858b16dc0324251896e4292032c065054a1eb40088251058a36443d742c58f3a1e9c1fb8bb10e66344c0088f3d204a1e62128c0110a06141425b80f91ec637fc6c3866a80cb0a943ce87ad04a2140c27c80630f4216741f7858700ca1eb43ce81e10f26018c3d0858709f2140c2ce87a701fa1ec45a6857d0f350af681280fc8413082472642af8536001a152c0e104a313e4087420f97e6013a103c2991c0107ee162856b171205e45f341f78c3e1c8a0fac1f51a4e2bf20fac1f5161a085c58c41f5841e084c592419f838a135a0b7c185032a09f2034c90712020c9c481405b870633a41d6404f82de01a402d88251066208c350804f104233fc0fd87f501ee34fc3aa8b0a809f1e5c0348833009e36bc2ae882d12d6209a02dc16f00b60b9c152419180ce0bec1f182cc82df01a4419816f0fea18ac332804f095637f40cf416f8322013c02d84ab053e20941448dd7106235cc126824710160d34410408b84a6022a063c4ab2195016e034883300b6328c063405b80b620940b781e121ea20c2063c04f03ea20b463487390ece1cfc38284650f2e016c412816f016e18ac0fb8821040e0a3c41182db1bae1f1c7108831212216a422a85e1105212f406384c0840f013c255805b104a05bc81582fb054e0aa4122882320ee432427481b5193907de02781f5105a31a439a8cf702de35bc3db882283eb1e5c02784ab00b620940b780b7097611bc69b8297013e27bc412804f10421ad41238d731061016e034883302de03dc1638d3f059e117c053853f03ae016c41182071315067e843882a82df067c0b78191009e1fd441088e1055e091c66487a31046362c41841a5852e39a20cfc19102de209416187f5104633fc410416f832205bc0cf82971049067e1618291104505be0c8862b02de209416182c90f02094435086950ac20c520b7c16f009e0b9c26780fd0c3e328c5924191906601a6034816f905a12ec23781e682bf0b8415982f4824b186c6b6408d81ee02dc747801115a5022e30c88f9073501de16881251a1501a6034882521da013a034c42105ce105c045806900ee023402784a71c66237c15e829f1f96041a03bc08b0c5e094468c883102be026c046804f094e) (ReplayFast.packedGroup 6 0xc1e34e862b096e11cc6da83f10ca90a7e73b829e85eb161c2b6858d1ef616c2068cd79093e1a742dd848f07921ed406842e38d3e383a16fc12f1c890b3e10d826a858f13d418c42c5815e13ea161c6af01c10b0610d85a48513185c14441838bca060a0b8c17101c10ade3098322845703542c8415782ee0d820aac12f0455038e14c80e281a3129c24b404d8d4a12dc6ad82b70586055c15981550cb61f540f48251009a39b4834883c809b0134068881682af12dc23986a51ab60ed401682c103d241a43fb8efb071a01340ab87f2858712dc6da83d30d4a356c15b847304a2196c204802d058a0acc161887100ce33bc6db86c5107612fc77d8814858b0ed420487fe8587196c159887100d629cc6db8a75051e20ec168884a85830a640ea8bc703da137a15dc1e90236041447542b7876a00b4352825108e60adc14b9069112e3bec26f42b78566196c433806b1b6e20e477d881303b60c2a151ce8108fd0a7e106829f02ea05e44cc429f931a05dc4d4429d89fa13cc0f68ddc851b27340bc89c8851309ec2bf42719306261433689808477126c24c823b0fc2269212fc9bf15de295403f89e28483272c0418a02847f014c0188014847b142c51f423b937a26ec2524225932a265c252421b829e1aba103c3bd071107e6297822483cf185c33541dd938a17544e041d78c86191c62841d18472095a0dbc475081906260cd81891c09066e1f683ef110d06260c48191207a0fdc495419182de157a0c4c887125240f40b7c3f707ca24c20b6c21f18ed057625d815c82d333a4290854082bb11bc1cb8cae826b026400a403388320edc23f80330901048e285852f026a1532090c5230a7903b6291816e81cf108407640c7856e0a742ed82a2816711542d540778aca181201fc3a70759003600684b7097612f44438883007e214c342842e807f01dc063400d801a02cc443400d807e201c00682c5111502ce03b80e1007e201c091812100ee003444580e700ee0384430803f100e02dc091800d11160aa4059823f10f901de01f8807001a222c03b815d10c20b3c07b832103110576006888b00ee00b4443803f100e02dc059887d1f361cfc3828f77049a091c40e834d108501de01f8807001a222c1718077007e201c006888b02ba05a442986650c561f1c6e28c6f015605b20b4c123007e201c07c888710c205a4154812082d3080c43b81d50956048c7c081dd0c3611942348883085621b20aec07710c2048c01f8807001a222c85f81d70642210c429805d1c820aa46084077824600fc403800d11160b3c07b832100ed048e01f8807001a222c144812305260a64429886105820c1a091c00d11160384430828f01cf083c42940c7801a083c445408d98d2187c7f7407780ba39043508c32807f01dc01f851880ef2184006888b007e221c03b82ab1b12214a03bc297005a0034445869f1b121b3201fc0df001a222c267807710c203f401f820f10a60aac67f80c70f620c0c48688430426087c0e8887d05be2bfc54685c7012a05a201fc00d111601dc430862b095607543d8803e80ef003444584ab05861a844298cff108640e4212819b0b5221b43dc887d04e21cea01fc8530cca37f4843887c801b0034403808d10a635244218077095e00fa046c08d10c2366403b84af011a2184006880705660a5c876861f110e32fc67387750efe110c4a6870505a2039c17b80830771023e04d8297084d00fe32d800d100e02344308d49087a0a3c4218cf70ce6187c03b400d801a214c01f888700cb1494152403f801a214c05b82d7007e029c056808f00ca059c4ff408f811a218401f80ad10860754103403f801a214c16b8dc500ce01ec43e83e3059a00fc047808d0c31023e4218063011a218415881d50a0500fe046886110ee1dac3998d13007e3cf4421403f801a214c16b8dc500f621f40338877011a21843b587330e3a3fcc19f8d3910da11d431790e30c2a0642006c08d10c2197c156800d10ee00fc2548edf0ed6224c39988430e3a344c056867d087e409416e887d1b7e424201fc887054a03e404688611aa6210c01f805f08fe0e5404f83bb110500fe443800d10ee023443085e10e620f4c6c087850e2e33dc6fd400d811a21843d587a90246221c01680f9054a364c03183c300c221b4006828d03aa11fc0db81ab170228140ae803d008200fc1ca81bd0386023c04a825f0bce2f0a091c08d10c20a2c18881218322210a046c51901c2196c09084bd011a079c4038d7d02463a2c15d809b108638f403b41e781ee0b0419041238242023414f80bd097a1464255865b01c235f4486835f10fa320414d8d67163619d413b818a811b214c09188431a920234403412390a6146425582c70479048628c8121108601dc23280e11c82196c76f829b09b1048628c84ab1dbe0234842880680ef079c443851910c2220c016862f052e18a440382b3024201dc60982d1043501de0f388870a322184441862f0c52201c15981f91a9a190c17a8077001602bc09184fb195a090203bc1e7110e146444188610c5e18a440382b3024207e417a8d4d0c86226414b802d01960e6c00a8077013208ec42942f588d612dc03080531b4a21dc1c3805f09aa21f20fcc0cf0243079c443851910c2220c14b862f0c52201c159802d16360b4442986f71ea634740fc86fd03aa))) (q (ReplayFast.packedGroup 6 0xdbc5e0854f172e15c4227834f06ce15ca025c0d307ba2dc41b780270a322f042a78b970ae2113c2d4804b1e4e0d3c1b38c27042215ce60c850f000205541c585e086df034c28c854f172e2f042278a7100a23c5c5b881431f120dbc1a78367184e30642878f0f0e8e32dc2d98f108a9f06140698519178215f4613852d0d5e053c0a18c0516e2153c5388711186214343a386d71e2a35622a7c0d30eae1b7c397850d0e2230c228cc0d3089e33040a5814d027e28bc6138b7102fa063478c86df0e5e0e9c60c850f0a9d113e22781291981113e06981291782113c517813b049e309a227c0d3178204a42d483dd16e204bc6138519089d157e253818c8ab3042413d848c8aab0f4c25c454f86ae153a2a6c3a10bc1150678c86dd0d7e15c4010804307be0fd4089453d810a308a29dc07f14e114d631784608a4b041c25345198ad60612281c0cf1561113665e8e09089a195a27ec0d316450fe62f483f908190a26069870714c5086606987110d5e2a0c61582190292300c27d80cf043e2aba10cc0d3150608646108bbf0e2230ac14480cf16410a2606986af155e087c601814f010a28b210cc0d3150639dc6138bbf02ee2e5402b85850e2230ac4d289a70ebe12f405e85a10cca0a245f884fb019e086455744fb81a62c82104c0d3041107ee06981fa861f0c3c0b844d183d23a5a262ce07155104ce285856f027214bc09986e8895f12bc62c8c570ba22f8225fc0570b090e5e22b853b072d12be83e8be70b9a176c5f444a183d2181a226c44d1c3d0e1e5568a97155e1524558423d87421652008c62f002100b635786a5074e173c20485cb08e633cc01681290aca05ac0a481410e22043c2918fff1bd617840678387053621740ea823d177d0e1e0ca829b09a105ae2b2816b0a4e38c21b0c05f076e11da190c47302d50c7e6278c4b0bb62f6a139c27308c10c4e2ad838684eb09d41c340d780ae16842f780d70d5508f65ad8a63047a2f02171c4a10ab5065e0bd8179153106560cb8194850305d4500426d953a05d455242138426177414042139842176c5de42119782309c2ea8c2e832b2f140ca8be4832f2f140bd8175174906560bc8b8682e3065408380d300ae05c4171831282e303842aa8170832b0384083818b81a60c820c1c5d90bbe2f020b6cc9901ba02545fb40d78cca166a069c0d301ae065c0ca87110422060c0c58e7702da2d9a108c31f04262a541088b088427084c10f8a86832f06540cb814f0282035c25783a70e220d840c1826d1cee1312136c26d15222a044e88549151d09b625f84fb04322b2c13689ea89f7277455f8549160113165838a9304322d2a1b0c711074e12bc0c58e7718ee0d843078ac916962cc4262801a878313241e044df813e396a26cc56f02a906463c6892882df06440b7888689af0d3441f44d583c2003225fcb4504322c1218fcafb063e2a22136c5491669060e136818282db05b45a5419da10a11ec0ce407180e211fa257ca83032909ce1399090891b015c2ad859b0211075e2e480c681f7050435740f3845a094c3218cdd0c8a18f40a884af0c8e035c06780cd01b2320407984bf00c610a426a81d709ae3f6c0a08df901f600145778b39166e123456244d7a11e104420a8e831b29135625786430c8a39dc74b44bf8b260c82257c1490459129e0f4863285730ae449983f5124111de1bd80dc889f392c023443f816e113a0f6c92700d622a20f4c1ed0d5e07a221bc0d50b410a365378a5f051a152453543bd986630b460f8b770a9228d219cc64d0672193a1b2c5e321310cd62c088c682671cbc0994307984e1f1460c42e384aa0b0a11ac149087d054625b869f08e6138c0a883070c56149c19a865506ca0b8c23b86610cc6189411685cf02820ca4031823486cb171c0a8869f0a4e12bc6ff8365099610dc347822a86cb12bc34f847309c6132c1b2433582a2149c2578dff0d3e11cc27183070996129c2ac856908ee0cd41de8365081d0ef61de8534895f10740a84497977628145df87c516b50db614b829112010546713857302a2125a183c69f1e9a0fc42b98307096e3f8c204862b20ea16f47f28b110cc207b4301836d20c5129e1168497849e15ca223c48f031a114c223826a891f0524660448d80420b7a213c50b0a5e055a015c02b04e3106411dce09074e018a0e5c1450ad5036e02f8014810f021c0ed81df126d021e46281e111a900ae2288447010e00ac21d818d21ce0dda043c419083e0282015c4270056036c070402b88a2111c01583770ad24102015c42708a2111c875837101b606547ff820d083600ec73b834f093a107c229848d01ba017c00a801d1f8200ac116810d0a12021c2708f08810f03f406f808712ca2634110899c810f021c4d489670442270a043c419010e172c0e5895d12be08844b041cb893a1234138823b025e2752043c3d30822072c1d781c509ae1cfc36480870db6014484b806c81b73ffc06d829e884f107c22380630d5e043c28e8fc1084d10fe0a68654820703fc080810316a510f61198f2081b7034c06d423f847e056201fccb5007d10ae2e083ab00b9109e0308014884b0d5c65580190d810eee1d2805c871b1af402343878b3612921b0c18b16810d6e1e182a4801f003c3af43219cee082218cc29d06b5092e1598d5d0dfa092a185c1050645) (q (ReplayFast.packedGroup 6 0x6540678188821303546b3843703ad012623a804902b2052c15080c7036a04220a5c44920ba033c1ce85590296058c0ca40d381a60b8a1f3c0d307cd084e0698212870f034c1c3419581a606521b0c0d306c105b6069816c851b034c14643bd81a60ef224bc0d3092d11de0698476822f034c08b429f81a60a7a274c0d309d116de06985b68c53034c4db41f581a607d2062c0d30189063e069818e837f034c0df423181a608c20bec0d302f918960698e4c8487034c121461981a62a7a30ac0d313fd183e0698ad68c0f034c4c545e781a632022f2c0d3213d01e6069807885d3034c17445e381a62fda2eac0d31d8d0e6606983988663034c19845cf81a61d4a2e4c0d316dd171e0698c0e8b8b034c60e45c181a629aa2ddc0d3180116ce0698c1e8b57034c51445a581a62e422d1c0d3177516860698bee8b37034c58e459581a6305a2c9c0d316d516460698c1a8b1b034c5e1458181a628c22bfc0d3185115ce0698c348ae3034c5b9455f81a62a8a2aac0d313191546069898e8a9f034c5dc454181a6268a29ec0d3134114ee06989d28a33034c58d450f81a62842286c0d312e9140e069895689fb034c4ac44eb81a6308225cc0d3145912d60698bbe8943034c519447d81a62d6a227c0d3177910960698b6c8847034c5b143fd81a62b0a1eec0d316c90f5606989f2878f034c57443c581a62a5a1b7c0d313c10d960698a048693034c537427d81a609f218ac0d317250c1e0698ad485e7034c5aa42ed81a62e52165c0d317010ad606989fc855f034c4e6428581a6294a141c0d314290a060698bfe84db034c531422781a63092108c0d31859071e0698a348353034c59341a181a629ca0cbc0d3178d060e069831482e7034c0708183020e0c3c0b88e77019e043c38884f502e606540c4c14b02c70a6c10f81630025060e06982ae82df058c10f814b81a6052c0098a9b02ee2a8a0b1c0d3171a05dc5d7414d829a0a04506414d82f205ec4fc414b832e09b20a4c589002504c6098817902ea2ed2098cb7f02f62e3a088c0d301860b5c141410981a62b7207bc0d3163d03a61a482f2800f034c00340dd84ba089c3e5408181a60372025c5bd0941006e2f78ea280270444069808100362f040848a7100fe28bc0098c2f01d2309c07b8c330bde012c0e981d90b46050c5b887570dbe1cbc0988ccf082904c6069801b17820424538807f145e012c0098c2f010230cc2f785a302862dc40ec80e9184e0e8460c850f08f904460698013185e020459180f7186617bc02589a900c6032c06a90b70d5504260698013185e03dc0408c330bde3a8c00d8bc100c6076400640f78aaa0206069804b00362f040098c2f135226ac6118083010a29c45178b2300a6070c60880810196035407c8dd91f7a15ec77c84710b8a0f141e385bf0b8e054c6138371030614a41ea88a28103034c00d8bc11846012c04081d903c20fdc1f78063125102060698013185e006c5e08c23010629c40428a2f0386009c27580d3180a006c5e08c23164630cc0418a710096004c61789a91356304417680810bd6309c09c85bf06ca07041a78b71044e14bc65d82b50dbd02060b783c502121a1c355404b81a6006c5e08013185e03840ec80810bc2014c25e84fd01ee012c6118085145e3be41e2803e8097034c009804b185d0206069801b178203840ec8013185e29c40418c23009730cc2f7800c8037041c069801b16e2004c61781a3172e13f40888a2f004205246028131031a129c0a68c27010214bc2f08a71019e326c55886dd002e1afc021834f06ae012a040c0d3022228bc00d8b71002630bc1c581af14e20c1c04083a1184505260a4855e822306340a584a68037034c00981a9185d004e00d8111002604fc292411181a62dc4088801381a62f0400d8013184616a4041808503aa29c45178b2300a61784013857d042218140c480f90e523762088c0d3022228bc0098c23089e02045388b23019e06845588b97002e1502088d0e70035012e65e8c188037034c0098c23031a2f0400d808314e1006e069818d178206145cb85710026308c2eb844f003628bc8758c270a5a3ef40a18b7102c61ba43a386fb18e20f7c2a8401b81a606345e0853d0027034c28c8bc1009628bc03f8a710026006c5b88141028a06f46028c2718220bb408881850e1e2e5c37686eb0ae21d2c65b850d02c230c412c8b8b02364072088c0d30026006c5b88145184e012c5178519178201fc538844f0bc215341c58c191956143c1ab82848037034c0258a2f0a322f0403f8a71003617842a6838b15060c1a00dc0d3009628bc28c8bc100fe29c427e801b05960f4c25a82288037146408885a9030a071a009c0d3009628bc28c8bc109fa004c5b890270db21c2c28180d3049e09a41168c271832006c61840138d5e034c1168c31002613f4165844f019e018c7c28ab104d223142118c188027034c0258a2f0a322f0403f8a7109fa06f4608803100a60b2c1e981d505da301425c80fd0842004c1eb42cb81a62c8c06980e1009628bc22780f718660b2c1b780530a9a178460c838b001a17f41fe8c2700fa0074212436f81a6038428c81d917810b2e06985191782012c29d8a2e8003143c000421181c2014c2f08dd9207a3be416580f70611012e1b78dd901a614642d4804b02a6084461383dd16e2) (ReplayFast.packedGroup 6 0xc3e07b859b06a213ea17fc44f096a0d442d142fd82f6165a17dc5d10b9a12d217cc5810b220d5c2bf42e587aa164c1ab85c881830dd41f3804c817f02fc06042e386ae0132022c04500990b56156854e859b069c00342c38686013208ac58902290b06238804c857f425402640d783d23de2024c04901ad021e02480868573012415c41ed809207b215ec0490669074602481d08563012419942a98092120a114c04904510a8602488a68517012471d4287809235b2140c0491e5909fe02488c681fb012407e427b80922302139c049125109ae024892e84cb012442d42638092230a12bc04912710956024885c8493012447d421580922232105c04910b107f6024883683af012443141cf809220420dac049108d069e02486aa83270124456418b80921fea03cc07918a5052e25d8360827b0a6c0d441259ffe062a078ccaf00be00ca071c375009902c62708a4680df0e0470e804d809a012c006804d00de083c058884881a3019c0c1406f81a201bc123804d02a221ac06884ab053235ca058c0d100de0aa4058886b095604f2037c06f107102c60a8804c80df01bc026c04d10dd01be058815100de1ff2058c1510c6e034443580a310920b542d480d1041e421c058886681470aac05a828f0cba0c0c69a894d0dea099467a406f839e019c06885cb042a21ac0788867059a104c05b85cf03c201bc424828b01a101be17d844f048a069c683404d80de12dc051847309ce013453d80d103d6038c031886509aa161c14b814a81c7162414c818f002501be024804d0cf21aac051816301a1013607180d1009a01ba071c12501c603440f58849112a1ff20a5c3c70326004a071c12501c6028c25b8a7b01a207ac424828f029221940a5840e8293018c1d281488297161c009805d02950496024836d0092038c33c86ab014606a2071c1e90092034414b80a30cf204940da80e310d212ec28c82e50e56020404f850700be015c0c541b581a20ac415688f2824b034414b8125036a038c43441b584a6028c23781a90c861a5a092c04901a2013443580a30cf20ba415380e310d2183c09287d881c70344026886b21da0342051c0a301a2038c0da81d70b9609540fe884903b60c44409834d107107f607187fc83af135406841b58146034402680f903c222ca071c0a301a2078406880e3048e19e40f581d71071038e02480d101c607ac435825506da057a071c0a303c20342051c0d103fa095c12482d104c60acc135827301460be40da86fd0a0a253468986590fde19f414b847b08860bfc66640a385a20344126820b1026153c79d81e50146038a139c26301a2082c369426b8092098c06f80fc84c709240fe825704c621ac255826b10ce1ff42d683e1050e35aa135c0490579098e07c87fc84930924068425781a207ac0fe825581a20034037c06f049341a441c421590d60f8c812886683fb03440fe80f910d6082c42482ad14ed082e14b80d083fb1ff442490d301a107ae026800c822b0a54009406f8c5e012c435865b03ae1ff426682d3015a35ac3b08869083211bc0f490251e7601d4037827303fa0edc2cc81151cb5075e02482970cb621ac681815f0ec2186c12688691ada204a0dbc1e905a20ba20dac049052a153c1408253094d0646352802c831f17dc1dd416b856e0cc2093c233139e049a016c02d0d5e05aa0c4c05f026905ce5fd8215156d05ae01686b1005a08b4016817302d611cc06c416b82e607a430185bf02d600b403181b701b105ce016824e82d700b40f4824f0c1505065a58ae115ee2b2c26c8b4481b3012419c402d9cee15940b985b50b7e0364263840908e637ac0168105154211541e8864d0c220ec206cc1e90aca182c0b985b50b7e03640a0810508aa062432641418aca05ac0a0814f074e0a6c1de40d98e2205cc21686210c2216d42dc8527056e05ac20e8647029e07a42b2860b0b7e017c031840d1c123f04755837706f604d422b80d92165060e05b8478826b0dec09a416b82e616e42b28e3103060bf4293832102e616e471885651cee060c17e81e90c1616fc0b5818988ea018c20641838e2238c20b9c1e90aca39dc30140f385ae059c18c85b6809701240a8862b0d3a012c0b985650c9a1954694907501e6124425180fd010105ce02481731c6e095a0b9c04b1c2216f42014171809206441f6839082c70a5c0d4404ba1ea012c34e815100920a5c07e81a880971a7466e804a80d3012442f404b82a211bc025829b08c601a42c1804910be0124822808d120d0346024885680d3012423a869d0b96004c19d82c10b66071c2d781290aca08442c7826280971a740b180690a86012a034c04902c6034423a815104fe01a20b1c3f108ea112c34e862b02a2058c29f85430de617a42a9844507060ca424f81bd07f1058e34e84d080d3012423a846f066e1a741138c41052201a20a6c0490491052e02f80f900f611fa09ec28f175104c60248256813b02742af4109831e04c4261813d0299038607080128093012416141078d620822070c2110b9a15ca024c049057e05ca024c04903d609540c1404982e601240708171061e041c35380cf0e2239dc30c831702f608642ed800c80931a9c07081710e2239dc05e810f09ee13d42798a83074e1a841878107001a004482e820b0ac2002c024826b08b2042413d8e770e22)))) (q (q (ReplayFast.packedGroup 6 0x130c00984b502ee0bb2015c57d08a200ac106841b0796013408781d502ea0ae429e410f893a126c4c8899306a20892084c55b062609c41d6401986ea0134084810f00322822087c35106b2281a084c375009a2f545058353179d04066258357188103fe62b8a4906ae311207dc37505c503861ff804c813b27ac6788af681332be459f85df168d0166725837a80872ce459d85d115dd00f652283531885008e7b3804c80332f341ab8bd4801f11bc51d83b6800f001c1d3843b091e043c2938da7001e00640878527000e0e9c21d80c101c2010c00980230a4a04fc094804d082a104c17c82e5007a0e2c1d7856d013a02643ee809500e60aba007c007074e10ec060810f0a4e088c007838b080a013401e809d20ca0262007c3a70446006400780a100b100f61d380070876149409f804300260864070812905ca00f447640e18086008c00383a708760304292813f0252044c070409d8086004c0118007074e10ec292813f025216ac2c084b9094214ec289817d0b9a099c821854a8133010c0098023000e0e9c21d8525027e04a42d5858107aa12e4250850f063a144c0be856d0b9a03fc3044059800e0e9c21d80c1004617843af805917ea12dc2e9837b0086020427080e10019010e00383a70876010a011c3a7000e10ec06085f10046148c1d2859e8047001c1d3843b035a06bc0d18525027e04a4009828d013216ac15a83d509720c7428981010ade0144011852f1e021b64661870b09e2059430682590c521c447e884a10a76099c2c588ec8133043c00381a3074e10ec292813f035e004c1468625003e06b4274848f09ee149c10c80fb0212026404e41098b7615241ee40fb8b4a1524179409980a2026204ec007074e10ec2928219027e04a436c86bb0e7a0b9456c80cf07890266009856f0432330c385816504b2098404c85c50b423f4410f83868133152419584231fa2090a021c04307760302021c3a7000e17ec2fa80c0803307a4003c00700860cb420c84870752017404c80190f16159c2b54019800e010c1d48018813314840ff8457068e0dec0b4404986ee0132021c0430182001c28b8049000e03ec04e85510aaa02641e340fb800e140c27e809906dd027604282310a8214f404cc0cb0855012600385f3032e089c04281c68087001c1d280190776001a00cc5f702a9001e0f6826d04ea055c0e58049074e056c0268043037e00647ff80d5091a032c20384050362001a021c04902ae072c1d3815b0b46004c25a850b06ca17840e0838b0b1a0264655852d0a21006602482cb051201441b2801f037e04041d381570396033c04e801901f6042200cc04906ca007c1d385a30032055c0e5815b008502761b285a300320c7425a86b90d761ab4385809d065501260ab81cb03da01242a683a1047a0a2403f81b284eb1554138827484db154454183a70091055e136828115060e9c25a847d0026055c2a485a28503004c0ab81ed00fe0a242a6827595060122136c1ed047a3ffc1c58a830092125a01fc495007d07b61d381ec84530fd422741ed950603020abc36502ee0ad2024c1d902ae0032003c00700923acc0d341b3802605dc7ff82b482af07540608157036616ac204825108160ed42e9804d1e0606fc157836b03da0a84193806b04d506ce0e980c102ae071c00185f7002605dc15a8057036606c40df81a1830603f20abc1d3018201fc00380030bee004c0bb81a10bc2101c0d98157009906862e0834905120d5c7ff818f880e01320aac197038e01fc2f081a08227006c0c68003088e063c08981a30502189427080cb086e1a1c0d34113803606340c7801304320e9c2e685810ae215242c8401b87a6000c08981850332004c04c801b096a11f4165852f0ade1b84136806307663a8a00dc0030226066400980990bb612e403f84fb06921384031801a8227076408981d90bc215341c58496822706fc2708113074e423a089c38b0742125a04cc2fb0b1a176c2bf40038132000c20484e10816013465e81188007026400181130742101c026811986de13ec1ab859a822702642ff80030bee004c2f785cb1ffe044c1a7815507fa1a8c27d4003813217fc00183a1080e013408c815b86ca0c4425a4119813217bc00183a1080e0134172839d074617fc2fb85cb0232056c28184fd056a061402b80cf0ab2032c13a81cd05ce03f20adc013007a055c0c288ed0431055e17683570b49046604c83a1080e013417285ef05f205f41c585f7002617fc2e5815b02ae0c8435185130b29000e04c85f7002617bc2ff85cb1ffe044c1a78155045211f42b885c905e604640bb80cf0e8e1d341e28cb70d7e3c7c0018ad8845308a425a858d0a161802114c07f065215bc11443298d460bb2114c02102ee02e42bf8349204e1c340f786d919863ccc15682290b8d02e60bb80b882ab0d941ea84b9056a142c0bb84d88227013465e840d05ca0be41d7856d02fa044c1b282b51b9a1bec0bb86e8822f1d2c28a40b98a16055204cc1e90182045c0298e770a5218141948cbd1c1211b41bc89f508ba0d1c05c809f0132105c3098aa08653030473b80130b960e2c1d3818506420ca425a847d089e1bc41654329810a1094275842706290c861b283d50972109c15a4317862e0dba18cca51042e296a18bc9dd042e27aa05fc00900a602fa188c3570b45) (q (ReplayFast.packedGroup 6 0x26604c810d008e038c031810a821b02640418063026e06bc017810d02ea0892086c005024e0af4174808312de0f1c4b880850366010c31d868915ee069c336846715e500be0d7897104be038c017844c813302640058045047e097a04cc0630132042e0a58e08813304dc031800501321a1207dc3f710e9026606d841f06f606640638185020a04dc02f8063010a00140ba826d044a052c0b8838908ba115c0d682e90d16026434982b702d604d47e1808a8133179404a81f4810b00140858af901f6020c04281990131021657c808502a627b2085c13d031903ee00a8af881ef29ec0d340dd84ba012a021c1af0d7a0132002c125000a037416d810b0876010c1d485f91f5903760c6800480872cdc4f180fb165d0016577801503322bbc00a8083024a2b6c59c80050286054c0a78ac5166e04340998b12800b049456d856f000a2bbc00a812701ee097c4f181c303822ca4562825d02c2008437280dd0d662c4c39e87eb166d00165778015010603dc59d81990086031c3f58153028a2c4c0028ac505de07ba092c12515de00540c2412583462cec0bf81250af207a40904125967210ec59b85cd04e904362ee8c6c81330264305800c81a706ec0634015996a049408680830412015c09781bb0372097c0228015097a0e641d383ad013e4194069412f8086031c0f6800c821b043407b817b1cee2ce2086ce77074e04340bd830f0afa001a086cb33166215f41a989e681af0a440254083824e1ac4086808300262ce458b82ef025e04dc13f86b1057a0fdc1f18355001a035c131412f8d622ce4097806307d209ea097c6b10ad615745994083821a049c041810701ee2c4c17781ce820f17741f483f307be003408381d500c6233c12888cc820f09ec204827e810704340938083020e018c0978137049e2c5459b82ef057904de25b82c109c904be12784fa820f15ac0bd84fa810704bc3588545018e04dc083817b037603dc0418284826f061456d8085010627647de8a4c825f1ac42a280c7017204bc56280850106275c7de8a4a825f0704724825e821b1ac4116812f0272093c13486af021a061428481370276050427d83fd061e0c1c05cc56f01710506336813682772d1459a8b3d0bb60d440a0413780262d2c11081f3152504be11686b1025e004c5a58217160d04be116812f026e2cf410b8b02826f021404183171f7a0c62097c24f024e1ac427d811301ee09a418780c10b3639241c780831f7a00045254127824e04b6094824e8087010c4fb8af50bba2d22095c66d169d049e097812d024e04ac094818503a104be09486ae825b04ac09b8127025a3f6c09d821d025e085c582412f825e085c55f4127826e04ac0948139025a3f6c093813b959604bc5a24127825204ac1348137021a13cc1198127025b04b409d8638824f13dc2798126825b2b1c09689e48467186c09b812b025207cc21e8237044208761fe812f09f507ce04a8f5d014104de0958129078e04dc6808fdb15ee1ac43368af2827308cc0984137825204ac1e386af026208cc11c8ae515d6013c126412b825604a41e38ae7045a087457b412b825204ac09c81f3025e3924560412b962a04dc09589e51c922b1a0e8c1d104b5031e06386050019096e303827d0095093612d804a807318bc51d80388487072c00641c7838e090a123cabb05863ef402383cb09321af2114c29b002507ae02f80d1207506d60aa82be835709a41168ed282bf102400640b180820fd40588004811b00340e5826c809707ac42581b50356091c41a808d001a012c0af87f9016e366c1a680631f7a05e20f5c08d001a07ac025885483d706ac42881b503d61fe43b5873519ee12a412388350cb61d8468d884f0c36137c21f41eb83d6057e42a865b036a0acc0d58851048e20d43b082970fb2213c0af861b049a0a1c40741eb836a06ac1238835011a09820d5c08d036a07ac0a88854811b02340a884b7036a0a5c165884b03561fe407c814914f506ae0da82970596212c0f082c910aa0ae432d8de5109a331c1c083fb0b520f341e481ab04520b0a165c1b503c2215415c889a859321541ad87f9057206d40f08de50da621341dc85a907de0fd442582c31a450ae60da82a705660d6c3fc408d836a0a5c2e58851048e0b6441a81e1049a203c15c808d034e07940cb42b9895606d473587390ece1cd467b829717520a9c1fb85890cee29e482f85a90cb21a6c42a408d836a0a5c0a882b910a2004c2558cc501190ae62c4858700c6212a046c6370b96023423784bb0e42018c743408d8b060544428808d109d0ad62e582cc855f094c17442a18b7e0032146c2c3079d091e14b8851051a003412382c8851b012c83488548513018c0a342818096003213ac1e9001909b610f8267858608920f8c1f10019098671b800c848706b4112423d82ea0b0c026423180f6366a111c04d0a36088a0bcc29b000d03760bc80dc8173176c05c4227897611da01fc48b007d01361bc804c844b0dc4026422386e6013210fc401009908661b3804c84270d8c026420d86ba01320f6c5670099072e2b1804c838f155c02641b386d201320d8c46d009906be1a3804c835b0d14026417588ea01320b2c299000d056e30f84650e4a0bc2080c101148502a6054903682af15a402641558816013209fc4050099044e1098012821f) (ReplayFast.packedGroup 6 0xe601383a300a2114c01c868d1c9609dc0e6406d83b201b4010407f801a076426d84dd15f101b62c48998809b02f40268039073a0e8c3ef82cf02f100e62298038809b05e402883a50cca01b402681fb031e17bc72586d480db199402883a500fe063c036407f80a20e940bc8073067a09dc332814300da07342f7802c80e7009c36a406d801a069c0ec858917cd01460f4800d05360522026c1a703f5010e009847d02ee0bca01cc45919f100d65e98a0f06ae2f82018c2d7018611e2017c175038d008635e86d4803f1064196401d815e14d200bc5470161003e13481290a5209c40ff80631c12051c0d88199030a063402f800f0b9607b400b81b50c1600bc276820d003a03f406583bf090100760178fc7038200745718b4d168e02e4566401d97ce2f845c48a0f16c2048c2b781f8802f09a42948063028e003c02f818d030a38240d881ff04e200743528017041a17bc00f8fcd02950076134852900c6051c00781ed00be00741da815504a2020c03e401d84d214a40318147001e07b402f818d033238240d881ff04e2005c276820d003a007e07e80cf090218ec632401d8b9604a40a5803102b218fc018801d1476255400f899713361a8c4bf401f92f625a416f8976802f07b402f818d033206c400b814b035e0114026401783da031c03980fd019e032c2108c650af60e5c059400f80be06340cc80631c1214a40a381b103fe09c408b800f002e069c265862b003e04d451d8c65044e0dec07e848102160e5c063401f801e005c0d3862b0996045c02f818d0332018c7048529028e06c4138801f018e010c34581a10295007e0078017034e18ac2658117001a017c0c6819900c638242948147036207fc134827109da0834085846101fa052c01a81590c863e1406690b709fd005e0078117001a06340cc8063095e007c7518016803f044c095831e802f003c08b800d0332018c00b801f002600e409584ed189d007e2ed85dd189629f4276807f148d005e007800d031a06140cc8063032e2f9c5c48a69025601445ed8f1f09da10443738a0f075e1b0c52e801f00da037c07e400f822e00340c68185033214a403181471c1207fc134812904e2131c0a8809709da0834070800f19f612bc25680cf019608ac06e8c650af6057421a8fc3023e324c2958d9d04b2013c08181c301d204cc5af8a0d170a299c5528bad0dc239d40288017012213bc0108740826729a45b090c1171103a601c85db16f62e8c8608a7c807329fc03f8a48801f14a4031814704e209a40ff8e09001a045c04b80e1041a13b4263818d033206c4270814b007213fc2708151098e003402f818d030a06640948207023a0564321863f1f0a003c06690c3191614ac0748acf149e2bcc8608abc81d30c5c03f8a570bb6296204bc151098e017c0c681990362031c6d084e30b52033c0658c650af605741df861b0c860e5c059809701d219647e1804f054e04cc0f0820b03ae0fbc2c38f5f0f0a19fa074c0e9045504b610885db032d045e031811682570fbc1fb829704e5045e6ed8268810706bc022808280e713340394107843e003206ec57b0a720c8a062c12b03510096062818d0049031604c80259406009409e8a21018a286c08b8a1f0ba204ec00640c5804a04f45108a030bae00340a08025027a288450f856d14060a0c0bd85d7001a09040c289fb018a27c429880dd0dd21bec2d883df039503760968024818b06144fd851d00a60a0c29b8031037a031406e8a16804b280c0128a1b0482041c0e986f9033207040634107804a05145018a1b048228741418117143e031c083828302f606144fd80b9038227c2083c17b020e041414441459436287450c835101c5045e0a28198804b280c0128153001a07640cc4025804a04a450f82830cda08b451140259406287450f85db001a00940b085ef1449009650f80251406176c0068a250bde288428585db050605ec0f181170dd9009650f8a030bb6003451285ef1442142c141817b030a018c4fd81670e921d74787802518e1059e661828f1e6505865018a1d143e176c006878313bd054e2fb8a24828b0a0c501817b196a287a0a0c5f3144904f6501813d0bda00340a08a1f028a077c0f081530b0e09ea0a9c13d0bda05145128e5f09c2277a0a2c13d14060a0c1d28a1f02f6018a09eca03143604f400685dd143e05061828198827b17ac512413b8bfa289209cc1cb043e08f2092c125009504d620c862b001d04ce0c68618812f025c1cd8a12825f083c025412585ae013a086c1670095042e371841102ea0b0c24040999fae05e2042c5d30da901ce26380fc805f12bc301800c801700bc04c814f00c604dc017800b00be097c03981ed01c6020c161814b00fa0cb41be831a80e7018c09b8099010a0014006819b07ee0f94139894b03c20b0c32480e315e21e2c2ec8af28017001400581af008a097c04181ed001a0fdc1f2819b00e6252a041c04d01c606c4704402f826e018c0938005005e233c1f188cd0106002c085807304bd042e09b88cf07c623341fb810b0019020e1618063010500be002812700c604dc1f683db11a60b0c017808382ea052c0238222805f04dc093800507da0f6c469819b00c6020c04c80850c9200bc085c0270519026604c8157013204dc0318127000a042c46783f70485042e00281cb0335))) (q (q (ReplayFast.packedGroup 6 0x114007817a8007002c0578007001a010c64680b701de014c094802d00c206f406b8002801702bc003800d00863234033805303e2016401d800b07a61a645d8405180020a9c02d80590086082c12a83ed08ca10bc18080510c4e07f2029c00100b6016402184cd0ebe02fc029805701aa0264848829f00aa0a9c32c806b0416163c14d835f20a501ae0ea829514ed003622e845f008602ac05380db02ea0e9c1678048800f000402c83f300860034037806b00ea188c0a38f49019e027c13a8005000e14cc02f807080eb3d74039c3a7001d01be000805908d20fcc006805b0cf2010c255820b09a61ccc39a8d1303ee0954037861b1cb60a1c1e181fd054e382a037c00119ee082c02c84ab0086377c68f806080d7000402c846907e6071426987331a26016c0218f3d21da135a02dc05b0502075a02dc00100b2016c14088790ed61cfc3828203103e010c1a688451aca018608280f280b70004021805b020621e202dc0590406076c255829700b21dac39f870507da010c17b82a703d50166021800d00b2040c4444059801a0164420906900d10166000800d00860a04444865b10ea01a402d887b103202b405b805901ea0f0c13a834d00ea206c0ed80610152036a030c06902c20b5202dc043015a02dc706805985ba010e000800d01fa0a0402180690316075c10584a907da1dac719819d0e6a09d40fe8cf7024e073c32d80590b1e0a6c829405980fe04340a080bd0291010e0008281001a03f40218889100a21d4159865b0faa01641ed83e910f600de007803680b30004006887511120acc32d87d5000a003c13a82970a32016443d806b0872121403f884080b300040d4859b0a1a0034093881b015e21d4264810702320c9c44086d508de3d7431d86bc8087003402d8bb10e66010c14080fd04ea049c02c806100de075414c83c680df09d44a6806f10fe01ac8419029054e0abc422406f8d0216a4037406180020a04021800d01fa09d4093805900b60014299817504861ffc40484a90ed61ccc39a8d1319ee3cf43fb825302b235a43b940438002003407e805b000a0a0408384691dda1ccc39a8cf704ea0a84003804300c21ffa021c00100e601bc2548878800f075457c8043016602c4003852921c101ce13a81270dea01bc40f81a5108a094c0ac82971a3e02d432e830305563fea037c275024e1f0c0ce8d7f021a019c09981c9101a04740a58063a1da20fa030c4a9001a03f413a812700b600140838eed0e6a33dc3998d1308d20ebc140878f0f2220243f98f3d015e1fdc129811b02b20a5c68f82ad219e261c0be861d05e9016e000828107da0fcc1f188790ffe090c0ba887105660b840b38fe1001d016640b87f3128e207a027c07f009d010e0008084807f131469c4007800e0bf43ed403988de06aa01bc175011900c609886f880572aec02381af0449005601b8f21009100060318099074e05fc01c8001002a0a6c17f401580720e9c0bf8001003205fc01c8175044a116c1674001874e05fc01c800105360302000c1d50056057c0348059006200fc01c802b074e0184013807d008e01bc1498395083e02dc25e84cd02aa00041cf804301d60052021c395083e02dc26684bd0786053402d82e68003074c01583a702fe00e41c580c7021e004c0e08177008600042d2405b8072016c252812b0cc2054a037c395083e133425e802b074e00e403683c305ce02e4037815d029a04aa037c17f0072127c1cf80d3022100c601f81d503a600e4030807304c60f8c065803100dd032e01c83a700c212f414985410d62124c009810902ee0c52039c059074e05fc01c814f0e2205d451c822480df0854197800480b301641f9802b08d200e40308073097a0014065829b0a7a01bc8228177062a15040aa406f80c2057c01880fc80b30754015815f00d100fe015803f00e6045a01fc03900560a84037402b805600e40bf829b022500ae085803903b205fc1d48019073e0eac09080ed007e00ac02c805a830b2fac0cb866d17cd060626384cb010505fe5418062807300e4031417b82ae012e0d78048806300c402540d784b2035a0b8c5cb0dc505be2e5818082130964084402b8b9600aa006c191001904e609c800c82d7172c20840f78b9603da0b3c26d00190196032804a82c309647d3415d84f2012a001c0030019056602581b7001900b6016800c81e7012c079800c8223044402540118022012a0aac2590625021e2e5808682a709640f3414d853a0032054c0a90095052615d800c828b0b1402540ed8b9603b2090c5cb024101de03b800c80bb172c02e41438b3a012a0a0c505009504fe6c3804a827b421c025404f809e012a09dc259055104d62e5828a8267012c2e1800c82570bac006412399ba012a08fc6150095045e6d9800c8217172c0c34103a1ea0032074c4310019037e77a804a81bb175402540cd9ad6012a061c669009502f6333804a8173081402540b38bfa0032058c5f7001902be2b2800c812f02f402540918402012a041c5cb034d01fe168804a80db0b5c025405185a6012a026cc5b04210096098814d004a01046ea81cf20d2203201cc039074a014402680cf02f20a6c38884bf0436004c0b78194809b00e40308585074a0a6c312403980a20e9405e8179009a131c204813f07f62aec36a814300720034263807f00d9) (ReplayFast.packedGroup 6 0x4427c8044802300cc31d803c800b133c0168005004a028c008801502c50046008802c800b133c01780050156032c0b1802c800f18bc011804f00020514003401998de047a00bc053196a016c04c8be680230034097400386960072000c00300d200640168053007200040078f5c800300040018015005a014c01c802f04aa10bc097400980a61c62001c02d0002000c31f864b003e00246d085e701c200840bc800f003212cc00f80091b42038400080030036054431f864b0c9212dc0088291023100460bc85e7012e050c2f18093012a0f04027803e8013007c00c80010006006c01884b100a6192c32484b709c2002411d8267009a0304068801101ae030c1c28097094900460a8801701820a440e781d70316004405281fc8013006420c8f5d0012396a00fc0190002000c0a884b7003e10647ae8e5b005602a4004c0c90012003a015c0b1001e08640bc401f80a600640008003096e010400f8081012e0a44009ce770025007e00c80010006006c32484e10092007c0bc803a803f000427080030062014c31f864b0c92053c1c6802b003e26e2024c049009b053c55d404982a2005c0e781d704ca062c12982b100dd01060678e810036365c03e805302a2368405885e71d0218fc32580930142118404a80af042600fc129804f05221ac4009403f848a04c40f2809d037e187c10b8257032608bc124401b8c7e192c32484b701f20d6c1528da10bce354c0988129007e024c05082a31d02118404a83c1015e049405881e5037a0a44109801a807f02dc7ae800901e1008e65a8055045100060008023007332d411440238fd6006401181990099008e00c87eb000206340078e7718be061401f8079007a1f4401c814f01fe008a01cc61f010d000600c87eb0b06013400080d90b06013402a805703ca0612000c1750b0600e403c800109ba031201eced3096600040d8403580a63d7a00cc6470c8618f40728019196a190c322851f00c6003c01a851f00a215dc2ba844101160b1a01ac091133d0066388800f0c8619147ed803d003201743238f4720de010405a8049006a015c0b940498c8a191c024845d035e0f5a02eccfb0e2202fa020c6430c8a3f6c01e864700e63d1c07f906f009211740d78711031100f67ed86430c8a017438880e70033006406980e3007e010401e40e781ce02fe00080be81cf033c67d40e5846a08b206dc0af001d034e08080e281a31f5c4ad40cd80b2434a065cd910029031e315813c817f02ac00782c300450226005805f01a2022205cc0ab0009000e0c08002802f005c00140b5825a000a059ce61000500060008171000502c6001800102dd02be000875e8157000c000816a815303dc001401b8036000a053c2b50005028e0518002810f021c001409183ba000a046c3d90005021624480028107000c000813480ef2ea400140759db2000a037c0e5000501ae825800280cf3bac00140638006000478240619cd6000a02ec0010851016e0ec800280b3078400140578bb6000a02ac5890005014e2c3800280a300043ac8002808f000443a4045800221ca021c001107501062ee8002807f177c00140398bb2000a01bc3eb000500c61f78002805f0fdc001402d8002082a013c00110f1009600087fe802b020c001400b80060004005805d002a04d4114401580160036000800300ba0452005c0030002002c006801502a2002a00ac30d1b2203f2005c00b000600041f780fa8017000c00083ef0416000c00083ef10f2000c00084b707a60fd4160800d01f2131c1f283ef10e21ffc161800b102a092c41d862f0982091c64982228017000c00083f507de0f9443882c307a6055c11e8225001641a441d400b800218bc12987730852002c260826e801b000c00083ef07ee0fd41e9813710e9002e0008fb0801300042c7829b02d2004a003c09101b5000e001800b008e002c0218009004e060c16e80090086002c01381830006016c02c8039000e0142005c179000609d4005800d008600546f181fc802b0004005800304ea017c02180b700b20034073806706120a9c10583ed00b6189c70583010f1210cc234871f02723fcc132400d8002016402d8043024e20543b587331a263cf46f1880c8017002c001805b0cf2009400080590016003413a8003008602dc00a88151b36019c01f8231102d005625581db0f6601040338365051e0332005c001001a000c02d8059008604e40058bb10e7e1c1400a881503b63a64255816510760b740f5401580b20034101800f001a016c02c813900162ec43998d131e7a080c121817504ea000c024833f002a0164254800d0272002c5d887330e3a000c02180b71b360b740338ff3102e076c0f54015809206b400a803110190036000805b00b2010c05b820b0ed61ccc39a871d1a261c5c0068175048604e41328683001e012422e833f1a86019c8488d9b027601b2006c00100b2082c0bc81f704aa003c25d80cf1e89002e00083ed07c621c2003d06900c5000e01680af000e00340298037015e001c006804300a6002c06d841f00060f5c06a80b7099a003c01780450002140430b90b2808b07c402180b7099a03a403b857b061500ee00780e2805b000402c83d30006033c0578007001a010c029800f1e92067c3998d13038a016c1a6806101ae197c09d8d810fda056c41f400b82ea)) (q (ReplayFast.packedGroup 4 0x1c0348f1b1ca6062c39980b71a26378409d4007800a000c12a80070c3e0022001c4190022003c03484c708d6169c00380230162000c0a5400f8022003c04f80011e3600340c58265015a38b4038401183fa006c002800102761e1467b800f013e141c7c9805e801f12ec0008081017602dc0c58f1b00d2036c768400d800a12a41bf8066800f00340078264800300140038053096200040fe8011014a062a008c007027e0194008400180fe18bc0008023028a04340a0804f0296037405e816c800f005c00381fc802f005c032801b8036062a00ccd2d0ed5005e07e80050cf2005404b806d0022005c03d80df021a006200dc0050962014c0524011800a01a403a8264801f001432d84b106fe023438a80b2801b038409b4005805a0a5c002800f001a04bc0534005801e00b40058151000a009c14b865b0566419c1dc807f0085001600280f90049003e007802d051e0014006802501f2011c02c84ab00c201dc39f82a70d920222007c02d0146011c0a880cd004d0016016800d000a011c2398cfb001e004400d8045029612cc320863b052e00a408c804a802300440128005008e054401384b7005a00340668142803700b4002804702a2009c008808f00490046016800d000a011c6d0800f02a2009c67d847300be0d6c15282a70136) (ReplayFast.packedGroup 3 0xa014c0098297000a000c000865d0962014c148867500321df2001c003000300040a880688007000c65a812f0001000e00184cf0012031c00380048013001400184cf006e02e2003c01500a62d32001c0030246000600081d68007001426780150ed61cd438b803700060c941c98083025d000e06780d5099e00547a28003000e04bc041805b01320d02003c0050c5601ac09e826a800700143b58735006e186c01a4001800a0004001800701f2062c7a9877501ae0212003c0050002002c03484a9001a38cc4498265031640940fe4003800a0004018800304aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24544 : (runProg 6 (evenMask 217) (s24544,get4 s24544 0) p24544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h8 h12 h16 h26 h62 h64 h70 h76 h78 h82 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4930 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1292,Z6814,Z1292,Z1292⟩,⟨Z2081,Z7734,Z2081,Z2081⟩,Z2887⟩,⟨⟨(R u8 Z360 8),(R (R Z5042 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1515,(R Z7174 u16 16),Z1515,Z1515⟩,(R u45 Z2308 45),(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1658,(R Z7346 u16 16),Z1658,Z1658⟩,(R u113 Z2515 113),Z3617⟩,⟨⟨Z1125,Z6366,Z1125,Z1125⟩,⟨(R u109 Z1918 109),Z7569,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4954 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1326 26),Z6845,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2155,Z7782,Z2155,Z2155⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z5261,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R u78 Z1553 78),Z7228,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u109 Z2326 109),(R u124 Z3297 124)⟩,⟨⟨Z970,Z5754,Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7365 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2554 113),Z3688⟩,⟨⟨(R u87 Z1177 87),Z6578,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u70 Z1982 70),Z7623,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2783,(R (R Z4092 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4997 u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1410,Z6872,Z1410,Z1410⟩,⟨(R u43 Z2223 43),(R Z7822 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u109 Z659 109),Z5374,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1601,(R Z7310 u16 16),Z1601,Z1601⟩,(R u45 (R u43 Z2393 43) 45),Z3359⟩,⟨⟨(R u82 Z1017 82),Z5791,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u43 Z1789 43),(R Z7388 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113),Z3767⟩,⟨⟨(R u87 Z1193 87),(R Z6688 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2029,Z7656,Z2029,Z2029⟩,(R u87 Z2828 87),Z4340⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5017 u12 12) u76 76),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1477,Z7098,Z1477,Z1477⟩,(R u107 Z2241 107),(R u109 Z3143 109)⟩,⟨⟨(R Z746 u16 16),Z5473,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,(R Z7330 u16 16),Z1617,Z1617⟩,Z2481,Z3517⟩,⟨⟨(R Z1064 u23 23),Z6162,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1869,(R Z7511 u64 64),Z1869,Z1869⟩,Z2670,Z3825⟩,⟨⟨(R u8 Z1221 8),(R Z6770 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2057,(R Z7681 u64 64),Z2057,Z2057⟩,(R Z2864 u64 64),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4936 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1302 u81 81) u90 90),Z6823,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2089,Z7764,Z2089,Z2089⟩,Z2891⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R Z5050 u12 12) u76 76),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1519,(R Z7178 u16 16),Z1519,Z1519⟩,(R u45 Z2312 45),Z3244⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),Z5713,(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨Z1664,(R Z7351 u16 16),Z1664,Z1664⟩,Z2522,Z3632⟩,⟨⟨(R u70 Z1129 70),Z6410,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1939,(R Z7577 u64 64),Z1939,Z1939⟩,(R u62 Z2749 62),Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4958 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,Z6849,Z1368,Z1368⟩,⟨Z2201,Z7788,Z2201,Z2201⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z554 107),Z5269,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,(R Z7247 u64 64),Z1573,Z1573⟩,(R u45 Z2331 45),(R u124 Z3309 124)⟩,⟨⟨Z989,Z5763,Z989,Z989⟩,⟨Z1754,(R Z7371 u16 16),Z1754,Z1754⟩,(R u113 (R u82 Z2558 82) 113),Z3719⟩,⟨⟨(R u87 Z1181 87),Z6586,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1988 70),Z7633,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2787,(R (R Z4105 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R (R Z5003 u12 12) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R u26 Z1415 26),(R Z6880 u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2227 107),Z7834,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u78 Z698 78),Z5378,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1605,(R Z7316 u16 16),Z1605,Z1605⟩,(R u109 (R u107 Z2419 107) 109),Z3399⟩,⟨⟨(R u82 Z1026 82),Z5807,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u107 Z1827 107),(R Z7392 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2649 u60 60),Z3794⟩,⟨⟨(R u87 Z1197 87),Z6735,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,Z7663,Z2043,Z2043⟩,Z2834,Z4368⟩⟩,⟨⟨⟨(R u8 Z305 8),(R (R Z5023 u12 12) u76 76),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1494,(R Z7117 u64 64),Z1494,Z1494⟩,(R u43 Z2247 43),(R u109 Z3151 109)⟩,⟨⟨Z750,Z5483,Z750,Z750⟩,⟨Z1626,(R Z7334 u16 16),Z1626,Z1626⟩,Z2485,Z3525⟩,⟨⟨(R u87 Z1071 87),(R Z6240 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1878,Z7531,Z1878,Z1878⟩,(R u124 Z2674 124),Z3830⟩,⟨⟨(R u87 Z1231 87),(R Z6776 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u8 Z2062 8),(R Z7686 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2869,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4942 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1310 26),Z6830,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2099 u72 72),Z7772,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u1 Z414 1),Z5211,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z7183 u16 16),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,(R u109 Z2316 109),Z3255⟩,⟨⟨Z936,Z5725,Z936,Z936⟩,⟨Z1671,(R Z7355 u16 16),Z1671,Z1671⟩,(R u49 Z2527 49),Z3641⟩,⟨⟨(R u70 Z1135 70),Z6466,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1964,Z7598,Z1964,Z1964⟩,Z2757,(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4962 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1387,Z6853,Z1387,Z1387⟩,⟨Z2206,Z7792,Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z559 u76 76),Z5276,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1579,Z7261,Z1579,Z1579⟩,(R u62 (R u45 Z2337 45) 62),Z3320⟩,⟨⟨Z997,Z5769,Z997,Z997⟩,⟨Z1769,(R Z7379 u16 16),Z1769,Z1769⟩,(R u49 Z2588 49),Z3756⟩,⟨⟨(R u87 Z1185 87),(R Z6600 u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2006,Z7646,Z2006,Z2006⟩,(R Z2810 u23 23),Z4208⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5007 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u124 Z1446 124),(R Z7057 u16 16),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2232 107),(R Z7841 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 Z709 78),Z5393,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u87 Z1609 87),(R Z7321 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R Z2456 u64 64),Z3464⟩,⟨⟨(R u82 Z1030 82),Z5843,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1849,Z7489,Z1849,Z1849⟩,(R Z2653 u60 60),Z3810⟩,⟨⟨Z1201,(R Z6748 u16 16),Z1201,Z1201⟩,⟨Z2048,Z7669,Z2048,Z2048⟩,Z2844,Z4512⟩⟩,⟨⟨⟨Z341,(R (R Z5029 u12 12) u76 76),Z341,Z341⟩,⟨Z1501,Z7141,Z1501,Z1501⟩,(R u107 Z2273 107),(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z774,Z5653,Z774,Z774⟩,⟨(R Z1646 u16 16),(R Z7338 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2505 49),Z3575⟩,⟨⟨(R Z1093 u81 81),(R Z6248 u16 16),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1884,Z7535,Z1884,Z1884⟩,(R u49 Z2694 49),Z3866⟩,⟨⟨Z1240,Z6796,Z1240,Z1240⟩,⟨Z2066,Z7700,Z2066,Z2066⟩,Z2876,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4946 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1317 26),Z6841,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7778,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942⟩,⟨⟨Z455,Z5257,Z455,Z455⟩,⟨(R u62 Z1534 62),Z7215,(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R u109 Z2322 109),Z3262⟩,⟨⟨(R Z962 u23 23),Z5737,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1676,(R Z7360 u16 16),Z1676,Z1676⟩,(R u113 Z2550 113),Z3675⟩,⟨⟨(R u82 (R u70 Z1140 70) 82),Z6478,(R u82 (R u70 Z1140 70) 82),(R u82 (R u70 Z1140 70) 82)⟩,⟨Z1970,Z7603,Z1970,Z1970⟩,Z2773,(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z4993 u12 12) u76 76),Z139,Z139⟩,⟨Z1391,Z6863,Z1391,Z1391⟩,⟨(R u43 Z2216 43),Z7797,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5291,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1588,Z7288,Z1588,Z1588⟩,(R u109 Z2360 109),Z3351⟩,⟨⟨Z1007,Z5778,Z1007,Z1007⟩,⟨(R Z1780 u66 66),(R Z7384 u16 16),(R Z1780 u66 66),(R Z1780 u66 66)⟩,(R u113 Z2612 113),Z3761⟩,⟨⟨(R u87 Z1189 87),Z6658,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2021,Z7652,Z2021,Z2021⟩,(R u87 Z2820 87),Z4240⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5013 u12 12) u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1466,(R Z7064 u16 16),Z1466,Z1466⟩,⟨(R u107 Z2236 107),(R Z7847 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3105⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5443,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u87 Z1613 87),(R Z7325 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R (R Z2460 u16 16) u64 64),Z3500⟩,⟨⟨Z1040,Z5996,Z1040,Z1040⟩,⟨Z1856,Z7502,Z1856,Z1856⟩,(R u124 Z2663 124),Z3817⟩,⟨⟨(R u8 Z1217 8),(R Z6766 u16 16),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2052,Z7675,Z2052,Z2052⟩,Z2852,Z4536⟩⟩,⟨⟨⟨(R u87 Z345 87),(R (R Z5035 u12 12) u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1509,Z7160,Z1509,Z1509⟩,(R u45 Z2300 45),Z3211⟩,⟨⟨(R u78 Z807 78),Z5662,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7342 u16 16) u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2509 113),Z3595⟩,⟨⟨Z1104,(R Z6278 u16 16),Z1104,Z1104⟩,⟨Z1888,(R Z7556 u64 64),Z1888,Z1888⟩,(R u113 Z2714 113),Z3875⟩,⟨⟨Z1254,Z6806,Z1254,Z1254⟩,⟨Z2076,(R Z7722 u64 64),Z2076,Z2076⟩,Z2881,(R (R Z4926 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4931 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1293,Z6819,Z1293,Z1293⟩,⟨Z2083,Z7736,Z2083,Z2083⟩,Z2888⟩,⟨⟨(R u8 Z363 8),(R (R Z5043 u12 12) u76 76),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1516,(R Z7175 u16 16),Z1516,Z1516⟩,(R u45 Z2309 45),Z3237⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5709,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R Z7347 u16 16),Z1659,Z1659⟩,(R u113 Z2516 113),Z3618⟩,⟨⟨(R u82 Z1126 82),Z6386,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u109 Z1924 109),Z7573,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2734,Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4955 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1330 26),Z6846,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2175,Z7783,Z2175,Z2175⟩,(R u124 Z2986 124)⟩,⟨⟨Z512,Z5264,Z512,Z512⟩,⟨(R u78 Z1559 78),Z7229,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u109 Z2327 109),Z3298⟩,⟨⟨(R u87 Z979 87),Z5756,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7366 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 (R u82 Z2555 82) 113),Z3708⟩,⟨⟨(R u87 Z1178 87),Z6580,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u70 Z1984 70),(R Z7626 u64 64),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R Z2784 u126 126),(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4998 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1411,(R Z6873 u64 64),Z1411,Z1411⟩,⟨(R u43 Z2224 43),Z7823,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u109 Z660 109),Z5375,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1602,(R Z7311 u16 16),Z1602,Z1602⟩,(R u45 (R u43 Z2394 43) 45),Z3388⟩,⟨⟨(R u82 Z1018 82),Z5792,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u107 Z1815 107),(R Z7389 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2626,Z3769⟩,⟨⟨(R u87 Z1194 87),Z6694,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2032,Z7657,Z2032,Z2032⟩,(R u87 Z2831 87),Z4344⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z5020 u12 12) u76 76),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1480,Z7109,Z1480,Z1480⟩,Z2242,(R u109 Z3145 109)⟩,⟨⟨(R Z747 u16 16),Z5474,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1618 87),(R (R Z7331 u16 16) u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2482,Z3519⟩,⟨⟨(R Z1065 u23 23),Z6182,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1870,Z7513,Z1870,Z1870⟩,(R u124 Z2671 124),Z3826⟩,⟨⟨(R Z1223 u23 23),(R Z6773 u16 16),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u8 Z2058 8),Z7682,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2865 u64 64),Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4937 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z6824,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2092,Z7769,Z2092,Z2092⟩,Z2892⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5053 u12 12) u76 76),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1520 26),(R Z7179 u16 16),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u109 Z2313 109),Z3246⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5716,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1668,(R (R Z7352 u16 16) u64 64),Z1668,Z1668⟩,(R u49 Z2523 49),Z3633⟩,⟨⟨(R u82 Z1132 82),Z6414,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1943,Z7584,Z1943,Z1943⟩,Z2750,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4959 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,Z6850,Z1369,Z1369⟩,⟨Z2202,Z7789,Z2202,Z2202⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u107 Z556 107),Z5270,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z7253,Z1575,Z1575⟩,(R u62 (R u45 Z2332 45) 62),(R Z3314 u126 126)⟩,⟨⟨Z994,Z5764,Z994,Z994⟩,⟨Z1755,(R Z7373 u16 16),Z1755,Z1755⟩,Z2575,Z3733⟩,⟨⟨(R u87 Z1182 87),Z6588,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u70 Z1989 70),Z7634,(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2792,(R (R Z4107 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z5004 u12 12) u76 76),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1418,(R Z7054 u16 16),Z1418,Z1418⟩,⟨(R u107 Z2228 107),(R Z7836 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5382,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u87 Z1606 87),(R Z7318 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3460⟩,⟨⟨(R u82 Z1027 82),Z5818,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u107 Z1828 107),(R Z7393 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2650 u60 60),Z3795⟩,⟨⟨(R u87 Z1198 87),Z6738,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2044,(R Z7666 u64 64),Z2044,Z2044⟩,Z2840,Z4472⟩⟩,⟨⟨⟨(R u8 Z309 8),(R (R Z5024 u12 12) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1496,Z7138,Z1496,Z1496⟩,(R u107 Z2269 107),(R Z3153 u126 126)⟩,⟨⟨Z758,Z5489,Z758,Z758⟩,⟨Z1627,(R Z7335 u16 16),Z1627,Z1627⟩,(R u49 Z2490 49),Z3545⟩,⟨⟨Z1077,(R Z6242 u16 16),Z1077,Z1077⟩,⟨Z1879,Z7532,Z1879,Z1879⟩,Z2677,Z3831⟩,⟨⟨(R u87 Z1232 87),(R Z6777 u16 16),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2063,(R Z7687 u64 64),Z2063,Z2063⟩,Z2871,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4943 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1311 26),Z6833,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2100 u72 72),(R Z7775 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z434 65),Z5247,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u62 Z1528 62),(R Z7184 u16 16),(R u62 Z1528 62),(R u62 Z1528 62)⟩,(R u109 Z2317 109),Z3258⟩,⟨⟨(R Z957 u23 23),Z5727,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1672,(R Z7356 u16 16),Z1672,Z1672⟩,(R u49 Z2528 49),Z3654⟩,⟨⟨(R u70 Z1137 70),Z6470,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1966 u6 6),Z7599,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2763,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4965 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,Z6854,Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R Z7793 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z618,Z5281,Z618,Z618⟩,⟨Z1582,(R Z7264 u64 64),Z1582,Z1582⟩,(R u109 Z2356 109),Z3322⟩,⟨⟨Z998,Z5770,Z998,Z998⟩,⟨Z1771,(R Z7380 u16 16),Z1771,Z1771⟩,(R u49 Z2591 49),Z3758⟩,⟨⟨(R u87 Z1186 87),Z6606,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2017,Z7647,Z2017,Z2017⟩,Z2815,Z4212⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5008 u12 12) u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u124 Z1448 124),(R Z7059 u16 16),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2233 107),(R Z7842 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z5398,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1610,(R Z7322 u16 16),Z1610,Z1610⟩,(R Z2457 u16 16),Z3465⟩,⟨⟨(R u82 Z1031 82),Z5865,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1850,Z7490,Z1850,Z1850⟩,(R Z2654 u60 60),Z3811⟩,⟨⟨(R u8 Z1213 8),Z6755,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2049,(R Z7672 u64 64),Z2049,Z2049⟩,Z2846,Z4516⟩⟩,⟨⟨⟨(R u87 Z342 87),(R (R Z5030 u12 12) u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1503,(R Z7144 u64 64),Z1503,Z1503⟩,(R u124 (R u107 Z2274 107) 124),(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z775,Z5654,Z775,Z775⟩,⟨(R Z1647 u64 64),(R Z7339 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2506 113),Z3578⟩,⟨⟨Z1095,(R Z6254 u16 16),Z1095,Z1095⟩,⟨Z1885,Z7536,Z1885,Z1885⟩,(R u113 Z2708 113),Z3868⟩,⟨⟨Z1242,Z6797,Z1242,Z1242⟩,⟨(R u8 Z2067 8),Z7701,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2877,(R (R Z4921 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4947 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1319 26),Z6842,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7779,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946⟩,⟨⟨Z459,Z5258,Z459,Z459⟩,⟨(R u62 (R u26 Z1537 26) 62),Z7218,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,(R u109 Z2323 109),Z3263⟩,⟨⟨(R u87 Z967 87),Z5743,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1677,(R Z7362 u16 16),Z1677,Z1677⟩,(R u113 Z2551 113),Z3677⟩,⟨⟨(R u70 Z1141 70),Z6480,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1972,(R Z7604 u64 64),Z1972,Z1972⟩,Z2776,(R (R Z4080 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4994 u12 12) u76 76),Z141,Z141⟩,⟨Z1407,Z6869,Z1407,Z1407⟩,⟨(R u43 Z2218 43),Z7804,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5297,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1591,(R Z7307 u16 16),Z1591,Z1591⟩,(R u109 (R u78 Z2362 78) 109),Z3352⟩,⟨⟨Z1008,Z5779,Z1008,Z1008⟩,⟨(R Z1781 u66 66),(R Z7385 u16 16),(R Z1781 u66 66),(R Z1781 u66 66)⟩,(R u113 Z2613 113),Z3762⟩,⟨⟨(R u87 Z1190 87),Z6674,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,Z7653,Z2022,Z2022⟩,Z2821,Z4252⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5014 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1467,(R Z7066 u16 16),Z1467,Z1467⟩,⟨(R u107 Z2238 107),(R Z7848 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z5447,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1614,(R Z7326 u16 16),Z1614,Z1614⟩,Z2478,Z3501⟩,⟨⟨Z1042,Z6006,Z1042,Z1042⟩,⟨Z1862,Z7503,Z1862,Z1862⟩,(R u124 Z2665 124),Z3818⟩,⟨⟨(R u8 Z1218 8),(R Z6767 u16 16),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2053 8),(R Z7677 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2853,Z4540⟩⟩,⟨⟨⟨(R u87 Z346 87),(R (R Z5037 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1510,(R Z7162 u64 64),Z1510,Z1510⟩,(R u45 Z2301 45),(R Z3232 u64 64)⟩,⟨⟨(R u78 Z819 78),Z5666,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7343 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2511 113),Z3613⟩,⟨⟨Z1110,(R Z6280 u16 16),Z1110,Z1110⟩,⟨Z1889,(R Z7560 u64 64),Z1889,Z1889⟩,(R u113 Z2718 113),Z3877⟩,⟨⟨(R u26 Z1255 26),Z6808,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2077,(R Z7726 u64 64),Z2077,Z2077⟩,Z2882,(R (R Z4927 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4932 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1299,Z6820,Z1299,Z1299⟩,⟨Z2086,Z7737,Z2086,Z2086⟩,Z2889⟩,⟨⟨(R u8 Z372 8),(R (R Z5046 u12 12) u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1517,(R Z7176 u16 16),Z1517,Z1517⟩,(R u45 Z2310 45),Z3238⟩,⟨⟨(R u82 Z922 82),Z5710,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1661,(R Z7348 u16 16),Z1661,Z1661⟩,(R u113 Z2518 113),Z3619⟩,⟨⟨(R u82 (R u70 Z1127 70) 82),Z6394,(R u82 (R u70 Z1127 70) 82),(R u82 (R u70 Z1127 70) 82)⟩,⟨(R u109 Z1930 109),Z7574,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u62 Z2736 62),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4956 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R Z6847 u64 64),Z1360,Z1360⟩,⟨Z2176,(R Z7786 u64 64),Z2176,Z2176⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u43 Z531 43),Z5267,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1567 u90 90) u126 126),Z7234,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u109 Z2328 109),(R u124 Z3307 124)⟩,⟨⟨(R u87 Z980 87),Z5757,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1731,(R Z7368 u16 16),Z1731,Z1731⟩,(R u113 Z2556 113),Z3712⟩,⟨⟨(R u87 Z1179 87),Z6582,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u70 Z1985 70),Z7628,(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R Z2785 u126 126),(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨Z177,(R (R Z5001 u12 12) u76 76),Z177,Z177⟩,⟨Z1413,Z6874,Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R Z7829 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u109 Z663 109),Z5376,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1603 87),(R Z7314 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3392⟩,⟨⟨(R u82 Z1019 82),Z5798,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u107 Z1818 107),(R Z7390 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,Z3774⟩,⟨⟨(R u87 Z1195 87),(R Z6708 u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2038,Z7658,Z2038,Z2038⟩,(R u87 Z2832 87),Z4352⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u72 72),(R (R Z5021 u12 12) u76 76),(R (R u70 (R Z296 u66 66) 70) u72 72),(R (R u70 (R Z296 u66 66) 70) u72 72)⟩,⟨Z1489,Z7112,Z1489,Z1489⟩,(R u43 Z2243 43),(R u109 Z3147 109)⟩,⟨⟨(R Z748 u16 16),Z5476,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1621,(R Z7332 u16 16),Z1621,Z1621⟩,Z2483,Z3521⟩,⟨⟨(R Z1068 u23 23),Z6186,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1875,Z7522,Z1875,Z1875⟩,(R u124 Z2672 124),Z3827⟩,⟨⟨(R u87 Z1228 87),(R Z6774 u16 16),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u8 Z2059 8),Z7683,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2866 u64 64),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4940 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6825,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R Z2097 u72 72),Z7770,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2893⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5198,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1521,(R Z7180 u16 16),Z1521,Z1521⟩,(R u109 Z2314 109),Z3248⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u90 90),Z5719,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u90 90)⟩,⟨Z1669,(R Z7353 u16 16),Z1669,Z1669⟩,(R u49 Z2524 49),Z3635⟩,⟨⟨(R u82 (R u70 Z1133 70) 82),Z6458,(R u82 (R u70 Z1133 70) 82),(R u82 (R u70 Z1133 70) 82)⟩,⟨Z1944,Z7588,Z1944,Z1944⟩,(R u62 Z2751 62),Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4960 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,Z6851,Z1371,Z1371⟩,⟨Z2203,(R Z7790 u64 64),Z2203,Z2203⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z557 107),Z5271,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,Z7258,Z1576,Z1576⟩,(R u45 Z2334 45),Z3317⟩,⟨⟨Z995,Z5767,Z995,Z995⟩,⟨Z1756,(R (R Z7376 u16 16) u64 64),Z1756,Z1756⟩,(R u49 Z2576 49),Z3735⟩,⟨⟨(R u87 Z1183 87),(R Z6597 u64 64),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1990,Z7639,Z1990,Z1990⟩,Z2795,(R (R Z4108 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R (R Z5005 u12 12) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u26 Z1424 26),(R Z7055 u16 16),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2229 107),Z7837,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5390,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u87 Z1607 87),(R (R Z7319 u16 16) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3462⟩,⟨⟨(R u82 Z1028 82),Z5819,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1833,(R (R Z7394 u16 16) u64 64),Z1833,Z1833⟩,Z2651,Z3799⟩,⟨⟨(R u87 Z1199 87),Z6739,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2046,Z7667,Z2046,Z2046⟩,Z2841,Z4476⟩⟩,⟨⟨⟨(R Z326 u23 23),(R (R Z5025 u12 12) u76 76),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1497,Z7139,Z1497,Z1497⟩,(R u107 Z2270 107),(R u62 Z3176 62)⟩,⟨⟨Z772,Z5499,Z772,Z772⟩,⟨Z1630,(R Z7336 u16 16),Z1630,Z1630⟩,(R u49 Z2495 49),Z3547⟩,⟨⟨(R u87 Z1082 87),(R Z6244 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1880,Z7533,Z1880,Z1880⟩,(R u49 Z2682 49),Z3854⟩,⟨⟨(R u87 Z1234 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u8 Z2064 8),Z7693,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2872,Z4696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4944 u12 12) u76 76),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u26 Z1313 26),Z6839,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2101 u72 72),Z7776,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z440 65),Z5248,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1530 26),(R Z7186 u16 16),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u109 Z2319 109),Z3260⟩,⟨⟨(R Z958 u23 23),Z5731,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1673,(R Z7357 u16 16),Z1673,Z1673⟩,(R u49 Z2530 49),Z3671⟩,⟨⟨(R u82 (R u70 Z1138 70) 82),Z6474,(R u82 (R u70 Z1138 70) 82),(R u82 (R u70 Z1138 70) 82)⟩,⟨(R Z1967 u6 6),Z7600,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2764,(R (R Z4060 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4991 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,(R Z6855 u64 64),Z1389,Z1389⟩,⟨(R u43 Z2213 43),(R Z7795 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z634 45),Z5287,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1584,Z7266,Z1584,Z1584⟩,(R u109 Z2357 109),Z3325⟩,⟨⟨Z999,Z5773,Z999,Z999⟩,⟨Z1774,(R Z7381 u16 16),Z1774,Z1774⟩,(R u113 Z2602 113),Z3759⟩,⟨⟨(R u87 Z1187 87),Z6630,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2018,Z7648,Z2018,Z2018⟩,(R u87 Z2817 87),Z4216⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5011 u12 12) u76 76),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u124 Z1457 124),(R Z7062 u16 16),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2234 107),Z7843,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5404,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1611,(R Z7323 u16 16),Z1611,Z1611⟩,(R (R Z2458 u16 16) u64 64),Z3467⟩,⟨⟨Z1032,(R Z5968 u16 16),Z1032,Z1032⟩,⟨Z1852,Z7492,Z1852,Z1852⟩,(R u124 Z2659 124),Z3813⟩,⟨⟨(R u8 Z1215 8),Z6758,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2050,Z7673,Z2050,Z2050⟩,Z2847,Z4520⟩⟩,⟨⟨⟨(R u87 Z343 87),(R (R Z5031 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1506,(R Z7151 u64 64),Z1506,Z1506⟩,(R u124 (R u107 Z2276 107) 124),(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z776,Z5655,Z776,Z776⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7340 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2507 113),Z3589⟩,⟨⟨Z1097,(R Z6258 u16 16),Z1097,Z1097⟩,⟨Z1886,Z7537,Z1886,Z1886⟩,(R u113 Z2712 113),Z3873⟩,⟨⟨Z1245,Z6800,Z1245,Z1245⟩,⟨(R u8 Z2068 8),(R Z7704 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2879,(R (R Z4922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4948 u12 12) u76 76),Z88,Z88⟩,⟨(R u26 Z1320 26),Z6843,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7780,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u26 Z2953 26) 62)⟩,⟨⟨(R u26 Z469 26),Z5259,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1547,Z7223,Z1547,Z1547⟩,(R u109 Z2324 109),(R u124 Z3295 124)⟩,⟨⟨(R u87 Z968 87),Z5746,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7363 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 (R u82 Z2552 82) 113),Z3680⟩,⟨⟨(R u87 Z1175 87),Z6486,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1973 70),Z7608,(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R Z2781 u126 126),(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4995 u12 12) u76 76),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1408,Z6870,Z1408,Z1408⟩,⟨(R u43 Z2221 43),Z7806,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5303,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1599,(R Z7308 u16 16),Z1599,Z1599⟩,(R u109 (R u78 Z2364 78) 109),Z3353⟩,⟨⟨Z1009,Z5785,Z1009,Z1009⟩,⟨(R Z1782 u66 66),(R Z7386 u16 16),(R Z1782 u66 66),(R Z1782 u66 66)⟩,(R u113 Z2614 113),Z3763⟩,⟨⟨(R u87 Z1191 87),Z6676,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2025,Z7654,Z2025,Z2025⟩,(R u87 Z2822 87),Z4324⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5015 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1468,(R (R Z7067 u16 16) u64 64),Z1468,Z1468⟩,⟨(R u107 Z2239 107),(R Z7850 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u78 Z720 78),Z5450,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u87 Z1615 87),(R Z7327 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2479,Z3505⟩,⟨⟨Z1050,Z6102,Z1050,Z1050⟩,⟨Z1864,Z7507,Z1864,Z1864⟩,(R u124 Z2668 124),Z3820⟩,⟨⟨Z1219,(R Z6768 u16 16),Z1219,Z1219⟩,⟨Z2054,Z7678,Z2054,Z2054⟩,Z2856,Z4552⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z5038 u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1513,(R Z7166 u64 64),Z1513,Z1513⟩,(R u45 Z2304 45),(R Z3234 u64 64)⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z5671,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1656,(R Z7344 u16 16),Z1656,Z1656⟩,(R u113 Z2512 113),Z3614⟩,⟨⟨(R u82 Z1122 82),(R (R Z6289 u16 16) u64 64),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1890,(R Z7563 u64 64),Z1890,Z1890⟩,(R u113 Z2719 113),Z3878⟩,⟨⟨(R u26 Z1258 26),Z6809,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2078,Z7728,Z2078,Z2078⟩,Z2883,(R (R Z4928 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4933 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1301 u81 81) u90 90),Z6822,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2087,(R Z7740 u64 64),Z2087,Z2087⟩,Z2890⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z5047 u12 12) u76 76),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1518,(R Z7177 u16 16),Z1518,Z1518⟩,(R u45 Z2311 45),Z3239⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u90 90),Z5711,(R (R u82 (R (R Z930 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u90 90)⟩,⟨Z1663,(R Z7349 u16 16),Z1663,Z1663⟩,(R u113 (R Z2521 u81 81) 113),Z3620⟩,⟨⟨(R u82 Z1128 82),Z6406,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u109 Z1931 109),Z7576,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u62 Z2748 62),Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4957 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1365,Z6848,Z1365,Z1365⟩,⟨Z2178,Z7787,Z2178,Z2178⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z551 107),Z5268,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z7244,Z1572,Z1572⟩,(R u45 Z2330 45),(R u124 Z3308 124)⟩,⟨⟨(R Z986 u81 81),Z5761,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1742,(R (R Z7369 u16 16) u64 64),Z1742,Z1742⟩,(R u113 (R u82 Z2557 82) 113),Z3713⟩,⟨⟨(R u87 Z1180 87),Z6584,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u70 Z1987 70),(R Z7629 u64 64),(R u70 Z1987 70),(R u70 Z1987 70)⟩,(R Z2786 u126 126),(R (R Z4104 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R (R Z5002 u12 12) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u26 Z1414 26),(R Z6877 u64 64),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2226 107),Z7833,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u109 Z664 109),Z5377,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1604,(R Z7315 u16 16),Z1604,Z1604⟩,(R u109 (R u107 Z2409 107) 109),Z3395⟩,⟨⟨Z1024,Z5806,Z1024,Z1024⟩,⟨(R u107 Z1819 107),(R (R Z7391 u16 16) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2647,Z3793⟩,⟨⟨(R u87 Z1196 87),(R Z6732 u16 16),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2041,(R Z7659 u64 64),Z2041,Z2041⟩,(R u87 Z2833 87),Z4356⟩⟩,⟨⟨⟨Z300,(R (R Z5022 u12 12) u76 76),Z300,Z300⟩,⟨Z1493,Z7114,Z1493,Z1493⟩,(R u43 Z2244 43),(R u109 Z3150 109)⟩,⟨⟨(R Z749 u16 16),Z5481,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1625,(R Z7333 u16 16),Z1625,Z1625⟩,Z2484,Z3524⟩,⟨⟨(R u87 Z1070 87),Z6218,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1876,Z7526,Z1876,Z1876⟩,Z2673,Z3829⟩,⟨⟨(R u87 Z1229 87),(R Z6775 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2060,(R Z7684 u64 64),Z2060,Z2060⟩,Z2867,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4941 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1308 26),(R Z6828 u64 64),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2098 u72 72),Z7771,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u49 Z2902 49)⟩,⟨⟨Z406,Z5210,Z406,Z406⟩,⟨(R u62 Z1523 62),(R Z7181 u16 16),(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u109 Z2315 109),Z3252⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u90 90),Z5724,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u90 90)⟩,⟨Z1670,(R Z7354 u16 16),Z1670,Z1670⟩,(R u49 Z2525 49),Z3639⟩,⟨⟨(R u82 Z1134 82),Z6460,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1955,Z7593,Z1955,Z1955⟩,(R u62 Z2754 62),(R (R Z4053 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4961 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,Z6852,Z1383,Z1383⟩,⟨Z2204,Z7791,Z2204,Z2204⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u107 Z558 107),Z5273,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,Z7260,Z1578,Z1578⟩,(R u62 (R u45 Z2335 45) 62),Z3318⟩,⟨⟨Z996,Z5768,Z996,Z996⟩,⟨Z1768,(R Z7377 u16 16),Z1768,Z1768⟩,(R u49 Z2579 49),Z3739⟩,⟨⟨(R u87 Z1184 87),(R Z6598 u64 64),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1996,Z7643,Z1996,Z1996⟩,(R Z2809 u23 23),(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5006 u12 12) u76 76),Z194,Z194⟩,⟨Z1444,(R Z7056 u16 16),Z1444,Z1444⟩,⟨(R u107 Z2230 107),(R Z7839 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5392,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1608,(R Z7320 u16 16),Z1608,Z1608⟩,Z2435,Z3463⟩,⟨⟨(R u82 Z1029 82),Z5828,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1837,(R (R Z7397 u16 16) u64 64),Z1837,Z1837⟩,(R Z2652 u60 60),Z3800⟩,⟨⟨(R u87 Z1200 87),Z6742,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2047,Z7668,Z2047,Z2047⟩,Z2843,Z4484⟩⟩,⟨⟨⟨(R u87 Z340 87),(R (R Z5028 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1499,Z7140,Z1499,Z1499⟩,(R u124 (R u107 Z2271 107) 124),(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z773,Z5505,Z773,Z773⟩,⟨Z1636,(R Z7337 u16 16),Z1636,Z1636⟩,(R u49 Z2500 49),Z3570⟩,⟨⟨(R u87 Z1083 87),(R Z6246 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1882,Z7534,Z1882,Z1882⟩,(R u49 Z2688 49),Z3861⟩,⟨⟨(R u87 Z1236 87),Z6794,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2065 8),Z7698,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2874,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4945 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1314 26),Z6840,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7777,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z446 65),Z5249,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z7206,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,(R u109 Z2320 109),Z3261⟩,⟨⟨(R Z959 u23 23),Z5733,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1675,(R Z7358 u16 16),Z1675,Z1675⟩,(R u113 Z2549 113),Z3672⟩,⟨⟨(R u82 Z1139 82),Z6476,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1969 u6 6),Z7601,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2772,(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4992 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,Z6857,Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R Z7796 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5288,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1585,(R Z7286 u64 64),Z1585,Z1585⟩,(R u109 (R u78 Z2359 78) 109),Z3328⟩,⟨⟨Z1006,Z5775,Z1006,Z1006⟩,⟨(R Z1779 u66 66),(R Z7383 u16 16),(R Z1779 u66 66),(R Z1779 u66 66)⟩,(R u113 Z2605 113),Z3760⟩,⟨⟨(R u87 Z1188 87),Z6654,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2020,(R Z7651 u64 64),Z2020,Z2020⟩,Z2818,Z4224⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5012 u12 12) u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z7063 u16 16),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2235 107),(R Z7845 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5408,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u87 Z1612 87),(R Z7324 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2459 u16 16) u64 64),Z3498⟩,⟨⟨Z1034,Z5994,Z1034,Z1034⟩,⟨Z1853,Z7501,Z1853,Z1853⟩,(R u124 Z2662 124),Z3816⟩,⟨⟨Z1216,(R Z6765 u16 16),Z1216,Z1216⟩,⟨Z2051,Z7674,Z2051,Z2051⟩,Z2850,Z4524⟩⟩,⟨⟨⟨Z344,(R (R Z5032 u12 12) u76 76),Z344,Z344⟩,⟨Z1507,Z7159,Z1507,Z1507⟩,(R u45 Z2299 45),(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R u78 Z806 78),Z5657,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7341 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2508 113),Z3591⟩,⟨⟨Z1099,(R Z6276 u16 16),Z1099,Z1099⟩,⟨Z1887,(R Z7538 u64 64),Z1887,Z1887⟩,(R u113 Z2713 113),Z3874⟩,⟨⟨(R Z1253 u72 72),Z6801,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u8 Z2069 8),Z7708,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2880,(R (R Z4925 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4951 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1323 26),Z6844,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7781 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u78 Z492 78),Z5260,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u78 Z1548 78),Z7227,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u109 Z2325 109),(R u124 Z3296 124)⟩,⟨⟨(R u87 Z969 87),Z5749,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7364 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2553 113),Z3684⟩,⟨⟨(R u87 Z1176 87),(R Z6492 u64 64),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u70 Z1979 70),(R Z7622 u64 64),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R Z2782 u126 126),(R (R Z4088 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z4996 u12 12) u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1409,Z6871,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R Z7814 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u109 Z657 109),Z5309,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1600 87),(R Z7309 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3357⟩,⟨⟨(R u82 Z1016 82),Z5789,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1784,(R (R Z7387 u16 16) u64 64),Z1784,Z1784⟩,(R u113 Z2616 113),Z3764⟩,⟨⟨(R u87 Z1192 87),Z6682,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2026,Z7655,Z2026,Z2026⟩,(R u87 Z2823 87),Z4336⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z5016 u12 12) u76 76),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1471,Z7086,Z1471,Z1471⟩,⟨(R u107 Z2240 107),(R Z7851 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z724,Z5455,Z724,Z724⟩,⟨(R u87 Z1616 87),(R Z7328 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,Z2480,Z3506⟩,⟨⟨(R Z1063 u23 23),Z6134,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1867,Z7508,Z1867,Z1867⟩,(R u124 Z2669 124),Z3821⟩,⟨⟨(R u8 Z1220 8),(R Z6769 u16 16),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2056 8),Z7679,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2859,Z4560⟩⟩,⟨⟨⟨(R u8 Z359 8),(R (R Z5041 u12 12) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1514,(R Z7169 u64 64),Z1514,Z1514⟩,(R u45 Z2307 45),(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5682,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1657,(R Z7345 u16 16),Z1657,Z1657⟩,(R u113 Z2513 113),Z3615⟩,⟨⟨(R u70 Z1124 70),Z6356,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u45 Z1892 45),Z7568,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2725 113),Z3879⟩,⟨⟨(R u26 Z1261 26),Z6812,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2080,Z7733,Z2080,Z2080⟩,Z2886,(R (R Z4929 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24544 ok24544)
