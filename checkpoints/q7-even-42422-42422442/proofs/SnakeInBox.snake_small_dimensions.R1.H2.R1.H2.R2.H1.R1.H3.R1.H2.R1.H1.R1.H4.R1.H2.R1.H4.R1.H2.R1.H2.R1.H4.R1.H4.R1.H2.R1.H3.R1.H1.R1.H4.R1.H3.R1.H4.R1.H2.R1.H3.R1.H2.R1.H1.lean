import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s44319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 12416508041) (lf 1008911876090257472) (lf 12416508041) (lf 12416508041)) (node (lf 15503843527) (lf 9298167932724164952142) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1153024869706203172) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370119) (lf 3293515) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040386703) (lf 1135001674298916888) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323533) (lf 738678308946083848) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167084) (lf 8707718984583891894322) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422740499) (lf 3178869) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 8855337962174994251806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 792721504877281294) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 1153051262549065832) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960965571011592206) (lf 1080971123556745246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356260921) (lf 8855337975369133785142) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556818524) (lf 828759099197292592) (lf 193520556818524) (lf 193520556818524)) (lf 17249034487))) (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 1044936279761125512) (lf 1080973874818842696) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614601) (lf 116009886548010) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 8560145025396877279270) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3473749) (lf 11476770955) (lf 11476770955)) (node (lf 12953460909) (lf 7527172385566955733016) (lf 12953460909) (lf 12953460909)) (node (lf 131405532717199) (lf 936845488643506184) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 9003056044246666379320) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691241495) (lf 3441021) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 9298239963929923944478) (lf 12416639129) (lf 12416639129)) (node (lf 1108004269683425430) (lf 8707709957593427836942) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16443547861)) (node (node (lf 12953329817) (lf 116561320181844) (lf 12953329817) (lf 12953329817)) (node (lf 141300197695665) (lf 9298239977124063477814) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 855785095008075832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248821441))) (node (node (node (lf 4630683653) (lf 3309881) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1080977171206242382) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1071972721200316458) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1044949474168602666) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835717) (lf 3473761) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685090981) (lf 9298113859841822457880) (lf 12685090981) (lf 12685090981)) (node (lf 132506252353737) (lf 1098992667415445512) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171696) (lf 1071971073140834364) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10330573011789929414664) (lf 864780748853870616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751533024952346) (lf 918844286689706056) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 15101272217) (lf 103364830920724) (lf 15101272217) (lf 15101272217)) (lf 1693418338862694456)) (node (node (lf 1315106069256880132) (lf 918834384642424867) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1044939577892864062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 11879669903) (lf 7084261376612771282968) (lf 11879669903) (lf 11879669903)) (node (lf 59928551710733) (lf 1044951124778221630) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314358860) (lf 936853187909369904) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892706439) (lf 3244397) (lf 13892706439) (lf 13892706439)) (node (lf 34638307680295) (lf 7600878300367170224158) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045589) (lf 936845488911941644) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507057660081) (lf 1153052359242137662) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 221195) (lf 107213927727134) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 1080980470345105492) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 792723705108496420) (lf 1663131) (lf 1663131)) (lf 14020088513050675347516)) (node (node (lf 1499303) (lf 1135007172595253302) (lf 1499303) (lf 1499303)) (node (lf 125908377247941) (lf 8855392028460266979400) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1071984265401319528) (lf 15906676933) (lf 15906676933)) (lf 3178773)))) (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 11879620745) (lf 1080969471201927232) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 9298239993616737894484) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1153029267752779812) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3440973) (lf 13490004101) (lf 13490004101)) (node (lf 1071953479747289230) (lf 7600878297068635340824) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1062963875027697804) (lf 846764700003172360) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298240007367613317292) (lf 1153051258925187122) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46730922074131) (lf 3375481) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 8265060166213724373022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 855771899660582926) (lf 974871) (lf 974871)) (node (lf 7852679253) (lf 1153055660864077932) (lf 7852679253) (lf 7852679253))) (node (node (lf 86441664369572064459407374) (lf 107214598930486) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 8265060179407863906358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345441441) (lf 114361021759536) (lf 141302345441441) (lf 141302345441441)) (lf 17248936127))) (node (node (node (lf 1597579) (lf 3211569) (lf 1597579) (lf 1597579)) (node (lf 1342130965958639626) (lf 927853686511222860) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107668906181) (lf 17181179999) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 936845490925207594) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 8855337958876459368472) (lf 1466419) (lf 1466419)) (node (lf 1071971074416656526) (lf 936849886690082824) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1958123) (lf 1153051259327840312) (lf 1958123) (lf 1958123))) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 4228358195) (lf 927841590339813430) (lf 4228358195) (lf 4228358195)) (node (lf 729173) (lf 936856484162600974) (lf 729173) (lf 729173)) (lf 974951)) (node (node (lf 1335331) (lf 123158389948512) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 8265042170506912530496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876163) (lf 1071957877122252856) (lf 1876163) (lf 1876163)) (lf 141303419248833))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 1008922875703066708) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181295691) (lf 116012436815920) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 1153049059365027882) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080497675) (lf 3162467) (lf 2080497675) (lf 2080497675)) (node (lf 103366442500260) (lf 819749700785061918) (lf 103366442500260) (lf 103366442500260)) (node (lf 1080987069898670284) (lf 9003074032256896827400) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419363565) (lf 1153049060572987452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520954929289) (lf 918841536568459288) (lf 88520954929289) (lf 88520954929289)) (node (lf 8389140541) (lf 1080973873275338824) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 855774093314916372) (lf 1007709) (lf 1007709)) (lf 2056315)) (node (node (lf 11611185285) (lf 927841589735833654) (lf 11611185285) (lf 11611185285)) (node (lf 46734143692805) (lf 9298167925027583557696) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 140750240350270) (lf 7047258181) (lf 7047258181)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 16040468647) (lf 7822131139562495524888) (lf 16040468647) (lf 16040468647)) (node (lf 12249124504285601153092) (lf 17181597904) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127639725) (lf 1044949474571255856) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288457229) (lf 3211631) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123407855638) (lf 9297978755151535980574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1153024868095590412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107210014896) (lf 1153049061109858372) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671579283) (lf 864780749256523806) (lf 10671579283) (lf 10671579283)) (node (lf 1432179870104207390) (lf 1135039059036438640) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 6510321741) (lf 1062939682751217700) (lf 6510321741) (lf 6510321741)) (lf 141304224768189)) (node (node (lf 15503646887) (lf 900827140743299136) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 9298239987019668127816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 140753327358060) (lf 15369543845) (lf 15369543845)) (lf 3293461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 1135012667535679552) (lf 15637717129) (lf 15637717129)) (node (lf 12101460469257547055112) (lf 116012436488200) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1908841) (lf 936845490656772134) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3408207) (lf 1006739467) (lf 1006739467)) (node (lf 7583834161) (lf 9297978751853001097240) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879339946054) (lf 1044923083607834632) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1648379043718709350) (lf 1153024871048380472) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1243039678253408274) (lf 3473785) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 3825655833) (lf 8265069173412979130398) (lf 3825655833) (lf 3825655833)) (node (lf 2023641) (lf 1098966279539032078) (lf 2023641) (lf 2023641)) (lf 68727329300565)) (node (node (lf 855771900802187414) (lf 107215270019136) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1441187619047669808) (lf 8265069186607118663734) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 140752589619360) (lf 1098975076840013872) (lf 140752589619360) (lf 140752589619360)) (lf 140754267521214))) (node (node (node (lf 872488965) (lf 3195187) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 1008918479804039244) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 950357389318963242) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742795) (lf 6936804527508742930474) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167489035) (lf 3391835) (lf 5167489035) (lf 5167489035)) (node (lf 16308953267) (lf 8265060162915189489688) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573325) (lf 1153024867827154952) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 8707718990081450033212) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546503) (lf 878288798956634136) (lf 10671546503) (lf 10671546503)) (node (lf 4094058539) (lf 1135007173199233078) (lf 4094058539) (lf 4094058539)) (node (lf 6510288921) (lf 1098992667818098702) (lf 6510288921) (lf 6510288921)) (lf 2023655)) (node (node (lf 417827) (lf 131954482970736) (lf 417827) (lf 417827)) (node (lf 9445602263833815416992) (lf 7822338327135587500096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892547) (lf 114361827065916) (lf 1892547) (lf 1892547)) (lf 3195139))) (node (node (node (lf 882795696314450053) (lf 3309887) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 6936768500368374268044) (lf 1080987066810892384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 116012436881464) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712141) (lf 1153019372953288752) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301854223) (lf 3342691) (lf 5301854223) (lf 5301854223)) (node (lf 134153036513444) (lf 927836091842150430) (lf 134153036513444) (lf 134153036513444)) (node (lf 696403) (lf 936826797213990924) (lf 696403) (lf 696403)) (node (lf 141303419363537) (lf 1153052359107919932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119309428072601) (lf 1008895936929988632) (lf 119309428072601) (lf 119309428072601)) (node (lf 16980123837) (lf 1008918478260535372) (lf 16980123837) (lf 16980123837)) (node (lf 1007691) (lf 855787287454646292) (lf 1007691) (lf 1007691)) (lf 2072827)) (node (node (lf 11611185285) (lf 1008906378532012067) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1071964474192019524) (lf 7852564549) (lf 7852564549)) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819194023) (lf 819749700382408728) (lf 12819194023) (lf 12819194023)) (node (lf 12249124504285601103884) (lf 720652915320127496) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091597) (lf 140751448440880) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225005487863463944) (lf 3375473) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 101717107957927) (lf 7822284265248361283614) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154915848402) (lf 1153029266142167052) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445818463007429755056) (lf 1071984268622545000) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12684845197) (lf 900827138461597726) (lf 12684845197) (lf 12684845197)) (node (lf 12953575583) (lf 7822284278442500816950) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 1062940782262845478) (lf 8389369933) (lf 8389369933)) (lf 141304224719037)) (node (node (lf 127005875298439) (lf 927847081589604387) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302198343) (lf 8265096220299510841420) (lf 5302198343) (lf 5302198343)) (node (lf 7047274567) (lf 1153018272636338212) (lf 7047274567) (lf 7047274567)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 15637880969) (lf 954873085252239432) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614661) (lf 116012436537358) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 936852087726637094) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033517067) (lf 3539279) (lf 5033517067) (lf 5033517067)) (node (lf 16174686381) (lf 7822284261949826400280) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967755) (lf 140748226887688) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648378493627318350) (lf 1153029269094957112) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 1515703) (lf 8855392005370522796062) (lf 1515703) (lf 1515703)) (node (lf 1728663) (lf 936845489046159374) (lf 1728663) (lf 1728663)) (lf 16443662549)) (node (node (lf 10805829785) (lf 113261241024547) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744817) (lf 8855392018564662329398) (lf 141300197744817) (lf 141300197744817)) (node (lf 876645) (lf 855781796473192498) (lf 876645) (lf 876645)) (lf 17249050849))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 1135019269370642508) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 950367284923760682) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 936853187506716714) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 3318163) (lf 13758472331) (lf 13758472331)) (node (lf 16443187379) (lf 8855364980474223640600) (lf 16443187379) (lf 16443187379)) (node (lf 132506252353743) (lf 1153029265873731592) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 9002893916859104002108) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 819738698689306648) (lf 13745439023113) (lf 13745439023113)) (node (lf 8254890027) (lf 954868685662224448) (lf 8254890027) (lf 8254890027)) (node (lf 15101272277) (lf 1153051256509267982) (lf 15101272277) (lf 15101272277)) (lf 7986815033)) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 7822347334334842257472) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1098981673909780540) (lf 1925283) (lf 1925283)) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 1135039058432458864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634004080183119200394) (lf 140750105501756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 7231970450385677025328) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 3309929) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 1135001674701570078) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 140748226920460) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 1071971073275052094) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972878684850667656) (lf 1134996726496591896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 1008919577772163150) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 114361960480788) (lf 1728715) (lf 1728715)) (lf 2056427)) (node (node (lf 1324114369164140578) (lf 1080963973643681827) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 112713432342661) (lf 8265069196502723313736) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 130855843659886) (lf 16443580645) (lf 16443580645)) (lf 3440913))) (node (node (node (lf 4899020805) (lf 3457353) (lf 4899020805) (lf 4899020805)) (node (lf 16040583339) (lf 927836091439497240) (lf 16040583339) (lf 16040583339)) (node (lf 112713566560397) (lf 936826796945555464) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1153055656837546032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 7527172388865490616350) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 1153051256375050252) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 140753327751276) (lf 16577896691) (lf 16577896691))) (node (node (lf 103364831690892) (lf 954870333990141982) (lf 103364831690892) (lf 103364831690892)) (node (lf 1564855) (lf 7527172402059630149686) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 855777398426681386) (lf 1843297) (lf 1843297)) (lf 1153060609606975676)) (node (node (lf 15637733541) (lf 954868685058244672) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 9298167931624653324364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 7010609514903689986084) (lf 7986798631) (lf 7986798631)) (lf 3522841))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 90117) (lf 90117)) (node (lf 15637880999) (lf 1008913531800387648) (lf 15637880999) (lf 15637880999)) (node (lf 13893165191) (lf 9298239990318203011150) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 936853187104063524) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 3342667) (lf 13490004103) (lf 13490004103)) (node (lf 16040583311) (lf 7084369463003828371480) (lf 16040583311) (lf 16040583311)) (node (lf 130305886822541) (lf 792721504474628104) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1153025970157371442) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9298059819944828796958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778311) (lf 801728704132038670) (lf 778311) (lf 778311)) (node (lf 9224480056519836713138) (lf 1153052362060709992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 9298059833138968330294) (lf 35738356260913) (lf 35738356260913)) (node (lf 193520556818520) (lf 846773497706807344) (lf 193520556818520) (lf 193520556818520)) (lf 17249034479))) (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 1044936280432230536) (lf 1135017068199903304) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119311039013061) (lf 116010289201200) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145189) (lf 1153029267886997542) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 3490133) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 7600959361861928157208) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 1153018270757289992) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974511) (lf 1153049060304551992) (lf 1974511) (lf 1974511))) (node (node (lf 84022336846697872777953286) (lf 3473789) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581241) (lf 864791195556511798) (lf 1581241) (lf 1581241)) (node (lf 1777753) (lf 1153024868229808142) (lf 1777753) (lf 1777753)) (lf 1135041812513980628)) (node (node (lf 15100813465) (lf 123156845821987) (lf 15100813465) (lf 15100813465)) (node (lf 141300197695649) (lf 7527172407557188288576) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892581) (lf 882806692772347960) (lf 1892581) (lf 1892581)) (lf 141304224686305))) (node (node (node (lf 4630814725) (lf 3326265) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 1080977173353726030) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1098994318964588586) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1062963872678117418) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734477) (lf 3490145) (lf 13758734477) (lf 13758734477)) (node (lf 16443220153) (lf 8855446045267516456984) (lf 16443220153) (lf 16443220153)) (node (lf 8855446076609906966728) (lf 140751448113160) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1657386792662138928) (lf 140751448539196) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10330573028832560988180) (lf 878307490654584856) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104750432842235930) (lf 927851485944463432) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 14564270233) (lf 104464342564884) (lf 14564270233) (lf 14564270233)) (lf 13872483031964266987576)) (node (node (lf 1315106069256880132) (lf 918834390481076278) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 46734412161093) (lf 8855392024062220468288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1062953976402378814) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 16040468651) (lf 7379409281792660979736) (lf 16040468651) (lf 16040468651)) (node (lf 59929625468997) (lf 116012436979780) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091627) (lf 1153025970023153712) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892837519) (lf 3309933) (lf 13892837519) (lf 13892837519)) (node (lf 34638307581975) (lf 7822239229252087496734) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 1153018271025725452) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 1044949475913433156) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302683) (lf 819744752982736926) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1135023665873649748) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 828752502127525924) (lf 2056347) (lf 2056347)) (lf 14020088513050675216444)) (node (node (lf 1368199) (lf 1135007169977540662) (lf 1368199) (lf 1368199)) (node (lf 117111747289221) (lf 9298113886230101524552) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 140753058922600) (lf 15906676901) (lf 15906676901)) (lf 3195157)))) (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 15637815461) (lf 1080971125838446656) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 9298240000213807661152) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 140751448342564) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490135177) (lf 3457357) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731369614) (lf 7822239225953552613400) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1062962225558880396) (lf 855771899257929736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 7010609525898806263864) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074117) (lf 3408249) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 8855355976573503766558) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 114359947870222) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389566565)) (node (node (lf 88521357582479) (lf 105564659515427) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806208975238779568176) (lf 8855355989767643299894) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345375905) (lf 1044931881311469616) (lf 141302345375905) (lf 141302345375905)) (lf 16846282943))) (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 954875282128011340) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 950352990869733412) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 1153018273038991402) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 9298059816646293913624) (lf 7717969971) (lf 7717969971)) (node (lf 1071971074416623758) (lf 1153022668803866632) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943823) (lf 1153052358839484472) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282175639) (lf 100066497421366) (lf 12282175639) (lf 12282175639)) (node (lf 4228358187) (lf 954863188104085558) (lf 4228358187) (lf 4228358187)) (node (lf 5973385241) (lf 1044949472289554446) (lf 5973385241) (lf 5973385241)) (lf 974903)) (node (node (lf 303139) (lf 131952938975267) (lf 303139) (lf 303139)) (node (lf 9445602264933595545760) (lf 8855337980866691924032) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876131) (lf 140749837697080) (lf 1876131) (lf 1876131)) (lf 1157563658807279808))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1008922877850550356) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214667) (lf 1071953475720077360) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 1153052357899960362) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723147) (lf 3195235) (lf 5301723147) (lf 5301723147)) (node (lf 1098981675520901284) (lf 864785697058848798) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1080987069898670280) (lf 1153051256106614792) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107217) (lf 8781713131959281877052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349911) (lf 927831143637172248) (lf 101715631349911) (lf 101715631349911)) (node (lf 173731159212093) (lf 1135017068803883080) (lf 173731159212093) (lf 173731159212093)) (node (lf 761883) (lf 114361020842004) (lf 761883) (lf 761883)) (lf 1024123)) (node (node (lf 15369347237) (lf 927848737836482614) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 9298239982621621616704) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 114362363936836) (lf 7047258149) (lf 7047258149)) (lf 3391755))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 12819243151) (lf 8264852997332330070040) (lf 12819243151) (lf 12819243151)) (node (lf 12249052438445024641036) (lf 17181573215) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307900154029) (lf 1062963873080770608) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288457225) (lf 3244399) (lf 3288457225) (lf 3288457225)) (node (lf 93696104703966975552176150) (lf 7379562407478526738462) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 936853185493450764) (lf 134704738771141) (lf 134704738771141)) (node (lf 8892402629997261095088) (lf 1153051260133146692) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579275) (lf 864777994370547742) (lf 10671579275) (lf 10671579275)) (node (lf 12953575607) (lf 7379562420672666271798) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 792724804620124198) (lf 8389402717) (lf 8389402717)) (lf 139105067245805)) (node (node (lf 12282290311) (lf 918839882200645667) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 8265069198701746569292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 140753864228980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326229)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 1135014321366990912) (lf 12416589961) (lf 12416589961)) (node (lf 12101532526851584983048) (lf 950352989259120652) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584161895) (lf 1153018272770555942) (lf 7584161895) (lf 7584161895))) (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 167133284139057) (lf 7379562404179991855128) (lf 167133284139057) (lf 167133284139057)) (node (lf 12322848423038629232654) (lf 1062937482117349384) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13503521126143666995278) (lf 8707718987882426777656) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1243039678052057092) (lf 3506553) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362543129) (lf 8855364983772758523934) (lf 4362543129) (lf 4362543129)) (node (lf 1777815) (lf 140748226936846) (lf 1777815) (lf 1777815)) (lf 13724936101522781798484)) (node (node (lf 855771900802187406) (lf 109962706092099) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1441187618913452080) (lf 8855364996966898057270) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 140752589553824) (lf 140749300826160) (lf 140752589553824) (lf 140752589553824)) (lf 140753999085758))) (node (node (node (lf 1409359877) (lf 3227955) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 1080976071694614604) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 950360687853895722) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 8707691958588081111082) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489029) (lf 3440987) (lf 5167489029) (lf 5167489029)) (node (lf 1089971177395601554) (lf 8855355973274968883224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595533) (lf 936853185225015304) (lf 132505178595533) (lf 132505178595533)) (node (lf 1958095) (lf 1153025970828460092) (lf 1958095) (lf 1958095))) (node (node (lf 12282224791) (lf 94568939978776) (lf 12282224791) (lf 12282224791)) (node (lf 4094058523) (lf 900825490133680192) (lf 4094058523) (lf 4094058523)) (node (lf 729161) (lf 140751448162318) (lf 729161) (lf 729161)) (lf 2023607)) (node (node (lf 1351843) (lf 138550008840227) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 8265060184905422045248) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1044938478381236284) (lf 1892515) (lf 1892515)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1080987068958376032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 116012436914236) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 936849889374437424) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789794827) (lf 3178857) (lf 43432789794827) (lf 43432789794827)) (node (lf 134153036562596) (lf 954857689606422558) (lf 134153036562596) (lf 134153036562596)) (node (lf 942163) (lf 1152999579327774732) (lf 942163) (lf 942163)) (node (lf 141303419363505) (lf 1153055657642852412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828750302635278472) (lf 1008913529116033048) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559213) (lf 1080976072298594380) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 882808885621522452) (lf 614427) (lf 614427)) (lf 16980599027)) (node (node (lf 15369347237) (lf 1008906383028650038) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 140750643003460) (lf 7852564517) (lf 7852564517)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 11476983951) (lf 864785696656195608) (lf 11476983951) (lf 11476983951)) (node (lf 114912724082885) (lf 936825697433911304) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 1153049059767681072) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 149536802717708) (lf 3408241) (lf 149536802717708) (lf 149536802717708)) (node (lf 101717107957911) (lf 8265006123018195828766) (lf 101717107957911) (lf 101717107957911)) (node (lf 134154714497220) (lf 140751448145932) (lf 134154714497220) (lf 134154714497220)) (node (lf 1990771) (lf 140753059315816) (lf 1990771) (lf 1990771))) (node (node (lf 12684894349) (lf 918823944785068062) (lf 12684894349) (lf 12684894349)) (node (lf 1581247) (lf 8265006136212335362102) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 801734202898137130) (lf 794719) (lf 794719)) (lf 141304224653501)) (node (node (lf 11879637157) (lf 927847087293972544) (lf 11879637157) (lf 11879637157)) (node (lf 6912811079) (lf 8855392030659290234956) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 6936804524210208047140) (lf 7047274535) (lf 7047274535)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 1008916278633300040) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595147973) (lf 140751649488910) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8707709970787567370278) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 80396297311661228071944203) (lf 3375445) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1581233) (lf 8265006119719660945432) (lf 1581233) (lf 1581233)) (node (lf 114912858300559) (lf 936838891573641224) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 1062963873617641528) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691192343) (lf 3375485) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 9298113863140357341214) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 1153018271159943182) (lf 2023623) (lf 2023623)) (lf 139104664461525)) (node (node (lf 12953329823) (lf 113261241720910) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744801) (lf 9298113876334496874550) (lf 141300197744801) (lf 141300197744801)) (node (lf 876647) (lf 114361155977266) (lf 876647) (lf 876647)) (lf 17249050817))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 954876381639639118) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262138234951729288) (lf 116012436766762) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 8707718980185845383210) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835723) (lf 3375457) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685041829) (lf 9298086838244058185752) (lf 12685041829) (lf 12685041829)) (node (lf 123709085556937) (lf 1044949471886901256) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 1153029269363392572) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301653) (lf 819744752580083736) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228276267) (lf 1008911881190768704) (lf 4228276267) (lf 4228276267)) (node (lf 14564368585) (lf 1153055654555844622) (lf 14564368585) (lf 14564368585)) (lf 7852597305)) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 8265069192104676802624) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 140750106132540) (lf 1990851) (lf 1990851)) (lf 3293443))) (node (node (node (lf 2617368583) (lf 3473729) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 1135039060579942512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 140751649865788) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408036) (lf 936852088397725744) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706443) (lf 3342697) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930791) (lf 7084369466302363254814) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 8560036924712169029644) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 140751448555582) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972878685320454280) (lf 1135014318682636312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2072765) (lf 1080977171810222158) (lf 2072765) (lf 2072765)) (node (lf 2056403) (lf 114362363183124) (lf 2056403) (lf 2056403)) (lf 2072701)) (node (node (lf 1324114368157466630) (lf 1080963977066709046) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125908377215173) (lf 8855365006862502707272) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 134154378543220) (lf 15638241477) (lf 15638241477)) (lf 3457297))) (node (node (node (lf 4899151881) (lf 3490121) (lf 4899151881) (lf 4899151881)) (node (lf 16040419471) (lf 954857689203769368) (lf 16040419471) (lf 16040419471)) (node (lf 130305886871693) (lf 9002650693891923230728) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 8707691962986127622194) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 3506545) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 7600959365160463040542) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 1153055654421626892) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 140753461969006) (lf 16846332147) (lf 16846332147))) (node (node (lf 12617728140) (lf 1008895937332641822) (lf 12617728140) (lf 12617728140)) (node (lf 12819292319) (lf 7600959378354602573878) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 114360619106346) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1153060609606910140)) (node (node (lf 12416589991) (lf 954870336271843392) (lf 12416589991) (lf 12416589991)) (node (lf 13893181639) (lf 9298239989218691383372) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 7231970443788607258660) (lf 6912794663) (lf 6912794663)) (lf 3359007))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 155653) (lf 155653)) (node (lf 15637733513) (lf 1080969471201902627) (lf 15637733513) (lf 15637733513)) (node (lf 8486430125394151096454) (lf 8855446078252865290324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 1153025969217847332) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268778629) (lf 3375437) (lf 10268778629) (lf 10268778629)) (node (lf 855780697633505422) (lf 7379517368183718068248) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1062963875027697860) (lf 801728703729385480) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298240007368015970476) (lf 140751448457266) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013756563) (lf 3309941) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 7600977379558972555294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 828750301896310798) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 1153055660595642472) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 1135014319085289502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356228145) (lf 7600977392753112088630) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345441489) (lf 855780696961564720) (lf 141302345441489) (lf 141302345441489)) (lf 17249034431))) (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (node (lf 1044936280432214152) (lf 1135017070347386952) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035269) (lf 17181179987) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 140751448358950) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 3359063) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607917) (lf 7822320290746845429784) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071971074416656582) (lf 936846588155150344) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 8781713129760258621496) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893331) (lf 3506557) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 900819992575541302) (lf 12953526425) (lf 12953526425)) (node (lf 6510288981) (lf 936853185627668494) (lf 6510288981) (lf 6510288981)) (lf 2023543)) (node (node (lf 15101075617) (lf 123156846370912) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 7600959383852160712768) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925349) (lf 114361558630456) (lf 1925349) (lf 1925349)) (lf 141304224686273))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 1135020366734786638) (lf 103915728511117) (lf 103915728511117)) (node (lf 7181279307) (lf 140751649718314) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1071971071932874794) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443187365) (lf 9298167903037351002136) (lf 16443187365) (lf 16443187365)) (node (lf 1008921229322191048) (lf 9003056017858387312648) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657386792527921200) (lf 8707908141265799938108) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10330573028832560988168) (lf 900809545872900120) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104751532353863706) (lf 954873083708735560) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1008925627771322520) (lf 129753110380564) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1693418338057388088)) (node (node (lf 1315106069256880132) (lf 918834384642531382) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336097181701) (lf 9298113881832055013440) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 1071961175657136190) (lf 7315726437) (lf 7315726437)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 12819243175) (lf 7526983234382605828120) (lf 12819243175) (lf 12819243175)) (node (lf 51132458639373) (lf 129756533751916) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873069) (lf 936856486444302384) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394254614662) (lf 3342701) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93694038668630720082395158) (lf 8264961087021922041886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 936852085981806604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 1062963874422947908) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269907) (lf 878301993499017246) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 1080987067414872160) (lf 35738356211743) (lf 35738356211743)) (node (lf 137453047988378) (lf 846766900637040676) (lf 137453047988378) (lf 137453047988378)) (lf 14020088513050138345532)) (node (node (lf 1892519) (lf 1135014320695902262) (lf 1892519) (lf 1892519)) (node (lf 8412670172896167502018) (lf 8855446071655795523656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1071986464424575084) (lf 16443547845) (lf 16443547845)) (lf 3227925)))) (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 12416491657) (lf 1135012667535654947) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 116009886015530) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1153049058962374692) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803497552822404) (lf 3490125) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731336846) (lf 8264961083723387158552) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1062963875027648652) (lf 882793497022201864) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856929871) (lf 936852088934596664) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243006692703223812) (lf 3424633) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953558553) (lf 9298077834343338311710) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 1062937482520002574) (lf 1777875) (lf 1777875)) (lf 8389566549)) (node (node (lf 105014166282383) (lf 105564660326464) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702584) (lf 9298077847537477845046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589619408) (lf 1062946279820984368) (lf 140752589619408) (lf 140752589619408)) (lf 140754267586798))) (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 954875284275494988) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 950352991003951142) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8707664936990316838954) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158002606098) (lf 7600977376260437671960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1071970524325265550) (lf 936852085713371144) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 1153055657374416952) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 138551552344099) (lf 10671546515) (lf 10671546515)) (node (lf 4228358171) (lf 1008906383632629814) (lf 4228358171) (lf 4228358171)) (node (lf 6510288969) (lf 1062963870799069198) (lf 6510288969) (lf 6510288969)) (lf 2023667)) (node (node (lf 319523) (lf 131952939393136) (lf 319523) (lf 319523)) (node (lf 9445602264933595480224) (lf 9298059838636526469184) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925351) (lf 855787294031331388) (lf 1925351) (lf 1925351)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3244349) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1080980471888609364) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 140751649767472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1153055656434892842) (lf 1941613) (lf 1941613))) (node (node (lf 2080497671) (lf 3228003) (lf 2080497671) (lf 2080497671)) (node (lf 134153036562610) (lf 900814494077878302) (lf 134153036562610) (lf 134153036562610)) (node (lf 1080987069898653896) (lf 1153055654153191432) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107185) (lf 9003074060844199149628) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715631349897) (lf 927848735823216664) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559213) (lf 927853684967718988) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 140749299908628) (lf 680011) (lf 680011)) (lf 1007731)) (node (node (lf 1351813) (lf 954863187500105782) (lf 1351813) (lf 1351813)) (node (lf 46734412128261) (lf 7600977402648716738632) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1044942876427747396) (lf 7315693637) (lf 7315693637)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 16040583345) (lf 8855148807692109463576) (lf 16040583345) (lf 16040583345)) (node (lf 12249124496039062568972) (lf 140753326932051) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091621) (lf 1071971072335527984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288440841) (lf 3285391) (lf 3288440841) (lf 3288440841)) (node (lf 93696104730989123407757334) (lf 7527136360068471586846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 1153025967607234572) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107209818288) (lf 1153055658179723332) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797005) (lf 878307491057238046) (lf 10805797005) (lf 10805797005)) (node (lf 106115691372703) (lf 7527136373262611120182) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 846768000148668454) (lf 6241820749) (lf 6241820749)) (lf 139105067245757)) (node (node (lf 15503646887) (lf 918839888039215168) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 8855365009061525962828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1153014974101405732) (lf 7449944167) (lf 7449944167)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 15637881009) (lf 918844288233209928) (lf 15637881009) (lf 15637881009)) (node (lf 12101532535098123534344) (lf 140751649472524) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7584161893) (lf 6936804525309719674918) (lf 7584161893) (lf 7584161893))) (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 1450157) (lf 7527136356769936703512) (lf 1450157) (lf 1450157)) (node (lf 12322920488879339945998) (lf 1071944681372106760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1648379043718709326) (lf 1153025970560024632) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 1243039678253408260) (lf 3539321) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1405158271937331224) (lf 9298086841542593069086) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728711) (lf 6936714440123032567822) (lf 1728711) (lf 1728711)) (lf 139104664576213)) (node (node (lf 855771900802154638) (lf 109964250415176) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115691389089) (lf 9298086854736732602422) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214162190496) (lf 828760198708920370) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 137455464202430))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 1080976073842098252) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 950362886877184042) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 8707709972986590625834) (lf 7449960491) (lf 7449960491))) (node (node (lf 1207006482449645572) (lf 3490139) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12685090995) (lf 9298077831044803428376) (lf 12685090995) (lf 12685090995)) (node (lf 123709085573321) (lf 936856483759947784) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 936856487249608764) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 94568201084952) (lf 12282159239) (lf 12282159239)) (node (lf 8254890035) (lf 918839888643194944) (lf 8254890035) (lf 8254890035)) (node (lf 5973286937) (lf 9003056021156922195982) (lf 5973286937) (lf 5973286937)) (lf 16577781943)) (node (node (lf 1368227) (lf 138550008840259) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8855355995265201438784) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1062952876890751036) (lf 1990891) (lf 1990891)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 1135030262339436640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772278987) (lf 1044951124644003900) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 9002839867066505691184) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 43432789794823) (lf 3211625) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 1008900885134966814) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 792721504743063564) (lf 679955) (lf 679955)) (node (lf 132507191877809) (lf 1044949475510779966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972865490711134344) (lf 1080953530968047640) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980123837) (lf 1135019267827138636) (lf 16980123837) (lf 16980123837)) (node (lf 1007643) (lf 1062952873400696852) (lf 1007643) (lf 1007643)) (lf 16980599019)) (node (node (lf 1368103) (lf 1008906378532118582) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 9298077857433082495048) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 127557308776552) (lf 6778560549) (lf 6778560549)) (lf 3375377))) (node (node (node (lf 1677795335) (lf 3408201) (lf 1677795335) (lf 1677795335)) (node (lf 16040419495) (lf 900814493675225112) (lf 16040419495) (lf 16040419495)) (node (lf 114912724082829) (lf 1152998479547695112) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 1153051258790969392) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 149536802717704) (lf 3441009) (lf 149536802717704) (lf 149536802717704)) (node (lf 135802102669491) (lf 8855301933377975222302) (lf 135802102669491) (lf 135802102669491)) (node (lf 729171) (lf 1153049057351761932) (lf 729171) (lf 729171)) (node (lf 7852679219) (lf 1071986467645800556) (lf 7852679219) (lf 7852679219))) (node (node (lf 10738679948) (lf 918841536971112478) (lf 10738679948) (lf 10738679948)) (node (lf 12953575583) (lf 8855301946572114755638) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 828755800662409258) (lf 778319) (lf 778319)) (lf 139104664527037)) (node (node (lf 12416508069) (lf 927847081589628992) (lf 12416508069) (lf 12416508069)) (node (lf 6912860231) (lf 9298113888429124780108) (lf 6912860231) (lf 6912860231)) (node (lf 7449927751) (lf 936849888569131044) (lf 7449927751) (lf 7449927751)) (lf 3473689)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230564) (lf 1008916280780783688) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 110514274869385) (lf 116009885581332) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 1153024869840420902) (lf 16175145191) (lf 16175145191))) (node (node (lf 9597722763) (lf 3391829) (lf 9597722763) (lf 9597722763)) (node (lf 1974449) (lf 8855301930079440338968) (lf 1974449) (lf 1974449)) (node (lf 114912858267791) (lf 936839991085285384) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 140751448506424) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080563219) (lf 3391869) (lf 2080563219) (lf 2080563219)) (node (lf 12953526455) (lf 8855446048566051340318) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 936849887092736014) (lf 1630359) (lf 1630359)) (lf 16980549861)) (node (node (lf 15100813471) (lf 113262785298510) (lf 15100813471) (lf 15100813471)) (node (lf 141300197728417) (lf 8855446061760190873654) (lf 141300197728417) (lf 141300197728417)) (node (lf 942183) (lf 140749435043890) (lf 942183) (lf 942183)) (lf 17248952545))) (node (node (node (lf 4630618117) (lf 3178809) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884139) (lf 954876383787122766) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769480) (lf 1044951123436044330) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1153025969620500522) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 3408225) (lf 11610988677) (lf 11610988677)) (node (lf 16443220147) (lf 8265096191712208519192) (lf 16443220147) (lf 16443220147)) (node (lf 132505178579145) (lf 1062963870396416008) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 1044949475376562236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759285257) (lf 819738699561877528) (lf 31337759285257) (lf 31337759285257)) (node (lf 8254808107) (lf 1080969475228827712) (lf 8254808107) (lf 8254808107)) (node (lf 14564368537) (lf 96767761055764) (lf 14564368537) (lf 14564368537)) (lf 1693418338862825560)) (node (node (lf 160531180961796) (lf 900819991971561526) (lf 160531180961796) (lf 160531180961796)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 882809991307231294) (lf 1990819) (lf 1990819)) (lf 3318163))) (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (node (lf 11879669927) (lf 774706007527112728) (lf 11879669927) (lf 11879669927)) (node (lf 59928551710789) (lf 140750105600060) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 8707709976285125509168) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671480967) (lf 3178861) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 7379517371482252951582) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 1153012773467504652) (lf 1728659) (lf 1728659)) (node (lf 141303419347153) (lf 1153049060707205182) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 94568603475998) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1135020367338766414) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 129756331606036) (lf 1728667) (lf 1728667)) (lf 68727329366077)) (node (node (lf 10847144912192639614982) (lf 1080971125167358006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 9298086864632337252424) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 17181573280) (lf 15638241445) (lf 15638241445)) (lf 3490065))) (node (node (node (lf 9740205143286557491204) (lf 3539273) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819161231) (lf 1008900884732313624) (lf 12819161231) (lf 12819161231)) (node (lf 130306155323589) (lf 1152999579059339272) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 8707709977384637136946) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1812111379) (lf 3539313) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322675) (lf 7822320294045380313118) (lf 135802505322675) (lf 135802505322675)) (node (lf 680007) (lf 114358738911246) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 140753864622196) (lf 16443662515) (lf 16443662515))) (node (node (lf 12617777292) (lf 1008913529518686238) (lf 12617777292) (lf 12617777292)) (node (lf 1564831) (lf 7822320307239519846454) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348696) (lf 140748898172970) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703804)) (node (node (lf 11879637129) (lf 1008911876090232867) (lf 11879637129) (lf 11879637129)) (node (lf 15503794375) (lf 8855392031758801862734) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 936852087592419364) (lf 16040927463) (lf 16040927463)) (lf 3408159))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (node (lf 12416589989) (lf 1080969474624847936) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 9298167936022699835476) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 936856485638996004) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 3391821) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731369638) (lf 7527091320773662916632) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 936861435992506508) (lf 828750301493657608) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9298226494919463764140) (lf 1153049059901898802) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 945853788618670227) (lf 3252619) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651826838) (lf 7822338308443889827870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 846764700405825550) (lf 581655) (lf 581655)) (node (lf 8389566579) (lf 1153052362329145452) (lf 8389566579) (lf 8389566579))) (node (node (lf 10551960982613777367054) (lf 100067102187574) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222010417) (lf 7822338321638029361206) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709622460577) (lf 882802294725836848) (lf 123709622460577) (lf 123709622460577)) (lf 17249001711))) (node (node (node (lf 1335435) (lf 3178801) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 927853684363739212) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 17181597856) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 7231916403891613597738) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476787339) (lf 3408215) (lf 11476787339) (lf 11476787339)) (node (lf 16174817457) (lf 8265042148516679974936) (lf 16174817457) (lf 16174817457)) (node (lf 936862535504150670) (lf 6936804508817045258248) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040943823) (lf 9003074058645175894072) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 1515673) (lf 918834391085056054) (lf 1515673) (lf 1515673)) (node (lf 5973385289) (lf 1153025967741452302) (lf 5973385289) (lf 5973385289)) (lf 974963)) (node (node (lf 1008911880453079192) (lf 123156845822019) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 7822320312737077985344) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990885) (lf 1062950677867495480) (lf 1990885) (lf 1990885)) (lf 141304224555201))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 1135020368882270286) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996939) (lf 114361021128752) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 140751448391722) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 16443220133) (lf 9298239960631389061144) (lf 16443220133) (lf 16443220133)) (node (lf 1080978823360118984) (lf 1153049057083326472) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107241) (lf 9003056046445689634876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560971784) (lf 900827138058944536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 1008916279237279816) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 846766893925957652) (lf 761931) (lf 761931)) (lf 1693417238545760312)) (node (node (lf 1417381) (lf 918841538581725238) (lf 1417381) (lf 1417381)) (node (lf 55531042054213) (lf 8855446067257749012544) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 1098982773421408318) (lf 7852597349) (lf 7852597349)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 11879637135) (lf 7600770210677578252312) (lf 11879637135) (lf 11879637135)) (node (lf 59928551661581) (lf 17181573203) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1153029268558086192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739465) (lf 3162479) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855654) (lf 8855256897381701435422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 8707709956493916209164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419117745) (lf 140751448604740) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269899) (lf 864777994168983582) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1135030262943416416) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 114360216453156) (lf 6510321749) (lf 6510321749)) (lf 14020088509751603462204)) (node (node (lf 12282290311) (lf 900825489529700416) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 9298167929425630068808) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1099008062188847212) (lf 16443547813) (lf 16443547813)) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 15637880997) (lf 1135012670153392192) (lf 15637880997) (lf 15637880997)) (node (lf 12101532535098123534404) (lf 950352988990685192) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076870068535266164902) (lf 1153055656032239652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 8855256894083166552088) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 114359947821064) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 8707709980683172020280) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362543159) (lf 7822347315643144585246) (lf 4362543159) (lf 4362543159)) (node (lf 1777863) (lf 1071944681774759950) (lf 1777863) (lf 1777863)) (lf 7852564565)) (node (node (lf 720663361889681550) (lf 105564659540032) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1441187619047702576) (lf 7822347328837284118582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709555343520) (lf 1071953479075741744) (lf 123709555343520) (lf 123709555343520)) (lf 140754267586750))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 1008918477656555596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 950356289807319082) (lf 128107668971721) (lf 128107668971721)) (node (lf 8255283307) (lf 1153019372550635562) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 7822338305145354944536) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 8707709954294892953608) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958119) (lf 936853188714676284) (lf 1958119) (lf 1958119))) (node (node (lf 12282159251) (lf 734173610880778264) (lf 12282159251) (lf 12282159251)) (node (lf 8254906429) (lf 1080963977670688822) (lf 8254906429) (lf 8254906429)) (node (lf 794713) (lf 1071971070053826574) (lf 794713) (lf 794713)) (lf 16577880247)) (node (node (lf 352291) (lf 131952938975299) (lf 352291) (lf 352291)) (node (lf 9445602264933327044768) (lf 7600977398250670227520) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1990887) (lf 882808891795603516) (lf 1990887) (lf 1990887)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3326269) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884109) (lf 1135023667417153620) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 1044951123972915250) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930667) (lf 936846590839504944) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301723143) (lf 3309923) (lf 5301723143) (lf 5301723143)) (node (lf 134152768077988) (lf 918828892587393054) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728595) (lf 720654015100207116) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1153051259596275772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307817394313) (lf 954870333587488792) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581245) (lf 954875282731991116) (lf 1581245) (lf 1581245)) (node (lf 679963) (lf 1062950674377408532) (lf 679963) (lf 679963)) (lf 1007723)) (node (node (lf 1876133) (lf 954870335600754742) (lf 1876133) (lf 1876133)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1062957274937262148) (lf 7315693605) (lf 7315693605)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 16040468623) (lf 9297870665461944008728) (lf 16040468623) (lf 16040468623)) (node (lf 12249124504285601153036) (lf 140753327775852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823917) (lf 1098992670099800112) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 149534520999944) (lf 3342703) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015777091763) (lf 7600923336363444011038) (lf 105015777091763) (lf 105015777091763)) (node (lf 118761551708356) (lf 936856484028383244) (lf 118761551708356) (lf 118761551708356)) (node (lf 9445818464106941382832) (lf 1062977069367787624) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684894363) (lf 900809546275553310) (lf 12684894363) (lf 12684894363)) (node (lf 12953575607) (lf 7600923349557583544374) (lf 12953575607) (lf 12953575607)) (node (lf 8389369941) (lf 114360350670886) (lf 8389369941) (lf 8389369941)) (lf 141304224719085)) (node (node (lf 15503515783) (lf 918841539252813888) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 9298086866831360507980) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 936845490522554404) (lf 7986815079) (lf 7986815079)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 927851485340483656) (lf 15637815433) (lf 15637815433)) (node (lf 12101532535098123517960) (lf 950352989393338382) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584161865) (lf 8707691956389057855526) (lf 7584161865) (lf 7584161865))) (node (node (lf 2885902347) (lf 3490127) (lf 2885902347) (lf 2885902347)) (node (lf 12953460909) (lf 7600923333064909127704) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879339913230) (lf 1098966279136378888) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1648379043718676558) (lf 936856486981173304) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 8265096195010743402526) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 6936723447322287325198) (lf 2023635) (lf 2023635)) (lf 16980549875)) (node (node (lf 855771350710796430) (lf 112163273670732) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744825) (lf 8265096208204882935862) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 846774597218435122) (lf 843877) (lf 843877)) (lf 17249050865))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1135019267223158860) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 950363986388828202) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7181262891) (lf 1153024870108856362) (lf 7181262891) (lf 7181262891))) (node (node (lf 11610988683) (lf 3539291) (lf 11610988683) (lf 11610988683)) (node (lf 12416606373) (lf 7822347312344609701912) (lf 12416606373) (lf 12416606373)) (node (lf 132505178595529) (lf 9002893888271801679880) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 8707746011679214305340) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 107213927677976) (lf 1253401) (lf 1253401)) (node (lf 4093992987) (lf 927847087897952320) (lf 4093992987) (lf 4093992987)) (node (lf 729113) (lf 1153049057485979662) (lf 729113) (lf 729113)) (lf 7986913385)) (node (node (lf 1400995) (lf 138551552737404) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1071960076145508412) (lf 1925315) (lf 1925315)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 1135030264486920288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893197963) (lf 1062965523153518652) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662989) (lf 1153022671488221232) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10671480971) (lf 3228009) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930803) (lf 1080958479173025822) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 114359947853836) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 1062963874020294718) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972878685320454294) (lf 1080971123154092056) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548461) (lf 954876382243618894) (lf 1548461) (lf 1548461)) (node (lf 104576584825608356753915930) (lf 140750105313300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056435)) (node (node (lf 1324087979878400006) (lf 1008913531129298998) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 125907840344261) (lf 7822347338732888768584) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 129756332032108) (lf 15906709733) (lf 15906709733)) (lf 3408145))) (node (node (node (lf 1677795333) (lf 3424585) (lf 1677795333) (lf 1677795333)) (node (lf 12819193999) (lf 918828892184739864) (lf 12819193999) (lf 12819193999)) (node (lf 130305886871749) (lf 720654014831771656) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1153052358302613552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 149536802701320) (lf 3457393) (lf 149536802701320) (lf 149536802701320)) (node (lf 105015777091735) (lf 9298023791147809767454) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 9003074034455920082956) (lf 729159) (lf 729159)) (node (lf 111830139851395719213236274) (lf 1099008065410072684) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12617777306) (lf 927848736225869854) (lf 12617777306) (lf 12617777306)) (node (lf 12819292319) (lf 9298023804341949300790) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 846770199171924010) (lf 778271) (lf 778271)) (lf 1153060609606975724)) (node (node (lf 11208532105) (lf 927848738507571264) (lf 11208532105) (lf 11208532105)) (node (lf 5302181895) (lf 8855446073854818779212) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 8707691955289546227748) (lf 7449927719) (lf 7449927719)) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 1080973872671359048) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035271) (lf 127557509644308) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 936853187238281254) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403029131) (lf 3424597) (lf 10403029131) (lf 10403029131)) (node (lf 16174817457) (lf 9298023787849274884120) (lf 16174817457) (lf 16174817457)) (node (lf 131405666967695) (lf 936842190108573704) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 8707908139066776682552) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080563207) (lf 3416479) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719513) (lf 9298167906335885885470) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 8707691943194918322190) (lf 2023575) (lf 2023575)) (lf 16980549845)) (node (node (lf 123708011454623) (lf 116559776604244) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 9298167919530025418806) (lf 106115288670369) (lf 106115288670369)) (node (lf 942187) (lf 846777895753318456) (lf 942187) (lf 942187)) (lf 17248952513))) (node (node (node (lf 2483200005) (lf 3211577) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 1008919579315667022) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 1062965521945559082) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 936856486041649194) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472325) (lf 3440993) (lf 13758472325) (lf 13758472325)) (node (lf 16443138213) (lf 8855392002071987912728) (lf 16443138213) (lf 16443138213)) (node (lf 132506252353741) (lf 1071971069651173384) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171752) (lf 1062963873886076988) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10330428896601853558792) (lf 878301993096364056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751533025017882) (lf 1135012670757371968) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 15101272265) (lf 101165807632404) (lf 15101272265) (lf 15101272265)) (lf 1693418338862825528)) (node (node (lf 160535408844834) (lf 900827140072210486) (lf 160535408844834) (lf 160535408844834)) (node (lf 1663171) (lf 9298086860234290741312) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 114361961283646) (lf 1597603) (lf 1597603)) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 12819243179) (lf 6715326495137909162008) (lf 12819243179) (lf 12819243179)) (node (lf 42336231399437) (lf 116012436930622) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 1153024870511509552) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113810124955783) (lf 3195245) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424767508519) (lf 7527091324072197799966) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1153014972490792972) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 1153051259730493502) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 253979) (lf 94568940027934) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1008922876307046484) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 140753058463764) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 10847144912192639614982) (lf 1135007169977434147) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 1062977066146562152) (lf 16443613413) (lf 16443613413)) (lf 3522833))) (node (node (node (lf 10268778631) (lf 3244363) (lf 10268778631) (lf 10268778631)) (node (lf 16040583335) (lf 1080958478770372632) (lf 16040583335) (lf 16040583335)) (node (lf 114912724033677) (lf 114358336258056) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167116) (lf 1153024870645727282) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422724115) (lf 3359091) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8265042151815214858270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974931) (lf 738678309348737038) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 9003074085033454960744) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 1080953531370700830) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 801737501433020464) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1153060609204256956)) (node (node (lf 15637815463) (lf 1008911880586788928) (lf 15637815463) (lf 15637815463)) (node (lf 13490512007) (lf 9298113889528636407886) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 8707709969688055742500) (lf 16577798375) (lf 16577798375)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p44319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32742fb8cbf05ae327c7d18cc30f1232ca3dbc7af10960d2a2cfc59f0f6e3f0a2cfc59f0f6e32940e3802505ae3e2464e8c9f035e32a411185dd05760afc6568cc1106620743d7884b11ca17dc65f8f9518f2016c0eb82d51f1232841c381b306961d741598cbd0b6a3f4a7cac2d7193e0a0c480c32b196523967c48ca119521edc652801504460aec656838705ae20cc40e87af104e0a4c42587e10f9a31fc15f859f193a327c0d781d91ef20b6c63c8cb3013a0a0c01c8f129067167c04782d7193a327c0d782291f46166c31a8cb31ef223922cfc7b7194a071c047801505ae3e2464f81af1942204c40a87af0f661f343f0884b1202207c11485990b3e18ac3198cbd0bc60adc15d82bf1952088c63f8cad19820e1c7e980391f9a1c4a3dbc08f05ae327464f81af0f6e20543d9881f106208a4198859f195a0b0463f8ca901fe0b6415647b7811e1edc16b8f89193a327c0d78ca103b23de416c82e118f232a4659820f050632ec65f86bb0c6a08a440f87b311d21a423dbc2d7193a327c0d7859b0b3a17cc1148cbb103e208410787b30f6e32a440a883305b23e540eb4fd79042205c7bc4fd18eba32f2482cfe3191d1eb63d6801085af3e246508fdf19520b5c1c38385195a32cc16382bb18fe330465280ff0dea06c47e88c9d05b20ab441887b3102a24140ec4fd19fbe32a47c48ca105ae0e141388cb285af0b5c6598fd11f1232847f381ad05ae32cc7ef8ca91f12328413c827718f23f8440987af104e0a4c7ec8f1285af3f7c6548fe50f5e204c16b8fd519390b5e7eb82d7038e3fb40fc8cbb1f123fa46504fed83c22cba16bc1f919763f7c65482d7194a3fae15f873b19813fa613a86bb197d3f5e7c48ca11fce3f943d788131fae3f7c6548f890c7e191465f86eb03f232740d682db0bee07627f2cfe51f1232847f3c0a1014e3df27f2c8271f1232847ec8fd70c8a3c4c1494fd7838e3f5a7ecc1c71fb13f8e1cd8cc29fc33f5402d8cb3120a076a7efcfe10c8a3f7a7f0c1f5193a06b41078cbb1f12328465f86bb038e0b0416282b7195a330465285c70dea3f7c31f8cbd0dd61d744d78fbe9fbf0b0465682b7194a0ca465981c71f1232840d9822f04ee02847be47b18f6200427eec90710993f6e0d681d903b60b8402d8cb304ee31e2482c5f712093f6631f8fd7836608ba7eac1ad05b607640eb85f700b632fc13d8c789fa71d6c3408cc30dae3e5a7e8c27119393f3e05081711efe08bc323c6470ac93f3626f84e3196a3f2e1dd848307d93f261da85d109c60f4a7e3c2c719813f1623b8564905f245c41747f9828a1f163e287f89f870adc652490584f232fa3dec71302261ef44824f8f9f1e327a7e0c833120e20827dfc62d0bda196c2d088dd122e23227dec329196500e663980930bc632b46608f89194200e4166834b016a0cac3ad80e908b632cc6618c8f18f23ef436b867e9f7b31cc63f8039036630442db8fbd09be138c1f68cb49f7b16dc2da818d0736044c08a80f9026e0acc0d382fb05fa16247c98fbb80da14827dcc3bb07d901be03785209f6f23b44814fb584fe32ca7bdc2771ef53ece48c88289f630cc46564faf8f5e207411448e5997e0a0c63c47c18f8223927d6c9171025234622d80b4902f1edc40b46078b421f0446844a3877a01b4251860708093eae33f8fa98c7618f42b241f18b8200bc0f885c1005e1cd47d3c135060d3e9640a8919103d3e8e195833b194a3e8615d8cac9f133e246608fa31f4a32cc7c48cc106523e827d2cf8919820b1c656825f193e0afc7c74fa3858e32b27d0c2bf19493e7e7cc87cc9f3b0eec02785e907d13e6e1dd804f0bd20faa3f4c1ad03b11ef63de87e89f33245c40e4f899f1232a41058f978e7632ea7cac00905593e4e7a5817a8fa322e43e84f918a7613c27c7c33119493e363e78865920e21927c5c09301693e2615b82c1194a32b41988329193e097c6594f8791c23e16483880a9f07173c7c0c03f03893dfe32480ab045d23363db88cd0b413df66398f7b81d231e2344c5390b1d093e12786858d0a16943444f79835e016c0ed4f778faa3dd649487fa9ee73a7476183811db53dc602b85f303b53dbe1da804307a633042718c7e9edb088c10d85dd0c513dae314820b0bae09627b4c35703a20b4a7b3c6fd0bb21c8a7b2c50d014a3d8e05485649ec31d147afc3911ebb243448788589eb716242c3878d0abe12927acc9111eaf23e443c4f5589ae14e42904f538962113c2534f5182c6063a21fcf2d032e05ae0b5802e887310fc28784388c83190c32085649e9f11542b2864109593d362a181589e9705940b3802e9e9322f47a3c91f11393d1648f88bc9e87110c2354f4188ae12b244bc1b3036a08823e1c7c3112d3cfe1fd844f095e129a79ec4b51e770fec2554f3987f612d42534f378976163279ac44f09093cce2bb853702320c4c0c38f31828a056e3fd89290fdd054e0ad851302a53cbe2f686350d253cb60968169032d3cae2ec86289e53199c33b85c09e4f19a433c85c09e4b022c21d4f238a6e0c443a04f1786ca3c5a790c51f0a22022c78fc32702b13c762b985250ace15fa78dc16303213c662b485809e2f04840c14f158ad211aa789ccbf197a1ae46504f118ae614c42c14f0f8ad23c362b9857b8a6215ea04fc09f01461592785c1ab0381) (q (ReplayFast.packedGroup 6 0x7160e2825f193e00e464d826504d6207c64e423d9fba202a0e2ccb3001632a40e28cad037a201c48b8813065608f20e2c039193632cc1778cbb0b96002c1108245100e245c40e81c5197a00e464d81ab04ba099c64f8c790c663dba323c0930451071601c8c9b19660bbc65d85cb048a202c48387cf001608840e2825d193e191c639803b0126330c36f877311a21a12323c039193632cc1778cbb0b96091440788b910d2071415e8cc318221b7c3b986850c8e05c431d82f0848b00e464d81ab04890bbe0058ca903fe327416d8f97195a3e0401c8c9b035607640eb85f700b60bba7cbc00b195206f4403891710260cac7ea8c9e9f03204c48b88070072326c0d582bd198231fc2e98f809203245c40381bc848b3e5c0e1423d8f66327a0e2c23d001632a401c8c9b035609140e28c9e848b00e464d8901048a3272480ccad04ca2402481ccbf18f220ce31a8f6e837b00e464d81ab037908f6481823d193d0916122826b103f31e42ccc05b035616640ed85970b3606fc3698f6e8b3306ac4098815122e2464403881f037e16647b74245996608f441941bd9f4206f211ec039193606ac1238245197a08f46394f7b80d214827adc50f0a223d6a7b7c095045124163f388ed1019240e0058ca90072326c0d581c5846a08cc65e8c730b9e00ec0e28807122e204c3d9c25d04be32747ea8cb28da73e6440346478072326c66085d30d021a142f0845b1ede32d223dc8b910d10fb67d6880685e311ec2b242ef997e09bc63c423d8c66024c7d787b2820b11e42b2400b8072326c15c8cc10ba631fc01f82b5195a08f40dc81ab038a201c48b88130da6002c08282b305aa0bbc1788cb3193a0cac64f80a11f7e19141308cbf18f217dc02d81de820b00e464d81ab0ba600fc0e2880d11da1f9c0dc80f9020a044c0128c110c8e0fb464f464784663efc7bf864687db138c65a8039193606ac2e9803f038a202c48388e107da176c2f08cbb197a1d747c4832b197e09b465943ed89c632d426f802d002e00e464d85d307da3f3422d8cbd0eba18cc32f400b98e631fc3698039193606ac15c8cc10ba600fc0e2880d11da1f9c11e81b9042a07ec18c8cbb193a0acc00b802d01f2044c2718cb509be17cc01c8c9b0356174c01f81c51016241c3e788091232235440389171026241405a845b07da0f9c2f08407197a1864384800a8da700e464d81ab057233042e98c7f007e071440589070f9e238415a8cad047a06e42d385b50b761bcc380821503f632ec64e8cc30da63ec465e89030eb619fc340845b046a09247d94903837208f463f82b5195a0ae466085a70b6a16ec3798701042a32ec0fd8c9d19863ec465e8039193606ac2e9803f038a202c48388e10da617cc40688ed12061f3c403891710261c4c7bd8c73120a02d422d82950d05241601c8c9b035624127bdc4e31ef53ec601c8c9b0356174c01f81c51016241c47085f3101a23b4481880912322354608875d0e26137c2718cb51f62002c639804d07da116c32f809f0c66327c7dfc233045d002e01c8c9b035600fc0e2880b120e17cc3e78807122e23244098fbf0016001c2d0865101693efe2f98039193606ac0ed4fb18c321984203845b07c93e2635b8f888da700e464d85d30d6a1b4c36f8fb09f6b1adc7df4fb398e63e2c64f4fb1997e32f43ae8f889f470ed427183d09f2b02547d8423d847a080c7d98c9f1f463e544038917103a3ec404a8c7904fa24027d9ccbb194208f413a8271197e32cc35d82b5195a3e541c188091f660a4a7d8c039193606ac114863506563ed465f423d847a245c4038f949f470ad46564f958072326c7ca82b919813e8601c8c9b1f2f00fc63f4f958356174c0df423d993a06e440982b5057231fc6568cc1047a327c1958cb31f1f330c3c48cbf0bee18d47e94f7b996a01347e6423d8072326c0d58cad007e06f4405890711c2174c11e86450c7e3f447c7423d8072326c0d58ca1195a00fc0de880b120e21343e78809123220a47ca8c7301d231e4053822f1ef6096c13d8cb3197e0e0c2fb829303b61aec0038cbb0bae08f27cac039193606ac650803f037a202c483884d11c2174c050822f047e32f43ae8f8f04f232cc1c1834a9f1f32f465f8f131f1318b432d4f7b9ef63282482c00703b508f601c8c9b007e09dc117823f196608f46398cad07060d2c05a82930eb6116c46bc6b50cfd212e01d87ae90670cac65647b78a7614823d9c8070072326c01d803919361ebe0d581bc8d8f00ec16bc1ab0b9607120fac6bd052500e616b8cad058e330401c81f5195207e47cb42d7807207e465d81f519523fac16b459f920e235a16bc2d71f1d00e601c82b7194a00e416b8c9f06620b04656403985ae327464f81af195220cc01c8ca505b2076440a87b310623ec416b8c9f035e31fc07f82ad0dea3f1a01cc2d7193e00e47d18cb280733e246548ca11f2a20cc16b8c9d193e0aec65682bf198200e465e86330eba1edc7e940399f12088c2ee80390c721b1c0e386810f160aec3c487788073071c4198f8904461774654859f05ae327464f8ca1182232fc31a8fa105763f4c3d787cd0fc2209c4258293120a3c4c0e682bf18fe330401c8fcd018a2ce424184f29fa706bc409881d03b63f0e00382289f433e246508f95870e3e82472c38705251aae35585c09067) (ReplayFast.packedGroup 6 0x429e7a18b36923b14bc48e50a5828a07143a250a38962121248ec91d0ec54286485873ca13f0c6c823509d8aee04640c1438b9eba0e2a3fdc4fb0ff532f63aa87530b8121de2b1877c9007243c43b4389900632f41c4509b8f2e1d447c750998ea20df4831508b8d46422a84bc7330d1642561bc8794a1271cac3a250918c221d0a847c53d20e908ee1bd823aa11b02bc237508b86fa1e42844c37d0321421e0a3887289cf134427350858ce22cd2841c443166d13b62768fdb07b61a0a81dc57720751fee2bb839110aa2164494890f0ff624340c190818a121d1283fc639205141f61e18ee8a0f70fc420a507981a22cda83bcf3f166d1eee00888b90f753fd62bb8ff4a0eb1c7c7ee50738232050a838c7250e5614840958b22a0df0fec7f348a39eae1fd2447c8c511451f7e43087de828f24a4447413f828e13ec09f506d8f464082835c4bd091941a67f788589fb7135c7ed42e189ae0b82833c8c720cb217c1c950638f2e1a8c3c848f791f223da830c4b71e75417e189860c8c8f15dc323460b8636182a48ec74106030c0448e460d86c604641c6860d18213cf63598f3ca0bb31cc42b505ba0661d0282cc7210b81415e28e851b0605415606380af01dd414e2208564a0a31a8c3d5504f817e05ea826c5e70591412e3d0831707550c0648f890a85ff0bfc28f83009ff33fe439e50498e664112823c12b0a7a055a822c79b2031410e268870d09d141061a4838ca07f150481ec12b0636055a81dc183207318341c850378d6e1d7a81acf4b02e940ce7a3890a902715cc297856b10253e4626b8f90a0630dcc1d34847923e211a41ac929106940be4858740a05b1aa4814502b86e63722452c929114a142a814c72d0e62170264ec365193a3f62813c2a905d1409665f8390a0471c143a050218982407e29f858ca03b1aec3a24c9d8ff60d2464e4feb8ff61c1449489090e81217e430885e9187230c1a48feaa0370d6c0bb489591f2225280cc7510f1d405e03d8144a02b1c7c3bc501380f632aa808c32502a5403e22784a4a01b0d4419283b0a017185c32c8ec4a0131e642c850078a66401630b8744a00706747fe436d82c60db2800c07b00093ffe04f802e9ffb04cc1bb8f1a9ff7035c0174ff98a0a10527fbc4bf0b1915f6296857c9f5f215442e8929118a1fec4618faf03053fd62bd8119118e060c402c861100920e648788389fe7050c7f8c8bf1fdf243c3f94fed8cb23c22323c64703053fae65e838c9fd3215442e8929118a1fec46181830a9615fa7f3c6a109493f961ba81910ac61e3a7f1c3751e353d167a287fa9fc31d643ab85c09fbf200c65e838e9fbb135c2784fdb87aa13b27ecc12118213f566d083871b093f4e26b84ec9fa30d6c3bc4fcf918a230a7e6c11918213f1e1be8fc38d461e4a7dfc1311f7b0ffc2904fb386fa1e3a7d0cc110ff624a442a8fa09f631a2c3614faf89f615fa7d0c349071d3e5e35485c09f2b1aa435785c09f1f1a8c3c64f81917a247c48e8f7d8e960d243b1469b8d361a7c2e04f45925222ea1b6c36d02660642789c1a302ed21a629584d110d1330678e838d197f230c65ec8c510b932ce094802e993f19c43bd4c9d925221541c64c7987f610f2639c91f123930462bb836302be060a44ec89d1207247c43a489f921e227a480c4d10a4a13a4468cf491e3921a627481431063227448f87f0903f049c0ab481d8bfa1e32409c7630afe202e7a2891c8fef1d2c3b147b3918a200a3b9c8c3118a244a323c38d0c1b1fec49488548c1704ac39983028383010c0e042ef8a7613ba170c3d509dd093e189853702890916306860b0a4108ee399878e83b308b42e041c59226002e46287f6800b07146598003194a0cec64f800b04e600140ec8f7d1941077e2eb868283b307146598003194a0cec64f81b7065232b411d8c111f9d002e0e28cb30006329419d8c9f0072326c0d58c9d05c2077c63c827b197e17dc00581d883bf00e464d8c9d000632940e28cb305c206ac02d800b03ad070e0db80a1047608ba002c1c51966000c6528039193606ac1228cc10ba61bd419d8c9f04c209741318c79193a32fc02d82e10bee077c4098815122e24644038831055a00140e14245848a246440481bc848b20541228ca90586093a122c1c51966000c65287b30489093e6568003194a07147de42458676327a0e2c039193606ac0e28c9d04e209fc13e8c9f197e31e44198821120e202c0de41c5838a091464f41c58006329413c8cbf0bee3f6c005c9011025000e01c8c9b0356002c65481bd100e245c4098003193a0714659824f193e09dc7f08c78849f07146598003193a09160de8807122e3e3a0e2c003193a06f44038917103a204c0058ca90072326c0d582db1faa07640eb8c9f0b363f0a001c003196606f44038917103a00e464d81ab04e209fc13e8903193d000e0de8807122e207401c8c9b038a32840d5800318e603a463c828104e632fc64f86350c8d000e0e28ca1001632a41c281bd100e20244078917123222e440e882910d20a4c1228c9f049e31e41408002849f06f44038917103a323c7ca8173195909160e281b904ea3c4c007c63f014208fc11740038d6a328401c8c9b035632fc789863506561aec1148cad1976330c001800f0126180c2eb877318e618a4127840708b6120c65a85d5079d))) (q (ReplayFast.packedGroup 6 0x1d9a835cb3b14e614c459f9155078215ac2bf88bf110e442c591870d118e1f7c45e8c73131a2644313843900e60224041915f018e03bc057906b1f260d1c3b3517787e2124a8bac8ab11a923be59f8b3d11de2cd434286590f563be28b9d137166d45c626f8b3514e62ccc03d83c3000a3b948b7c04907cd45b63a5875e91df2cec59f856b14e614c459e857f117e200c0d388ef166601ec30b841507de0fc459b844f01c6129a8b5c90f011945a63868ff98c2e3fe28b3c37d032d23be0d388ef22cb2ce48b1c3d505dd23be59d8b3f0ad629cc298857f118e1f7c45f88870f561c34885913322aa3bf459183c106323a7409e8cc30112020c8af80c701de02bc47751618bbe1a028afc133131a26441bb843e91f304d447c515d86b605ea8adcfb90bc217943be51598d4a12a28abc53122aa2cfc33887970de145562b3870d1e933c747a484e4a2a7222c450515183aa087a8a7c4e71e8e22f42bf47c389221afc3e188faa29345243ca50d5967e435459a514d825a00ba86acb3d0d0a1eac86a514b8cb21b028a4c68b092d451e59a8b3f167a1a1432c8c92a28b0d9c0c150dd966a2cf486e8b3ea28700bc8a0c2af020d44fe2f283e8a27b0dec0c8513ba066139289cc52b0e1a15bc27488691e8e142481751378886124a89ac553092544ce2b3870d0afe3d242745131825a041a897c89d082144b62798f9d05a544ae234864d0efd44a619a8852a24f1d443c851258f7622b2891c2af005d44861af91078f32441a88fc5db07d14476308861708722cca418c8310281446e0f0828ca23307841834fa783ce3e9a881d1030e79445e59e8b3f166a1a1432c8d5ca22b185c20b51138e0a3c8a86bc88721ae44041e091118e0a13ca887c1e1044544363d687e0a2171c347915109828a3fbc87f51078e664062882c7730b05440e282840ea203185c3a350ff917e160a87ec18121f73dd445d8582a1af200c4438617081e14143a2506f8ea21e327f4d0bf0f193ebe22184909f133c8c5914f838c221d1a7b7c0af08d53c6659f8b35167a1a1432c8e9a9253050441884e6923f078417f491d839e07347dc491988a600ba48bc4a7166d243e02484ee921b04d4483c0670a4124061fe85c091ff19343af48f9825e00ba477c48d090e177c228868091db15d486b44ed89ae13b2473c5731e31237e2b5891c91b715cc7f448cf8ae63eba465c5671201232625b906e838317540e048c58b8a3e2245cc1ad1edd22de0d58f8290c314f478f41858aee06120ebc1ad03ad160e2b98582855b06c415641db835a076a114c1af04510f3e1da83ce87a30ed41e843d3876a0f4a0dfc1ab037d124e2ba849289d3134427444e589a213922c0c5730b0106262bb8188830315dc0c041878aee061a24bc575092d12462ba8490892b15d424a484990c22122453c8c5114d21c646288708fbb23143ee487b918a21ea3dac9070f691f9648387e49157246445547b192321ec2431c91910c51f8e48c87e29013246440448b59232237a445c8f911151f6e47c87da90ff243c43f4887921e2432440c91f1101026e48f809a9107247c44346f792521bda429c9291105211649488448fdb214c3f647bf90a61efa459c85311dd22c642988da90d7214c435444d917211321fcc8b907f11f2645c87c8824723b409147e791da1f9a2d0c9170b411eb648b87ac915f245c47346f791fe1bda2d0c8c90b4122b646785a09157232c2d04557916e155a454c8b30aad229e45a8556910722bc2ab48819162155a285c8ad0a1521fe454850a90e322ac285486f914e142a226c881089921b643f844c8fdb220c22643f990de0fe23e5c86d07f11efe43883f882471fb4091409b8f96026a008c7bf00211ee63dc80108f6b1ed400850f98be607760d681dc8afb15cc2be50f78242060e2bb81829fb714ec7ed506382c6066481fc12703213c8e3958f229e2f15dc78b4fe38ea2418a7e4c1a3207d32960cd8fe285df135c1774c9b80823f22419c1af10650f961dd83e487d70eec1f5470389b61c0a083c4dd020d13ce26b84f289df135c2774459877e11621f3c3bb07cd0fa61dd83e8880b0ef4202422f836e08ba01cc0391935000e0018ca4856706e415950af8a7e42ba1b6c19b06d941261b79048801f06dc0074f7f836e3dfa79bc53f1e6d43d6017812502a943ce2278fe6a1e31d1c8648799167d43be0248486a1db005407250eb815e03da874c377032d41ae32683c1015e119c8358b34a1cf031c8708acb21cb058c871c37b0266065a870c0c701a22cdc1bc83fb0d6612b42af8794a1bf26344c88fe10f1e057c1af909ca1bb1a1432c8da6a1b70f0c20850d98cb23be286bc1810aa6124a86ac6591bd1434e2218468a1a314c42bdc5730af60512867c53121963c72866c44f09111fce2b9813f0af71fcc48788bf0af5432e3fc88c6a1931c3459c90c789ae13c2853c4bd096e429c59a50c582ee430e1a387f689e31c1427850c182360bb240ec731103942fe38d87150d3542f63958b230ea208ea85dd0b70cc61dea85cc7170d35198e3319028a16f19b438e877ea16b0fec29050b3908e1ff2858c3c1086d42be25d858ea153116c32c83c30d0a377c8548dcea15b2494446c8c5111942ae447892492070fc47a184111206221a43cc8f90a0a21e420a50a98bb60f922bfc5730afd) (q (ReplayFast.packedGroup 6 0x1ce420a8ef310e6188c30e8f7521bd445e3ce8ff69e33000c4868d2f8f3a4082696c1bd038a424a486cb3f000629cc6978b3909ae14e429b90c9121a2ccc03d800522ae2c8c399916a921b2cfc6978b39000614e41708b350ae22cf432c86852192163426b8a73033a2b2c08c898d132234b406391711e462c8c3998f19121a02247a582ef011214e426b8733121a0f6c216841d1eaa04bc01780a90aca3f843c181e90c1d3c6629c8b3f219229cc7918b23000a29cc88b813d06323c628b8c90912163dd463981810aaa1d7a8b5c90d22d53d8e59b844f07f63bde35984a49a5f2cfc2b78a730a56000c0ce8acb02322cf44c689910e1a306459a86850cb245c46328ef91dee14fc6968d2f00c201cc04491571e962c8c3998d1d09ca0f048cd83fb216a10d409786250c3e00bc7f08f62a3370c64072809d06f207847c982bd05fd34b669680d1166e1acc79d4c19967e1c342b78a730a56137c5658b3d18322ccc03d8617000a44741e0845323360184072808d089e0114243519b967a2ccc30b918b1a6234ac8ccc5d91e56465e2d78722a317034459b844f22831acc254511d882e227644e84e498332cfc386856f14e614ac08c898d132214fc79b8c191a5e01cc044808322ae3d2c5918d1d09ca0f0422990f1805e42c6097914088a702e42294d2f818e14fc3868b3d0ade29cc2958119131a264400290b11646347427284e9078204f421c8437223a189430f83ef07f643c47f08b371212425c0a384969a3b031c44d8f7519fb057c0c04c19967e1c342b78a730a56137c2688119131a264479f8b3701a230646988cfd00e602240418f4b22ae2c8c39983191a3a462c8cb86250c3e08147b38fe105fe425c3c48d2ea32f15dc69584350e720fbc43f91958ffe224c476518b87ae107439185210df604bc48cc9190ac9455e0de81c51e4533f6539800521622c8c18c8d1d027a33f2858c52b09a204642bb872b1e46242448588a51e8e0fbc85884e49ecb19543af48ef82be4272001ca731676069c298816311de3d94599807b2316455c59a85690afa22fc4638fef0fbe464c59c800309ae46340de8b2321c6031c03080f5011a0a3c00a804902f613cc3b687710eea159425086eca32715a42be88bf1fde200c45e8f4714e601ec29883c3082e104427291918a0e457e39d8144a2af462c59d8f65166623bc0d38a730a6219c48ab915f0b05463e814878ca2bf2ccc539807b02c614c445f88c71fde1f7c00181bd1646438c063806101de023405780490919455e3388a7300f6058c29885670afa22fc46388031fde1f7c0de8b2321c6031c8ab80ef0c2202bc8af8416a223185c888518d808a031400e808ca3172cf459d8f65166629cc03d853123162ce430b8583117e221c4019111882e10541e0850522221cf28c5cb3d16763d945998a7300f6159c2be9183917e221c4018fef028314c430b8417082a141c282814109c61cf2874c0c721d1455e2b38a730a6215fc46387df01ea03bc14780af22ae457e1e0848c9ecb23bc0d3915f167629cc2988583117a220c45d814702c626344c8918b2306189430f8cbd230e463421b850d0a22144c2b2837d032e3d943ca84a18c82128422c50938622424a8c6cb3b14e614c42c188bf1fde01cc10c8205037a2c8c099837d0e660c1a8c1cb3b14e614c42c188c70fbe22fc7f78163087201cc0448083037a2c8c099837d2306065a8c5cb350ad20f041ad817b015e013478a8f43018a110459b809d07f6129a8afc8ef22be45fe59c91678a7641d28afcb3b14e614c42c188bd1e8e22ec0a388ef034e058c4c689910ace457c8bf86250c3e32f48c29187086e143428885130aca11042278b3722ce031c0c6849523131a2c3ca51878a3a0fbc28a83fb0aca2cdc2208493018e459a8c2c3c109ca1c141ad817b09061df28bfcb3b0ace14c421c917f0a1a0d6c0bd84790ea215928afcb3b14e614c42c188c70fbe22fc7f780730112020c0de8b2322be460e06380ef015e26344c8918186b63e4a8bfc98d132210e421e83c107ae14541fe84e5197a1c147e2906b86b61df263fc0b9005d23be0d3816314e62cec2988b3f0ad623bc63f8b350afe22f445f88c718e6221c4018fef0fbe00e48358b3300f606f4591837b032e031c07780af22fa2ce40018061011a01240bd84ef09e60d1c28887050ec61d9c3a4846708221e541f886a1166d45f61e19154a0d729cc59f8b3b0ad614c42bf88bf110e00e445d814702c6189c8358b3909ae14ec8bdd0c922f33c8c591837b032e031c7c491738e661482835c56b14e614c42bf88c70fbe22fc44388bd18e61c34885915516460f041bd8439032e01cc06380ef08ce45b27c4c3ef07f645ca63fc8ef16762cfc2b581a702c629cc298857f117a22fc4638c73110e1f7c8358b39007231fc0639163166601ec00180ef00c202bc046804902f613cc24683470e0a45e2229c453090d31fe59d8b3f0ad629cc298857f117e3fbc443917b166601ec0cb837b164606f608d8311028900e6289813321923e22001c003007206f44068c7f0fce03fc01f8112a2f729cc3138fdb07aa10e4382808901063c8c8af8b22a0d72cec59f856b14e614c42bf88c70fbe22fc44388bd18e6058c386910b22aa2c8c1e0813320d62ccc03d837b032e031c07780af02f612341a391798c9a) (ReplayFast.packedGroup 6 0x221c0d3816301361b9c3718b3f22f62ccc03d8039037a2c8c399837b21c6031c07780af063205ec7d3830305760af411284f323670124046517b967e31bc59c84d7000629cc2c58b3b0a62160c45f88871176051c0d38163013612f429d8b35007245ea637c00314e6162c59d85310b06231c3ef88bf1fde200c45d8147034e058c04d86dd18de2ccc03d9193166a46c60de84b316462cdc87183f1018e104424980ef07821104057848aa35f45f459a51aba18605ea637c09b0f2e31ba890c17b015e429c3d884e3027a1d0286fc73306f61e52637cb3f000629cc2c58b3b0a62160c45f888718de442c86f4c6f967e000c04d84bd166a12dc59b844314e6162c59d85310b0622fc44388bb028e442c899870d164641548738c6d827a124c2828740905b031c0cb47b181de03dc06780cb052616263dd882c8137026c59c8c6d000616241fbc58720e90cf68118fdc813716240ce8c6f166a29cc29b8c6d0006162459e8acb0232057c04d8b37096a2ccc03d83c30c2e105c439887d1eea1f140c181bd22422c8a04dcacb0b12000c2c58c6f2356057c53981190aee1c9459a856d09a214dc4c7898b088603440c087fd0ffe20044408fef107221fc44a874907ea0fdc24a868b0e661e44591835f062206f417682e9028601dc0ed80ff067a20543d880b1013546ae2c4819d23553ece3a88fb2a35731bc59a8a730a6e31b400185890b162cf4565811923562cdc25a8b3300f60f0c30b841710e621f47ba87c5037a2c8c0af9121030546ae59a856d09a2110c8d4c0d10aee057c0c087fd110233e63a48ffa98df000c2c48b3d14e612ec2588b33166e01ec29a83f10c2e46a2636c0030b12161c2c58b3d14e62cfc6368b3300f6185c8d58b3709622cd434286591e02332c10b918d18de39d467c8b3901d2243c69c91ad80c202328d5ca7318da2ccc03d8535167a185c2c483f1235310544398f75028e43240ce8acaa1930464775c0d111d931be26f83c322de3baa636cb3f0006162425d8685033a2cf4001858909762cd432c858b18da12d459b84430ae215d42c38a731596046406890c922e23c8c591918318de1d243af891b234b057c429518382ba06043fe874b110131be59b8acb01a234e46378565015203943998f969ff71e3c3c6835f0d16061c24a8fbd912a20027cbc0691f7916260018a730b122ccc265807b167629cc2988583117e3fbc0d38163230516260d3816314e62cec2988003131a26442c188bf1fde16247cb80730112108404181bd164604cc87187330a4213747fd45899676000c53985310b0622fc7f78887117a16240d381630a1a14ec59c87510ace15941ad91a909922cd48d291851646046c1888f2309c6050a8d4c47502f53e5e59d800314e614c42c188bf110e22f42c481a702c63e5c2648b3507f615a43a891a516463c8c84987050c2210ec7ee83c1230a2ce28d2d0e306f61ccc8c3c49f0f2946167a3888309ca1c141ad877d02f6459632680af08e13e5e59d8a730a62160c45f8887117a3d1c45d81470b12069c0b18751230e3e5c21d83d51672159c8c24f9794e626344c886110c4a187c8498b2302660dec39987950a42136c7cb4589834e058c5398b3b0a622cf40018b3f0ad615fc45f8fef0b12132459a8685099a1eac8b2918381c606f48718b22a2cb196459d8a730a6215ac2bf88bf110e459429d8b392266442c09e8b2306323aa28b2cb3b0cb231bc53985310ad615fc45f8887034e00e48648f23216a437e3998b228b13000c59f8b3d034e058c2c484cb089e038c86f850d0a1e144c2b284ad0f16065a86fcb3b14e614c42b5857f166601ec45f880321be2ce427783c12229437e5398b3300f62cec298856b230615fa2c4c58922c932d628487408b132cec5398531167e2cf48998003095e2cdc59d8a730a6215ac2bf88bf110e069c65a858920ab2cec53985310ad615fc46387df117e221c45e8c73034e058c386910b21862c8c0bd905521c533be06380ee8b1329cc039813d0b1132d653985110a26442c591837b12530c6488c4589967629cc298856b0afe22fc443858922aa1c343a383c1109b184421d4589967629cc298856b0afe22fc44388bd18e622ec0a381a702c6146c1f791870e921c3488587470ebe2c8c35b90e7092d000e001858921be1e8c4868b39234a2cd42b6906d16660f0c539807b0a6e0674565811912522ccc59c8b35078629cc03d875b131e262c084810b06b642dc1f28cb51d6a46341a58cef109a02c47c287b50f5e014c70381cd0119469e024804509194696001858921be1e8c486906d222f19c41ad8c9f216e157c2448485009a0faa381c72f05621c0a86fd117000616243cc90dea347027c06250df94e6163429f8b3300f6437a88bc003167a29cc2c48537222e2ccc03d86171a5a467c59151a18a7241d28cfc7990ea24676399919b86f21e3a88bc0030b1241de3cc8f369e33031c0689076921b14e42c6469d88aa1a7425248b5916a23522c4cf1916661624539807b000624343ce90df966a2ccc2c68cc30a722ce41e1916f1dcd162678c8b3300060674565890d222e144429c858914e614dc03d8b3f16721c348ab8b2306323a7453985370e1a15bc26881190aee057c86f916b1a66060468e87ff09ca221c43f84090e7945ae063918aa1bf29cc03d85370a0a)))) (q (q (ReplayFast.packedGroup 6 0x45e608c857f11763dd47f1835f030545c629b8a72a28f41d401c51118f321de286ecb3d21ba44445998a7300f6185c6968b23233e00e2888c003007214fc80450dd967a29cc59d90dd0b0622fc4438803228e2ccc03d9110a28f43748b38038a1bb2ce459d8a73167a159c2bf88bf1fde200c44390dd1666050603d8140a1bb2cec53985670afe22ec7ba913d02ba058c5658119213a0d9c86e513d8072000c80d512f8d6612b2870c7510ef943760c090d51645431602683e8a0ab1394230d0ab0ebd0fde6399054807329cc29b8b3f000629cc01c8b3909ae118486e83f7218a2cec29c86890b2212fc37386e309e2455c59183191fba13bc39083e91f3a243c11250c587ee2ccc539856b0afe22ec45e88bf1eea31cc4018fef037a2c8c870800314e631bc86250e182ba158c0b18acb213a0d7c39986a30f290fde00183f6a1bb118401c8b39167e000c539807b16660fde8548b3b0ad615fc45e8c730ad614ec00182e105de3f741ee870521860fdc0bb4d459fde46523d8c09d0189118659e803916722cfc0018a73131a264423087b122ae2c8c18c8d450ad615c459d8b350a721a247ee84ef08fe0f8c399903502fa04d40f382bd0609351653980391672118459e8b3f0f62455c59180031a8a3ff45654d4594e600e459c8461167a2cfc3d891571646000c8b8856302ce351429c868909de0f0486e8b330c2e105c43a8c73218605f423f804d018943761708427228d351639987ab23351ec626b870509e213cc29c853b07822cec599856b0afe185c45f8803082d118659e8b3f000629cc03d8b330a760b841778fdd166a1a141ee86591a8a04f486e82c30ed20fde0be8167018900e659f83f700721184565870d0f61306625f84b9166a2cdc1e183f1225e13923d8c163000629cc8ab90831645118601c856f09a21c343d88b3b000642a4539811922ae2c8c8b885630f3a1ccc3c68ddd19321b2c35084bf231a37a459b8b3519b211848d447b194e615bc01c81190e1a20c408581090d6a000c4c7898b0afe22ec45e88bf118e3dd47a38c73110e1f7c272910b21862c8c60c8b3307862cd48b8817d02ba02bc0c087b1018e2cdc259918a983329cc08c8c1902ba060486ac73321c130660018176807315bc0018a7300f62ccc8548b3b0afe22fc4438c191596058c8858039227a2c8a854c4c10a7e163a60cc56f14e601ec599870d0c4e01cc2bf9155226622ec45f83c1027a3dd40a3888708721d0425b850521922cda1fbcb3f000629cc1fb870d22ae2c8c7fe8c18a10704cc89e4c1994e62cfc2b783f70e1a2b2c08c8b3d22ae2c8c26f8003132243548b890831666185c8548b35183212c459b90e787e2034485e9194a1071ccc53981190aee15bc26880030a7e42bc873858f166a460c25a9082906320c4274517194e60464001817702ea430c057891b124a3dd43ee815f01de03dc0c180c701a20a3c1af8b3722431acc88d50d594e6046459f870d167a0fdc2b78003167643542bf88bb117a22fc7ba8c73110e200c7f79055028205745998f19030142f64018414a0ab15bc8624d1d8cb2343623784738aa21d7a1fbc3f716762cf459f800314e601ec59990af166a1964342853f0b1e12d459b870d1bce11cc56581630ed2437409e8d448ed30b0c0bb4473967e1c3459e8b350cb21a142b7800314e604640688d0d22e23c8c59183191a3a026c86e43f7967e15bc0018a730af215fc45f88870f5644cc885813d16460c646d5409b827a13a2001c7690006026c59c847307ee2cea239ca7308e62ccc29a85830ed215e40d3816314e611cc599853500f622fc4638fef0fbe06f459190e3018e03bc057915c813729cc2398b330a6a01ec04d800320aa2cec25f84b9033a2cd459b8acb07860fc406881190822200c8ca50558ed229cc2398b330a6a01ec04d80030af2159c2bf9193034e22ec45f88c7166a058c0a388031fde1f7c33891b08ed32cfc5398473166614d403d809b00061da459c90551676161c25c819d166e2b2c1f880d1023246544018411078213ba82ac769167229cc2398b330a6a01ec2bc856b0afe069c45f88c702c63fbc3ef81bd1646438c06380ef015e14d42b5857f117e3fbc40188bd18e605ec8618c6f8a6a1c1427983c1082e464420847718a0e05123b4c56f0e1a1dc43b48b3a8ee329cc2398b330a6a026c00184bf0972067459a8b3715960f0c1f880d10232139444f91948ed329cc2398b3300f615e482a44738ed245fc04d800309821da459d8a730a6212f459a85690afe22f47a384730ee213a43828c6d86b61d443bc473583d21cd4307477188e6026c00184c1034e1da485e8b3b14e614c425e8b350ad215fc46387df117e221c45e8883096e2cdc0b186b5131e262c084810b06b644823b4cb3f0136000c2608b3b14e614c425e8b350ad215fc45f88871176051c0d3816300721da459c84d70a7613c48bc47698136000c2608b3b14e614c425e8b350ad215fc45f88871176051c25b8b370886069c0b1910b22661c3459190e320aa031c636449b815e46aa239c00314e6162c59d81a70a62160c0b188bf118e3fbc3ef8c6f167245ec8da8b3300f606f459190e3018e03bc05784d702f61da43b8856509e6126c23984c4a36b45ec637917ea2f7000c2c58c6f167229cc59d85310b06231c3ef88bf1fde) (q (ReplayFast.packedGroup 6 0xfdc59f870d122e45541e383c922fa2cd4899856709a215cc56585a10812103445d8f75117e000c09b898f131620f24c7c8bf110e22ec3a088a50242047418a810d0fc620fa4c5c5130a221ce465484b302be41e47d8483d8006307c0ac81170a3241c443f45a1917e221c2b987470e7a1cac3938729117a31cc45d8003026e263c4c58315107a1d2c0af85a10ebe18c4429491780060c2c3a0872b23150fde59d8b3907ae2ccc59e91690ace15f445f8803110e22ec0a38f750c2e45e41fb85250006054c0398417082a0f0c1f78505166a1cf4382835b203605f42b181630efa2b2c2408916a2f7078c03851698ace15f445f88870a4a45a28bcc3f716760f5c5998b3d1672159c2928003167e15f445f88870c2e1c3478c874700e60c2c0a9516b892e420607586c2983f143c28e815890831fb400843f7800606645658b3b07ae2ccc59c85250ace15fc46387df117e200c4c68991108245ac039814d010a01fc60f8b35099a0f0c20883ef07ee460260fc98d1322000c59d8b3907ae2ccc59e8073010a01fc7a585250ace15fc45f8803110e22ec0a38f750c2e420420b8415166e14143a8844f0e7a159438284e3183e08441ad82d2a1030fc40688751210145ae59d83d716662cf459c85250ace15fc46088f7117e200c45d8f75117a45ac59a84cd0786001430b840f0ea20fbc28383f1230a2cdc0ae85611def3bdc0c0516b96760f5c5998b3d167214942b3857f117e221c45d81471eea000c87a916902b2143428785110ea2245c265844f0aca05747d880c7225d3ec60c0818502420d7c88c8b229def031c0758fb10959245e3a8916b122e3bdc59b516980060c2c19090050e562c8a420c003033221045654f199006221c8b4484196762cfc1eb8b33167214948d78b39167614941eb8b33167a159c2bf88bf167e221c45e8c7311763dd42688573000604dc4c7845b0c2e1c3439e87470a121cac3a5815f0ebe0c540c088530c9e210406480d10899245e1f890808c3726344c8917887ef02bc06280ef0146027448b43d780062cec1fb808b07ad114e1648f6705a50f5e59c862708a6000c2a183d702aa1474093843d159612f430d8b3487af000c2a185670a4a26344c881991596186c59a84bd1e3210f421c83fb07fa0f5c59b8cbd0afe45fc86ec89511813e2628384928c3714942b3857f1176051c7ba861b096e2cdc22180d12306124a30dc5250ace15fc45d81471f123dd445e80030a8626344c88437087a0f042ed861b197a46148c68561018e245e068891688a72ce459f84530006150c86e44538006150c2b3852503322b2c2298b350afe22ec45f8147110e1c348aa83c11f1210dc21d84b70c222cdc39e80d1088614142494f8987f641e47c44453800606645658f19097a150c2b385250afe22ec45f8f75028e221c3869155078210dc1fd917b166d0fde001854316762ce42b38525131a2644229857f11763dd41fb90f502aa021c04091799e96406a87ac0030256049c5918acb21ab0d9c0af90f687ef2cec59c85250ace114c2bf88bd0006150c4c68991167e1c3486e808701023d2c1fb4f63825243d2229cb390006066456584531ec645e4264808b21a9464623386c4a1ab0fec7b18b3b0a4a159c2bf88bf110e22ec7ba88bd21aa2cd400185430ea246341e0843b0c22464439e874720e20c2c28c8f4ca3231d44001870506b61df42eb86830b6a0c9c7a682cd02560494159518d800646140ae8181022e04847a6918b86362c8a86acf63167614942b3857f117e221c45e80c707f62cd400185430ea243543598b23095a1cac2b08455230a0f0421d86110e7a1c14312868320d545e659c8f63167614942b3857f117e221c45e8f47110622ec0a3800301162cd459c80030a86159c292800522f23e2421b843d0782176c30884e51f721c14026804f06b605ec169855d061641c43a24f63967614942b3857f1176051c7ba80031e32462c0458f62a31712bc59b87512102460e2838cfca103125c476909702422c8a7b1cb3b167a14942b3857f118223dc45f8887117a3d1c45d81471eea00148408f629def113c77b50818ea23c640018543131a26448bf8611210210dc1e083d907ae1394382835b0efa193433384830d8a40a40bd8f9301da15747cb8cd0a10314741f78f4d11da0c2c840517f887210f41ec83ef0a2a0ffc7a590530925114e59d8b39167a14942b3857f117e221c45e8c731176051c7ba800303322cfc3d5870d22aa0f042298b3522db19648b644538006022c5658f190006150c22984af166e45ec21d86110e7a142428288eca2f714741f78f4d11da0c2c65a445388a634ca8bcc0030a86031c06880e7166e0fec253843708820f0478a5171892e125428391478aa6060289ec3fb0991114e21b845307fe0fec072512b8c721a0a86ec70d0ace1494001857f117e221c0aa81530a32147418590710e8142fe032821ca10b0f043828fd2983322bc3484a738a3612b201cc7510f2e4672001c00314e600e48b890dd210a41b43d18b330b22164c03d8539097e12e459c8b35166e15b41e183f108863064208870510ea220c1ad912aa10b00e48b890dd14e626344c88b3b22f6451c288913d02ba158c0b18acb0f2e1e348bc90bf0ad242143bb5147a28e45ee59d8b390ace29cc01c917121ba44f40ae81631596) (ReplayFast.packedGroup 6 0x196432a864f06d20f3c308847b0e7a1ca439388ac86d325844af83c106d2214607780af1f26022440cc1cd00a10da6567895d076a0b5420380c71e7e2b4406580cf0f76004440c885110d607840eb8369079e1854710499b80e604f4750499980060e6c1d2839d1e3a231c3ef88bd18e63d1c45d8f75235615bc295832302321c3427284e9008204247c1813d02be060406380d122da336c79f899b133a26640f0861f0c4a0bfc142828d056219142e04cdb818e03448908b4c9333466c06380d10f9a3cfc4cc47cd88b60ed416a8407018e032406680110f5a1eec43587cd103207841e780b503ae087417f82850caa185466d82bf001e3bfa7c1c56f1e3a22f47a380030e1a13941e08119117e221c86780731d433e0c44bc73307360e9459e8ea1087614741de83fd112d46ae2b780032356000c78e88bf110e45fc78e88bd18e622ec7ba856f02321c348a99193a2da2c9c8c98cfca3572cb40cd811b15aa1c348c5cf231212242c7ba8c73231645b406380d116a246a679f8b58a33703bc0c080af02ba05ea8c9c0c701a23cfc594518b86ce061a8bfd10b2185454e78e88bf110e442a861c19b1591415e06880eea06703440c04ea7917e3fbc45d88350236051403982cd04460aa472ac1d505d52cfe14d83a8967b089421d82bf20ad2ce61b78fe10f1d225e3088897074a0e6c1128303039e0afc15885c11fc239543ca86bd0c723a9a295c52b14f614c45af452b8a56149453e4acb9e1626464358810931b399c2718d4c90e31ab435547b18bc20fa2278c78d0f1e1a2c1af9183092d0b8640285010301000e56587b105c2000c8bf898d132215042778fdd0bca21c41f4890f09e2054a438c5411fba13bc34483dd084e21c40a980c502ce1da2202c4050a412b2e4c8898d00060b848bf87b10a823f7434484ef08fe0f8c438c54102fa40d409482c302ad1ec68bf800305c215042c887b122fe000c170886f8a8240223d8c00310de2b2c093887122fe0b842a081631ea205540ba80450f612cde48d875e966b03448bb486f90de2cfa599c4e522a611c2591c01301c921be59c8871166a14a48bf800305c215042c7856d21862cdc25a84b916662cf41e1886f0a0a1c3430b84e520661cf2437d17f00060b842a0858f21862cdc25c8b3d0cb23f2459181210aee15b4268918b0aa21c34395875f18e621ba861c4430aee15b4268917f00060b842a0815f0b1e462c1f88b3309822cf432c870d218605f4057846f0e96214c44250c3a186246c8c6c74b10a5462e17080031f922c8c090917f0aee15b4268879d0e1a1cac59e88a50cb2221448d846f21864616057817c90e345fc00182e10a8240244385183913220140c2487196722cfc8bf82e1215e2ccc00185410b1e12c459b83f10aea12fc59e852709a23f248c18b231596048438686170e561cf44388912a307049c8c0c32702ad45fe17081a300053e267c4818090930cfc4248926a1eb201448a4b3b9f9e15fa48bc32702a513c67ee84ef009a0f1e161817c85c3000c1e3908f05c1126e443874085c32cfc59d856b09362ccc296857f117e200c44388bb1eea000c1e3853d09ae13c448b90f505c143ce862817a85c3000c1e3853d1fba13bc2f283c116762ccc29682e102b201cc042841107d20fbc1f88b37214f12cc879449b967615ac297857f117a22fc4418c73110e2cec297800301160b84313856b078e14f426b898d13220bbc27883c107ba245c60f8159087a04a48538f4b093545e63008f2aa2d30fec252514f80fe04a40aa42e185c20f1c8478002a287154423742e196762cf459f856b00060f1c29e84ef1fba0f04382852f22862cd41708b330afa185c45f9147910e200c88151438ad615fc45e888318e611ce32c847308d141e63598f408cdb3f3c2c046638cda198a838c44310a53ec602683e69dd7147c0ab4e998bca0faa6d1c3f11f5d186e2b385250786453a1fbc19707af035c06e802e878f0f5c5998b3b1672159c2928003078e0fdc59a83c30afe22f445f8f4710061394775815300e6105c39d808507ce368a1fbce99078e2cec59c85670a4a000c2bf88bf110e0fdc48b8153010a01fc30d43f79d320fdc33883c70e0a3cd680d835b10ed3bae19380029d332cfc1e38b3b1672159c29280030afe22f445f8c73110e1c3448b8153010a01fc59f898d1322430c2d048ed8966113c8ac45a19e9605da1e4c3f11dd50f1e1fb83d716662ce41e38e9907820f241e18b350ce2168459b83f11e6a23b40cc800291db2cec2b38f1d117a3d1c29284e91176051c7ba84d10ae6000c09b8acb01a223b44c7c509131d3cd6382883c9d332ce459d85250ace0f5c5998f1d11763dd445e8f47117e200c1e38883000613943828e99082e103c2838f35166a0664565883d0c9a11c423480e7228d3cd64c583f69d333cd459c8b3b0a4a159c1eb83f71e3a22f47a383c709ca000c193873b0e0a0d6c41e82d31f3a3a6436e8e969e6b2ce459d85250ace0fdc78e88bd1e8e0f1c2728705131719c441ec35b21c116862598f34878f000c0cc800316762ce429283d716663c7459f870d107a021403f814922aa0f1c1e4917d166a44cc2b384d10ae62b2c2d08409131a26447a588bd18e6000c09b90c3131e05ec39580b922862c8a41ec00303322cec59c852507ae2ccc78e88bf110e))) (q (q (ReplayFast.packedGroup 6 0x221c7f7887f09ca11043a1814500b223242e485f116b2186422588b10021411649a8b63165615ac750c8310afd24d6750879f0646046449a88bb1eea057c1a782a703060d7c1d44ea196d2454c5974cfd96921a845a149358ace15fa1b4cf451e39050600181a5000614ac1b48141126a29f45a390f1208924d60a0836900064124295893514f629c42b3819b0afe20c452e49359c421c1449a8b45165601ec8ab49359d423c720a0c141000614ac53e8b5f16ce0da45a38cfd165a066c56a8a7d16ce0dac08c807b16be14ac3998f1906461ffc3ec834f233624d406383a52236057c08c818101a21acc5ac4cfd80f63326386915693270d1c3b149358f1e0ea42b1828f21d605ea421c3730d661e4a3f6c51f032d05062b983690a56000c0cd8141126a29d453d8a8114ba45f430b84d10ace3c7438688bb117a22fc7ba814718e6221c3a3873d0a121cac1e4815f0e960c540c0875f10a6210c064864f0fd90506001819b06d214ac840814115a62d14788807b0c2e22ec45f8f75110e200c18e84150a0a0d3c39e870506de0a6c67e4141800614ac1b4908103363c7445f888710063fbc191814116962b340018f1d117e221c4018fef028222f445d85670e1a0dbc899915500820d3c4c988c70fbe3dd426885730232057c0c08cc9018e03441d29121168542068408b45165643c603d86171a59420678e88bf110e200c7f7908102822d2a840c88722162c9403d8f189f0707ac017495d859a0b4c15781cd12ba00ba66dc6af1fc10da6001836919b614447c15045a0922cb27c1c37320893a8645f88871c421c147c14cdb86d2144c28880030646336c53e8b5f16ce066c56a90811d422cb2840c1190e1a15bc8c54cdb800614ac19183690006066c289851119b629ec52e8ea120ff1f345384cdb8006144c2888cdb1d430dbc88c4cdb80063a845958f11117e221c7918705069e336a750c00303363c7445f888700063a848bf8ad89d433c7445d8f751d42057c1b3909c9d43046478e88bd18e622ec7ba856716621c348c9436986d23a84001507983c2087279fc61f0c4a1702750cea11352269479f4ea19d4224cc49b8f3e9d433a8483c89a1133e3cfa83ccf1d117e221c7c1d0491e46261c4c48f3f86e63bfe71083550ea21e6c3bd85df208a41fc3c84ea18e0a38863cd875106aa1de24c7c5df0c7217021b4c00306460da453d819b15a604645af8f11117a31cc45d8f7516c615ac295898f0e96057c3af81810cb2031c0688b4f1e7e2d5a4c7c34f16be3c44382898f19b63bfc595498f8e0a0d3c0cd8ad316be3c4445d8f75074a0e6c4c78b2b19fb04644cf89a105a60b340e782b102be060406380d103c20a344388b5686d3000c295832306d22a045b38f1d117e221c45d8f7503362b647508e211f0604641b787330f26057c0c080d119f93e0e7918b309c43066c56c83a507363c8c7108b309d430d3c5b38f1d11763dd43828cdb16623a8477fc36f167d3a860cd8ad9074a0e6c710c11902be060406380d103c20a3467ec6b316b9336e14d898f917e221c188872b2126184475343698ade1344001852b0646101c1b4893514fa066c1a785731e3a297445e88c71e8e1f7c3e68a71131e1c340af84e509d20104664cc7306de1ccc1d4878f051e1d242b1817b0ebe220405786590caa193c07983cf01920344432886c931f000c0cd8a5d0f9a29c478e88bd1e8e15cc2b784d1074a0e6c386815f09ca13a402088bb1eea33240c08507131d332606380d1224229e259ec6b30519266e456847b079d20c645d8f7521a91f360908f1d11763dd40af914486d3000c295832323560da41a787cd06d620c41d448978e661ab459c48318536000a3e6c0030e1a066c56a81190ade0e941cd88971062042c08487cc90a300544ae47cd8e663e9c4d289a90ade1f34308861f0c4a3f843ca868b10a22d4432c86bf199223ca428c003069e26944d4885119fa20043ed80ef015e3e4c04483d91031214606380d123511f363998fa700060d3c4d289a90ade1f34272889b11423dd43ed81e1060e088c8cd812f0112336c01747cd8e663e9c001834f134a268c4d4856f13361ff44008c730fb61f348b68b508f9b0f043e6885093370f043998fa7134a268c4d486b513361a145a88659167a02247a590b1005e33f466dc0c701a22d641fd9078999331cc8b64b3d967a33224cdc7cd19f9225e001819b15aa1c341d2839b0ade225c274889b1e8e242c0a38f7500e61ccc4d289a9221e184430f86250e7a3f840f085050f2a0bfc86482b110e22d623dfc0110f7e229244bc0730006066c56a81190e1a0e6c39989a5135215bc09e8cdb09ca0f0444b899b0c22187c312890912223f847ba815f11ee1e540c0868b2101336e399800307363e9c1a789a513523d1c44f890b124245b44cd8b5107b23d2c4ae90f09333002c0a2495d81723e4a1b4d1ab0ade000c29583231e3a22f445f88c71e8e31cc44387df12ba1c3427284e907820104084899919b6000c1a7836f0e663e9c1b44cdb80e604f475687470e821844392843b0a3a0dbc3c9830704d22cf24cccf1d11763dd4001815f213a0d3c1af8b3e92bb3c7446387df117e221c45e8c73235615bc001852b06460e741cd89990e661c348aa9133078201040848fa713360da61da84070006066c4ae874b0ebe) (ReplayFast.packedGroup 6 0x71c15082248ecf27bc1e189fa89d30c4c91344618ade118427447618ec215243b351338a5e44ca96bc31106794b5630890789e8b3d140c252d3a1f6061a968c0d1030d3f2e02685e11f954b3e03980f69ee306b47b852cd81fe00cc37a87bca59706b401a85cb1ee20fb478552c9834e05da963c1fd060d4b16482810ca5873c2c960c7c9101d4afe2d881ef005d4af6032806105114aee05b802e9f0708ac7c152b995e20f0c57546d390661b4c78552b78c6608a2852c119214945b631a916ca56b18b432e52b3838e0942958c3ed25354abe0f2821ca2530ccc89452ad80ae4a5a955c2db0fd14aa604a8228a54f015c0ee52a5890247a2951c14d034d4a8631a8228a407172c35d85ed240606fa94fc6bb253b17b430c529b80b64a5a94cc05b03b54a5e2fb81daa52b1ad493852938cd6170283cc31920f14a4620384c4a51f016c2f981daa51b22c440d528b80c20392944c6d304510b9e2a0859085cb0b9c28482e4a50f00d478552858b9e4a047c3865ca50717b42e59203250300ec785527f884e3e7293ec5970b36197293dc093045149e60d0817ca4ef034493ad0fb030949ce5168a2b005d49c631c867ea4df10b42ed804907d52cce2938b32a4db14b4915526b8a5a160a7dac5c51f69469627b85070afe3d140c1450389fa140c3a691a4a4d3030c0bd52678a66185c8a352658092176c21683e89bcb18fc2f182390d0537866f28d8f0d7a3782931c75106aa1e6c80a522d8a5e48b42c1526191ee2302916d22d1181497e2038628a4bb17842f2877ea4b7132421a52598ea21dea928c29b24a1495e30b8a1ca4ab00840119028a4a31e6c1aa9250a4a70a841d44e3d866238f2928c3230751493e3ef88c6a49b12c42c64d7d867635f28d5d1ab0e8900ae015802d2051492e29c8590a49310d410c8436a48f14447e352458f221e4c3988fe081bf15a42bf40d981be0364017524381d6344a920c273043d48fe298807b0b063fc40de523d917e3c3a91dc3b70be20fe491cc8d90c3148de26286f18de2127c3745175a2ea186291ac1b50366087a919c04f09dd48c681485c10d5e1e327f4c77b1fd21de2911c887244544162979105200948be0d681b105d548b647b86c0a37b46f445e522b8ad615fa914c7e70225153640088950ffe15dc2a648a38a6e185c03d81451146105a2a6c0d107e221fc2a68492a44f14dc0a152258a6e43c2911d0c71e4548860758d22867b1cac29b90d50ffe221c19e521f83ca183a90ec6a30f261e44288873109de3f742f28fe0a437115c01752198c7a116290bc107005d48563088744a4271e7c1ba83aca42301342774fe98ea2198c7f4416b825a06540c9813102d5483e8148792a41b3c6c09681630a2604c40c9817509de0274026802ea4173f84816c78f205a1e42904c54d0886111445288ad00b20fe2903ce7101da33ca902cf0b240718644588810a4031ff486a51ff8a26147421d51fd86d243da8a8c61122a147ee2e58f0b23f30fb40ed51f79e8a3c32859d0b3067d47c60cd91f0a3eb02f4017513183aa0bb20b4c169226147ce3a083010ecd04b60968f1aa3e30d548f7c16302ed47b633e877aa3d719f424551e9893e13228f3c44309294796339877aa3c7126c3ff51e18abe1e428a6c1312299477e294853315493f963d085910a22144c7f251dd8d161e3282dc70d20b5476e35186e8a3b3221c3a251d78cb21d2c3b245958a7e13042ca51d58a6e01ec0de51d38786374a8e8c3c320b7416c27251cf8b6a1a0a8e6c16508b21592599c56d07862cca453c8a7124934460758d10a39708bc13d91c98eb21e528e3cf850f9d470e29791c2a38b030c12d51c38a5214dc55e51c18ada13a220fc42f083e14822ffc6010bfe14828dfc4a7050612928dec88308dd46ee2578486a37306bc0e051b7837e08f611e834aa36b19c433980c49fe73fcc78751b18236050a273c3c309cd46be3a091ab8ee615fa8d4c4b90b25466e150825aa32712fc2c94ccf8a7e164263bcccf18ee03b4680518b86ca048446d838ca2ff0f7417749a3934610d28bec7c10cb945b67cc8228a28b19c424251218e1a1d02887c31d167d43ae0ad90d4a18731cc3fe50b9802a0232840c29b221d20fe431883e919b020c017486d919a21b283fc0e3095924d614d8ea68283000c0d281408e871ccc7e141418282000c49a8742a08b1c144438f229dff20d43f749a7a1721e3249ac37306aa1e6c3a8877b0f2224d419186cd0751268e0248fb8926b26b44d88efe90d30efc2b248418bce1c8a3a1c0030a5605043a1836f0e6621044348a7e90831ccc001836f108221a45b248418e660dbc420886916c12106399836f033621044348ad690831ccc1b7884110d22da2420c73306de21a408c856709a215cc4d589af0e1a455478e88bb117a3dd47a38c7309d2042c084815f0e960604429875f01920344066863108ba2102434c79f1f851d0e0cd874314f629f483f8a5c8e87066c3a18ad515a62b648a990c28e8714ac2bb811910d224d45af8b67165a2d1c268856f06221cac03d870d028a1fbc3f8800b114a3d1c48984e508121d0a49ac869023214ac49a8b63168a2cac2b5807b06224342434c1190aee14ac20390451346269c5b28b5f16ce2cb4268856f06221cac3868869021604240af874b21aa1ff43ff8f471102)) (q (ReplayFast.packedGroup 6 0x7a60f48f2a932f265c7a751238e660dbc18b8fa7069e14ec8bf93031e9e071c8cd82c9016e06e48914f4f86de2d6c4d688710536446a5fecf4f1fb92cf62b8852f0afe22ec7ba89d902320dbc0af8181018e034414d81e1167a2ff24ecc5710a5e15fc26890930e1a22f463988bb0aee15c40af874b10a624d622e875e8b13300c19185710a5e15fc45d8f750b1227641a7852f0afe22fc443845b126a3c8c91187051e9f14ec89649358a5e15fc45d8f7513ba276c08c834f08b6057c477818106be031c068829b17261acc146828b03ca078c49a912d099a1c8438c84a90c92170249ac4d70a760bbc8bf83fb1fba17947a587191e9e17022c4c34f0ae214bc2bf88bf110e162455f8b990e560c4479187cb0e0a184449a4589869e15c4297857f118e1f7c45d8f7521260f342c489d9a1aa2a3a2c4d093076a44cc3ad91530212276459781c7260a0b4c22985df25b2466c03980af01ee03bc14980cd01921622601d3a718162c846018ac7277a068418f90471812116c1a7903d0a862fa49ce83c3099a372a9dec56917424eee2978ea09807302c78788bb1eea43545d0811902be23bc0c0835f018e034460193b983c20a6c59e53af9f3a13ca9d3d3af274d4ede0d982c8a75f41249d753b58a7a3f729d7c1a106aa116c80d933d864a49e40a9816502ce4cf2840c31d21014e9e9d38a6d163a15a49d7904915cd4ece6f2877d0ac61d540bd80a1046e08ba9d8c089039a086a9d7c5370afe4eac45f53a7a0924e9c5618569158614bc7508a8ea74f41249d353ad8a6e05143a280730c22088a276c77d0a7613b29d3d3a7173a43543ff93aba08a38829d3cf0f24a20d7c9d353a98e3e44b29d3c8bb274b3dd447753a39fe23c329d0d35706ae16829cfc3010e7d4e767d8817ca7370d2430653998e760e429cbc57106924bfc9cad05d071d31e629f84b518f14e4e6d6858b1d5d477639291dc8ff7057c1b187fb26fd4e4622180d103023ef4249538f8e660de40bd82c905a6158c15885df271b3e543ca538b8e0a0b4a9c4d37d1ce94dce9b98d80a6d74dac6cf53878692475c9c2d05d072548c61ab87990ea21dec7e886690cf21c5c9185383838e046c395888710723c8c174870505520b429c0ce791b22162c737537f82be0d8c81d537d9b1a162c7355371a6e2369a8a1d3751b6915262a49142919b14fc25a83fb086a10f402488cca6f7195c32888aaa6f3360c9bbce5f0b16396a9bacecf0b163afa9b9ce530b16395a0adc363023223bc0ad824ea6e33aa42c58e9aa6df14dc1898744a6db119c73250a58a6e42929b5ce8d0b163a426bacda11b3e0cac6ba5369a63e2b629b3c1e1052a071c71d843320f140663cc9018a6cb1cf49b1c3010ebd4d860db9035014200ba9afc61d0c463f829aec6a306f20a329adce8f1c660cc473d5359852a078447c822b05094d5e05e8e8186ae05f273ec167016e05e271dc319038e086a716ce2d1c763a041988eb09c5b39f471a83291c5939f619d832b1cf94d560688af0a6a70ef426c8520a39b009426e91cca6a347fc48e8224a69f4b9c29e934da27e3f727b1c5131ec54d2e12f825d060d041e0928106a693143428c81569dd7144477553478ac605d29a2c1b9036a0c129a1c43d086e4d062ed8fb8878f4b9c29e8fdd0bca0fa44879211078e054a99fc16702ca0c9c0a9933d808a4cca99dc16503720acc2dd8f4aa673150c973842702a94cde268856d11012276299857107861c3444e840e8e7f1cfc27c8746a27715b42948617078644ec3a3533582be4632230c52908c144661bc873302560c8488c533382e203140e3933185a60b2437e82b2a65f05dc0ba835701894cb606d8f40a657258c4b2802ea653260c4c2802ea64f04a40408154a2cb022c48b4f3586b63cd48b2817ca64b16442888fb29e771a9479d53238886196430b9146a64314fc25a858ea63f196456b531d8ae20f0c82d531b8e0a4c528a3c5330ae21c341e19147111211a2855c5710e1a0f0c7be90ab09c94c66287858ea62f0d5c74553158a723f728ebc57123ad472e05391caa2af14dc8ab50058a5a4012696c5371a5944062969100a5b718fc96d52d986464b6295fc1b5257d45562e581bea12714948aa47cb8a6e424a0dec53703791bde26986f6889b0ee422643b7876e1f2a1fcc3b707f1477e29b91de838306ac0e04fe58a7213ba173c1a305cd067e0cf8fe4a6270aa41a1822704ae0aec12a53119fbe061290dc4ab0952100c90d530f82c606640bb530d8afa230447b86c4a6170a9c984c79f07511ede26b87b6a60f0fc424844a19eea15dc3a58c1102be140442940a98aca02a4250481f8332207a982c2d305921bf43915303877613ba980c44322ed4bfe1a491d69fab3f541c083831b014bf61b99250932f265c32c89b0a5f70c941d352f98186122a784c6590e1a3c22851c3bb077e428a97bc5391fa54bd63868f04875f0dcc1d752f387764b9a230c70d08c14bc638f8f349ddf3bbc73486b91de14bbe2b18176a5db185c4a35257a4ae294a975c3bb077a150c21d4f258a860eec1de86271e494ba626c83bd25bb1ccc96e514587760efc8a252e78a7a13ba972c75125c70efc26c81630ac946f62b48443237a3c72970c3bb077e19c424552df877e0ef47f352dd825614821b4c36903054b6e11a8682a5b3) (ReplayFast.packedGroup 6 0x4ccc9fec36f27f70a5c1d35333a6ae059c0b2933302f94fe60bb816702fa1a14062917f099a375a9fbc7330f2a1d649a381e103860a1a9fac37f0d6a44b43d4c1a50f520d3c191829f07614cd62bb9334a7e714a42998bde875f1e7c1d75363a6c61d029f8c0a101894fbe7d3802ea7db193412b53eb8e1a34ea9d7cf91275d4fa62ef8722a7cf0c44395888710723c8c174870505520b329f2c40309594f8e308807325b14f861ca8dbaa7bf0fec3db53dd87e24e429edc2d3038e2cb291cc0e1005d01662f8805907f30fe491c50278b4e0aca3f1c6e90d4a13121e6c839204d0ede26891c109ca229407f83cd00be17ec08687e3076d4f6612980c4a17f42fc11253d780f62f8a9eac07b17054f4e27e8492a7a31e7c6f54f3b896e3cea984c2a526114f3e18b930986de4c22896d12d09e14f361a781c7055e06dc12953cb8cca170285fd0bf01194f260b290b0940b281416953c78e0a3d229e2c36b074d3e0e1468f8305154eee31393a9838e41e2840c07321011d0e1b7879f0e85408e1859022a4130dcc1d5512d869e43a61b98323261528160e3814089e313c45028fbf178e418c2b4837b16ea1cac297857f117e221c0cc816320362f2c89687410616207c8b2853d17563d245e14fbf824e3292504c2a10189281627891a5178e2a745028bab141248fc5ba4a098ad22eac03d8a0900053c561ad93a8941304cc297857f118e1f7c0b1835702f602bc87480ee940b13c48d28bc7153a3efc5ba811b06221cac203852f0ad215cc5028a0902c615fc45d88bd117e3fcc441888721a21f2c79185c70e0a3e445e184d122a61c2427188a5179617c41ad920902f602bc78a530786f60fda7dfc4f1234a4c1c5e184d722fe14ec0b190b11416281c001835702f602dc01787331f7d4c1e2788133234a2f1c2978569153a058c22d930717960d6c0bd80af0afe231c3ef837b032e031c04e80ef06324eec38282d32787012c0e380c4a77701cc5e3852f0afe22fc44388bd1e8e232c27283c1027a1d0439f87250c2210e43a891e90f294c1e27891a50eb61eac38684df02662f1c2978569153a058c22d857f212622f445f88c7078231cc44387df2266000c1ab93070e821cfc39285090c224344039837b0f2610e48f48196a60f1d6c185813d038e114c3a5875f08ce03dc14790789fe7046c7f951a5833616260b1834f02ed140e4ed89dd005d13c62c48bc715ea140c9dd93c5260e1c149e18589178e140c2788bcb15ea4eec9e293070e0a14bc2b48bab0afe22fc401845b07860d6c18d82d31f3a13349d98eb51d2e057c71f873b0656469420753078a5e15a45d5812b08b64c1a9e2c589178e2bd428184f117964f149dd513d887644f421c53c58a8604ac5058a0706b60c6c0ac808701023d2c7c990b125774aec00153c3a76a2f0a9ddcb751d4314bc2b48ea099b7031c25644f18a0616245e3852f0ad22bd422d875b0f5644b466d8b75025613c45d593079e922f0c29e934f121e2766190815889e3150c0958a0b140e1ccc0af89d909ae4b9c7ee87b7216a17941f783fd177a3f8406884f093b327645e1512d8e1a44b429e8bc2a25b1c143868fdd1785336e2c48bc70ad22bd49dd8bc68a0716245e38af5153a336c5e5912d16ea3c3c45d81471eea22f43a8873311de0d7c3ca868b0d662ef42218503260e2f0c8b38baa8a071d443998f7511de0d7c3ca86af06b614bc5058a070a061c14381877d23eb3c9c00145039e8e15a48e084e50212042c1e581471eea04642b48573140a28243a8873302be23bc0c0835f0f2a1a2c3598bbd0886034c06a8faf266e140c00883f50e9e181a896c589153a2bd45e388311e1d336e2c48af5178e1d6c3d58f0f11763dd486a8b7508b6336c382870d17860c645fe905986ae000a66dcf0f11763dd486a8b751416281c22d873319b61d2c4ec88ef10262f0c1af83470f261e3c18c912d0d521abc3ab905899b73c3c45d8f7521aa2dd45058a070e6627644778bc306be0bbc3c9878f07b6336a2c4d1f50b1140460d09010a74f1ccc1b7812b063e06849638152a3eb06841a7832502a63bac8fa812b06de4b1a9b4c3c31dcd4b1e96383a6a3eb0d3c93c81a108b64cfc0bb493598e63d1c2b885290e1a139449a93369e930f0c7a44c038a7a0f1c0bb93271e9516262c48a6d23ea2b9c58e8c030a6e15c42bf88bd18e61d2c399836f062e0d3c4c0897f0ae21d6c22d93a716322ff43829368a74f31cc2b8875b0e1a4da63af864d055e4da28facb1d14da300c2b8845b069e14dc2bf9153117e2c644438f230e0a0c8c5fe45898b12300c9d391f4a7831acc9dfc7950abe4ef625484ad07f613329d3c73306de0c5c1a78a5114a61d6c22d8b65273b0abc0e382d32393177c93891c90cfd47d65618b9d22470c44395834f023214dc86a83670ffe221c41c874105d21c1415483230599265e2b28641132d3d3e03d8c6e967b0f0427949978d6611622c4c5891806265c22d895712aa15c4297857f117a31cc18b834f06de1ccc3a589d9157e2ff4382875f0c9a29fc157c317069e0a840e38fa70592094c8cd82af014247d24cbcb3d08b60d3c18b8bfd0e0a04642b8852f0afe22f463988bb1eea057c3a581810ebe031c068864d0e660dbc1a7831717fa1c643908fa72246265c15081c7233602f404692d91c76))))) (q (q (q (ReplayFast.packedGroup 6 0xc1b3872b0232088c22d835721aa43d43ff83cd0e0a1c345e093af05a1510e111944182fe1ccc1bc90510ac6000c1ab92c8a0a31e3c8288794a87f1c6c33c877c8eef1d4484d87970cc61dda8f2c7510f2e4792a1ec1a7099236fa8ecc77b0ef21c5479347c38d7e1f0c47a850523b15056221814710a613f47d753f78e660a7435193f725de1e5299ec3631781427e1b18a9a9dd7158c0bd439986264e6a111c45b044606841cc8fc9069e4cf47894a098b4650523d2c5a90b6218a21ccc2230342116c5048355203649e499f845b064a50f43d281a120360d5493c90111dd604ac9638399213d50f61aa81a1076249e40a98177269201142b191a304921dea84fc1a102a60114045807f213e16ce2d585b3036a06cc314821ca13f116c266816702ca00bc2d485b124ae18a46ea4a09869e427c11181a108b60c948088a0924f150ee28e9180a74f12b436884a694134e9c8188a090412409a504c045004a2822813d305204e0b22a1cc12b060d50de092802e926b15dc0af874b126950d6138821ca13f088c0d092f30a7a116c84f845b286a088a84fd17f264e0d3c0bb8325213e300c99d93b6a86b06841e34223a412088aa09c32328251e9e191829b0f4d41f630b907ca86701ec64c48a990fe22a2a18d25d07c91e9e0d283550f4e0ec2111c32325fa088a9e2d3b126b14d6e0b282b2855f06bc0d883448447088c157834f0e0a2cfc5b342af84460dfc89682af069e2b1452b90f5173e0a6c35a837f08b64f140a081c706de4d6ca0382d2a85f01340bd50f389e63e44a0090f2a85b13cc7c8817d2802431285fd0bf01060892157c32308b60abc3828bfd869e2ff2157d427055d50ae29c8fdd227e3f92a13c1a50f42492a999c427121e0fa28e7c5a7239d38ce31f822e94ab06cc0db825088e3089479f8f2a88db11b42a38470855f0c8c1bf912d0446116c1a7942714ae29545628e33266643d41578b9ea1eb3c8c87a90d4a6b70a849ad533388b60d3ca138b669c670d3ca138bfd0e421ad426b86850cfe18f431f863b0aca38cc99954298c2e3bcaa13c71f17f93cae112821b0c063caa88fc425223d410e2949042a4130d3c19181a524115096191941ea847071c8cd54218bc218f433f541f85360e9aa0ec5331ff1506e02185d515960f42a0cc63f0cfd505e2eb8629282b16b433f52439932490c6c9541385420ec20f4c21b03d20892a01c1e3043d4fd606884929bcf19646f352098f4248229e1c24d0d09088e191822299ef16942da8722872b14a429b8abe84470e54111829b034a1d6c1a783a702ee059c0b2845b02fa4f0c502d30508a60b2410e85a705f20aca1cac323072a33dc1118a049cf7090c3424a05869e0dfc5024b3f838e0b4a1caccf706fe44b432c822327ea1d6c22d9407069e2cfc1d183951d9e500c76f4b3f869e0dfc8968e7b167d50460db930504b616a405080bd20af4f2439993ee9cf70dfc9fa8223225a33dc3ad834f074a050422d94070e0a19642b881c708a6096c12992d9043a02bc05e807303c209cc13a90bf0e961d7c48d89251eea22343ee90d520ae11bc5c8844107f612b267bc32308b615c49fa822306fe44b432c94112826470ca0a8abd09a21c343a58b370ebe249444784e508be33dca0b8e7b14fa0904169541786a629f2a0acde70e1a29245258da706222e5c5af82af86de1ccc15754138eb61a141a9817d1aba40c2a08c37f225a0d3c382829b1cf5503e11993f09cf719642b88e7b074d50362f2940b809a3ee2a03d3ff27d1088ea038222a813046481954078a723f747f285e5034a1a2422d834f02fa05dc90890c502ce109c21292d90189501632c874b05fb15c423890ad0ebd0bee17e82fb0a41088e1918222a8070ae41948e88a7f30b149d7422384460d3c1bf912d08b62ff459fc7050cb215c473d8b3ea79b1ccc3c94e7b86be0dbc3a5875f12363dd447790d515192cde3a59335166d38ce0b6829725653576124868484470c8c1bf912d069e4fd49fc839b074a116c26b8bfd0e42500c71982231aba071c12d4d5d8cb2116c5fe84d70e0a1c8438c940304463574057816d016e02f473d535b8e664f3273dc1b70cb215c40af874b0ebe246c4928f75111a435473d89d7151a04647ca822d0302170406381e5051939ee0db84d708b64f24238846f0782110422182ef09de1594266850f0eb21e0c2528a3f03e1357612982bf1c59088e22d8bfd0e3219642b88e7b036e4d6c0bd856302ca059c11785b70c8a1e54288873309de0acc16481cd1f3a3e4c0f18083044610940028d5d027a29f29adc4d702da3a6a73dc7051cf629f41888b2c9cf71d2c73d90c30ebd3a6e7bf80a10aca3a4e3ac822e9cf7057c53e81190302031c0f082849c67116c5fe87050e421c6432c8e331d263a3c74d825b057e0ca473d4e9b88b62ff438287210e32196471984df1d364d6c6a782c91bee0acc01f80f902261f9c40687ae9d37116c5fe87331d364d6e15f823726b53a6e05e80b708b6135c16481b91d36133426482ef0a7642d41dd88f89c6719647498e8f0ae229f429b89a5135238cc3a5817b26c6158c392938c9c67116c1958e331d364fc48bf84cca8071d6c342867f0eb218f431f856502da4acaa00c5df0bc213ca9ffc5a70b6a19fa9fcc34f06fe44b432c93f50eb6116c0bb93f92667) (q (ReplayFast.packedGroup 6 0x1e747e14221823208845068a1102be11845e2856d10ea2efc068939107ea32ac0c085050e9e1d343ff888700060d5c0e383cd0e1e181c408884f037e0d2c7008d650b1637f21e6c2950a6e43d439e83cd16ed21d629b846102be2f1443a8bad1a5e14fc22d84b507f6000c4518705119a0d5c0e382d302320c2c18c814521d62dda466c35700e64d0c21e8017017a07447b482d10632085415993ff04b5228e1ab83fb096a14fc5078a1321ea2ddc18c81c71146020c0448f4b02f642c422980b71199228e229843c90f33ddc07948758ada046429b93dd00f60f0c5df8ca91796185c451911d0616000c38287f186ae2cfa230c11902be283c509853709ae4c547f285390e0a0f0487a8b770e6611848bf8d2f28a22f2c5df844301a24e440c083ef0a0a1ff43ff88011eaa220c44388950fb604d439e84950c221a2c35b86bb08da03d41bc80af00e61e4c81a858b0879118638290f516ee04640af845b175a3e7489f804906324f745df8ca91e560a540014221844221d46978571023214dc0af874b195621e4268870d126a43d43fe87d711de06041af80c7019203343f8830b1e7a2ef45b789f313ee196439981e108c22cdc3af8307027a249444784e508be03dc14793b126b2000a3f8c9350fe2242c38684d10ae2046429b9139028a1cfc3a08109021601cc30887290e4e31e45de89f113ea196430a8011166e11143034879823215c43a5815f195634bc5dc8bc30cb221e43fe87ff18e6221c7f791d70ebe000c1a38705038e429418582d2a14b14dc0a2807318f20b4c30883190f962dc243cc15f023206040638f3c90eb15c408c815f0e96000c43c830b062232ac85291790e1a24d43fe890b10ea23bc0c0835f018e4b545b58ba50d66078414a828ca5ab14dc03d83c3283a105c17d8b74a3130a549d4517986ae1d2c2b88537174e2f0c03d86590c2e071c9c59364a14b04642b8874b02be32ac29b8ca917722e945b7893500f60f0c0e382a310ea4b5420b48798006046429b9179195246243868ba717861fd603d8617028a429443c87f4a313046429b90f5231224d43f8814500e601ec5b5938d852a1f0a8c4cba7038a2f0a8bcc1190ae21d2c0af8cab0a6e2ee45d2893500f61fc40a24ca98f3a1a8425c91a91eb6163217ec1e1053a4d7217dc29507990be6438878c84434c547f287210e3232a4188800306ae0c2c1e083bb0e0a14e426b85710232057c3a5822122fe34bc65582f913722dd45b7865910e212d417e9169015e42da17cc1190ae2057c3a58cab05f6196417c4cab8aee32aa17dc7330e96057c2b881190ebe246c4918f7511ee23bc0c0835f01a20be417e80af01d205ec8a5856323110be66978a0728a22ef2110c3571fca0eec98a87190e4214e426b845b1f3a44fc86282c90032005c487817b0566158c3999459271a0bec17c91790441516634d879d0f19515e14a93a924ca1f0aa2ac7330f1932a698a8fe500060f041dd87050a72135c2b881190a6e15dc0af874b21ea51543268659195245fc6978a0716ea51445de8cab888603449c8818109fa22043fe4ca986ae3f9498a87210a72116c7ce913f218a4d5c487825b05322eac5ba807b063232ac2c58ca8a8ab15c408c875f123624947ba800b0302051407382fca8a7110c59b54518e6642d41fd84b5026a23e42c68f4b08ae15943c184a4a6cb1d7c9b289250a0a21ec20a544f818e3ce2a26c7830ac9071629b807b0c2e05140e2873ea8831ccc1bc8792a5931ee43f3810ca13f1cac18787408557088c1558a9b213e057ca20835725922a341878121289a2b148f28ac3052240eaa26c22305562a6c964944b951a50f61878c9ca59351041ab82230556427c0bf845b0e660de4964875123ca1e54359943ca5930d5c9645441855629f2315c30f0242191a1e6c61127510aae1e6835b28820aac31591e506c60c4c08c937f18221ffc9c18291173951061558363079a0c4ca20811926fe0a445b254418ea214dc3cb909b1fa21c943828741274a242285dc35b217538ee33189a68c570f341558e3b0c554eb63be87031e4d38ee189811926fe0a3c0ad80730f87078471d462b8ea20de439987950d161acc189811926fe30445ac828f0ffe2004221831903c2221c7f78895275a141424843cda8820aac1898363079a1f0c315544185560c4c111817f079a0de439992c9a0a2158c964525b85a6177c98248ab8e1a1d8a3e1c31302324e6c6088b9f27061ffa315d39b16cd0f361a3860c8557046411182ab06222dcc1e6815f0ea20de439987950d161acc5dd80d103023ef48f343cd84460aac188944116e50aae1e6835b0446280c50089fd13fe046429b845b0f8623bc3ff88010ea251244438fef10722254278814524b62dcc39590f50f960bb417487050c26185402b81db05520aac3be881505a2071c0e788ab0c561a0a92dc75106f21ccc92d87950e8a1a2c35985051f5e2eeaa24c75121771e5c85d909aa16f15840bd49a78ea20d6c3cb90b7134e3f423e1c22306b6280c4ff835f06ce3f8c3a88b7309e21ccc3ca868b0d662eec221925b0f8619343be94478e3a510e38b8f94a4b71d4439987950d663f8c278835b140627fc22d86110c2e2ea40f08319060e0bfc289851d05623e5438e877d0bc2496a1e6c2231792510c1e68b72a88b1c847ee43cd8446) (ReplayFast.packedGroup 6 0x110c0688ffb061e2a440af8363030a1ff44009337112a1d2484b91e68ff71fec185830f1522057c1b18f5f155612d4359874f0abe45a27afca8106ae071c7af8185018e1acc14a837922353d7e1e187ff2716499a3fdc2910ff63ddc30b80c71e7a2aaa554c2e1044203543b08ac7052225644ad845b15522aec068903906160c3c54893151fca1ccc38c815f06c63d7c0c29311150220041a381c70fb603cc057938f11d140e655d80d1158e3fee1488f7782be0d8c81c8184955314e426b822101aa1d84170895912b6116c554830b061e2a4498a8fe50e663d7c8bf94509ebf0d8c1e087050a722b1c1488aab1f3a44fc480861724ce243c3ff885911ea3cac608838f0d8a045c1a3864d269609645404aa98a72135c170822101aa1d84563829112b2256c554917f28a22a4471dc12126fd2aa6170822101aa1d84563829115562a9630b87fa913b14fc25a858c8ec30b8406a8221195234bc55d8aab02be0d8c0689183166913d612982510c9a423226ac73306f20d2a1dcc4e511423d1c7ab890b2205035617082210772135406a870d1a5e1d8455f40d585c2088427a80d5113922b67af874089ab1354170822109ea22761b18dfd15720a449cb47bb86920d8c7be905d07191a36324845889fb0a441c944f59a5e0ee226ad31b01ab0ee4170857102be0d8c7be891b1eea035425044d392123dd478b40d58882513c0c240d38cb2110c2b8857702be1d2c7be8b371236249449084f509fa13fc26984d5028e505444688870e7a124c347868d08d211bc30a80d301aa22b401e87ba87730b8411083b9113a2a945548e3a9def03343d64aa986c60d2449a8857071e32a41488aa8913b477c44e8d0d0e1a37f455b4d0d8ae234347be489da3be42ac157865919522afa1dcc2e104420ee444e8e3b954637f606884430ae215dc0af83630e96061465587fd0a0222026dec887196922762998571113a3436157834906c6057c2b8891b124a249c7ba84a110f6217c608818508ba0e3c28388f381d610421dcc2e104420ee43b08ca915511d86148874786c64e5a1dcc2e107724c6c14886590c2e1b1447a888711f621ec4798c73110623c47ba85330ae21d843af941d0e8e15542a480e7070206121dcc2210ae2116c0af836306921d2c157864d19524c6c53f8f7d1fca0d5c48d8f9d1202211412c822706810abe3a5834906c6057c2b88765123624944938f75108a1284446885f03060614157834107721114223838f023a047c074822908da20841e287b493472484443891b1eea1cf42848c1092470f047f2489da6363df2170c221153e15c41708a9d0cb2268c54c84d10e1a2274a298a96913b088454f82e1153a22744d18a990e1a134432c8571166e1acc49149a384422a7c1708a9d0cb215c44d18a9708860344686891b028e4f4c99a49a384422a7c1708a9d113a45fc26b853f0cb215c44a0894328a22a0c68690c321a9248e2208443152e12d48b4489d84422a7c1708a9d0cb215c454985330c2e248c54c932307861c3444e9147152e499c88e83ef0a0e154c22087ff11ea3bda491c221153e0b8454e8a930c2e000c32c857108b6343448d89231eea23dc35f868b1346435454149a38e9e158c1ab89a285c308841708a9e966b110c59a42e19a5e1d2c0af82210ae215dc5498ca9152e110c06883f10926224444c82e1110134363a5931b0ebd33f62718dbc942314fc1fd84b5086d1f0e14c87c2941b220c6398d0c93eb4d0c026843693e3071c00149a382f6240629c92112855233618c937285f332f48ec422185f20c4c08c937f0522046417c8c110ffe221c3fe888302b601cc189937f0c1a0d1c0af82210a6e233429f906d01da1e643a8858d1fa21dec25a87050e3a1c5c32687410e7e11b439285050c220f043c69391087618e45208a431201233617c8313023230443ff888702b601cc9bf828f0c1a0d1c0af82210a6e01ec3cc87511fa21c1487a87410e4a14143c6939119fa47943e18b8090eb12d41fd853f134631e217cc2210232057c43a831106b646843cc87510ef21dec38b82f9119a14fc2c684b5233e2dbc4dc89bb088603447fd873123e923363cc87510ef21c141888537233e2dac5b8861700f60f0c2b6911c85f30d6c3cc87510ef21c5c38e877b05f223e422180d127ba3fec466873320da2dd247cc751177a27cc4fb90ba85f332a45ba8a0b140e1ccc17c48e9838e0a5483c8253045a3cfa43ac15f0442046429b87990ea23f44382871d0e2e23a487a88f90a7e163425a887501a24e440c0850523c523e635a845b038a27a44f38b6b0e660c643c68e9d10e2131a474c7990ea23f44382835b0ef6046429b90f511d2051403d88cd20da467c5ba48e98a6e1fbc3e28f75122a23bc3a0835f0e4a4062466c9e913ce38ec5d54875a33e2dba34cc8e90d310cf644388030e8e42142074221844221d4189811906c61834608937f02b60d1c3fe87ff051e01cc4418f47110e3fbc913833d05222da43e193831741228e1488be8867b057c22d8d2f19520cf49eb856d1146138c076807b1e862f72451c56d023214dc3a084e50a0a0f0c9c88bdc867b34bc98a8fe50a720cf4a22942b0e320eec9ea90c500321ccc0bd856328b121d61cc8220909f21641c8474f8e6642523a6c73306f23f0a230c0b711f10f360688c7c8697))) (q (ReplayFast.packedGroup 6 0x163c11189d113aa44ec32c877693ab14a45ba872b126a40ba4e8c0d5002e068c1db82e70f3a1e641118bcb2276227e8b28bac8eef1d2c59b936308861cac5b784b516d50ede06a8017076e3f24187830b05ce1e642a081a302ae045c0948777182224d43fe477793c227949d08b30876f005c06a82e70f3a1e642a081a3134e0edc382870d0eee0a4440ed37f022e46023bbc36302be2e840908647068e2da434cc327167d0ede4d3801701aa0b9c3ce87990ada04dc1db8f3d0f76154e1488ba0802f035400b881d0e0a4ed42a98699061e44645cb469981aa207438293b50d32154c5ef8017154a30143bb8c07113e32745cb4777949629243bb489f8aa6035440e8705276a088c99e8017180e0c6c1a48379262e2d7a2a9c81d0e0a005c386855306160c3c4d38b9f06b64f6a2a9c81d0e1a15b43828699002e116c4d38363113e1cac09089d10786154c17482a913aa1d441ad8fd105a21e5c7ce93b3099a3ad41988e3e93ab057c323834719b5274650e8a1b17ce4dfc3bb829117c9227e5bf89d713a62e7c3a88aa521762e722a9c12106ca20dc41d883511061ecc42a90f7030e0e442a980e908d5207634c801701aa04dc22d881d0e560c3c1b283b7113e14cc45687410522242448a911d1eea217c87b838d02ba0d1c84a489f861e2f7c64e908f17cd0ede1b2830f0e5614a42b691d1076d207634c801701aa269c5bf8533103a2e5c686908f173d20764d3869916fe274c4eb80170ada0f0c87583b9113e185c4908b9d220620724d3d11901a91a6600b80d508b628147bb830f216a3ddc18580d5002e2814187808b1e9a045c60f8f2113a6275c4ea89d10a8630443fe87ff10023d1c63988870fb623dc40e908f134e2e5c5ce852921d60a441e090b108760344308873d0d861b1439487270ca24dec34c50eb8a5215b427250b1878210ec3088627173a46440794f77940a005c06a845b216242d40908705276a3ddc5258a49193a4dfc60382910eee30127bbc705276a14a404583271eee3d3285ac705276a275c4e98b9701161c345cf8f21064e1d441ad89a71e9a0b4c3be82cd024a071c8e782b2a16343ac06a8137002e101c5028363216a0edc1478291223a423c64e8b671816022c19390b0a23b292c5248c05193a301c881c751217543ae79e8016876f048439585770a5215b43a0890912163dd441a8f47076e061a85acf3d01160a3c1488327165a2e74858c1c70c4e0892855c74f214b1c0c169877d0bc63e5279ecf3d09f64dfa79ec3631e79425e1ad8b3ea12b4b9ca17934ea11b338c65180e71a353d7e08b8f4c9e7b4dfc28488ac99b70b440e38b66940b0e5406a4a0182424b42059c23727e1005e11180d5002e0d6c50189ff0166116c3a890bb14021c1404583271e9a0b4c28c8129039a071c8d18f929403088c06a80b3002e0d6c5008b730e56423c5e0856d0a52150c22d808b21aa1ff43ff8f47110e139439e83c10c2244f21dbc2ed05d203441db4a01940627fc09593c906363d344fec08701024aec7c940b3802e088c50189ff01aa2ea48478bc1078615b41ad875b08b61d4485d84f1099a185c1dc87050e1e000c3be8f5f0cf20f9200bc2231792035400b89fd16e602cc5e08935240102ce2a18fdd0e321c14a22917f09ae04842b88a0313fe057c3a590d519561ff44008bbb18e622541fd88710ebe19645e388c9096e115422b84ab20523e5ca1b80b293fb035400b8223140627fc09593c906363d3404380811e9600bc82c8003016e05ea4c9cf3d25cd02ce26b87b7216a0fbc4488bba802f088c5e48571140227f406a81370aee116c5d48533140a2dcc3958121002e2f0426883c30e1a02cc27283b91776226c30b88a5178e0fbc350849b9eea04840af8367266a06242208cda802f2dcc3958ba90a664b9c29e8fdd269e3e743828719002e43544c987ff0616126a4c9c74b21aa0acc3fe82c918e6264a83ec53d269e3fae4878158940b088c06a8ba90a662f242b8845b1fd62f041e1870d09ca0ee444f861712422f1c1118bc917821c3406a831b279215c43a587630ebe000c1a3864d038e0a8c1298a0528213fae29e934f121e0aaa7bbc121061e1cac86a937f0ffe0a3c443921526a13cf6095873306361edc20e8f4c9d7317841f243b98a660ee24ecc35d23c9251639591f2903b0b845cf44e787863ae21cac12b01160c847a642e18ae23df2155c12b13b1035611182ab0442035440e82e109ce0e54187919f127624fc9188a70872b25143cc8751233e0e541488f7726fe031c068812115123cf45424395872a2a3c7e8872b1fd643524a2c75120da251c4a290ba89cf0354170881d0442139a81cc7051159139e20387990ea2116c83e830f2072467c5478a8b06b63f44a18871d09cd421638e87170b8141f6552907d12ae25549188a7ea073467c81c507d99520d8c0af919f2072048432393dd068e479453c50398ea224ec49f90ba9ec30d947b04ffb8a6615b41e184e50e76103a552c2911549224622193f4903b03541108943128248c400144e7a0fa207431440b38ada14a426884430aee0fc41e18b351122224c4418f4710fe11ac273811d023e02cc05892c89ebf3ad40e391b71c0d2aa67e8877b0bbe510a3fdc1e1043d1d86382873c85c3468406ac2210aee0b8406a8761158e2aa456087fb1576) (q (ReplayFast.packedGroup 6 0x31c8c084150a1e185c35984ab17423d04259932e8e8f0d8c0af852f02221d1c1a3883b218743ec86a483b8a5e04444f089e516624d5c4ea8b8d180615a45cd857f06d222fc28488870e821c1434c474786c6057c297838d0e8e233c3828567107542d6297811121f641961b1815f1e2e23bc548505786f23d84305874905520cfa828ca8106f20a546c2502f83c24d7243cc8790309369e1b18a498a5e43ec477489f86c642d41bf8e810f550abe44f838c822340bc2508a4902220abc18780171712275459642af855e369ca1e8b96855f0d8c0af8349055e191c42c93b5110e1c1459b502fa23229226d3c56f1b4d1286a1e84a09ec31ccc1bc9050949329240888f610732512a7b0c4a10a5e48ac45d8f7501aa3c5c1a3815d02ed0f8639083e109e529267408a48894314bc91588bd18e622ec4228f750ad6057c1b1834909413a061bc93f6949304441bf87ab14920e641a4943d1b760d5c5384a4986fe04443d591d093ab030c74047bb86ae29fa088c1110a821eec52481110a82163c25f89d4949304442a08a490f771c342b78f7d0f76246c1858f751ec23042524c1110a823f244ea858f0962057c1a4943d149240bc5cc4a49a87a04442a0858f215e3f749798fe50e0a0f041f1847f02fa05d4161816702ca055c8a781171e96140c60889bd24ce1ffa4eac1110a82163c0888fc90af2057c1b18349287a275400b8b8693ab15047f28fdd0bca4ccc0aa8153022e2752250c74b1efa12846088341030a0cfc3b287070c62047404a8a49055940be8328b8e9eef0a441c74d3f897e163a4e8c56f03d31c347be411183d22cfc0f48399022242bc861856f0e1a27447bb902f287a34fc542502f8962057c1b18349287a3f045444f778222430c82b856f0e1a12c40af83491eed27460af902f13a1430e55f815f069240bc8615199868e05f28c5c5d51e1540be359902ea187419455b505786f20d8c6df4da78e1a1eea6cad069072534fe30b8ddb23323752088c3990d1212c429c90af02220c3c7f29315288a4c0c1e0847f0e0a1c649a3817502fa05741a3835714e234fc1488363071e4c4442c80d12315358e1bc90569a7f25548d741118d12137c7f2931508fe11f40be82c3057a0b1c6ca8d3f1b4e358c07f8111120a22da832c29101a20d8c9884f7793a20a441b1906493a32ae406883631efa430c0c241e993a207a43ce91d11eed476604f8458a3a30d8c85a41e993a207a47bbd1d1061e0c4c54349a385220e420f4c9d123b20c2c1898ab302be0d8c1a4874b1eee2a84299861703d22abc2b7870d134507a67f293150d1214e4a22933303d13dde99082911eee2ab20f4c70507822acc5508f9d24ce07a442c828f071d47664e891d1a736057c1b18349055e191c42c8887166e1c143869315155d3f7e7ef8182a16742cc60851af9f2a1d3a8c8c1e10e660de4183518ba4ce2a8a8c1c52f2455410e2b79042a2f311fc0ba514787aa4b9a89dc38b0e7d44762b78f7ca16b0de46e450b1869241963a593950ec540be2589319201d268e4d187629f830a447bbc0d126213d8608b81569e430f8497b4dfd843237523d9c72b02421eca41dc0d5071a2e6c46d93b502322a423d9c2e910763f3c3d98dfc8e8f0e3442c874711b53ad684f890912263dd47e78dfd9e2e152c2bf4dbd818605e2686c8b31021336e2b58cb58a5e46ba5f2c6a30e9d24568328914967f1e748c94b3789f632d244fc89f0c8d2a96359874e94933f041144a0181d211ba4e8c57901a5272608c818092571a94374489f90b21d1e27d8dbc867b185c2998887067a1414803445786f236b21dbc30f06262a42157c3632081088e0af836324ed06a61b28a0081ab14bc187918a802f03540d4908f01aa005c0d481a308b6034c11183c70a82068c22d92e70b1e3f742f2933302aa04a40a9870507820eec854917f0ed20b0c7a5817d140e283c05794048353088c1db80d301aa005c0d1815f1f922dc41b381210e5615042c7845b140a2e9c29981a913f227ec2a081a30b1e0b9c26383272302453c9a481530a3a04949d08085005e40d422b91a3013a1e0c25641a982fe12e45dc93550a9a0622069c0d5002e15040d1858f08b63f2415792e723423f741e392f322fe4ce4a2284270e0a42a49909327022e04940a9936106164fe43b482c302ba059c7a5817d018a16e433f8253051e034c1b2903a81a706a44f089c91256034c4ed42af81aa005c0d18fc908b6274406a801703463f241db85410b1e0b9c44f8aa50e8e0c3c5cd8b7d0cb20aba3a3c0d5002e068c17385410b1e0edc7e4889f154a035400b8fc9076e0a443a38a48954b2cdc1878b9909722a9259bc79d181232745cc4aa5973637f45c74a4997c62e6c29986170e563d824eac30b0c8d27461ad901b134f4cfc0be489f81aa281400b449b878643aa1dbc01701aa0b9c3cc85410346088c1db849b0e1a284c50780030eef453c9d0449b934e0edc00b80d505ce1e743cc856d09a215040d1858f0446116c3bb830b02ae054c9a4851d0252227c4ea86590772274450284c713ce27a43a58b37010a1d7c2208f4b123615943c1849a940b068c8b249d5940e282c9d08002913f2f2c1dc889e93a315b42688b6b166e4c842218b6e877315b41e1861707711dde4d383b7002e0354173879d0ada14a426885410346) (ReplayFast.packedGroup 6 0x6041af80c701a21d2c18a811f0ebe19645e68b85144e28a45a681e1063a464414d93c4862b1c143868314873b0c5c5fe431583420dfc1918bfd147628f45c7814123223da49ac41c986462ff208fc07b1ff100461b9852f1482160c45d8f7525fa057c00881190302031c08f844f0d6612b428d83bd0a2a10043ca87930ac60e941ce828d051606d47f08e9b025f030c33d825b0bd2122a08fc52f0b0622ec7ba815f002204640c080d1117e3fbc86a8803117a31cc08f8b9503921c340978b8f1e9e2dea0e4c56b069e1d2c3af864d27b62ca2097c7050e1a3f6c5c7411f8a5e160c45d8f7502be004408c818101a2031c1b988c111ee1ccc08f8a45148e0a6c18e81e123223e9c17f812f0c2208741a782bf12b904be14d81e1051a1a2c5238a450d7e19345ae83530186466c0e49358823f1ccc297858311763dd40af81190302031c1b98845034215e43a5811f09960a6c19181e11f4e16cc17f828d050a0aa4357822706863db41a3808d003602fc798817a823f14bc2c1874b11763dd40af81190302031c1b988c111ee21140d0837f05360c8c0f082ff051a0a14154868b044e0d0c08f861122c64ea40a0411f868e06841bf86bf0c9a458c9ed814080f313fc394872710da4cd2008c52f0b0622ec7ba90d502be0dcc45f8803110e116c0d0837f0022113c35984af023e24fc49d8a91150a185c1a780790302031c256851b07de10043c98795082a3f841d183a500e6073c79582d280f3141c2848415081e1cf43a280790ba21c3418a883f07a5047e00886b302be0dcc297858311763dd4399879307460e9488740118a5e160c45d8f7521aa22fc4018887117a31cc0a381a1025e185c81b8a89152224f449c80d107e245dc1e4907b0ad61d2c24b840f0892112c284811f023a01e43478919002217443838606a06f15e409784070996185c0af83730a5e160c46088f711763dd40d08733062e078414d91911f4e045c0c080c7051a1a2c35786bf1eda19348d3808c92970c2c8c8412f8a5e160c45d8f7521aa057c45f8887117a31cc0a381a1025e2a245488a8501a215ac3a581810a0e142424b89190e0a1c347ed8a8a923340dc39e412f82be0dcc297858311763dd40d0873327ba060406380d1129a252c551834f062e078414d8fa723220dac9d8828d0a3204bc3c18f4b12314fde18b9190948314bc2c188bb1eea43540af8a41089e06841b986b327ee2a3c08c81810536031c1a784ad0516146c28a87950ac649a474dce9b02f54fde359837302be1ccc3c983a3074a1acc887ca430302031c88d44af889e12bc8b44a418a5e160c0d08a41221d472e8e58286948314bc2c188bb1eea057c5208ab901a206049eec3171487045c8c84a4182be0dbc45d8f750232060406380d11486290418e829b03c20bfc146834f05623e540e7821d16b6175c9edc0c32845443e45d8f7502be4354547940917250dae1b5910ea7af19f40618eeb0ef54f5603d80f4a7a715a42bf88bb1eea051c9cb53b38e660dbc3c9539788864e560688f88a02b0d6c80a538f89ca0f0485bd0b7090d2a8655090f516f12fee1bf912d17f54e0e2af874ea6f7185c9864fb1864e3ec27ffc51902523ffa9b2c6b317714d8e39285090a0a1cac0c18b6d06be1e5434586b31f5e2dba9b0c75113d2279c85d4c9f8ea21e5c64f535d86f236fa9aac36716e14d462f08fb8a69b1d444fd89f921754d2e2788bb4a6871c1484f533f806a4cf62e78f0aa6730f0c518532380e6105298ec5cf037d4c6e187831315190e2e1c59006a633005c53b53179166206a988d34d09dd4b561f8926b25a322ec0a38fae96772cec42e52c99e521df295dc4550b8148564048f0aa40306e40da8308a3eb005c5505019a012144480c51e59bba1e246df51e385623cfa8efc35d1cf9474e38f877ca3a31c7c1ad942d25e1448613587949eb3103c7ac9006a1f701cc0a950f187e21042877c579002d42d62f085df1fa5419644c8805030141462f08680a0770c4400b8b6ca06b1e4c3598bbe9feb0d9c67e4f7b869e49e2798c56121de3d2a6e3c56102f136a608c8f310301350e0368f7a9a7f1c643814cfd8ad63fd263fd0d516d526de18c9190903b018401746478a5244822cac70d077111ce2b884728aa714cc98e43b798fe40d2088c5290ade1c3484f83011ef9034e67e80d30af204441db85530b2a0c3c598801713aa2e322cac5411039154e06983b70a8233f4088864706160c3c7d885950aa5191e14783b719fa0d8c0af80d302220c9c6d58da10f3a1e246d48647068e0c9c7d8854122ca453c789817d0b663d2c99f89d5136d191e1c6864710b213ec2848121110e40745d043b799fa0d8c069857902220edc83287ff1eea21541c8838d068e005c69f90af167e228c4ea853316622a048788b689a7f2e3455a938316a933f60698fc91a7e0c4c1b1811119fa0d8c8284cfd86160a3c1c3873306f207846d682ff060e0af415d85131a863f746e3907904362b049378cfc9a7f0d8c1bc83191b4116563ce8d3f0b2a492c5c68b8317360f9c8e94fb1810a054a44fc47f1f6120ee1b2812120751d1e10a8dc081a704443a380d316ce27545fc4747913e42d41b1815f0a5e04443a3830b061e27844f291651706054c039807f010a3d2c93b8b950b0622ec45f8f75100630440c281170a0e)))) (q (q (ReplayFast.packedGroup 6 0x199e29787b28057057c2978579148622ec45e8f7521aa00ac3d5934b0cce2a845bb93d30e660de481a4aa198e6057c297856b0e9624d432c875f0e0a4ed45b8873306f24f4c9b287928ccf44645b6402b8a5e290c45d8f7521aa22f4015911916ed00ae86a8c7302be1d2c5c2893500060d5c015831b17ca2a844ae856313f62adc0bd402b85320d5c2b5852f16e24f4c9da853d25ce51145b787050e321d7c32681c70cce096c12982b3218a08b4092802b27bd2e163a58b6d13de27b418d8be51542158c5d8870d10260d1c0bd8003156f02dc05e8d6295430c6c095899320f9199e1938666948b0c3c1b28390948748ac2bf8569176d290609481588ec3185c3b0486989b221a20c1c1832232219a51dc3871cc5289e08c831326fd278e148937a9083210416449df815e4b3a4e2c35d27ad19c630b86be897b19c425e84849383072c0bd495d83724eda49ec44f095121de33e877c8307060c436c52f2185219e008857902fe069a3dfcf1d25990c561ab871f062919563a5856b2456202c3b2418382fe15e400881a710da21dc32a835b0a5e0c5493487050e2e05740b282b30b0622ec45f8f75110e0d8c0c18b370616199e0e382c88cab0d6c84781370caa116c2978707165e160c45d88bd118e23047ba8f4710be23dc3df815d0ac6199c3be864d0d8a185430b836307222cac0c1873b0ace232c08e84e500820f3c08687e710cd199e2978583117a3d1c5958567130e262433348ed8ace13923dfc52f0e0e160c46387df06b605ec057875101ee03cc03980c701a223b43be82f10f7e24e626e84db056523b63828f3d06162ca460f844f225d21de436835b02fe15e400881a7211e14bc4dd89b916e2159c78e88bd1e8e21dc18a866724d121de00880028ccf1d4438287170e3a13947ca83c10396199c3b7918e90db004432a817f0af2069c29787ab10da21dc2c188c710be23b414880c306ae49a42b1816512721e3c3c6868b04f209b49f6922c92731c9439682b312720b341858363072124e62978583117e221c38289390e821c8c185904c927314bc2c188bf25ce458c1e0926709422e0a476c0110caa05fc2bc81a710da1284598487789422e82436cb7716ea1d2c001835724d221b4382870d276a2dc2436c52f245622f463988bf0ad61d7c32681cb0782499c8498b6b22c62dc241fc4e317351c1e1488b2e8cab1954355c35b193d19560bf85790022069c29786550e0e1aac3d9c30f06ca035475a87b3068e1c1415487bf864e0b32355c6ab02be0d8c93a4707a1862dda355c0c701a223b45ca465582fe15e400881a7094214bc91588bb1eea4354297922b117a31cc45d856b0e9619545b884d121261c3499a83c10ebe1104326848b0d1f030c00146558e9614bc91588bd18e615ac9da870510261d7c1a3864d0006071c14e91c48c0f022c7a645558c4e10d22a8c0d1028e3dd42aa85511f1100461a790e9002117a603d91088bcf14bc2c190d7117d13fe38284f3090611fc257cec30eba3be206dc0db247107b6142828b03da1aaa18ac67d10ee49a20e7c68b0d81072e2b0816d0915072628d8070819b218c46a407981a245c2008c1a10a5e15e400881cf02be01e42c188bb1eea43541b99251019a2a443598733277e1e4c06383a314860602066c52f0b0622ec7ba90d506e615e40e488bd0ad6072c2bc852f0b0622f445d8f750ad60c54284811718e61d2c0e490d502be06141af80cd095e24d432c875f0e0a13fc5458bfd1f220c2c8828a8489ff1ccc900831727920e74183894f14f601ac06d8f69005d12be9fb8a86862b072486a815f030606041af81cb818e03320e4c37f225a2aca066cc730e960c5454386b3126a19649df8a8b0ebe1444863407982be073c24780110a5e15e42bb811900f2072486a88ef03020d7c06380cd019249445fd8f11117622f445f8f47110e200c0e58705023e0c544f28b8d13be278c4f08b830d660a6c14683fb277e079425687250e5a115439e85c10c261c845cd84d12382042408587be8397494406384af13ca2784359829b05164efc288851b0e5a12b4255855f08aa3dfc266879120523cfc1a983a3039608942138fd324b617aa257c0c7062907267ba88bb1e2101e608c815f039e00441bf852f0af248ac67e88bb06be0d9c7ba8181018e01e489693b9171501e60af81190a5e48ac45d8f750302032406388bf1fde15ac45e8c73118223dc4018887110633f41b3835f0e96073c2478011034215e40e4811f0ebe19643278655062a2a844e089c507f601e4359829b095a1cf448c84410d7a312c99a43158e664f020e4c0c70e0a1c340e491d70cb20d1c18a868b277e146c25684410ac211bc1e4c0af02f50c5632c914b0d7e03ac8af41c9a77207245c341cf802206841bf852f0af2057c0e7912d17da2acc068811921f9073e0af81a10a5e160c45d8f7521aa0c540e783c927a62a1c8248ab487932a248248aba839f43540af811911de06041af80c701a249445238a45172a0a6c0f0831d05fe0a3415881cf1f2a179c2ec9078839f0c741a782b11f2a073c16943158a5e160c45d8f7521aa22fc4018887117a31cc0a3815f034215ac3a5831507921d7c32c8aad01a2060428385091232125a1e4c52f0e0a1c341e493d3155e0e7454343c995120e7455b431598e643540af811911de) (q (ReplayFast.packedGroup 6 0xdf483151cf8a82163a7afc1331ebd44461bb91108287046c1888142a38b04cc4db51c1833a3ad23f6c7ed0f2946d628c84dd0ab2065c2428489009a0f5a8d8c90f262146ae487942a817702ec060802e9edb037c7b688ba93370ed44cd4fd79fae22e28d4d40109e63f74241853b21891ef631992a88deb1bd407f87bc9aef35e46d68329067635da8d3c5db281535e619483311af1466e9588f0aa31f00fc8b851779b26344c0748cd8a2e3173c78588071f3218cc45c4dfb8d724ad26a9cdfb007e010c6a94dfb9a8e01046fd46ff8df21bfc168515fa45220328adc5d3007e3c2a3b9c2d90ee5209640d88251db3076c00382289b8b3b646e2858b1dc145660998b85227b158c0cb5135a88e3e22896c30d1e79445618691b0a02f14d480b51118266038c887c163032d44363d191a8a21302f40bd510588fe05f287ec15f1fbd35f66e48d7d1b3943ae07f810ca1d332c42068ebaa1af179486250bb90120702855c45509593c1e35d86bd1e0d42962339284a12714bc8d5507d98e6475a832c8e720c3493c07947739f5a20bc953859d055915f629786170afa1dcc39e50578ae21d92828ce730e7639e2826ce710d763bca0c4c15f02420d9c0c450418ea21e5c11d48638b923dc41e78863102940de05487eca06b13ec2838414a04714bc2c14ffb8a6e0c4c3a0431f83420c7c8234ff98ac605947ff4fbd82c6064a202c24508093e263a89110821f44340874f7f828e3dd49ca449191e223ec0a38fcf0b02160c2a384f709213db62ba856920e12e163998794956f01e445d8ab717093da60d285909ebf067478d4f4d806217142338f3f881a0f3a79ec36120813cc614890670b01210642082cc830b057c1b181848ec303843b04f2b8cfa0d743be4f199fc246ba77bc36313f901e60a38f7500f12e162c085830a8e2e12521c0d11eea051c0c3835f14861e4a4fec187117627f275ac799264923b629288ec9d3714bc9f9447788ee508274ac543264d358e29990d699a3149c78c4cc98a52332259cc733167132ce2b892fe98ff41442434a7394e61e4a625c6ef08fa1ba25fec4510c952fee0648ef697db3b6476b86b71da927f606889fd0b06152c2a384f7030a3ef49fa4b8589f62a8255bc54b0b012a8606890650929290e3459170947719d424549fd8b02061c45d48f38d6212b2433c3bf0776122a418ccd101da34623b3cfcf2455182e3f78fef1eea22fc3054761889e4f92305cf0d0a9642720c3c1471eea03440c381850a0e44d2280c53124550e56045860a851732fc2c141838ea21d3ca2386af275900ae015828b0022060c2bc817f034e1d841ca87610a5e14042b4857f11763dd44334607864e181a280c543211e1d9c78e88bb1eea14046084761a2321d8429785690afe20c445d8f7506c6057c0c280c71822141c463885f117e200c2bc927713fa23cc3a8835b137a26fc5928b7b21760c9c0e386b3099a0b4c25584a90e3a1c5c20092ba93fb423c3a8835b16fa27344e78b2b21760a5419381c717320b4c795861726451d8688c908f0ece159c3a8835b0a5e15fc45d88bf10623dd44438b791386271c5938c1121760c9c0e3850917161d8416948f387863c7445f8803117a3d1c29788ed0822103c075939890cf3044193808b1ebd1d9e4368b868a030c9c045811702b10a2e008802b06b6060c2978867211e0a2c28093c90e6604ac18d934514761d9c2a18f4d25d227f23b3c5790a5e15a42bf88bd1e8e133452183bb13f61e944f4876711e5290e3a8835b21561d44a23874e94770c6c399812b268a423c3a88a3b217623e62a192e88a0314bc008818300560d6c433828b0ad215fc45f8887117a3d1c45d81471eea423c3a88a43154214040bd815d02ce05949b188f9156e2e14382832712ba0c9c04582d31e9a07346594b858a5e15e4476873d07822e1255bc579269614bc2b4857f11763dd455088bf100622f4441835b18fe185c1e18f49081e1c14283877d030219349bd80e908d923e62b0815d0d6a28ec46493d311f11406008852f030600ac1ad8867051615a42bf88bb1eea290c45f8887028e423c3a88579015e05b43d98501156e057c9b18b850e8a1cf4185870505a60b343be824d0096473c8d18b8f89ba0aca5c2c5430c22022c89e4ab78ea20d6c3cb90bb0ef6009c00c91b48a0315a42bf88bb1eea2a8445e88830ea215e451d8c7f099a1402550d0d516e10a2e847875113de27b45d88f1d11763dd4145874f288e0c6c8524a43a1aa26ea51dc5690ea21e5c9a69361278e3f42479d0eb1d2e1cec77147b3809a456a333c3c32229182e2a191ff02b114061e1846b18c6414a1a2c45304490a2e86a8b6c805705fc2bc8011034e060c297815f00560d8c14587ab0cce15a42bf88bb1eea21146088117068a0c6c399837920ae1e4c1838e9504d228ea1a2c52f0ad215fc45d8f751822045c86a815f06c6233c250857917420a441c88b3106160a54738860709990a2e01584a106c6057c29785770d46199c2b4857f11763dd442290d51822061408b85010a0e142406387b317ca1d341bc87490abe182c42982a908860d14113828b0dce0a648ac8b5c8f6714bc2b4857f11763dd40c280c7117e200c44388bd1e8e233c9e98b9520c22e0c3d98b9b1ff60f0c47983908f674ed4811907c8ccf128433391191719) (ReplayFast.packedGroup 6 0x44862ed90fd809a0fa47c88fb883bf1b6c0ef47b180921ec26f5cfad1ee136ae6f58de30e7636aa3aac4070119027e34286830eaa027a86fc4e300821bd23fac1190a6e0c4c3fa5035a7263aca813c07b0626185c1c8885910063fbc80cd035202d2e860b189d4973b22f45cccc7322392e4e06b914c971714a43868f3d1eba427a5c0d34f07cd2dd60d191ce965f26440e04ae7811a01140ba4a8fa106158c86f4a73a29a1482500c53d02b10e261b1830f071243524eec30f1e79276e0cc812701c63d42381c7530e0524f62b98faf23ba21fa467d1e114e5213e1a693fa90930234002482d8962121a320d0610b01140e06386b312790f260988025173a0dc44278ae686e347fc098c1310a2212bc5d0850315ce0dc40ce900886e304c41b88b75173a2a3c18985370e5a1cc42578ba10ea21c9428889db13ba0d6c83a8b991e3a22fc44387410e0a0f243be450386e22dd454785031b4e2e72281c1310e5a1cc42578ba10ea2276c4ee879906b61dec1e4cf27165d04c62578ba106e22dd4098870706ba21245ce88cf15ce276c4ee875106fa408c3ca88bb117a1a2c359814711062e4ca23877d1e5619345c5856923ce110c500413186e22dd480c8a8f062621245ce852f119e2b9c0b184af17420d6c81388c710be1f7c1c8835f21fa20b45c08131018e0f240794131895e2e843a88b9906b60dc45ba9019151e0c4c4248b9d119e2b9c0b181971e5a144c08b85190a3a04c4867807302f6190404f80bf0a0519063a887950aca027c3d98641086d20b62f493d5022e20b287ed027118e1f7c80c8a8f119e2b9c0b184af174245748b380af170240f603d80f6a04f21245ce84af17423c749358b9922ce2e0280cc8cf15ce058c2578ba113ab066480d49a787863992467c849173a213e1b88b75095e2e84015884f1b4e0d6c80d89a7151d213e01589d5165d21262578ba106b6276c4ee87510f3244d43c6464386b63e2222cc64308b11fc67f7884e895f40641b88b7510920d8c573819d173a15ac1a4874b23fe2a3c298857f117a31cc3b2864d0ec61c14463885f0eb61fc418583930f562cbc147870d06ae071c5cc825b1f22030c26684ae8fe340641b88b7510920d8c573819d173a15ac1a4874b23fe2a3c298857f117a31cc3b187050fe22cba424d01906e22dd41a4874b109206740cc8b9d151e15ac298857f117a231c639885f0ec60e341c7870506161fc4383484995ce057c80c837116ea0d248138a8f03462e742b588cf071a0e3c185870706ae071c16482d305521c14424502782be0dc45ba83490e963f3408c939b0ffa3f7c18588470e0e0cfc1ab81c705520b2280cc37116ea1d6c0698ae702c605dc1ab8b2e9fb7058c0bb835702ea483426b924b0a723f94344921108fe1e148d143ad82be33f21b8c37305360eb45ce837115ce00ac191834f074d0eb60d287a1069e0eb21b8c9dd13b60dc40cd8f1b1fb645349ab8b2e9fb70dc41a7819b1f7a02740be4dc780fe1682245cdc709150bfe0dc81b505fd3cfe2e48f3e9db317dc31a8ed891733eb47cc8f790b3622e2752c1991ea13a7e01580169c2f175c33f4df786fa038c3ca855f0ac612b428e81969b870f5c13b812c9a9f078481786a32395347e2648fdb099528160d0903c8eef2b543bb8ac9233e2b523bbc36123420d7c0a090188a830d7c1a543c786c643f21dbcdc30d6e37120e1c1a30386150480480d2804b1ddc0e1802505ce1e742a081a3201247fc0698fc903460a3c50283b7161a0f1c68f870d160d0ede0d1854113aa46047d8914f024a3ffc4af83b69a3f2c345858adf15f20d841a4830f0c2e44ea3bbc1a308b61ddc8b283c68eef1ddc0d191cf23e612d41738579002e116c0e180250f3a15048048fc9256247fc8cc830f23023ec448b81fd04120c9c28e851f024a409c1ab8685263e1acc6fb8e171a9e3a7c752932d0b9600fc8cd932f1a3e158c8904777834615e400b8541201247fc4c289830eee2b62789cf13015e4bfa8f9c1a305ce1e7422d91f2a5ff15b432c86470e1a283448551f3a39e45942634f138ada14a4789519995c62b74574859515cd3c4e32c870d233247ca207c4690d6e103a0e1c1a31f92070c1ab89d5134e3c4a0e1c1c305cd4ac610a821702a516ce0698ad6804b0b9c3d0879d0a82068c804802502ea05f40b1835700060c9c8b28fb1229e16cc7a58fff81a62582167cbb5002e2bd2012c5410346453c01241c38f42000a012c54103460b9c8e7879d004a3f24804832722ca46047d88917269216cc09292b1005e4b9c2d485bb0b6e0efc39182b31082070c167817103ee15943c28783050d00968b2809d017200a40138025002a131ca1d8f410f063ffc8c04cd599aa039c64152e98f06027c32085649f1b3e3405a52cf82c625b44b48f4aa59b47642b252c786fa3c6a052c0a502c6039295dd289116d4ac623f8427078e0f9a8b0ccf722c14aa60da81b705114a9e0928ffe932f1e0c4cb46418c82126422c52858c2e39a293bc07b02b549d67608ebd0d6e3afa81ec12b064a40f48088511258d493e769873b1d912b2e56583cea4731d440b1819d20121e6428685110a261e340548f50868b02140e683448ecf1d9c492480b9016037a49ec4b1127948a60ce8590a25b046487e4b3b8ad614c459d912c90931d2c4248762a3ff))) (q (q (ReplayFast.packedGroup 6 0xeec9738a3d16a6291c972875112ee21a40ae836323fa44644e54b5387764b9c51e801113ee1c342508977033200444fb84a112ee3ff44e588df86921d2c395830f11bd26d61b2850a802300448d28976802300b42dd801105664bf4420894d148e272c1b3815f136a33f451f4841869e0eec2dd832525ce21024dad2fd07763f942dd8011069e00b4159832310810d361a69422802326d451f8317069e00441b78b53074d2d5629e8fd2936b0dbc4da4b53852e26725a6c13326a50046008819b12ed2d2e3b7867e9687156c29046978c5a173c32d8f87250d1a5634a859b0d2d2cc608c92b095b319bc9e54ad18b8e10347d14a818c6649ea502c47f170126ce0748d22922714fc9114911a2d641ea3fac0e918e11fc61f883c3088643c484384928eef046c18892271fe21602281c31f2382140a2a6c11b0fe1140e2a681a50eee1534488831f0006068c3fa89130af2140c53f93190f4641b47fb84bf0a72445a281c00306ca15e418680170a0641b43d18ca9213614447fb8b4d1a8a2d02281c5790e061e6479b8b4900f63514799850316b5244e0d183c914e241b493b8b248feb000c2bc8017122629c459387f520ee2c92489c003061e0484148937e90df41a480b47f180f614d418687f102891dde2a68911063e2b243bb81a314ba21bc9128ad690df25844af91028eef15343bb81a314b91dde2a68911063e069456483110a6e04dc395920d0af2000c14887990ea21ddc81c8fd08a9b0c7c437831f1222244c52e8a71239e1e642bc801714ee1cac09885330b2612c453c854d21a9244e09884070a6a01ec4898ac9023606f4696872b0f8a4a343d1910d185230948cc8ad0922704c403d92fd02b6000a488d19f063d002e03d8617200e24444898f5700164062381c01716a50fe638b87028697162c730431f93662d9c1fc8b310e660de41a58b69063e2a047af8ad9168626d60d2834f209526ce1fc8b311366471456c49b39366000c18f8da7150126ce1fc8b3106de0db456c815f063e2a0408c85310b0622ec7ba8181018e40cc9dc8b5c8a17057c8fe43f987f22b6418f8a8102360c4486a83670ffe28147f7901687f30c7c540850b16ce48fc5a583f916c6458c29d8b551e1e488c45f43f9863e2a042858b67247e0c4439585310ae6046c4da89b309a2159c78e90cf117622fc4638075106a2294443885f1e461f2c38785f1234a000c1b082e9071a0e44894829110fe11241fc450b833a0c7c54083110a6e1cac08d8131202e489403d87c516d234b46b48d710a160fc45ae84b9173135c63ce8c249ad31e746144b998d12101c1f78409191e372c8b78049235a3d4a18fc31f23fe2b6218fc31f004a2d9c78e88bb1eea44646b4431f804a2d9c5cc8ad91ae22d5447388bb028e3dd45b1831f169614f426b815f21aa4e5c5988b5d07f64b726b8cb63063e451c5a54b99968a2d8a18fc02516ce49ac45d8f75168a2b645cc831f1ad343545984b99968a2b649da8705117e221c0128b670a5a000c5cc93b50e0a00945b3909f0056411c5984b99804a2d9c296909f06422cc25a2d3b50a7a06640b18769103d26b64d692ac940b4e9442a88bb140a3c445b34a05969604c45a2831314092d160d28002940b0e441488d2f16d1229e1b7834f1409138645391d68757049c7524131804a04c41d58b490f3a2cfc5a08579002e16449238acc875704c453a84e1159a0eac5a1c00313630a4451344e18756000c098829114ea0c4c29b84e10d162a3c5928eb506fa1cac1b08b4b1b7e0e446e488ad0b0a216438692231689138609883ab00060a441be84e106c23ff459244e19b0a26c46e24131875604c42708b42928b14a43868944968724cc49b90af14ee14fc001900915022d0c7fe8a71061e1cac7898fdb14f51386098853f0756402427049b184de09b47de44e18d6a42bc342853f2642000c14889b11ad22e640018b5d09c22cc47fe822115b113862218291061a0e4442a885710b2061c4418ad902c63fbc443811b24463c8c2748b6309c2138c7b781749ad314fc85789b1000615e46b4801715b23ff41b08b309ad314fc85789b100060a4435a8685173319649c4800317320c4c9b84b99842a081c0fd82131bbe35a46b892cb192526c6001829116aa034c5678ffd164e0d843958537062622b41c8870d10b2488c5a743ed87da3dc24d6c3ed250d04c61d590a9215e14fc5a98a7f13622b5c7fe89ad026126c61108a7e935b000c395830d201226c44d6800316d23f6c5b0890b8e1a191c5cc890a9687034c52e487f8e1e1c248ba43ab875614fc3d08f6887570eac0cf8acc87571e842bc80171682164c2588b4301a2344c191834f075609ac1d8454f8a9a21fc2a79032a5ff0dec9e64d4581a20fc408c8d45202d4ac629a807b21cd4a3656b86171599483656b906d15991016010802701ca4aa2037c06f080947ce21984cc9e7f405c5a343af853e0eba59cc0371e7d1a7e1b793cd0d3e2ce28f0c34f12b94776251819692070f0c48151cf94e2048452e4fe98ea23fa28ccc3f10a151b3631c86cd0d05447e23f911ea30304f4019807ca2bb17b46f5c6191bd6234a8a7c5f30c324a347bc4105809a04148d141af835e025402a87ac8edb22bc34941718eda468c23a81709f4701047d1477381fe1dca0b8c1710ac944d62138b810119) (ReplayFast.packedGroup 6 0x28921b8c37107763ba415c82c51abe3a1c706804101fe457c785437187763ba42e885d51e0a0b1470641b18e9615d422184e0824f0c3480b41018196062401281011442251c09392e5136225c2093c025128e14dc3478a2514320e64386911d12e224840ce8ffd110e427c4df41018196062401287a50036008c0468101033a3ff4972868f06fa049c4ad8957129e24fc1a4829125da1c3418783612275049e03d8c9119160d8430b83708203009400d8023011a1e9400885bb005216a407281010d1e1c8c0939277130a26044bc807b0c2e1c3466241278b7616a439187a512b624c44ab894f01a24bb43868d348203006c011808d0f4a1e64080893112ae03449768d368203040403d83cc8203260403d8617198d032e0c480110052008c065810102e20394093875b13b2140a093c0250f3a16ec2d4868f0e46049c4ad894f12621c340688d3a824f16ec2d4868f0e46006c0118025011a1e741898127073225e403d870d199905c63ce8b52824f006c0118025011a0eec5278a3d1a8a26140ce8b3f191a0f0c51c4101819606242bc810112e2005c50a8b63097e28945ba8399128d04060ce8ffd137e0d843ce837d1b91032e0c480110196287477b897125ca28941a4874b0776204c382870d09e62862065c12702e2004422d8189098a14b406f88bb028e368c3459301118e217c45e8c730ad2110c1f880cb02021d2c1a487630e0a040438680c727ea27741dd8123092213cc4bc4123877613cc4e741018036008c9fa898523fe023451e800481970eec1d985bb005a14b406f88bb028e4c0406780cb07e2110c9fa8da30d16231c42f88bf0ad215d43a8879718ce3b9c3c89455127a0f141af82b31d0a06c48948101071a1ee41878313024505c60088127031200a40118171098a49ac45e8c73092628e4972879712ea03940688d3289271d2c1a4856b092505c60c481270a5a262c0b88583118e0c7c42f89dd131221261bc8733053a353a0b8c98b25c2451400d84d902e2327a249c7630e0a0eec38684f31459049e0938a31131626a2093c0110776116c262899d024e01ec2068953092603ac14e8e6489270eec01480231a5247fc07241278022116c262801b0046212422183f109264fd4093897c892714cc1dd8893100610441e192e71495049e093844307e2124c0638ea4933b110c29983f1133a28ec20a8873028e368c24993f50d16031c4be829d06fa0014102828c947701cc03d8953002e25f40cc8916933b0eec77183c31496267403d92e712a526761dd8ee30786292c00d802319764b9c0464911a606292a43dc53b26051f0e38689fa89230dec8ac418980221f0c5058189004a250c24887510f320efc26c85650af2282c008801b0b6216a40118911259e029443d80d113de34dc79b862892230efc26c85650af2185c4f48f3713de21ee00d8023002e4b3a248c5790776006c1de80290046284c3a5868f13f615bc24886110c2e27a429f8435097627bc00b899d12da0674997449194261a3c4fd870d0ade1d2c29b89110ec6124449289210a7e21ec443811f13d1244650989fb0e1a15bc3a585a9068e000c0e389110ebe193432c8a3f13dd24463868921110e1cfc1859304892314dc3b1849112361c94282872b1eea051c9a990c9137604cc4b6468f8a724c0a248c76318e642820c4c7c3140600441dd84910d1606244fd92e712863c4445d8f7513ee25b4972837d0f564c0c28887928313280c78e88bb117e3dd44438189128627dc4b692e506fa284c3d5910b279a26ea0c4d11923fe26ec4b680d1031112465058a0300220eec1de849113f63c7445d88bf1182051c40188f7122227a451d89430116150c97584370c22132435f864d0d1e219a51dc0111416280c24889fb1e3a22fc40188c111ee22ec0a3891113d2221c2dd85a9156e25b49728a130f561c8c885870d000626ec9b38efc8923280c1dd92e712863c4424888bb117e051c4018911260614ec4f449118a66185c1f8891093170eec1df80c3147515561dd83bd0aa91f0e3e1898b1405155629f84c10aa9262e3ce801b00460b9c4a1902113d2023403d898b13de12fc661498b80221e7481089e907e20b9c4a1898b12da2d4e92392289317057c4c5499d82ba2674967498b82324e423e1c52f13161f0c79289e916a6284c3cb857f11763dd43a689bb21aa42644b64b53877616a43ad874b24da22f4639832725ce27ec3868763068e27c498247c393160eec1de89431e1a2d4c45f807300f6221c4f486270876144429d89fb2136284c88580030f8626ea4c5c01b09b215ac2b48a1313de276464f914525c205c60b8898a96a7250c01480231e1a22fc7f781bd13760c648c88133053a0394817435586aa327a523c5251e9128f64ad807b144928a66d68d791b3127de0af940893970dcc929499d823232aa4bbc3bb077e32cc49b92f9129125367ab90f0802328f45a9894d002227dc1dd8313133a25dc972819d148e3ff44e5872b1fca2d724cecb53129a00444fb8313133a4e6c523499d96a6253400889f7147a1e643a8905f04420d1c4ce91ed145128fe0618866947b2d9c9728b53129a00444fb8a3f0a620eec523856b245622f46398f7d0e0a1c342798a3c96cf28fc4bb8b53129a00446d389f696c712fc8a24b5d921628f25a9cb53004a28fa5a9c01113ee)) (q (ReplayFast.packedGroup 6 0x86410b937283d33cdc8cf8975130216dc2dd85a90d1e2614391867f1e1225e20c3c101024600e405281890b7616a4529897d052204cc7fe819905ee14ec52592e506f6295c3d58723221e4f34386826f1cf104060918039014a0624008818707760ef406881850ffe3dd4443885502020f24529872b061e277429f81c314b6255c3cc87510a6e056c7e880730e0a424421d410181a206147ba885502be0d8c7e0801705220d2443c8a45015e04020c3c123007202940c4801b005a00a4011818707924cac4eb819d23fe42bc49f8291138e0c4c9c38484830f048c01c80a503120eec395830f030e2604529819d215e28d417d8fe50ae2088c52641878312029401c812306c20c3c39589a3052221644438fef030e07a49728a57066a191c291891083d30c3c29f819d245242bc971819d0b6e16a497287830f0a19fc6d08d85076e1d1a0c3c3bb077a25f429f802512621f2c1b881bc824700e405281890022006c0168029004614bc091833323fe160c45d88c710be061c0f4898126561246148830f0721061e1b18186866714bc2c188bb1eea0ccc7e690d5127d0cce2978583118e217c2038491062612bc242836107220a441994485803600b40148023090912be1a4856b16763cc42574491927e27742614485a6564b944f241e9803600b4014802306be0d84831932a8247029447c81230312004425e852f0312160c45d8f7506263f34091803903d20bee4c092e514b507a6091852f0312160c46088f703d2261414887510e9e1a2c4b082fb0d8507a6099852f0312160c463885f0af200e41bb910f25ca1eac9e6829104de09ec1c88393065638aa091c18900720294250856b06921d2c1dd9183102622f4382870d18e6124c4bc8765149a3ff4326819912ee0c4c7984039814a3c940088189014a048c248852f0072160c45d88bd1eea31cc242853b129e159c0f484bd9dee130a01cc039238a048a01cc1890922369c2bc81a70922062405281230a5e160c45e8c73097a25d42b48038897b0eec1df898b097a3ffa01cc039130a07a443d897889230294248855502460bdc29d8a4b0312254c18985e706c625f48208a57069215bc0f4892710be0e4c14793bb1351179e05284910aaa048c17b853b149606244a9831309c2410452b83490ade0e3482e81e889c306244a98313002200a4011897d034e039406883191a090bde0c489530626004401480230e662d349a9897d034e03941b180d11a0a0bdc6844123814a06240918f250aaa275c4a9931b09c1088e11181e889c314dc1dd83bf066a295c25e8a310a6e0cd452b801725ca25f219ac72b0776277442c8887213e191c38284931495048e05281890022006c0168029004614bc2488335127e160c45d88bd1eea31cc7e6932b25ca27943a583490ad607a43b1870502450cd635a840706670d84187872b0a5e15d41d98583117622fc4638f75106a221c7f7885f21aa427c3a289dd071a171c261811b037a445491782ed05d200cc2f9833506661bd443f84d10ace112442944c392624b944ad44938a763f4a248cf25014912163999353169a045c608893086e301cc42642238602191a09cc4d9077a256c2a192dc82030eec1df89e5138e47ac4c440cb852a140a052c13925e60624065810106e204e411180a4881f25f400b8a30844714bc2c18223117622fc7ba8887081e251c24281170a124014185830f232224fa242cc1125ca24c2207c3131f9a179c24942239442294c29992f312ae160c45d8f751f9a4b944c041398202032c11184c31d361e9400885750776103c5108a53149a28d41f884d11e3a159c30d83c31e9222ec45f8ee30e6e1cec40188a51d2e104409c832712ad103e08080cb0446130c0c483711d361e940088751081e1a2c248848489274b944b844918776185c77184e10926037c1e188bf110e1d3c24889ce8927006c0168029004649cc78e874f117e271c44384918e560c3c802440f881e130c74d87a500220eec24886171dc63bc43c487871daa0d8c1b084e10f7225d424989c68f73037c86e8da289c34ce45254491881e130c3d28011143a286450a8f1d0ace22ec0a38faf0a0a265414a84911cd23bc48498789070a3b52248ca1d14323c7446088f7132a0a5424886bd1cda1e243c38e6106c60d844b889bf09272d3488c854489230a44360440f89861e947798617132a0a541488e70844700440c4810106e23a6c20792e51496088c4bc440f86e206240808011081e121650e92e51dee25c2207c371014a159c97281890196040400880a51d360eec1df84cb090a193411189e3130102961b8810101961e9492b92e50ea225f443480110046029426580d11a550f3678e88bf100622f444185670a5a0fc422183c3081e4b521b8c5bb0b5204040c480cb0f560dc439187a5079a495c52b92f514950f362dd85a90202062406587ab06e20f3439187a5077612445128a4f0c2e3ba478284e31abd12460c480cb02021eac1b883cd1d361e941a4856b0afe22f46398f7d0e1a268450c861706ae3b221e6ca5314b629341e2cf1d0e1a2e721b8c3bb06e228845298a5b069215ac93688bd18e63df43828b5512ae417c59d8981238a0f221b8c3710f4a4bcc97684cb1de50dc626f87a507760c4c1e2874b069213cc38283cd06e23a8a1e6c81324ad0f161898a570bce) (ReplayFast.packedGroup 6 0x2416c8c3109b60b545c740098b2e201c7d680090fd2075c2fb805b18820a0c60b459d81ce03b460b826b185d165e2cb84d71291002626b8009102a20242ce89498baa173c61c8c3f1f96212c609459d8012205440485979e1600fc60e4009986e0b6c26b8009105e201c2ce90f903ba30f42cb8f0b008600d461c926f181d167626b800100ae3c2c16b8c0f0baa30f49378c38801330dc16d87e9186e0b6c2ce894918620ab400481d69293145c185851903aa0c1c49c4947865230c240ec04509b2137404e881c927f1dcc3e3493d89ae1592488cba900562baa45ac8b51dcd23e62ac84a4916b3be42338cf2912f00d43d792c100f921a631a92ad1f4a08a2433c70d0935218e063910e847b08f478548518b8a17b446288b50c31213636a91e8806f00dc43145e98a6a17a227dc56f09f50ede02183b6908314dc0a145d18ba2437a41dc53923551ee68b38f148f5315a452340278052009a261c5d509851e9e19291e08e8f17447d140d38eb6034a055c0ab0d1919b696f80108ccf428c008411f8a66047a30dd2a91f05179e08d93e683e30bfc0f8418386b2060a2abc5290ccd15562ba94148aa314c47f9454b802642fa27dc52920b513e644b93b2804f009c42844e18a6241ca261c04307a512f610e814d043d12be1488fdf071e13ec1454485852220ec1c8854b0cda2172229c5cb007e4812217c13d00f90ede2ea8aca86e3263473c436b9bc20dac35c86bb1bbd0dae6c686b71b150d5601f919a866b2c5c3868b1e86672bdc3868af085f71acc6fb42f786fa1acc07188cf1bee1e043f640398072295a166c1c708a508be7798ef90d6e3bea0e1c51120dd0626395811b1149061e0c48a188273030c34041238ad213e428292d10afd04060748e708137231c3ef80ee80731c3452540118072026c3d48139020200e404d81230f3e05fc00880290046039406883731a4d04e6080802b013604e401685bb056600e42db80290f3e36740c3835f065235f46dd8353045d061e81580388273026c3a18038813704e408080390022070c0c3809b14a6255c3cd8a5b05ee460a04dc01101360404015852f030e070c09c815f02fe00e41de80290046408c45d88bd117e3dd4639888701ca0b3417d80d1156e15448198f7f0f361ccc68581170a12151c4ad84cb0f6e2464386894e85f7408c17bc8bb1eea27da166d0d50665026e0e181870202005c518813912a600e4008879b14ae026c308925701a227dc40087db05ee275c87a870505990bde84083bb077e03bc05789a926ce121a04dc1c3020204e44a9801113ee070c0c380390f36295c09c89530a6e04041dd85bb0b521ffc443880301361c1439182ef023e287204dc801112a1ffc40188870ffa3d1c29b817f002200a401182cd0e7a1cfc28280e501a2047c6988d3527ea28742198d1f0a8e31ec04d8a4a859b0eec38684f31495061e0e18139020200e400882cd020205fc00880290046061c01580e501a2344a0c3c1c3030e040452b817f002216ec01485b10b52008c07280d11a6e34cc314842f26061c8c9f58a4a830f070c09c810102be05fc01c80110b6e00a42d48023030e0bec17b8953002e046451880d101ca060469987ff10023fbc3ed83350d021204150835319a6346c07681bd06d6275a19ac8671a7202bc35e80f285ef00440808139204622ec7ba90d505ee0cce4fb893e85ef040481188bb05ee004217dc15f14a6296c4ab8cfd0ad60d9c78683c911760bde3998a42859b0b344a989f70ffe388482488870e0a3c8c4eb42cd82be408c45d8f7521aa49441af909d209224fa152c4cb1bb9070e01c81870f42070a111c94f0e1a256a0f4ca4d0e1a296a0e1c68f0b7616a439181a5199e1e941918daa83131c345124187a5fa00e209cc039034216ec01688a705660d3c80888410f36403410483252661048e1b3874313ad04060c383bb02464b9c08080390b7616a409c89850e460eec97389790e1a06849e8413993b2006c26c83550ea2468c7bd4123830e040401c813912c224c400d85bb005a00a401182a513160d4c4ba818912fa4f3c09141898eb624c41dd801b0b7616a401185550d1e25c404689790e460f0c03d870d196d061e0808039053e0d3c0cd9212820300e4080819f0072040434785bb0b5226044bc8187130a1c8c386818912e21e9430b87a11e0906260d290af0445061e01c87a7020300e408081c30312061c49841c386a625820c4c101130200e40d0916512e21e9426586171ba9061e080897d130214bc01c818720920c744c2874b0ad615fc45e8c7312c20a840e3818927161d7a0c4c64d0cb2096c0618974830f04044be8039003616ec01680290046048e159932b0e560c44191812282734bf44c24123a5fa261466d8705059904068d28038814b0c8c1a7941e8073048c01c80a503120044080818702fe04e447c84e0827303440c2880502be15d41dd83bd0a7e070c0d1813912ae1ccc0ad811900e610dc7f284bb0b16293451a84d10ada110c67c85568273057c1b18fc10522005c1a48a27027241dc4a441c3a15e005c51a82910386289c4a44187820200e405281870a7e07a47fe90af2012088e4ba89810b6e16ec2d4868f130a1c8c33f89790e1a379a0f4c0a5030e14fc080803903120eec1de819d034626044988291062607a42c58435086e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10be0048c2b027a303c12ac21104a90e7e621832318660dfc0fa8c35001230ac26b875d187e09341cf8137028230821cfc1f5001230ac61a875d187e135c7e58c3909c60104622875b022a1fac4358c9b08b61cec9e186d718790ab661a8c3106520ab215ac4d70ba230e4061891c855b30843018c3683bb30cc1c389f0837706ec607800918560ab460e803303e6081c1058c2d186630f402b85f3056a30e4206842f0f8e3eb40ee82d9057e30c215ac057001230ac60e803309ae3e6c20382bf085e24fc61842ad9886002461582ad040e30ca156c0091856082c12ac73b187906ee0048209185500260048c1c815b17cc02d91f90f5d00260048c33055a02b460b803f073e30f43d788071f5a4a3c1008c2c815b0ad4621803f073e30f42e582ad015a002461981bb0a2a143412a8c21029a167461787af102222c42678045103a46b40da8407249230b494f859707da310435a852b23d116760048c3304260ab212ac00918660ab415a8c43007e135c0248e99080e084c1cf8c3d0b9630bc3d7881104aa22c4616929f129d133e1618250881701249a842b5807e0e7c61e85cb1e160ab40048c33056a30e42058c2d042609561cf8c3d0be60ab402488071f5a02b40dd84d72532305c12a860907d509562d585e1103a0952205c2ad0012080461943ed8b9617cc30c42b5815a00fc1cf8c3d0b963c2c407847b101a1f9c4038fad055a002461981bb09c61d1c2038213040230b42f99299182e0fb48d68045022603fc61882b504a10fb60048c33055a0804109839f037612f4610439f855a002410c8c32855b0ab42678c2f0012085461942ad899e30bc1f68c0f187a0e7c20382ad1876304c073859d182e156c28b8c450dce461c265439f987a303c01a87af102222c42e584cf185e02b42ad8517073e31042f686190d6e30fc1248c130b3a1e521cfcc0f006a1ebc40787c9099e30bc1f680091866157428c840b182e015403e8c21026e0e7c0d3826d032d102e2678c2f181e00d43d788071f5a102a267cc3b181e133c0758c16899f303c14786df099e30f43ba86cf080e0fb424f84ca8eeb303c14786df099e1dd461e46df981e1b7c0768c128dbf303c0758c1707da1b7c61e8597105e227e36791e8905f30f46078775806a1ebc4038fad001230cc62092ad040630b236fc0350f5e03ac60b88111162201c7d685cb253e31041408f711859133e05681bb055a133c12a459788b611fc1db8c388a57162c62243ed98760fb462244cf89ae101c2068c3908fa3ae2205c26f04ce31049568c2c87db162c61042bd902a202416b42ad89ae0af2056c009186602b40fd8c2d042a30f42058c0f055a174c01a83ed1e15102e0568009042630ca01bc40d006d0ab615680ad0dbe310c15684d7188a1dbc8b043a187da0b5a156cc3f188602b40048c33188a0e8400182c3186a307401f88b7100e203441787e7055a0d2428142ad851e30cc62283a10006310c16182b91862307407f8c3509ae043409b852b06520e4442c8887115a427c39382ac83eb15740bd40ad801230cc61780ad03ea0b0c62141f5985e07d4056839586b60c7a0fac0ad0ba6002461981bf101a1f9c60e803f03ea0ad461841f5983a03fc3868112815b30d40048c330646000c1c18c37188a02b43c48c40815b02b461e85cb186a00246198323000606fc40887c1188a1aec9018319064e0e540fa840a872b30d41ca840b86920c7a1cac533188a30342ad84cf09ae1d6c3be8503072a29fc5b083c916ca046c78e90cf1176102c0c443958dba30ea0fac75b0ede231461f40ad986a31140048c33015a30b410c8323181e000c01a8383186e1e2462092ad102a20243d740ad8012080c6194009801230b4056877503ea165c40488290729180e1cd8c44872b30bc3018395182d180e0758205181d0e5613e8603036a156c26d84d90a2e0e542eb85c10c721e521cacc2f186a0e1c1498c3f0d72253a0fac775185e02b461a8387187a172c0df880910520e540fa8c3e872b227c1ca8c20913f135c021803b18723f2c6094395913e303c61e8395132a18262138c3a872b0024616889f181e01943ba8c2f015a30d461e85cb037e203c3e88387036a0c2c0dd84d909ae137461c8609182609440a08c45010a0e540178953011e02d2304c009185a06d440e8c1d0c12101c61d848112923112304c775185e172c0df880f08f6002461681b509b6136490187471882310c304898e913f1dd418581bb00e608923bac0ad186a0024616826509b613743ba81e105651dd64a38c36815b30840b98775181e304c0568009185a099c0738c168eeb02b400481fd18591b7e36f8c44815b30840b980ac857b101c2068c39113e30ea056cc2f001230b460980ad040a25da056cc13007630bc3d7880f08f620343f38c3d12ae31144c58c1d015a30e43ba89531936310c15e90eb1861254e22d8467187630fc2c586dd09991dd661c8c3d00761ebc407847b0a2a1434203843524060edc3a38c4108b6119c62186d1187e1dd42ef9270815b00246168065036a15742ac84d909ba012401780ad12a6265602484d71d32263639d8c42931730bc609897781da303a4abcc3d185e304c01d87af101220a40048c2d01d2305c1408c410d760c4c1494953880e480c4a7c281188125262ac85150b1613149d384cc8013) (q (ReplayFast.packedGroup 6 0x2456395830f11591d06395830f122a1d0260ecedd1daa162c6e04c17a0be2be2609d19f0791303e1c68c0d9eba3fea428c6b710a128160268a048d2717dc3494bfd92a6486a5fac35722111dd62e28774965f0ef459741c38f32070a5f9c03505ad1b9e23386e6804f00740134a1d809a447a0f6c28503d911c650e8470813f02dc04f4345864e0d124a2c56f1289062629b818897e30a44813469f8f3e1a7a5e7c1b71b851fd663b8cd501d61fd25d8c30f0626297a30ec3770c392e760748c7c97331cb47c74b9386fa17425c7c37d24392e1e3908f2085870b0c98a4b759cc603a46934b2f8b5216ec597469b8e6604cc1bd92010d352da6471865c96cf3f843ca4b638f2e3fa25aec3bd077e26522e8c5d120592d563598ab896a70de43a782ff14752d3e42f8f7696972d2c8f34b4d89ae42d47d54b4ba1ba1602142c1b5036e0a123f8c5270fe12cfe2ba9070965f253c1df907f00212c1e2718e6e959739942c58e66955f12c48074a8f852a4aca525c2611c6d28760da81b304350e161f88147226d0d661ac91ec85f719ec94941959d660e14748416b89624332096c37d032a04b4008816a832b0df417d80e30a3e06523c9c793143a1e52523d06f0cd240a2522c7930f22147c89e4a3d88ea159251dc6b300223e52516c36115d1255e1b281211fbd08ee11d8563210518760f082990632462448f861d0c460ac42e0822d12ad28ae375858b0dd128a63a792ff143b1d443d54a199a7a35342c58d4a89470dec0998733097628648418a8f032a15742b184a3047616142904a1986f604cc39984bb0b16161c11d92ff0ac647745a147f98ff221f2325c4550c951cbe28290bc86071cbc18142bb8576094a4f8c6bd1ba9279603d8da893c71ccc42149d78a5e0d424e7c22d17f9271e3c48db687470e8c6d6469b8c464d7c34d8b84932b12b400841938cd608b412b419188fe096a06ac99517ea06445f88193160e03545d8918311763dd486a8b8706de0c5c5a7802b109d26560c98b0701aa4bf45d84375834236ea0c9c1931762271c1ba8ba1155d0dd60c98bb1145a28ac1ba8bf3132a0d248818bf486eb064c5d88375170e28b4515899506922fd40c18b4e86eb0c4c0c88bf10a5e0d841a8c583197e268a0c9c19b03264d5c5a74193945a28ac1ba81630336064c5c98ca4832306445d88351138f2fd41a48994931f06742c94191931e067c583418f8322063c148826b1b25263e5a7898f17620d4c0d2898f176226763d0941286a31e641a882e7155d0d464ce819f20922c1c5c390f50e0a0d447c4499d9762035491c8b06932b035458391ff155e26545f8899d17ea42645f98313204626fe1489066933b0354583899517e247fc5578b3b238a2e1a4cac0d5160e0df40ce9003170e0d846d68357169d03564c78bf101aa369c55740d581aa44645c3498f931e2fcc06a879d0e9a2e1a4c7c0d5170e0d8c4c7919f17ea121608c82911f41035606a8aaf132a26c45f940d5804a2fc41b28a2d14560c3c06a84a1090a0d1c5fa944917e52656189811907323f345fa87ff1fde369c5f8906d202e2f3a4c7cfc9155d263612d8251216a5062261cb2f0985262e28785110c1d25de8288e5692af253c1434953877a0efc2528010929f1a94008869a82d70f5c0b5446d878611b24a4c28f01d620c24a3c5a3232d070e0e18590927f418478848d985924cc40bb801f2675165e5148d770b2e0cac6b948c58dba2d2a434c72b26dd1e2e2af878b0959026e04d8f1c8aaf43ec2ab482f8c2e1b0a405c517206d02a605481968fd71c9428291488fd304cc98347c7a10a32f47e847719b2a0512208c53510063fbc3b884108eeb1adc95a46e78b9a00f41e746df9b12323c0768cd68c13024c43446038022482a2e8c7570eb23e54907459d8be63f5a2cbcd771b2d0cee759833b1cfd14ae0da81b7050d0cee19d8e368a1b202c8eb44cfa16a19fa184c12b00de0c22217c15f1fe90e7e85a86e90bb617647e9438786c23aca182c3791d650b661408e1c858f31fc34242c186c642c215dc2d30ede496a15ac42722dd0ab6189830f14e1095635c862d08ce19720eec6cb24e106ee16c85f70fd100260048c2b037608440ee8c3d001230ac16382c118861cec61941bb83ba002461581bb058230ca125c47b11c6236493e8618819b033430c41bb837630f40048c2b03ba0b1c4c641bb981e092c60981bb01da30ba125c0091856303c18581dd0a2e1464286824b03f20aec60e8159185a0c14618813d05b229c20eecc3503ba0d24156800913e230aa0eec2ad186a06ec61780091856077460e8255001230ac15b8c310ab60b14621877d063e07d400482b51855095660e81f5001230ac26b8fcb1872095415b82c5186217446214255801230ac1568c35037630bc28b851918660e1c12a82bf186210bc0fb8c2d060a0b641cf8b76885f307412a82ad186a06ec6178c33070e14642868c0f02b204f454f839f8ede311212acc35037630bc619838703ea135c7e58c39055a307428c850d188610bc2718a9904aa0562156cc1d001230ac0fa84d70a3214341918c33055a0afc621842f0a5630e4271839f049a09540ac8a7a84ab002412a8c2a873f30740048c2b055a0afc1cf855b099d14ae0048c2b03ea135c48e847f187510be619842f1885133e3be81c7063d) (ReplayFast.packedGroup 6 0xa8c153821303ce000c1568e90955342946744a45829a05f2515c26f1a4503366748945019a3b3c4f1c6e11d85033635a80cb0af23b0c37286d51da2033424784c4819b18b476485ed1962033475d8f9d1c024cfc3b68806819b17b42e2840d019a3d3239bc09301221cda4a2c0cb0af21334761486f8bc2431239bca4b1a4518362338ec3084e3aea2fdc2671da2182470e454784f6348a2a0c13d02290b6616c8ed0883f12e407243a19962031407582d5813a348a0f3c2d500a604d40f384031c3a01c410b82091d92380487c8815101245521cdd1f514c5017e2fd805f03b50d06022817a83f703ac65840cb81960d040fd874d0196058c0fd8fc70d4647fc1be908b05ee144428f851b148a004465280d707360a7498d852b1d222e4c9af86e90dde19bc2f084c51d2610ec10082868737426484586a3153627fc5b98bc906222e3c14e935f17821ba4326894483f7032c0fd8341833a36ea0fdc41f019605460b182f68197032c0fd834109aa05421bac11b061a21bc1c6434182a232a481082e71b760d041ba905f06c6057c00b862b150d0dd6550903b002e2e8c6a28bae868332a435182e718ba31648108375053a10141cd834106263a421a0c30b18ba3164173902119520dd414e83a1071a2164443885718e60e6c00886a328920d047c787250e621cb46078705262a15045158ad918591506308936e86830c2c654801120421d243ab935f1d9228ac32685411da64c5475c8ebb0e6e0d04586890b01a90d0682b83408a83177c77589010e450e8665480110d460d7c2a083611fc614ac288872515d21744485839f15c50e6e62e8c5905ce40846548375002229944978a5f176251241b0872b071a29bc76188570ae2242c2c38c731efa431c534437594c22b6c577839b15d505460a8815f0e9a0dd41b1862b072f005c5c44375802e2eca0a8cc391b762c243a6897b12fa2bcc572944906c21cac1878b1f12163a441c68b1702a2215c61f8fdc83f730f4065837503f6278c3a18017072d07ee1ba8a6b0e86151c57241b1842e32c2065c1b1074207ec61c80cb15522d3c5da860d061a304a5dac11905220f1a5a7c1b1074207ec5548c39019636ec7c48705233e3a7c87a8b6c955330e40658dbb1542467c5548291002e2aca554ce9f07122a1a550c0171529032e7c4870501962a848cf8aa907920c4c1b0872b181d2aa655087510ef63e242ef87050522397c554906f0f221c941af8c0d1eed2aa614a912a95431d6c4b689692462140a065c75b14c229b414880cb1cbd278e00b8ab0908709a470e454786220c8c74843a185ce06c41d08ad51b763a7c5a843a18ea21dec3bc85df074236ec74f8a2f1462107c3598a4687431d443bd87790bbe25f44bd8a4712f625f43a88aa883f74bf40d8c1fb06ea06c20fdc1b103f60b9c4f18b1d07422bca0fdc1b105ce005c5d98bf706c60a440af8eb312ae07ea0d8cdbb0a8e06c40d28a6b163a30ec4f18921110e3b0c264853713960a5c42186b30616397c392901d1da1151e0d885471b75278e3428c331d9d151e0d285468ecb005c5fc461389e22fda2a3c0171562107c4f18397872e2e2220fc4c91d850e5e1b38311072d0d0658183c316350bce386939e83f70de45c441b19b7630e40d8834103f62c845858a6d05e60d841e4831307df0c6474842f386260e3442b8c7305c227443829315163107ee61c8c5b083e07ec1af854714de0d841488ae91cbe3b0c39993cd04c6161c34586b306762c541898e9107260bcc42a8521028e0fbc7d745478cb23b3c34283a185220a5472f41fb883e1d9453782911cbe0c4c74881fb0426081c10a8e1d1962380476480770741107e61c8c5b14ca2c341488e5f15420d7c1b08adf0e664f3434586b304de09a413185471a46387471b833b0a7e16341898e9107260bcc42d841f11ee3b2436086130c9e3f5a550cb0d14ca30e47598f7710ae21646398bf113a2305c06a853f24460de456f4341802e0d023b2ccb3169e249a1a0c341156618341b1830d1d6612161bc83c886830d8c1a08ab5052244b21a0ceb302be1214148895706f22a1a0d8cc3918b231741a08af518822bb457b8a611d9e15c43a591d71d86246c2c3876502ba05b40d8885319d22bbc22f84b51d762bac2f083e900f60124658476595ea31047678c5b1f562d342ef83331da50d0600b83408a8f131c76143419872316c5db8a9502be1d2c08c834106be0d9c5b68733279a1a2c3598baf00f227dc0688aa11d86246c3fe8d230a8e161c263884704de3e5c13d87650006039419d864d013a4c4a1a0ca950232057c61c8eb311de1ff43ff8847110e3fbc1a0833f044e0aa45da8ba300f6405c7618cb10616131c16486b3039a08240fb91ad05112ed65da889d175e0344691826b0506397c1bc8ed116da1aec3e54c4381da32c2620caed0cb22bda61fcc730e0a0b8261ec1a51b7530ee58f91d7161130ce619831e9873069c6dd4c379f3e4a8261acab1002e29aa619cb650cb22d421d1d2b915d90e6e8ea83f103121fba1cbc39b07460e5c9f0439b9b3e3a441cd8e8a838b002c28481c487470e8c7594c31838e0a8c10f4c2f8e560c3c3a24c2d863e191c569494fa6be188c4a787949857065c0639136939f273c8424c298c6a015c612c5f703b64c5c3484c21861e275a44bc057112d))) (q (ReplayFast.packedGroup 6 0xd42bc805d1d92172c03584071e16172c40888b101d60a9a035ce010b96397c26686cb1da221bc75d90e9253e42ec46a405d9c02397c50e8ebb0baa15e436c84cd080e1934057928728360edc40385671e3a3eb47cc88bd01d6220c691846f04aa111c76892a1255a01ac71b404f8062032c027805d0412380476785791d860114a078e370b9e18cc07d8ec9021e101c2138ebb03ce0704768881111620242087c0fb1d92133436a8ed10bda0114a078e3703fa0a8c70e80c51fae0b5207dc6e523e50176018804f019601742bc8ec31cbe0114767927f1d7617340598e3701f6101c21981491d92348c35e87bd229e20847cc8e1d0b3e209c94f8293041a3b4413f819481f713342628211125501767678e5f1c02013c065805d1d86101c2e78c5918ba109c2198ebb1d92010c0e0941b0d7a203440885251e3a1f9c3e088b1117622fc30c88870b3617bc2f8865b114a44cc323813b01f6043202ecec31d9e38042bc84cd098a123c49586b524ca1b3c75d8ed1038218b440388af0d26081470e404f8062013c02e8ecf04163b24120804b281e031471b809d0c66348c0f9859d1c390176018804f019615e402e8ec31cbe32c40878407244205267678ec90b8a397c35e804b013a031411b8e370c66052470e82811da21ba494f85ed0992234c247876c829317cc30c88b11049043e72f8cb1244248dc266405d9d9e3b0c72f8cb1244215e4658804b013a227c0628ed1046e38dc02e86b9185103369e4802e80bb07e470e404f99623b3c01880cb1c02173c0278e5f267e2044458805d080e03ac69180cd1d921af494f83ed05b10336761933f080e03ac69188071f3215e462c8c5d143a3aec1db941b0ad2117478e88bb113e3b4435c8697019a38dc95080972319033699f80eb1a46201c7d692ad00d709cc70e405d9962032c018804f0af23b0c02e87e3099901760658e011d9e4cfc7618807115e15e426684c50d6a1b3c378404f9d9e38042e78cb10af23b0c99f804f100e204450e804d115e22c4764940f1c6e017420380911da2213469188b9108501767618579099a131435a86d5091e3cbc768404f9d760ed476185cf196200d42bc81c1100e203c40887c91162013c26684072836355c0358ec901223b4442682631a46017471b40918d6e4a72035c1ff042a387474880572301017602a81af00fa04246ab404f8d6a1b9436a8ec91da2103494e403180ba024475d80cd19d232c41e780911d76013c48e8ce9196200c49d781f3040e01aa027cce91962013c1e78e0119d2043c658404f81223aec02e804f019b109c761404f9d9e33a4658804f079d01ae0a48e1d1d220afc6ab87e10ee639fa027c0911d7633a402e80cd009e06cc65883bb080e032c2bc8ec3084a3b242e284091a46213476886b722ba38740358f928813039c674414989be4fe474885411aad033665883cf1c0232c420380cb0af23b0c2128ec901ce348c4268ed10d6e4a0a048c05d019a101c048840919d2397c0a48ecf1d8610cc76485c9019615e424e8e37012603a469182551da24a84410859f253d127621984210bc6011c0d9863f1bca08e434384b70d96459c008808b010608343e38f4b1d221cd40bc82ad02810526203860d0b9a1b9c23d81ad01d2238c76180931a46052471b44098122082406641bb9da2151c71b4091819a33a402e8407019615e470085d501223b3c0dd8e5f1d8610cc76486c7102222c407482a7a53e348c76882558d9647a20ddcce900ba03340488ecf0e6e380406585791d861b8421084c9037638dc0f38ed10c6a4a240e042438da6348a0f3c84d04d2348c70e88b9100e07020ddc23504c64cb471941ad807a079a048c03d080e1834373847b10d6238c3e980b50126024471b8d231d860526219827b1d921dd476840cd99d203346218e5e819b32c4674803d019615e406681490486178c3668ec30dc239ec341863b0c7a1de426482c5057e4ef46ab82671d2239fc70e813d0ee61f848754149996233a401e805d080e3b3c23386e710d61f4c07380b51a46024c52540cd996233a402e84071c020334767810f9d861cdc0658579021e3b245f988071f32039c691884d04c23b449508e36821f1b8406585790bae4b6c71b80e70992348c24f85fa819b380423383b680bb33a40668e5f054e017475d916f00924d3c07491ad1a45017615380cd1cbe33a412a894513c61ad476186d90d963b24768805d0f9e205c10681f71d2238740dd924f057e39fa02ec047019615e40748d23235a13140fb820d091e127470e8137007a17240658c5b18b231746dd81a10332053c0a48d570a421c9455480b111ce22ec02e929f11a622bc34a405d835a0ed429684090786229402e80fb021d2aa60748d23019602d40498e3704ee00ac0ca8aec93c7251435a825519d2032c2bc83f3100e22bc76186cb098a1bc6768848f0d290fce70085d5007a3c2a12acce9054e0334761894504aa397c0658579098a26cc10886f084ab251467480cd054e01cc065825b1d9e119c72f8b410a5a1ad476185cd0af21314074926b091e348c45f849f0de2200c76886110c5a095420a88dd07e61db21e7c0ed1cbd0a9e0668e5f188633a2066c94513c603320f3cf8d079d03364a286b5019a032c2bc8ecf1d861b542628ed10c5a08247008aa91d7601245c091ad2366) (q (ReplayFast.packedGroup 6 0x491200ec01d217106ee0dd817c83bf36cc6db8d652406360a0edc66320dd072633c8a46837705ec0b181a6836318b461241af8a3e0722048c0911b05065620384cc8293018c483404f8b760efc51d804e827704346a340fd84f2174207dd14d1ea103368a681968197476401840918122341a062caaf0a1e4932034c0e500d23eea05ac5170ab61e32059c5170061027e9fc891c80d301a407240998df21e3204bcf991db102460758c8880bb07ac0664057880e131a027c3bd132900de20383e8806305b42b2400780ae00c4048803108b6001c027805d041232c41058ec904d200dc70e405d9c02015c003803108b6025c65880991c6e0174674803b011e1f3c7c28f0b0b96085c76440979d86380402b803108b611f42408ebb19d2175404c8e37011e471c9434057800e013c7678057012e3b2201bc0371d75025e1348e1d0be6098c71b86331fae28aa02bc007009e015c04b8e1c8133001c131804e812f3b3c1058e0104c638dc1378d231172201c99f81b080af013c1348006809f001c018845b009e015c1048cb101323b2404f8e1d006e025a04fc00703e6015a04cc0070416015e700804f0062116c04c8ec90b96015c71b805d19d2023c8e392808133380402780070062015c71b8ed1042e07fc6588e1d0c124ab46748815090620240e08eba80af001c0278e010062116c0078ce90e6e00ec05a87cf00ae025e75d809188fa3b0a02bcf852315013e7678007009e3b2402b8091041232c2048c0571da200c422d877511ba3eb40488f711c3902460f9800680af015c768408f80763e2a02bc03108b61dd44708f851c024cf401f8d56809f001c10580071d9e06c470085cf1da2001c0278e3700ae00d42e782670485013e2e7804f00af26b470e404f84ba001e7618057000e178c02781b300621204674847d1d7600f422d808f1da2084476480911c6e024c05a87cf102e07dc70e928f1a46127c00882830ba102460478ed100ae00c42408ce9013e397a047c057000e013c018848119d211f475d803d1cbe116c02f8e370472083404c82771365017e0498c370169001e02b8031090233a423e8ebb000e1f3c7c283f2800f001c768805700621204674847d1d7600f472f845b01d202d4691809300bd001e02b8031090233a423e8ebb007a397c22d83f3100e203c7d687d101d202d46918007012638dc13992971c39017e13d8e3680af3b3c0478ec90b8a397c35e8057009e00c422d809719d2024476881f71c3a17cc02f8e37013f09ec4d940919d9e00c40478e5f1d921af422d862d0bda024204bcecf1d92116c04b85c51cbe1af422d81f71c3a17cc02f8e37041a08dc13c8098812f3b3c7648e5f1da217b431686bd01231dd460c88dc811f015c108804e80bf18cc8be882480af3b0c7678e0100ae33a401d8e5f0b9e00c422d933d100e20447cc87c1150203a46fd81ba80af3b3c72f8e010b9e013c018845b18b23174022847f1d76010c02b8ec90d7a4cf41db84c3100e203440884071f5a1f9c3e087750cc21974768856f0c6618bc3188e37115609ec48d89251a46214c447928f2086387407e810d00ca04dc04640579c02010c7678e5f0b9e316462e8611040a387499e83b70986201c40885271f5a3e643e08dfb1da2015c71b92b700be086400380911d21015e0398c5918ba09ec691805b2532017c0eb85f9082a21cc45282e304f23aca027c04f1962397c76180310902015a027ccb11cbe015c7618ecf009e32c472f803108b611fc75d85cd011e3b2435e90e904962ce2047ce5f1d9e023c76881b30bba17f404b40999cbe06541d48002812f11d423f8c5b01d636ec691849f0022072c7f08564812318cc2e68807101e20447d68f9908f61f040eb92b707a6197c16f82dd012e02642b7874b1151023e23f8ebb0b9a116c6fd88dd11c23eb443292ad167238740fc8ec8809f32c472f8031009e015c02ec4811d85013e6588e5f009e015e0768ce8809f00c422d8e5f1d9e38042e78cb1006a4cf440887c11bf63b4402792211c0232c401a933d100e3eb41408e1d0436015c19181d700060a0c1c3404f818600c2025c9b5079100c60658031009e012c02e808f04123802047cec300ba09240258045018a027469180a3281e38dc2bc8c5b0dc203ec09d8d5d09923b2492e93bd1d7609a40218e1d0be60af47bc405d8096017412682111d9207dc70e85e3008a15e462d80b3018a38dc04e809f1a461ad4947881b11663b0c1088ec90bc649fc0488ebb1da21724797914f091e4a4202ec04b00ba3b0a035c5cb0be60fb446988d51f5a20240ed80011e1501767008e5f008a1934057857902924fc40628e37011e017476886cb22561334342925d080e01aa0a4c5790c9a02bc11f8e3700ba3b4436591e9099a348c2038427012a01ae75d91b928360edc40385671e3a3e6445e8229110618dc237405d80ba3b242e5806b080e109c94f8ebb11aa20248dc406b80ba3b2435d84c50f62123c75d8f2f1a1a46e202ec6d923e5012e62d805d00d6012c2f18ec302770924370809f018901ae7618e0100ba1b84035410fa4c2037a035ccb11aba043c764806b0bbe49747698ebb1aae456c4c88ad080d7092462d806b0d05043e1248c5b03be01ae7d4816d1b750176035805c81231b2c895406b809609341d08e5e80bb3b0c6588e5f1c02) (ReplayFast.packedGroup 6 0x166e20888be8ab7489c3df81bc8a9f1c341cf45478636464225fc4e31b0d0f4e382839f8ad60e7a0c7c18f047600421cfc7670fed0d5e1bd9062810b021402842f3861e330216ec2f3073e0b72179c2dd05e60f4c1be801d20c60d5c53e84bf0a5b471459644bf862600741a3872b06c2046c79e890b181e21645af87051fde3e4479f43d387a60b72223c361061e0e321e9c37d20c6460c463885f117a31cc1e982f313a227741ab91c516550f4e8c188c710be22fc7f78803117a31cc2b582f31efa27741ab87051f22471453883a99e9e2c921cfc34705e60e7c1d483d306ae1d2c40987050e1a4ed456943d385e612841cf43a985e60e7c1a384a106ae29743a58b3b10262b24382870d15a63f7428989b6873f00741a383a9073e0d5c0af83630c56446459643a9803a0d5c56a439f803a0d5c1cac39914f90e1e268856f110107861bc81e083ef1a8c1b9852b0f3e1a8c1b98fc303ee17420f0c73303c2472c88d434f80f6221c4018fef18de047a161c37d0d66038c467423b8d665102033c19d047500761e982c3069e0d5c0018067003a0d1c1c342a799c60a9c73a43878a060b9c2bc8387033a492c667839502610e1e00b8a5d070e0c4c1d442c386ae0d3c03382e707a60d1c81082c3249604c42818003072b034c1ca839f088e2b4a1cac23b0a5a0ab4a198a7b097e29c2161c579002e0674033902106ae0d3c173801d159a0e5429c82c323622974001831320250e5603382e7069e0d5c810819d072a2b3452e8ad3088e000a1cac3570729128e83489dc888f01ec26343d3803a019c1e9834f06b60d5c2a38ccf05ce111c2518ba2888f034c2238bd48a8f019c1ab801d0b22144c9638ace897f1cac0b744a385ce111c25f8a76888f2edc93b8ab487a70d3c1ad83d302fe00740338579068e0b9c1ab844705ce128c25fc3990005128e5db905f15690f4e00e819d06ae2b3a1c5d0d507910e161c28884871342b423742838a4e0a0a180c5350ff243c216fcb9d18e90b1e65c8c7508ce332a153c4671ccd092e29a807b21b5007603382e7003904061f885330aee0484395854f232900761a790590202007415383470712092c0338173a45206740b18513211100761ad81010f760d1c0338173054e092c25f801d02be0d8c31584d51511092e1ab8a5c82e7263c91484a3097e14e41e48ac7157e1cac187816e803b03440338f370b2600746998173240e099c130826f1c4a391c6148efa831f0de42e84101820241620b7c70d0ade191c18087f6820305bc080834702eb01ec29a8313049505be0b7834720be0d5c0338f37159905be08080672452144c0b1819d031d04060338f3702ea04040b78bab15ea0a9c12a8bbc854f019c062416f820205d40b7429d81d234ca080c06702ea12fc8c981731e6e3fdc2888067068e0d5c0808002803b03446618d33003a4a2a080cca90cda0404153828f0d461bbc3c6840526bd0406566807b19e6330c00e928b1a660a740804175833a05d4033835707a6326212ac3f10aea14dc08c80d11a8a2cc48ca87390a9d031635980c4849713f400586170e5e216210dc56f04a9019e03382f282eb0674857852c82df0d1c1ab82de80cf15e4012806702de086c1ab844682df086c3ce834702ea0d5c3cc80250a060e2c0b9858b02de0b1c1c48357004a019c52e421b82ea019c3cc824b00e60d1c2a382910626086c27e8859110e3fbc0de824f022e142459b86470e0a4c544db8ae28a8f0a44189821b09fa21647f781bd049e0af457442e385c62b1a033c19d0496009403345419fca018c8d940678a5a101c1ab813080c7018c0338f548a5b058c296802315cd14b60b18ae7003a004c010806101f5131e29b831313a2242c49285091331130e7f2883b083a1eda24fc6b32706129224ec0d115b5105620a8a9c888f4c6452e441586220f22179c34f20b108fe179823e881303b4675424b869e092c82c43f3a44621644ee43ed8e5643021e7c3650c550e8682e84fc85b31c3406a424b84961e740ba82d90b160f3c0b7819d02e61d6c0128357068e29741d082c707130a440af83c706c60e2408b8fc1136e2a221e7c19d06ae0d1c1489001062613f442b8c73054e475c4e88acd159e458c56942d982ea092c1ab834705b20e2e0128291079e058c841813114e20ab41c543cf804a0e7a16cc3cf02c6420c0ba802506ae04c4156861705b10f3e0ba824b0f3a0d5c1a38291079e42bc09882a7251a0c4c16c43cf86ae1d6c34283cf19260f4e03d8130879f19640698ace82eb1e74012835714fe1e741ab834702ea067416fd05f15ad05d6125879d06ae0b7c0b1908307920c340ba83cf1fca45e4344417582c6420c1e4830d06ae05d41e7cb8b16c105d61ab83cf02e90b7e125875b0f3a0d5c2d942c7889e05ac163863905be3ea21e7c40702610e2e1b0872b07150ea627e907d10ad0e8674f8a76873f034c52e43878e062b5a171c0d314d90b7e28a900e85bb0d5c18f42d9852201ec6438c91042a320a16ac8f50d890af608b89b6854f04641e342a38d92254a141c56d120505d6480817485031c147fd42558ae20352125c3570a05090e5508a60847f15bc455421b8a6e0c4c08c8770841b138c5d341f9816e3d2c90b41f78a220e7a07ec6b3002206dc07e41f382ca15920f5ca9b06222dca0f3c1b704ee)))) (q (q (ReplayFast.packedGroup 6 0x2d7c2398003034a067c3d0802502622b4c2c98a7b002e0354258825516ad11ce1458b5f003a11cc5698489833a47ba239c28b16be140c012839914f50a2e145800309120504239858915a50a2e2398ad305160d7c1b08b2b02661ccc494428b891229ec298828b091229ec4d0899f0a920d1c1a4831f28922d842a5c31313451526189838c89e3406c18f448988e647fc569447388e612241b18002891300ac397847388e6122418f918311760eb47ba8a7b21aa229c59544898a5e41248618b2a88e714bc0018da714f6430c88c8b2a88db1cac8024353851e0d4c7774461a09a3bea228ce69073b1b9c73543538d763bd21a6c02b15d90c8e2288488863b0c74a0f43078a7a3faa0f0ca3b03c10bfe3ab8d3e852f48cc908825a80174bf4191829700160d4c0d293fc85430bfc05e80b7054201741834335817a4c42150c0bd08c10a5e005836d052e0a843b284f1052e0a84005836d066a1d92150c00b06da0d340d08297005629bc4c289830a5e0d4c399836f08da2c842c188bf0a920a8458d839d069e1c648e4863316050a861a9800b06da260c150836f130a071c3678b0d0b0622f47a3832303ee11cc58142978a920d340d0800b06da0d4c191837f0e660dbc23682ff0a96184c61a859d12fa2c242b886590e960a5c1ce870523921c643af8921069e18cc57f459d80160d342a4854b06a611b4191836f05fe1ccc74f8a312739152e191800b06de0bfc1a9846d0e6615241a681a106da0dfc297856b005648ac45e88bf18e6152c3dd859d073a1c148e48719069e1d2c3af865912ea18cc57c459d80160a5e1918297038e0b3483c454b86da0dfc3b68a650cb21d2c3af87050e1a0e74534454980160cd4278c0c306a60c8c278433581860c8c19a447385fe11ca1d8c70d0ade3d1c63983b089e30f847758d3f16a511ce0e3891f23c641e2236c32326110ec6272875f078219344e0434d80160d4c3e442efa30a11b2005c00b034a0d4c4ce42df821604243da42bb8eea05da0fbc6cd0935047e84682df01d603b4669400b87620d340058ae506a60c8c00b84f11711002e1a6811f057615242a58b1f12fa002c0fb8b1c80170c44395800b15fe14ec17791631f22488c1e08b090e0a222449084728a970aec1a691230a930d4c1918c3509e349a40b281c70d310d3608f834d09e2152c57489650ece14bc91588bd18e6220c45f834f15ba0bbc8b18f9107821ecc56f44f1869a0aec1a9854914bd0d3608f834d0a96167429784f08b3b14bc91f8b030a76488c87f454b86a615260158323052e40c21a6c72b0a5e0aec1a98323052e272c1b9879f074e00ac5378a6d0e9615ac91588bd117e231c4608c73110e1f7c47b81c705a61c142ce42cb80562ba208fc3b1023e0c8c1658ae5002e2e240618335838e17ec1a642cb8a92047c19182cb06ce1f8486a42cb86460cd48ab80730595152608f82bb158a2a345358c35157a15bc061870d0e9643543fe8c7311fe0d32278d22b117e221c7f784f0823f047c1d8c19b0f9d0b2e16692d8823f0aec8e183230f9e00ac08f8ae914de2c6c78e82a10c6d047e3e7802b0576470c1a98323245622f445f888318e6221c4018fef076213c408f87350791047e2788ae30e1a25942b5832305960d4c08f8add0542071c16692d9011217ec2a58f4b069a49a40578d1d15bd13c63e593e303790ec63e782bb238648ac46088f7118e1f7c45f8887117a31cc441856b00560d4c191837f14be29a4395870d0e7a184415081c7043a17ec1a68253015e030c1388a65261613c432c85490b390aee0d087b71ef61e9c06182bb25e6179a15dc29703420d4c19187390762071c15d82cd28691f861a287fe8b3b246439e875f0d7a167231bc72b117e411431b47d38fa61474201843e8fa73d04256856101991f3e1918373109d1f2619193fc8f8f3bfc1f647c19ca20cc471547bf8ad232d23dec5690ace03523ddc4f116151ede1a980bd24f11dd68bf87748f671c14239478794761e523bace951e951dce71e8e828ee339945838d4a832311f40c8410181a204023b2c765163d13869d184e08edb13c4559457b8a6204642bd476783ee0f22367c5a50b5a1b3a39cc35b25f5076612d825703a6076239bcb430f291cd63cf89ca8e5f0d7c052404f8b52013a15dc35b05751c461e5870f11d91c0e3888f648dff1c1434346f19db60cac72343598e621cb4793875106b60d6443b8787139d1b9e35b8e6c859706e42d581b30b7a1c8c16546d5838e0b4230ece55043d0c0e32e82ff0c390ac615883028da7079413a8b668d9f3f845c286450c72094a366c70505a518de45f888706221f2c308863683d74c6c0f541db8f2e076a363c04922691a661ad9330856b4ccc15a4697803a450a349c01d26e90a7e00e936a83ef0a7c0fb43ed86220fb20f9c4dd03e51a1e1ad86988cdb0d6c547466386b6474a330c35b0dfd0b461ad82d085a70d6c16942cb86b60b2a32fc48310dd19762df8b2e8c7f0d6c4ae463786b63a9a319c35b11d10b361ad82cc8c3713648da461996ba186a2f3c35b18050d161ad85e685930d6c16442dd85ba0d12306c35b0f6517ee1ad925a8bf30b7498245f1803a40d22f7c5691695171600e93788b6700749bb43d781c600441eb459f8a76488a2cec6c30d821844326822513be096a1adc35b05b9) (q (ReplayFast.packedGroup 6 0xf220f0c067211e0b5418f84a10005068e0338f1d2306068c0cf419ba232029603381050a5e297405290c314e102960828a5d0336000c033802b06de02920cdc067005624cc49b80d306c60c7c4fe8751220629e453f89d7154a0ab20a2d0d702f905060be8e95062d0416082814500060dbc09b819b028250920cdc105028a000c0cd8067020a0514001836f00560c720cdc74300ce14c4824831f245622fc1b6895f15ae0d3c56682ff053614eca2281e0828b019c6d3819b020a051419e88c710be0b04148884915ad0cf603385311e3a48ac935819f063e459c56642c186260e420d2c8c32455066e1b1835f020a019c29881450e66066c2c188c71182217c47b806715ae0a444b0895f06fe15e43c983130d161aa435784fd0d820d24326831f210a43820cdc849020905168e281058336000c1c7836103360e3c0828003061a019c298814512be258459d831f28920d4456b4145861a046c03385310c16236c0a2839101d64b4a082c16300ce14c40d2885d020a3f3c16041a58336000c1c78067067a058c17b9099061a0d841c6839106c20c3408d80670a6215cc2f48291169226bc4d58b5b0e56459c0cf902309a2159c45d88a5196a424c41a83f510fe069417441058ea2066c03381370af221747e78f1d033e06ec26b8105072b1c7c279438f8336000c0338531071e0c7c9158349117a22fc1cf8c7310063fbc38289d1033e3e441d4438f8336000c033838f1b4e2b221c7c067072a2c9c78788c710be22ec2b481630ea2066c001813721320bdc1be83c90e0e0e3c1568b290fda3cc41c8868b065e0cb42aa439582c6261c4c48c9f071e0df488785130a32147428f817b004e02fc539438f80ce066c0018707026e15e4063893f015e06ea1a2c91d281a0b4a19ecb3b063d0696224912883370cf40cd81a500ce1cbc1d6433d80ce0d1419e819f1e3a454c45f93ab063d0cf60338345071e0cf429d923f15990cf60338345244622fc8c1833c871f019c2988ca523e2144c18f922b22a622fc911819e868b4694564433da4c60c7a0cdc37f026e066c0a0806700562b2491f8acd0a76458c911923d159d0b5629e92e7064a3dec0d087a724220eec0ab8ff903d90b06915831e83db0d6c0bb41318782124a033c1ed0a06009416a800300ce1e740b981310e1a15bc19e8a7f14ba0a44160433d83da0b5400180670f3a05cc281833d07322b5a19ec1ed0a0604c416a800306260c161a483a113a105ce00e848880cf07b40b9806705aa000c0f68503060a04c4189833d17162b2219ec503003a0d241f7430580ce0b5400181ed004a140c18282ad27350c1616a800303da140c00e830480cf0b5400181ed004a140c00e806714ba0cf4182c34906c60c1219ec1ed004a0b54001806714ba0b5400181ed004a29c428182ad1939019e012850300ce0674538924b033e0ab45c542d5a41207b2103c35b02f907b610381ed00060d8416a8b2c8517271c6dd4207851647fc0f68003134a26a41039103063e0d2453e82d5165a0c3408d838d10ae21646398fef202e2d1c4e8859f033d0b568e2828a840f0d6c14581ed00062d9414882d5067a081c296433d82c606641d5903f04d6360a103c1ed00060a4453e854d168e0b541c7885718e60cf418f8751040d0cf60f6800319662d444e89163033d081e0f68003052229f42a68b4702360c3416a838f10b23fbc42a883506b6459c0cf91c30e821cac42083450e0a0ba4271877d055206ec1688fcb040e396216ac1ed00060a441ad828b06920c7c3a88ba114fa0c4c5f88391072a2d1c42a8859165a459c41a88871fde1cac7918841068a046c0cf870509c60ba43be81bb05520cc47e5800f05a2081c713428b95aa0a2c59681ed0006446419e428b82be07b40018f171eea215414589dd063d0a2e0af81ed00063c5c7ba885506c626944d4910309222d920f6c28b034229f40cd8ad50232057c1bf8141134a26a41ad801722462d44596916307c2009c1b782ff168e1a7c12a8b6516b20d3c43884f90ffe2e141d281811d26031c0f6428b85160b5453e428ba0223dec145835b134a26a46e34317817e168216ac2d5234a2b5216ac37f06b6448c596836f062e0e9c1ad817702fa158c16a8b8504c635d21cac16313aa0cf48e28ad4867b29f44d289a906c63f347ba8855072a0c7c881854b16c90b569e480030e660dbc00b82d5017e2d4216ac30b134a26a400b8b5101724fba145c0bf008a01345a8901125ce000c0cf828b06160c6c59680170e562b544858163033213c2145c1530332005c56a41a5a5fa0c7a0d1d08f063d05d603d859b24d504c60cf801d051604c4979817512be068c15d854902f905d6098801d261d04c60ba8131033a05d41458acd1a5e05d409881a505162b3400185030eb62b5c16a8f370d0a2b3c32c83490d250b560d2800305162b5c0ba8131159a140c3ad801d0b160b5419e868506923afa19ecacd07aa3f9216ac65922c62b3a0d2c175034a04c20bad427080e0a2c2c480030a72140c18984730c2e05d414881c5067a1d7416a447380f6101c145847315ae4c54382915710922b222c4ca5d08e70674239428b8516000c0d28131080e11ca2a4c9010d1200748828fe488e71a2400e8fe502fa11fc480428b8a06034c0d1834902be0e641b1862b14e20de42f8419f8516) (ReplayFast.packedGroup 6 0x103c8c188c70fbe069c00d8023260614ec046803d01a624c44b88259286500f601483bb25ce00a434785a90022002c01485b10f5600f4981853b009e18a42668a252852296a027c0290776006c2d885a90046148c29d808d0c5213347798ee71986254c92b840d0d1628545108291018500f600587ab0b5200442db867f0052284c4f78a0b21b221ec2664011801600a400892f30d1e00e40d380e30052004400592f30d1e00e40d392e302c64c0c28983bd0f16065a01cc19b040d00b601483bb072900a6008802d00520b9c00d8023113a02342d485b1007218a401e81e900be013c03d829b198d013e0148011005a2274027818680bf00a401682e7009e088a01ec011005a00a4173801b0046227404685a90b6200e4314803d0b76013c39183bb1e0a3334776840d14420a4400182951cf100a601680110052017c25c82a280bf00a42d4804f0b6e017c33f4029805a199c01c810500521e92082c03d009e00e40168667003a16ec2d48723002221d408281391442289432c818706923b3209cc02d0cce00e40278105077604e45278a5b0c2e0f0c12b8ee2827300f4016801d0692402c016801d0b7616a40278723077629340f484e6820b16a4016801110ea00f400e85bb009e1c8c51c82d9146a285430b83491d8d00f6027803d0016284a01ec02d0022060401e805f001627ba02fc02d009e16dc2d486670272067a01ec45b007200a4005803c805316a402785b70cfe00b400e80110776006c1df8029142212d479c887512a609bc13d81a104224f6201ec9fb13d216545054039837600b60278011077e002c01c803d005a284c4fd89ef0e1a1ea44f488c9009e002c0168a1313f61c3401e89ef0b7616a439185b70cfe1eac7f68a0a805b00e401682470cba0414250805e820b00e401e802d048e197408284a112e9091e0168039009e002c00887ab048e12841618980848f002c02787ab0b5216ec39181e1048e0a4473c424783c2002c02787ab0b5200f42db867f005a0b6432c82911ce900b6027800b0b7616a439183bb149e00b43d58a5b05220dc40f0c295000500b6027803d147224b4527803900220eec1d9801b077e00b401480230cba23243529329144a254c74f87a907861c246e98dd10dba1b8c6e78fb51b99043e0cc8206820b00e418b852f0afe22f463982e08187043c8a5405f8e1a25e201ec1050b6e16a402782470d02193422d80c303c200f42dd85a9009e1c8c2d8862900161eac7828cfb00720c5c297857f117a31cc02f8a0b14b62744526405f87763bb42e4861713d206b41db82910126383c73c82311c9900f62d485b10c52002c02787ab00720c5c1dd81e906b614bc14d81871d923ba467a803d0afe4c3446088f70ce21a2c02f8b5d1c9209dc76e83830f86284a18bc04f0ace15ac52742d586b63b4a01cc2d50072091e51f80028073013c0058a03062e294c14880390b7616a439187ab1cf20b542db85b10d02092411a824703c23dac92b8f04862f041416ac40f0cba28c4027803914ae002c2dd85a90e4616dc529867f0f563fb214dc04f0c2e061a0f4c04f03d1095e6e6858b1dd106ee008818189724b7a0bcc35b037505060b1819d02f1013e0a087970ea213641df856502ba4b9414d92fd0006013c12b840e809f0b5400885bf0d66013c3a780c7204622ec7ba8181030a04844dd42d58022006c0168029004625b44c089791e3a231c42f8209154a4caa0a0c14105832714001414182820ab64ec800282830a6c972840f25fa004400d802d0052008c156896d13020504463885f041208ec99542ad85364b94207852f0f7a1d4400884d9077e15940ae85bf0d66013c89380c706be3d142bf429b8ea200441df85b709b216fc2d4801d19521e643bd829b0d061acc02781c3224e00c413b866c853700442dd85bf077a16a451d8aae84b300441df83bd274e031c2bc801b004602341dd81a712e201ec082900101de32344ba86dd08ce324a12bc67d147d078600883bb077e030c8dd41a386b60682005c00b000505e600e81788343095c001419f80220eec1df882c8337030c00141418f7a1602082c01109664b7a052c25900070d6c05291ff0005019e463885f13b9000e082819b063e050400180672306231c42f819f13ba29c20cfd1c50149066e0a08003014a058c08280670ea24b945d089330336067c26b8b6314fe14bc1488583118223dc0d0877d0c9a3ea436284ed0c2e29d20d0c19b0e3e067a0cdc0a5174205040018105034229fc148819a834324cc97291028337066c0338579014a2e840a081bb015e3c7445f88870a4a159c00181050c82031c84f90e514e1066e0338579014a2e840a081bb015e3c7446088f70ace1d440018163020a1c143bc877d0f2e193453f82910d8a1904916873b018e1a2c4eb835f0fd905068d280a5814a066c0a0895f12c22b240d188c710be078418f89dd000606848088fb11b8d078605281410346231c42f819b159225844af910315ae082400181a103c108261b084908283066c0528067005605f405781a31176231c7ba87df02820c7c80d815d03c2000c78b8989130e440c38380f700e6245a0f0c17d0f364044192900d0412011446c4141814a019c0cd84a10006404403983250f4e07840cf81a311763dd445f88bd0056435449a8989164e05041d78b2519a2))) (q (q (ReplayFast.packedGroup 6 0x16f439182d08cbb01c401746378336124c319c29904b518ae6c48d0b01d6323a314c0bd0c33074412d461388a20012305c9910e8d0d061a0808c8bfb0dc40dd86230dd516a62f185a8857717f415d45f18552162222cc49908b1179e7c2933c8bbb3be435c8efa8ba309643ca45c19b12335c0748d0a8b7f1d441be8fb3074e449c33b880a8b77065c06a45b7806a1eba228c9491062039c670435388a20d4c35e8eee8b6309e406645a98bba1baa2d0c60f0375167e17386e8868f234447642af855e0d1c14a42af855e05cc5364347855e29b40b183470b3b066c0bdc35b02f50d1e0058a9d0af20abc5368163068e16741e4837d05ee13241b0835b1d5d16760058ab30af20abc536816302660dec88780c705ee2ae42f7868b1451166e1ad8c52868f0d1c1578a6d02c6166c2ce87510e3e0c5487986628b3b002c54e8349158d166e1578a6d02c60d1c26c8abf0b362b1c2cf859d016e08ac2a6459f855e29b40b185488b3b002c1578a6d068e16740ce8a9d052a3c7445f88870a4a1d440b1895506da0df417b839503e64734354863d14521df49a183c88b3b0abc8f78a6c8b37002c1a48a9c8a170d6c6da42e386b636ea157c00b153a0b8c14a850b158e166c1a4815f0a162b1c2ce83c90b3e0abc382870d262a2afa2cfc3790e66142c563874b02be0c2c494891f022e0aa4859459d82be18aa2cdc36315390b8e005850b0af205fc54e81a705c5142e3a8835b0a161c74244877c8a172554285859b052a0c7c321459b8a161a2c55b8b548a174bf454e835b0ea225542cd8799052a14bc285877d0cc61c1455f8f1d117e221c84f859c8a17166c3cc829500561d444aa84490972474414d8abf0f2a0d7c3cc829512aa142c2cec1830791166e1ad895503924962296c35b0a59001e1ad80068007477c0014593a87e000a14bc29700050be617c8002866b0cd400142a18542000a05dc0bb000506460c8800286b30d6400145898daa000a181c303000507e60fc80028ab730c40014555a8ae000a2a6c66d00050bee17d800283930724001454ba3da000a0c9c193000515265fa80028a5b36f40014513a12e000a166c2cd00050dc61b8800289eb13d400145039e56000a18ac3150005060e0c18002825f04bc00144f9a71a000a278d189000513b630c800289cf4d5c00142e185c2000a16cc2d900051366934800283d307a400144d38cd6000a25cc66900050936126800283a307440014237846e000a120c2410005092612480028183030400140bd817a000a11cc239000508c61188002846b08d400142338466000a116c22d000508ae1158002816f02dc00141c7838e000a259c66500050a6614c8002892719d4001425b84b6000a248c67b0005122633c8002890b19bc00141d383a6000a128c2510005115e43b8002889319f4001435d931a000a0ecc1d900050a560058449163a115c001816306ba49a42248b1d08ae000c0b18bf50ea20d7452882f706fa060c09684c90792124462f8565038e0a540558251007a19a4065444988921c1422b8003178e005c5fb84850792057c18a8c050a52134c84f448588ae000c52881828893115c3a8800306ba21dc224445788ae2b0c1ad8c0b087e2f1c8ff8b1d06920d8c0af8eb30c56121222bc35b1816000c5e3845709120f2408d84910692071c79e885510b220d44438fef202e1eac1f687cb00d63802248c361178d12266058457178e0d249cd8b1d06f612241ad87ab1d65115e5e3830d0792115c244cbc706c6122222bc35b178e0c341e4834908ae12268e28b1c88af04dc0bf81a708ad11ce26d85b50ea6032a238c5f31bd5112600b8bf6881f0dfc7df840f087f00943d5440f97420dfa1d9c0bf07650dfe1bf83f780162bd21bfd1ff06fe423c58c8025163a3c7445f88870a5e000c4bf818307921bfc84f437f804a0dfc3d543f58d0e000a04bcfad012d01f609e92c300f90aee32281ba8023004415d42f980220be2150c0110541076600881d881b7004406d43ef80221f4a05dc01101750efe00892c881b3004406c43bd80223c621acc01106b10eee00886d283f300440fc41e78022079a0edc01103b50ece00885a080bb004402e43af8022491207dc01101f5033600880cc875300444a743a780222e4a1d2c0110d350bee00882fa839300440e443a180221fa21cac01107ed0e3e00885d086e3004456c436f802242121b6c01122990d460088bce867b00449534325802246ba18fc011288d060e0088182863b00448814317802211c2177c0111ec50b9e008935e85c3004491842d980224e82161c01110e10a8e0088cbc85370044814425980223f820f8c01103e1095e0088f9284a700447a54247802210fa111c0111e5107a60088f26837700442e0402f802200ba0cfc88305dd065e00b8b16830f0f245bb865916d90606008914d1e3504e601f8114820b05a41eb40c38ce6000a02fc9bf0b05013e37080a480972954001403d84a6000a016ce7d000500a61bc804a8037046c188855a802300b401483bb0016004400d8a3914264b9c981868f12b614ec52b83131e1e28942f488bf0a12221c4018fef1e9e3fea00dc03d0cba006a011c349073d006e01483bb25ce4c0c29d85130d1e0044005840f0ad6006c4b689e9128648fc03d89bb129615ea00dc00b00520eec973868f0022) (ReplayFast.packedGroup 6 0x1c0c35181070b3e1e42083c35b0d460a6414681e31fc60bf4319803d0e06026435a879f03be157c2b086490f2a1fb414d85110c461bac23a80ab1e7605dc1ad85c3007a0284113870300a6069ca228137140a354c16e802f01f2041c317813b11c21d2c32d413b86b63e143f2931d0275077e1ad879f0d460a6414681e303ca3f8c17e8633007a07ec10787950a364e9c3518299051a0794107835b0d461e543968633053200f43818099045a066c2fe86e3098a101c0ef420f86b64bba0fdc35b0142089c381809902da02cc3a48259025e18a401780cd020f0d6c0d38125020e0aa430383f5212a1c140fd80d5032e3a7c4098b1a83f707ec3b286d5059619cc17941fb9d36086c4098763123624944908845111e221c1a184e502be0e8c84f8ae4816702cc3ca41a186b61b8204cc35b0f3a34bc6dd86370d461dd414c86ed0b0e06841858623038e026416941a186b61e7414c8e5f0eea1a8c74881a11a4608640fd41fd87320e6a04cc35b24b2007437d8098803b007439141a18f3a06841ad82990e061dd431183af04ee00f41078211194d06861ad82990e061e743ba86b50c460ebc13e8277007a083c7558e3118523852029c35b00a63b2c0fe8e5d034234840748ce70efa36d47678c57056e05b497442b786b607f472e81a11a4203a40cd8ce683430d6c0298ecb04f60d6c0298ecb0d2e1df476786d123d207f40cd81a083fb0d6c0298ecb0a160d6c0fe8ce700a63b2c0738caf0b4208c4136835b04223b1471682bf1d9a1cec15b45a186b6014c3498eca8a1709bc69041fd86b6014c76582631c6a07f470d82411bfe09bc2cc8d20899b009415741fd86b6014c1348eca80a7071c1ad80530efa133401e825b0a1607f4657806104ee3ac42d08e1b0bee39746ff816d03361b1c75b85d50382201c4088fad11624aac747814d0682101c219929f1d8907f61ad85a103fa386a2d0c35b00a61334139803c83fb0d6c266825b0efa07f46ff44cd86b637fc2668caf0efa014c13382611c3602940fed2ad03fa2052266c35b099a085c76244cd86b637fc2e58053037e201c1ad826704c2386c04b8e3483fb2024266405386b634840fe8053195e0d6c0758e5c899b0d6c3bd405386b61de46ff877d099a014c0328e1b252e205440481c11d6e28748aa8ec4899b0d6c3be84cd0ef201140fe8e5d1bfe168476287070efe0232383c35b0e0d1dfe1ad8703008a37fc01e80a1005e03e409b8d55007e0b5c01f92c48efb0d6c75f44cd86b63afc1ad877903fa39746ff877d040a019476285cb03361b1c75b81c1102222c494f840709991df61ad87791a4237fc70d805b252e2054404835b03823adc23f8427099b1a5c2664707880e109c2e5929f1d6e2354021921483fb0d6c3be8caf0ef208cc71a8d211066208440b81fd06b61c1c690477d80e60d6c69087791bfe32bc75f82331c6a20cc4108f850ef72fcc7628a1d03823ada3bcc35b1a42339c3bc80e7195d1de61ad825b042e0d6c052825b04ba0d6c6ff8ec50b96339c01d919b1c351c1e94d8e1a856f0adc74745a186b61b8c767434186b60d0228bc5170b411c06094814902b11b6616882d30e021c1a353c35b0db118ce1ad8632885f2f045b88bc5153210bc578402786b6009a19ec53d24220cf2325c6a70c951dd614c91da8edb048c65a4683808a027434140fd853603f23b3c7671e063c0435c8e7288b311d422c47679e0e39d435b86bd1ced1d762d585b90cfe1c0a38dce111c26162c6b5468d814205b40188a3d0d191c5638a871b03751d4e75e86bd1cb51b5636a8bc88b43145426d85a08a33147428c944d09591d1e82e8f7c8b6309ec2d845338c2e14cc7ac4743986a00ac532474185361e5239cc1c7059a089239ac36d072903f607e878c8e5f09dc13d87928e1313246ee45dd8bba39c2383c31905651c0e0d981b700791bfe168866105651b9e00986e4828b036c9f2802e80234ed4973801102890ece1d9817c89f301cc27c46e582fa05dc90882528dc31e6492c46d98f461dfa36ac02b15ed02e69e480b8817f036c5fe40b982c60e8202ec0bf01720172178cfa905e2032a369cbaf01a22bb2367c34d17651b3615982d08d5300d48cd469f85361e322dec1b90b791a6e07b87db1182239a349c2630149127624e8b6e8d1f191431c803c8d0f0cc4727468586920b8a1dfc637055d035e17b837d0ea21df4326922d0d161e4c3f685170e5a1cc406b8565077e48622dfc5bf0cf70d6c92c41538636027433d81530d07018401746818aba0524129467d838e07da201cc490d7a31921fcc0b7005d07d61ad81f483e30fe40f840e188060384253465d8a32145426e865c809f013c128467b808a054a33cc6e50db2096a33bc3811cc1006e08d8391122a215442c885d106a221c7f78fcf05d21d1491585c7003519d6055921900790dd61b08374868301841a0467386c628b219ac19b066919c62b787028cdf1b2c95242bb836e0aea336c1b90dfa06ea335c2530ac919a61898c0e8c370d6c46c41f9817a07e21c2c55d0c3501760da805c85070f0c14180ed01d60e147a146678786149c30c88668ccb0e0c738461991422534450888b1136051c1e1856d1e86039c98042838fe203a414143518aaa3f9200ec01d052e50aa07dc35101f5030606086188c6f00740e386368b7b)) (q (ReplayFast.packedGroup 6 0x41ac0bc865f05e246a41068c62819b05441524027854a058c17b800b064a0a940cc8a9302c6031402e89e71e1a22fc44383f9175a12f45d191c516d63c8c8a987cb0e0a2e9c30884f3004e18b40bc84d71fba0f848d4847908fe136401887850f06096406686eb04ce262a25ec00b018a01741fc8bad054a066454983251e1a22fc443816308b6131414c86a3238a2dac79191530f961c145d3861109021baa1fcd09905490c9600580c500ba15ac2b48bad0d562e8a152c00b064a2eb457580c500ba0a94488918311763dd486a8e8116d50a9600580c500ba0c945d68aeb230622ec7ba90d516d6002c5d580c512221eac11d82a4864b002c57580c500ba1d4429790c316d61d3c552868b156e035a062c00b018a2e8c0b98aeb004a088454940c5801605cc5758025152603145d6832516d60fe487a4325864a1acc557851d136d0eae2b7870d09790316192879901890c9600583ab064a2eb21d5c79905810c96005817315d6009454980d713ee1ff4639874b0336071c1fc90f516d60c943af864d07550c9600589e70ade2e9c29c944505ff0bfc27f832487f3002c382870d262a2e9a152c6b50549019e17b806e80bb01745f3806715fe005c5e883f3833611240e383ab83c2096a02ec00b00ce2bfc0af8ba90eb60d2400b839917a22a9c1e78b7f0e660c6c1bc8f612872017427f406780162ea41d58be702c605fc50d83f327924394033854901b10fce00583ab17ce2ea41f98b450dd90fce5bf800b17520eac3348be68757002c5d48a1b17420c745538295062614dc14883ab16fe0d84104872b02360f161f989148757286c0c14153a79206641d58153021d0c2605e83f8860b199476d406f860a019c0378afd078a2bfa037c067060a2bfc26b854f06be1c0c9da853d0e0a237c56e873302560c2403782b928711c0e005830500ce069c0bc819b098a0d240ef454f95fe14bc381854f14c51c0e2b593b50e0a3e048c1454f86260692011c70d0045019e1828067168a418c1ab8e9b06be1bb41a487030a9e2df2381c30f03491bb65bf811117bd019e18280d700ce471437646fd80161eac00340b982c602e2376cb7f150a140445e888318e615ac0b1834913a21fdc5be870509e605ec1e080af1e8616745bc406780ce19a6553811b0e560c3c1a4836113ba19a41f9c85507431c1441a85f105d1019e0339182860b0e841f9831302e62bf418284d517162b72182c3a107e605cc1898afd060a2c021d0c3a107e700940b98a62874305cc29c834906260fcc56e8319053d035e00580d717b2009455183a115f62e9400b8bcd0c6e26c45ed43a181ae05cc5ec40d78016035c5eb86fd074215e438f8179235220f206bc00b174a1bf4551852f07421bb457d81630af215cc50b84d11e3a22ec45f88871fde05e4057870316f6427c61781bd03121c14387807524760c7414880d68e07002c5d286fd15460e843768afb055a43945ed80c7052224fa37ec3a10dda2e8457d40b98a9202e21d0cbdd00162e943768afb02c615e450b83490a5e0e7c91587050e1a231c5eb885f168a13cc223817916f601349e483a08ddb002c5d286ed09422f72376c00b174a0d8c2bc8a17063a14bc01584cb21864d745bd46e7823247dc81946e58f321632093c11b024d12fe6c884bf1a791b86022804704b51b4605b822b04a11b1e0b180cc8d2f09d401e4693833643f21dfc025077e2ad2347c119202d02d605a878d1f520a6a346c56102f519e6057825a8ceb148c27791c286b70d6c85b465b86b61d4a027c35b009d19261ad875c8c670d6c372462f86b61b9a316c35b209d18a61ad87028c0f0d6c347401186b6004206bc35b01ad17f61ad86788bcf0d6c31440c186b603022d0c35b1489167e1ad86748a970d6c2a5402d86b600b20cfc35b033d012e1ad804a8b270d6c2c9429786b60a5a17cc35b05f10ec61ad83b083b30d6c0ec419186b60642048c35b0121064e1ad819286bb0d6c1ae433b86b60cea2cbc35b0b2d13d61ad84f489170d6c245450b86b649d212dc35b04b513fe1ad8eea89b30d6c27f412f86b604ba25ec35b271d12061ad90f288eb0d6c716425186b6094222bc35b1ee5095e1ad825688630d6c62a442186b636ba20fc35b1b6d10161ad8df8814b0d6c05243b386b635921d7c35b1be500f61ad803c87470d6c6a0439b86b635421b9c35b18b50d661ad8db886870d6c72d42f386b6339216ec35b19590afe1ad8d82856f0d6c644428b86b63a32113c35b1d8507ee1ad8cb083e30d6c72f41df86b636c20edc35b04a2120401e41cb83e61cd20d8c35b076505f61ad875108ae1c5c38e83590f0d05de0dc82d082771bf4159871d057207c2096c35b02fa072c26c40a182e2107a04cc7571731023635181db05321012000c63300020d6c14c803d04ee09cc05087030d4608b408387750dd6087c04c8045103a0184071812d06da12f4046868d086210843c08b42820f188c173874081330d6c14c803d04e6028435186eb043e08740228061251612dc193808c80030d6c14c803d0d46026435a8053020e0dcc1be827102ee000409d821f043a4a8c145413b86b61b8c760400186b61ad4316813b1a2a345c2fb8c250d2200042f388ea82770d6c35a813b1c321b8c10f821d254635b20bbc35b1da2348c70e813b80b606c2083c35b0532) (ReplayFast.packedGroup 6 0x16223bdd3f905a11de68128f1087f70fec00047758e3e4bc410384f309064742150c73306f22f9415084fe8ec705740bd47618a7e00020e7c1a10c9a190c3828799115a0e44392885b20de23dc0e7475da03e0002380c53d09ae04ac18d873313260cd4380830704ad10be13d826f04a1002e005842e8dab002c36a472f80161cba369c00b0da51276005849c8d9f002c36742cf80160b3a21fc00b087d1d4e005934a830f002c0c3434d80160d3220ac00b0829090e005824283d7002c0f54179801605e23a7c00b18810cce00583328e93002c3c9473b801628a2396c00b26a9088600582208e1f002c5074707801625aa381c00b12cd1bb60058a068d5f002c4f946ab801625a2350c00b13fd069e00581a68cd3002c4a0466580162dda331c00b1371197e0058bae8c6f002c576462d80162db2311c00b13d517c60058bb28bdf002c4f645e380162ee22dec00b1779160e0058a968a9f002c577454780162dba28fc00b177513660058a988997002c5b844c580162f0225ec00b13f1125600587aa88f3002c5df443980162f2a204c00b17910fe60058bc487c3002c5db43d380162a521e3c00b153d0e960058a9a871f002c541436980162bca1a5c00b15b50d060058af0863b002c57b42f780162982158c00b178507f60058b7283971c640dd41b184220864169821904223d9c164417d838e0c6416940d78872000204cc5ab036616f2045c08b0001023632181a10f32177c1c7407986963612037d1690001019e0e3822480bb0dec09982990632071c11282b10749009e6178f5d088d008e0d18251003b178c33f4001804600040b1801d00ce009a011c079000242640138079000205c402e8023155614c478888bb117e20d44438fef00de2e0c1b081bd07da30bc03981d50c22156a037d1c5000301e400e896f00020c745814001804600745318079004e0d240378ca900ba14c41cf870d15fa008c00e8a63004e01e40378ca900ba14c41a4839f0e0a19543268fdd0a1e429c9d7800080470074013802500ba47fc297808d16060d240118afd07a64ed2046c01d23fe25bc18e80788047009402e852f0046009a03cc01d00f22c0404691ff055d023603c801d160205cc01380790a6e02341e4830f0e560d8400e8b0102c6287c02e8b3b00362fa41478751038e15241be82f702fa1b442cf81ca811b002c03c801d1602058c841835721ca067402e808d06821ccc1bd87930d16031c17b826f01ae132c2f78e61000a2f4c0cd8408811b002c3998079004e00745808163210606741bd87930d1601741ab82af21ca031c17b8f1101ae132c03788bb04462fa40a383830ea212542cd9052803b01e4013801d011a2fa404c84a100b9026600e8079011a2fa4013802507320aba046c079003a287c170801d00f20174015808d055e287c145408d804e017403c801d0ea23f347ba88bb1e3a2f8401582070e3e46a4331401d855a007402e802709420074046802700ba369c555408d804e0d8c00e805d055a12844fe80d70d42288c01581b1055a007402e80270942288c015815f06c600445f189b506d22e0c08b8546803b18dc2bc817f004e023400e802503f900760138ca901ae03440c28801112a1ffc41c87fd02be18dc2bb8bd50886479c89b868b0a0e141400e874909fe4cdc4808be2803b0a640138363004a2aac1898a230f3a18dca2a878d17060264288873105d20dc415486e90b12188c00e408d995205fc04681a0864b1c142f8418189ce0602179c17b015e02dc05e893f0413031c3634079841201e40b9805c841b1b442cf4079804e01e41b08c208413009c03c83610412308402e4209804e0834148807906c2009453185370412245442b870518e6190c98a8b0313a22bf203cc02705e6017403c820d15ba058c4de86b505220df48ff82f7150a035c2658531064a0d245c181e102fa39846238b79065a0cbc7b6432580f20bcc013820d15ba1ad40b182f709960a440f0834285e701e4106817315b908360138291041a0484187937e841b083403c8a85137a009402e82bd80560a2e0f689171f620bca106c9b1004d03161868f11118e217c1b0839080f3009c03c80c506920a4415e83c6818b47140628a63001601e4013806f0eb61ad41928027062601e4106806f09fa215c6398cb315f212c418c828a870b1964029420d8692009a062c00b00f2009c037875b0d6a10fc11d4079818a471403c896f030501e6062919f00ba14bc3a88583154a1d3c45d80d70d1601e2062c3e1041a2c0c0628ffc841b0e1435a813702fe08321f0c385004e01748e28da716050e1688c8aaa864b1eac11d42f380fe094a152cf750309088e137827b1c520cac1a141b18ec206c2106c02715562c0c4518a26825f0d2411340ed8692001a066c0ed05e503160ce8b02816b1acc05a4027804e0a940b181ec804f0a940b182f70016031402e80cd175a15ac152802703322a4c78888bb028e058c4f380d709960df43d583a718ce31a41138edb041a1d242af832d03c22cfc0978ba2841b1e443c785650d16147c2208863092903360058027054a031406684cb01ae1d4402e819915263c4445d814702c6279c1068b6b06f6439451480c70d1617bc24a8ba30882159426d83850d5e088a106c00b018a0174152819915263c4445f8fef110e058c79188410e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec157829506c20c340b181511e22231c42f859d071a132424a8304826302ec157802906c20c342cd40cd80024d0421340bb82e6006a01cc0af02f500a600d81730ea6006c0b1859c8037033400d80bb052a00a421c918311763dd41c580bb003600a424a8039047616f2076c3fb094d00e6066815f01760a5400d8029087215ac4fe8ab70dce0d7c1b3868b055e0f240ae93cc80530334076801b06c6296405d8295092a00ac6d38dc9055e00e40088029181103b60668363017604c40ae80ec826302ec14a80cd075a0aba05dc0cd026202ec1e48025055e1c241b281210e563f343ff883905d20aa4443877c8263006c21c80bb079203340988367099a1cac47787ff110e3fbc347876125ae191c15841318176009420a40bb87620c2c00d815b087203340b585bd026200941578255068a27dc3fe8f4727921bb439983791f4e02ec1d5823f056105ae0ad8579059e113c258815b07620c2c00d93c901c2113c25886ed017605ac24385e104ae07341f185f8876303340ad8025055e14dc00d84390af21d2c16784f90b7a27dc12a87fd0ec20d142c7819b07620d6c1ea82b089f315e416780cd02be14dc258844f0d66450425280c713ca0fea0adc025055e033427c815a896f15c450643ab8a520eaa23fc5690ed90bc60b682f088a7149c30c443d8b4a0e9221bc1b70b610bd617a86fe886b1f040f842c186320b02141c56d050510ce026847e885b1d64325442b803218ba061c0c30d4d05de0d98176880f101c2a243e5880e0f921f5c40707d50f9e20383e6800310f40004429886a0002213c43700010f761ee8000884b12dc0004423884a000220ec42700010f561ea800087b30f64000441b8852000220cc41d00010ffe20d800087fb106400043f78c4e0002044c08900010f7e30f800087b70f6c00043bb87be00021d7c62100010dfe312800086ef10b400043518866000219ac42300010c7e2158000810302040004087810e000218ac53b00010c0e1ff800085ff0ff4000407d807e01f20ecc62903b10b061bb8302856f06d41dd423f970e0bfa066c2b7047e0a5401282af07ee03341e4872b00362c8438483751e7a05bc000885912262c6211fc3f700362c8406683c9047e2cec15742818a0214c408d830d2195033606682af047f0adc1bf8006819b0a040668001047e2c648b18350847f0fdc189801b1642033415b91390e9605bc11f872908a60c640e383ae850304dc16040cd826e0adc39982811632033416042b780362c841a483f6819b14e420381370a8201ec15b81fb066a162c0f080cc8583006c59083f7034e1254342428180f60fdc00d84c7164104c62bc82ce8037006c0988751004a05742a587528263006c37682e100361d4c0cd8178825b1004479401b825a1e640ae82af0036369c14a412d98da1c1400d82c1025a04c400b8a3282630c7c0e4412d8ea24054160852f0f7a15fc45f8887213e46741e4401b8ea2006c58c90150db20a540968b0b0ad2006c58c852f0ea2164c4bf83f702ba0abc2bf831520d6193425c829b0262060c1404131852a15a4297857f117a220c1af87490d161acc58992d521a604c4000431580361c7c58c412d80360c5458c401b8db20a543a8801b033611242818705068e0f04096401b8ef20f2439583f7061e0d8458586d9052a159c292867902ba0abc78e801b023622ec45f828f219e20d4443807307da1f2c0e391508cf31b6414a875112fe19ec0e48fd109121a2c3828717058619e23bcc97f03051b664bf82e08cf31db4589428187921cac08d8313117622fc41a888705d20aa414085888393072433d465ba2ca0002306c6b5092911362268b688983130400045a18e0a190a25dc1c704b5103e224883c8817193433c4345897600020aec40f052a0574015803882bb0a5424a840f0ea6423c3de852f005615fc0f688bb02ba3dd478b83c9063618fc0c1414d8cb6014a04fc09f068a16840a681ed0ac6423c3064345813e01245c080810c7e095c847834487d30a6437585b10079027e04f804908160fa489f916f0b2646cc00f86d88817102c02491671f721c7441e440b8816459c3d8470987920c44157409f923a027c3dc460788fa4d42206cef3081a3b9a23fc47f1f7116e635986e51eb6070a25ac4b5000116d6116806c8b5b034c55d45a586922b122cdc2af0ef20a522a1cd61190203ac67f453f992e34446c843bd833604b21b8cb9f158a1f1c88a42fb8a860002036c03d0c7618f430385b904a201b495e879f061213742b2406d84a216d401e84b9077a18ec31e806d02da00c449e893927d20b42036c251017a1b442dc85ad0b6a00f417d837109720ef431e860703da05949ad825300da1254384406d84a216e42d685b5007a0bec1b884b90b4a1e84036940305a2505c391853f0b3628747f247a18c0e078c144479f808a4af41294709817a051438443bd8b6a16b42d285b9077911666eb8dd90d7236221ddc2710775028e05184588c17182c8ad443b887600023cdc89d00010b7613d803c819b0b7406683428f2f096c2ef87828f2709dc12845f38be647ea17ac2f505a51e4641e84948b3742bc34489f485eb0bd416840098012317c195859a8f1f459c000478b8336112412d478782520c223c1c25b2832094232ac3490ca91dfe63c80008107020c000477da226) (q (ReplayFast.packedGroup 6 0x91414d860e848b08ac11691cd257d07be14c800f037e09143c281ee848b08b40db827304b206ec398860e83df0a6426b822b045a06dc363828d067a06ec0f782450c660d940d3433d836e09662d782588547098c0eec275043d028e0278423083a071c20780a3067a132424c86b103c2500c91a803d04a210cc2f081dd009a135c151866a867b0a6419e4433807a3f2c128433d8d9600f2051c1e101450a162b0843302f509f60bd93b5067a091429086f90375028e05192a90512071c128803d1f9617842da804f066a07940dd812d8e323f72051c1c704a200f47e585e10146103c0278423083a0cd4096827d043d04b601e85b51fba23147318edd1dc2480c70240a3838e103c0278335014607842da803d04a217847e58fdd118a001a051c35f038e103c027833508fa07842da803d04a21b2c3378fcb03ba028c2648285025a125638a8fdc88fb0cac0f081c7081e013c21183350b6a00f412885e11f963f744628e2b1bda392c9018e4883bb17840ee442b895a1322207c19b08fa029214bc495055e103a027c42b0a76150402781c707ce0f94242825a809f028429d92910856013c9da8297016e07342d58151009a1a9415a93b506090ad62b0816502890a5e2a080a10a764a4421581c704b6178436e80370092047c10380e3034d013e2a0853b0856071c2f284eb039a00dc14b82b50bfa013c36e9241023d150614c842a8a7710ac0e38299032110ae05081c7032a07840c842f985f21ab40e440a18a7617840e6847d006e0f9429c842b0092005400981c70a8202840f091a10f0515062c584f6839b01340e6453b83c214ea1f3c04d03360f9a29dc1c70322096c293c04d006e0f9c2f29314855f1c7c157440b88863d0c20584688a0707842d944619896078e230801a812b0c0c04181e30129007e00f825689ef078408f44839482095a20bc4250035104e20984f7082d116e260801a88b338a434383428713071c128438396ea33b219dcedb06523a12198c1b9036e0cec198832b065238ba198c1b9036e1dcc19d42db8ec214e41f54087a23218b2033c32700cd0206043808080cf022c033426786a6162c0df42378b1631220ecc5a30b4e12440ec42318ec20fec06642059952006a0adc36d1e5a091c041815a8103020401741e987121d7a0efc2790079075e39690f7099506fe3b386e90035025e2648034812b000406b821f062a247201ac0351bb9023e3ee80f2806b075c6bd81df0656023c6c48dbf006a09b46ec4035838e359c01a8dcb03ae07044038d7b012e09946b7408f811e006c04a8dd50d7637640eb8d7b03be0cac8f24095812a071c0eb828f04a200f40478d67006a372c2ea804303be066c0df875b047906fe2eb84951412497c2814095811e0a4400d408f838e359c01a8dcb03ae35ec35a8299007a070440388af011e37546ee86c91bb218d42f68690811f071c0eb8299007a1b5c6ee4035838e075c01a808f012700f42418250811f00d40cd809310461f4401a845b038e359c0eb8d7b011e335a049c03503ae35ec0ef80950906335c04982290c6a0cac1028dd8812b02546eb4035837e075c0e38d6724ca323c01a81e9007a375c2e78f0b100e3e6404ac1d71af6077c95b80950656342c1358dbe83d306fc2ed81c703ae07a436d8251009a00dc1fb41e9837e499464781d71af607a41248cd701ce342c1338d6f0c1209bc6ec41e9837e499464785db03ae071c6b381df04a216dc0268fcb101a00dc26f86891f6e0f7c6ee84950eb61dbc6ed83310ba61c4c0dc86f303d106fe0eb81c71ace37542e582311b1200f41288fcb0bc2120c0268037240606fc6ee8dd9101a1b249388fb7013e48d411b42318462081a11bcddd062a137c0e38d671baa172c3ad84b90ede10e46ed82ff0e261bcc0dd4231853209246eb801b1baa1adc6ec81d71af6077c136832b1b7d08161368dbe83af075c11b823100360a642e086df04f6081211bc1e103ae359c66b81df1b12170436f8793085e09cc6df884b1bb235bc1c18807101217dc7d6882925560a4c6d286bb1bf908c60eb82310472362436f8dd7042227c2102c23904220d4a0ebc205001e08dc0eb81b70b6a09ec13b845906a6041e083801a840b09840ebc2331a1636243158237001e359c6eb931d100e20247d68829040a35bc02d929b251e075c6ec8dd50432369416d82791b7d08160ef8201040a36944f888e48a4b0fdc00d45038ec2163a198cd7b0662366a1a9c35309f31bac00d44d59a0635fc0758c84899b02bc05e80b70412190224fc3fb084a3f9a238c4d50035113e3ce84c10eb910e6214809f0001105616684f087c70c547ee43c987f612d424f43b18ade41521d5c04907cd0ade14d82b6855b0ab41af81cf00350e3635981c887170c6c31f4365824a1e1a182c1a703d90bce2ce820702c6069a167c53d05550ac6352801a855f17941f54295855a006a11fc72b11be30bc382870b0b120aa423882ea839b066c01b403990b61f6c01c80f682d70a6400d415d87f612aa0adc36d005e0c0c8bd4131917622fc41a888707da454443440c58522031205dc16305e500a607190e28037006c1be80290e66006c0998928805300a400d90630792058c1b08131051e071c0ad87510f1605ec00d8163017605442da84c918be4b320adc0290036418c1e48131051e) (ReplayFast.packedGroup 6 0xddc023819b07d6121c00a827b0c250dde023819b07d6121c1e083df0c9a006c308807306ee104c40188f50d7e1a2c00a43eb83361a3200dc16b0336006a1f4c26301290f7e0cd84ba87b31d8421440478336011a0f1c0430be5006e0f1801a80c71ad403143d58d6a47a20cac6b50329015e35a8056877b1ad426440978d6a025a1d7c49f00350ea635a925e870b0fa400d436b875e006a1aec44f00350d1635a879685430a8400d433d8d6a1e0a19ac6b50f21008e35a802280bb017400d43238d6a1bf200ec6b50039030e061801a863f1ad432443178d6a1cba17ec5a9003505c60b8801a85e7156c00d42e78d6a10fa0c3c6b5030d0b06160801a856f0ea400d42a38d6a2d3214cc6b50e910a5e35a873a851b1ad41ae42898d6a3eaa143c6b51c2d0a1634e801a84fb1d3400d426d85fa006a108cbe5003507e635a847683b71ad4a0341d98d6a0c5a0e9c2e70035068e259801a83271e7400d41498dc6006a0a0c6dd003503f6351801a8183121400d404b874e0df4198402180420a6c0a4404784da011c2c58206808f09b41a2802503b207840c9804b096205040f381f922ee161c06081a303b61244023827c818309b41a2802503b20784258814103ce45dc2c381f9009603f412d80c10422074c0dd81bf04f2181430140fd83c2064c02584910b3a158c07e427d853606ea0f3c06121da1d520ecc1c704fa13dc21781e10a9a07640f3427d84da050425880130b161614296848b005a157424884d304fa039492a806884fb09b42c581e10fe909b6179801325ce0ef4224822d838e0c9c2fd41f9982a306c0748c4c83cb1d8421341e3892612ea0e5c19b09a60c8a0ddc1490ea9062e0d380348303382c7128d330b32391a06ec50b17da0cac7218e410d6e3912051c6f1000d02560f08014812700dc20c4063813e1e0a00fc6ef03c50056051801f050e004c00a83530a560a3400781c7043e01240308256802b071c2da8013002a007c2958063039a0f7c027406380c6028c00f828704560a3429581c70b6a024c1ff8013002a02540fa868d094a03740724093838e096c03180a3003e0a1c115828d002600540c083e50126124c300925e8303004c00a80a3003e0a34143822b00c602540e3852b0b6a3f740bd85610302039425286010395060626b80dd8536350a04ac50f0836024c03f820681270f941f5900f164501fe29c853d034d018e051801f050e08ac146852b002600540e385b501ba058c0c0818b00c601fc20d81cd025901fe00980151316013a031c59d002600540318fb9009a05ea031c4d71fba05ec007830903f2077c1a9401f86fa028c00f81c7002600542da8063037601340cd8fb880c7071c21981b700260054024926f07d63ee428b831f06a6012400a846105361a043c28fc4803f028c0098015038e16d4368809300fe007c0cd81cd24ca027c18a841906a6133c0078289257a039465491bf034e15840f6401f80fe024c02481c70da2004c00a85b50096007c017806324ca00dc04a40638096004c00a81e50536018a0f2c1c704b6124c024801307aa069c14b8ddc80ff024c02481e5009601fc12b41e5802600540e6808a8127028c04941bb8026071c12d81e504a1024e0098015038e16d410f81bb007a094404981cd062a0fdc83a84ce8377071c26b8013002a16d40db82770c26066c0e6815d07be06ec01a816d21fa1bec96641e5801e09dc30941df820617fc33640a3838e004c051804d009206d612882730c25028e0da8013038e028c128827304ae019430940a3802600540cd8fb9038e06d42da90fd03ca072a036c27302b5013e14d85d0802b17842ed83528027013c21180a30982006c00980150b1601b40f0836a80db07840e3801300da013c211841d043d077613681de80db09a434b40158026013c05184c10036108c20e81c703c21d9c0ee803c802708b43038015014601b40a0804f096a004c07282070b1610740e3825d046a047a116c0a3009e0d142f084c1066a09f411690750cfd09f60e3806d04bb0784128406d809e028c1a2827d0bc212d42608335038e3f2c007824904ba492c03688c51fb909f626b8fcb03e9097e87e817a84bb3f2c0b682f11fba1dac5a64135826a45ca122c349070906be50083650905064631c90aa825b058c0bd40a3809e108c20e81c7014606bc92081c7035e028c115822d036e013c21183fd083a0cd4a01821f04ea09c412285e5077600bc096873702060b42096c0a3036e08ac027841d038e06bc2119403045a087c12283bb005e13742f082710d8e09d40df825b0bca170c112830b0ff6064409683c10e4a1e043c8906b084a032c2a180910a7e07bc12e8333236e13ec396425d869219ca12ccd0f192a03ac6c74245836e0ada0f7cd85191603ac68441af825a028c02783fd0532098413181af07760f64142842a835f028c131826104be09741198299045606dc027841d048a13242ce856304a606bc3ca412d814608ac0db804f084610740e383dd07aa0a8c09684c903de08cc122c2b502f507be027841d0846071c10f804f07aa04b426481c7066a107421180a3045a0f6c1ee82a309ae06dc1fe827304e212b41f7855f0ac209f4182412d809e0f541ee83db0146108c1fe841d066a071c14c842504560a8c0db812d003e500c017412d83de08b40db812d0376))) (q (ReplayFast.packedGroup 6 0x191c382817d15c501ae00d8027014201cc26385ba80cf006c01387bd0fe50116013807b1fde1044093883f027d009e049806b0cd2019c0508179004e43949e4868300b9009e049804500d60e3c013870500cb040427940278036024c035872b014205e4057802707a615a4297857f117e221c45e8295078e19a40338163096e1efc39e8549016e1934185861106da05ac0e3821d044a00f4032827104e6091a022c01b004e01ac04983d30ad214bc2bf88bf110e0a541e3866900ce136438680b9071e1cac323873d061618440b581c7043a08942fd803d04b60114115827104e61b1a05cc01b00d6024c1e980270ad214bc2bf88bd1e8e0a541e3870d11da31cc03390e50e96031c3af8467013601cc02e406b8126030c14a806702a22aec1be895901fa02e400d8027156a239c463885f117e221c45e8883117620d4297856902d62a441b0830f213e30bc1c88705012a162427982a9038e2b04172840b050601ac2718d488187009c06188e7118e217c45e8c73004e15ac07e80951efa1c140cb84f313a22774545419781fa05ac033813986fa14ac05c40c38036009c0339183118e217c4ee91c5150d009e0508093018602840498139003602840498ab10ae22a3439581eb004e0e944858abd1fba1c143a38f3c804f028404983a5004e0c5455e8197151a07ac395890b02730a54562402780ce0df40508093074a0a5456284070692137c2918197151a0d8401381c70736101401f82d7120a04e20cbc0a10126030e4a880b900cd024e8ff8066810f0bec40f40678186019c00d81bb010e02840498b0902be0d241e7911902e1024e00b801b0ae2021c05081e7032e135c97393b50a7a511438283491efa249c42f844715ca04ac18d82cf25ba0c1c04941e781421c342948087223a2494490888f110e126c84f82fb15ca022c1554145856205120ddc01b01420a543b24067818607ec14a81bb010e081447388bb1eea3f640f3801b11ce22f47a389e1059600440338b9a840b006c14a81bb010e28dc0cd820f0022035400d8295136a08445c641fb818606ec250808683cf0c6c15041bb8a5e021c0dd834903260e7a0ddc01b0a5e021c0dd93b5211e1c144c18b0d11ce22fc443909f0e022ba20ddc01b0a5e1ef42bf88bd1e8e0a545868b1b00cf0c9c33e806683271c141fa4171803602841cb40878142021c0e5412f8716198a043c01b010e18dc08092e706823c7445e8f47052a0c744338066820303f404a40878036028408085ef0d9e004406a87cd010d040647388bb1eea435445e815f052a03f404a92e72232199449a81d681a3006c2b5856907c1030e14a80a1034e0344061843d05c5030e00d80d104fa030c17b83d31d420e3a061c0d101860a5405081a705c60d240808a6e81a3006c06182950142069c0a48c3501a204045328a6f11ce0d24463885f09e2111c52f4101852a0d8c4fe85ad082e49ac45d8f751fb2061406384a1052a09b454840d18036028461a82f707a6239c45d8f7521aa13c41c740c38316028600d857902e2009405080c30486064c1138349004a05c42bc80c3052a29bc00b83be8187040406180d1014200940b8820506ba064c03d8cc303ce34ca061c01b014205c40618637052a064c0978b0c818702840dd85370186064c2c640c3820205c43b08539018506ee00d80a102e20a541ae819300f624341138cc307564da41a48b1a8203006c0508171040a04040dd8b0506ba01ec0c9890d19862c3c1d593688377006c08082050af2005c1ae92770cbd040600d802502e208142bc8a67002e2ab2050c02502e208142bc810104aa028400b8a6681430404125845b004a05c4102807b06020a540c98b1501421ccc2638349161e0dcc0fd8539121e06ea050c20502020c040b88295162a116c03d8ae11992028458743018af2005c12ac01b0202092c0128171040a2ab4582829507322fba080c01b0496116c012817102020954532807b052a2c3418084c701a90c06050845a84ab040422d802502e2095414a8a6f0cce0284534425588e2116c0808171052a095457480a10cce2b8a12ac45b00f6092c0808127061a046c7f7830110b20f041e18fe5052a05c479e8b1a8203116c1f8824b01a204044488899100a0612080c01b08b6009412a810108e22a1a12ac25508b5092e00d845b004a05c4102824b0c6e197c12a83d2849705c4102857904960d6e00b854e8497116c012817104962cd417b853500f6030c1ad887d06ed0d6e22d824b166a1f141ad4377924643c21adc171004a0bdc03d8471037a0d2a125c01b004a05c42bc8899100a092c4fb82428497224c401845b07e200940b882f70a6a01ec12590f112460d0216dc0131fc90a7614189a684c70cb459f406782d6149403340a18a72028427740c3803618dc1a0856d0786114c272870501860cca12ec01b0a4d072e0248368836b00ac2a7419b803600ac58640498036005c2f8404786361b3200dc1c7008e006c0e5819b04ba06dc0da835b012a012413184bb09220b6c14d86810b3906d612e819b06ee011c14e8095091a08d40da821e853b066c023842f04c6184a12ec19b04b9006e00d819b008e0d6c0e38095085e0f7c131829c87bf066c2a6401b80360fcc306435b8336011c1ad438984de02521bbc1e106ed0a766798e71008e0a721bbc19b0712) (q (ReplayFast.packedGroup 6 0x302033c01b00ba013c38280671e3a22f405c88bf110e0a5416080c1038e1ea429284df0132231c3ef8c730ace058c0b586d10e961d7c32685e704b600f41c280fb086e105c2cf837d00da056c059807301d503060278705008a009c79186648173006c013805d00ce3c7445f8887009e1c140228f23058218b2033c02700ba013c38280451e2222fc44380671e460b04265406b8036028405c405d808a02840e591c500ba01cc0278705008a009c050915703f9017602280a10396017403384c480cb1c7c027405d8036011405085f1004e04dc14a840900ba07f40f5804f0e0a009c7918909106a1cac2a9811b0a4a0bcc0ea83ed05d60ca40b7405d808a028402e81ca809f0114050806b0396071c02280a100d6019426286a1052a10240138137238a07f40f58cc90e5601ec27d837d0a4a0f0402780c10bd501ae013806b01a203f459e817481fb071c08040d1838e0a5403580fd008a034407f810186160b4a07fc01b004e01ec02290d102ea046c31683c3099503f6013806b00f60114298829501a215fc46387df042209b4075c0c701de02bc27f406b804e14c4022829501a215fc45e8c7300d603ac0b580fd06fa14ac082866501fe02543a585250ebe071c3268100820b05ac07e813901d503fe14a80450cca1c341f184ca81d701ac0138531008a0a54068857f11763dd409b80a1034e00d420b80eb04fa0d2c4fb854681d7009c09b80a1034e00d420b806b008a03ac063826d093903ae013806b0a62011414a80d10afe22ec7ba80eb02be2722075c027026e02840d3803502920114278834a81870114013831d13ee11e2035c0270a62011414a80d10afe22ec7ba80fd00d6030c1be80950a4a03ac07f81c7020317ac02740ff818205041d340eb81fa02540b580eb06a6013c0d1824d09fe1d02027c0fd02d616d43a0829b009e1d5c15b82ff243d03ae060836b05fa17aa061c0270a62011414a80d10afe22ec7ba90d501fa05ac0138531008a0a54068857f117e221c18e8015221613cc1a0406b81fa05ac022852b21aa0df4355405980361c7c3bd4045852a011402c806b00ce006c0508027026e05e405b80bd034e260c0f6856102ca00d40a280b980264a4403bc31509dd01ae00d834902d6011426f8027026e02840bc81c7017a019c0d3820f07460ecc01f87af042203f4403880d0c36005420f88af0fce13bc279869502260c5415c848f01fe4a446cd40678036058c0b581c70b6a0284013813702f202dc05e84d701fa05441be8015259a14ac36384ef09e6074c082850f0a221c8490f866c80b3009c08c805918221ff4423802706921d2c9cd836302be0cfc18582a9038e0b2202cc01b02fe009c0508da70ec9011600d806b008a049c02c8067038e05ac0138501117a31cc2508099062614dc05081a50caa27441af864d15c616d407e81510bce00f40368107252213e2036c1c702d61b44292806d05e5019e0138501117e221c45d8835062614dc08d923f047e0a0202cc06b008a0164395802702360c4c1a48f3d06c20dd442a8525106a44c41794059803601140938027062602840b88b89172e2b941a489d11216131c48d89270a0a051c42f839301d6054489b8b90808b006c0358127004e14dc08087bd0afe01145c68361038e05ac09840458036009c29b81010f7a15fc45f8887117a220c45d81471eea049c18981370142019c0d380c3040e02bc0228f4300b22e6c57484e3219214147fd4059804e0c4c09380c3117e221c45d8f751e46138c0d48b1a808b011401381370142069c01a841700b1019e0808045013201ac033805905620ebc20b83fb050a05742af8035031a1d043ca836b0a220002022c01b004e14dc3de857f117e221c0938313008a2cdc2f440678036009c29b81010f7a15fc45f8fef110e22f44418127062601dc03381bd049e2e6c59b8705017101de00d80270a6e1ef42bf88bf110e22ec41a8127062601dc09f8b9b02361cac2a888691e46171c37a836105d104fe00d8443004e058c29b87bd0afe22fc7f788bd110622ec0a3806b0a4a071c0b582f3081613d409f84e309d209c408b8507185504fe22180270a6e15fc45f8887117a220c45d814706263fec39f847f0a0a214489b80e708dd016600d80270a6e1ef42bf88bf1fde221c45e8f47117615cc0938bff172a1344388923f10d2062402c81bc8203006c093806b004e0c4c29b813701421d945fc8c07173e15b408d872b02020d8403d816b038e149410f81d505da0dc441b88351106242479184e302a2102c600412780d605ac18c87388187006c01380a10eca1ef43bb84e115d101ae061806b013206c40e3816b09e2009c03981270626131c29b80a1172e14040d28655118e0d7c32687df04b61b8436880af19de1b1a093c4a30379030e035807301864714080c027062602845cf811b037a1cac8ab836107421fba061c01b00e6009c18985370f7a15fc45f88871fde093c0de8b370e0a030c0be8b9a8187006c01383130a6e1ef42bf88bf110e01cc7f7824f166e1c140de88bd11061fcc03580b989c6006c0e3816b02fa2e342058151172901ae00d8073004e0c4c29b80a100d61d943de857f0af622fc58d88871fde433c0de8b3715d2024e382817c80d7009c09b80a1034e01cc18980d300d6140414088bf110e3fbc1278509166e) (ReplayFast.packedGroup 6 0x1d8425a825100b6004c04e8c4d0c2210ec28d922900d1016e04e80612452039201dcd1b0076384c02d83511ce637c420e81e31ccd00ee68d8df1083a399c02183511ce617240f880e904ea00ec0df40e99be207c47158f0b100e3e644198e7704fe0cac731403b801e08d40748e1300b6338c01d85f281d3031c0078239046a047c671803b01d20bf43ad81330402395a099c5cb001e08d411e838104e20e0a074c611040225da056c013046a03a409980ad04ea384a056c03b015904ce00980e9001e08d467140e9801e03a467881c1100e3eb4947827519b9048625a8230821717840ea819700dd04167298677068504061fd831e81ff058c0bd80af017a02dc10480f2811b47041b0817102a20df418f81e11cc101760b184cd02f5013e027805d00d70d84175405d80ba013c0b8830f00d638ec083406b82e247fc09883610a6e046c395830f078a0e4202ec06b009e05c4012830f02e601740828067011a14dc156406b809e0c3c090817126fd013e027806b0202034488c919f02610346068802501fd0406035804f026603fc0808ba1057a042a099c06b223215e4095c751022700240d3803501532a9418f40098ea204cc0b1824f21ca0dec054827b067e0022035c04f02de01ac095802502260d5c18d819b02ae00d40ca82fa81bb057c1b1823e804f08bc013406381ba009a00dc0270036018a12fc01b04bd09161228026867f006c1ea8026867b177401343358036469a01bc01b006d0c8e9428026832b006c0ca802680af009c00d8056863f009c00d83bc818b03140134097804e006c04b431780360eaa183c01b07c90c0600d8438829b053401342ff8752009a066c01b0199027e00d809e8463006c11842fd804e006c1a2420d80360832179c02700360cf2176c335004d008e00d8023004d0bae610802685cf20bc01342e58646009a00ec02700360072171c01b0e850b7e236802685af14cc01342cf804e006c18f42cb8806009a160c317004d0ade00d86d28023006c00842b180361b3a151c01b0b750a8600d859e85330b9c0134297803611ca0c3c0270036061a14ac01b0ec90a4e1ce80268523006c1a6428d8ce2009a144c557004d0a1e1a780268437006c10d428589fa009a141c01b0985090e00d82428503006c3a780268197006c06540a9803602a213ec01b0aa909b6013801b0545095614c8026849f0a5c013424d804e006c146424b8a1a009a123c02700360a2211fc4af004d08ae4d18026844b0f34013421d8b2a009a108cfc1004d083e7898026840b006c48e41fb803644820fcc01b050e009a0f3c01b132d02ae00d80aa83b73cc401341d98afa009a0ebc3b9004d07160e2802683ab07e401341d3803612020e7c01b03b6009a0ddc1d9004d06a600d91cc834b32cc01341a3a4ce009a0cbc02700364a520c6ccd1004d06266b1802682f3440401341758c2a009a0b8c291004d05be00d8b8c82d7195c01341618ca2009a0adc6b7004d052635e8026828b1ae401341418cb2009a09fc64f004d04e600d88d7004d04c600d8ab0824f006c32f411380362fe2085c01b15bd035600d80d48213006c31b410780362c22082c01b12e5040600d89c281ff006c54340fd803618b2075c01b0c45034600d8b88819f006c2f840c3803628ba060c01b0bdd02e600d8bea81671b0401340a18c2e009a04dc60d004d01d600d83e080db006c1e9406b80362ad2033c01b14c90196361802680bf1b14013405d80362c32027c04f02e6009c00d804f052201748cf8a2716190176013801b0522289c56f404f8036013c02f8b8900ba369c56f405f804e14dc189813700ca069c03389d700be0d7c0f083191fa9019e013801b0522289c58440658036009c88883bc809f04dc01a804f034e017400d8027026e069c872837b052e0c4c29b806517f2183402f827b0de10196013801b026e069c14b837b0266058c3a880a90632314202ec01b004e0a444e18b890626275c1af80ba809f006c0138291009e2e344e1808d062614dc02e404f8036009c29b8313006a0a440ce804f161a441c02ec35f039d013e4d88026808b009c3ad860d047500b6346806f085e03b2013c045004e04dc0508067034e013c382805d00ca14c40f681650ac215ac91588bd18e61d2c3af864d09ce00b401a806b02d618a40a2404580360194033804500da18dc013805d026e02840d3804f0e0a0d044658207015e1ea401a84170a9e46f43298443068e0f2c085810909a21c1c3818531245622ec0a388bd0ad615cc3a5839f22524cdc0b080b30136479c89b80750bea141437b91248167006c013805d0a62013c3828065008a019c03683410c6e1ea409b80a1034e00d420b854f088648ac45e85730e964cdc0b088cb040e02bc8de810b02121c1c38180cf05be1eb40b5882b100e0a4c45b81c71ac101b602e80270a62019491588bb1eea04dc0508067034e01141d6815f13ee1d2c1af89c909ce031c064806d03ae178c9e482b102d613b2036c04f0e0a0174032856b004e14c491588bd18e61d7c2b98347070e1734318845d0899019601381370142019c0d3805d009e1c14022806d11ce019445d80351eea0a541fc87a9082e030a036c01b008a0a541f0406580da017401388e711763dd4033804500ca0c740af89c9018e09b2036c05d11ce22fc443804f0e3e)))) (q (q (ReplayFast.packedGroup 6 0xf5c237844103e5002600f80970016002436a809b06f64394127831f04f6028a004c097223200240d340698d56060a033c4410139014e308805280c30654080405385f6022c000404f83ea02dc040404b803e002c36a40018002004c21d4041832a00d2014c01f04420d0200fc0290096007c03a91c1009600a400f80750012012c07e804b008201b40678f11117e3fbc08d801f00ea1d4444388bb106a00a40b181c70e560c4479187cb037a1c14308807320d60b440bd82a904921872014c04b008201b400f80750212013c06781a71e2200d445d831f0ea23dd45528028809f012c060801f05c201d2020c04b01820094027804101a9013e0258025019e007c03a8f1d11763dd402781090ea20ac486a8035015203f2027c04b003e2e8403a404b803e013a022c2fb0199007e025801f0eb60d240228053004a06740338313050a0a7c42b801518e64c544e880d480a7007c1a4875b05c9011600f834906c6057c0298137004a05c406e821112ae02e402280d080a705fc00f83490096014c17181710a05014e1cc801e8097007c0258207069205c415f80350482004c0ca83b3076e1082025c01f0692039406a804b0eb60c4c386829f002a0d62025c05300c204c40b9804a80c3014c00f80250186004406a80d3020e01840a980d080c3044400f40538af2007c3ad809b0d09012e00f80d300cd007e00f806102e6042400f8053004a01b40e2817f21ea03f418c81c7009637d41db827d1d2d012e00f8053004a01b40e2804a80c3007c0308071004a01b418880fd200604242bb815f00a60f2415b812713921ff44008f4718e61f6c034827d1fc901c6012806d062203f4801810902324f2418585370182028403d90e7024e2a948c886b30abe158c28e8519094a036c2c584e680c3007c012806d0a6e018418880fd2006042408c8071014201ec873823b024d01c600f802500da018418880fd200604242bb815f0e66014c3b0858d096a0adc09389c914861ff43ea889b12360b6c034c74b0a6e035410d828d070e410c272844b027a06b40774061803e014c012806d038a1d84914858d009712d402540538e0a1c3498a80d4809704240af874b003e009403682b7024e27243fe87ff1002004c6398887112a3f9406a821b0e1a191c3af873f0a0a056c24b401f819e15ac2c088bf0eb6026c00f806d009603548a980fd06321052025c0c1050e0c54a229223031e03f200fc0c1003e01065a282b10021007e3ad809b008208b400f4041819e15ac2c088bd1e8e14bc06a870d09ca0f0445f875b01360c2c020818d032a0b34206404185f6196c40f82908053435407e401f819e15ac3ad8581117e007c06a8189062a3f7400a80531d39007e2b58581117e221c45e8f470a5e03ac899870d0c8e05e4272873f0e561c9c394804102ea03f44cd8319027e3aa2005c01f001600a43ad809b038e17ec1a48053044d00a6122801f803e1d6c04d81410396058c014804b00a603a477c4029803e131410e81cb0016021c00f875b0136072c005802900c2073c0be81ea8053058c0a08ea91df207ac014831e80c3072c0b1875b01363a7400980610eb6026c26281cf0e1a3ab2030c0e900ad007e2b88581117a31cc00581410e961d7c38281c705a5002e3ad8061002a026c034870d064e1d6c00a809b00c201c4262852f0496007c18c800a80e315c40a0830b1fba0c5403881cb02c6012a038c581031222fa034c74b0ae2050416a875f123624947e7858100d1012e02981d31df1007e18c809b0282071c0f085b502a2012c1be831f0b4e3be419d86f103f20acc00f827b1e5901a67ba831903fa01a486a836880d305441be831f0a3e3b6c633826280c305c41858349270a069202bcfd325ee065418a403b8bc2065c04a40158076085401d85d9058a005404d80570e3201842da81f880c300f402982bb0679015e00a82c505fa0ae4167803b0bb233dc0e789470e460bfc10c8203064e136c33086fb0bce02dc03081a7019605a41b683fb01b2015a030c09b24860b0401e4015858a0bf415c803b0bb21844382830b02e6005467b81cf128e1c8c01e82ff0432080c18c84db0cc21bec2f380b70ec204840658069012216442a184d5065207bc13c80250af20964030817126fa1c6c6808c830b9e1aa2030c24300e20c741a0834b00c20422038c8ef0ffe221c39f4015858a0bf401d85d90e323f9450e868902da03a401e82bb002900ee01d82c503c20bf201dc03b058a0c9c0f080710bbe16d409c4071816e02f404d803d037e01c40b68437034d01c604d808e80af01c41844053832a004c03b403b8076177c0e781390c7618f426b803101c900ee04c8213059e02dc05e8173007605b41298083006a015c35982b480770b1418c821305721da401d814d06a6077419d81e70596029a01dc58b037e077401d86b300ad00ee01e81bf04f600ec0b8805302920a040c383671839014e0298e8906523b7a04cc2c5013205b40f0821f01d200f413a826681d3177c0e784d7048d026616280e501320b640f0940281cb3f940098688814f10c4627832918c1027625a806e811f37a46c981491bc50186395820e80b737c425a876100b6029c91480e504e609ec0308e131cee328c956881510122fcc73984230382399a02dc0c7007a094432680af00b6017c04788fa80b7) (q (ReplayFast.packedGroup 6 0x24005801f015e00341ee93b5168a0bec0128171001e006c4c18b1f002a1a6c03981ae80371e3c006c01b006600dc05e800d07ce0abc9da400d8012007c00d92e7001e00cc01b81c71742009409b817100822c5c1e18d5b1cca381c124803f1dca22dc40687e7021a003401540418012007c01b80af02e215a42c090650d362304063807311ee002400d8171064e307c255868b05cd00de019801b211e1a3427f81f3006e010418385a70bca011c1694041806e006c34680e1064e021431f8256806f1a340d981d101c2095a019c01b001e00dc00d800f0066066401a40338012007c00580af004a05c44c18b1f0d3601cc1b2803310c22c6a01bc01f001600940878b1f0ad2160445f803316364ed497387050782068a019c01f0016009458f81930f51006e0a8800b0036003c537800900f600140b881e106260c8c10c8e52803705442dc818a8033145447c400f838e003a008c00902e21162007c0110036178400782490d1a00cc25480ed094e18e40cb8037060e143c2008019092900ce00783890021006e004801b001e004404a838904d207741b18e1f1dae38e46928e03231e356200dc00f07d20042007c009002200d40b8817f001e0d8c73081dd0129003e00481710bc200cc007801b1942114413d8094806700242f081710866094403f816d0d2609b43b78e708023002400f81710aee07841a18e651bde0ed42ea81ab008600440198e2904a202bc6a581c1100e20344078f990fce11ec1b1815f067221e40648bfb045204742228c110ffa200499b87db07a240f408a4033801205c401983631cc100ce004801f02e2003c67084651bde010c0d583b50f26070468c880717f604746088f751176160400b4011801205c40f08e651bde010c0d583b50022096c7358629017a352c45b880706c6057c730887903ba2fec07c80be8057007c0b082331ab64aec71f400b80120d24004800b02e207842e2400b8016007a014c01f0ad21332008c01f26da39aa004c02902fe00cc00480110342072a008c011005600a2004c011005200ac019802902fe00240e5804b003e004402080af0c9a00cc014817f0396190c3828b330ea21e6424481cd001205b47f284bd0169010600f80291d3e081a015c02b0af20102025c6b303850046027803300961d44014852f0022002455290c3071d013e00f8033009615e4027852f01be22ec7ba8029005600241fd801102be05fc52489c906be031c02982ed00ba019c32290aa80cf06dc3a886b30e3a1d0202ec0030b2e10b4182820702ca02f409d4053806600a4025802b001229241af8751091212e402e85970372014a02ec1b700a71acc3a0404f801208ec019804b0a5e00a486180330012198c1c6404b805205fc00481cb00931e643cd4033803e00a400b801f006600a42bc800b10da1992019c01f005243bc004809b0475004600f80290012009400580491d3e00441fd82fb00660a644368c2725ba1992019c01f0052009474f8003009214bc00490c3025e1acc80d84e705690046019801f0052009402485690b0222fc4018e9f00161c3c008886d07f2199419082888067007c0148025009215a42c088bd1d3e1d44019804b211e007c0148025009215a42c088bf110e132c39582df03b20c2c382851280971d4455280088067007c0eb819f0e0a19341768fd08053007c014803300160c74034801f005200cc025830502ca0bdc0e585690b0222fc44388bb106a00241a5872b1e46046c1888705038e162417a82a905d20d7c35982548097007c0148033039615a42c088bf110e22f47a3800b063a14bc004908f0682012c1a5872b038e0c9c1fa870503ee1cf41fd80528097007c355804b0126075a025d3c907f60bec96e804f055500ce0a880088053007c012817305ee00cc29c8761005208740eb85a1063900ce00f802500121aac17b80330342190c3cc86e509121c1425a82f903ae00a2019c01f004a0bdc29b86ab00120c74140874b006600a4199821d076212d41fd83c1085206c40f24033803e15c42779445262a1c641e0870505861d7c4928921111a068c0338468801300242bc8033009601b4038805d0d560c741408075068213bca2293150e3228ec04a4075803e15c4221857509a21c343a5875f03d2246c057876310a501c600f80090ec214e4025803300ba0c7410e834080db0d6c00f405d803e43bc004404b82e60022019c0092382007c004802505c21aac11086688013007c00580090d42072c20481630ea20df40f0817b017a02dc39a81f3038e0a82004c31f006a012c18f80090332017400f88e7117e3fbc443856900160f1c332809b0f961ddc0de822702ea00cc11e81c71c15017600f804b00ba239c45e88830332058c2218569063e00240bd80af052e3d0c23783c10c9a19d433d82ed003e1c1447388bd110615a4221837d02c605ec057846f117e221c036838f0cc602ec0a4814502461cf2036c01f0e0a193447388bf110e1cac791871d0e7a19a451d814903c20a4a025c097034e012c3a8800903c20c9c0e385b503521a6202ec31f00ba06d401a405d803e002c23c8ba1003e002c23c80090a8e01741af85690b0222fc44388bb106a1cac2c1811b06223c8c19282e880bb007c0b185690b0222fc44388bd11061d4435790630b0605ec02e87cb015e02f405b81490d8e) (ReplayFast.packedGroup 6 0x1ac8e28033000624ec1be8028800f00048e2800300122a32001c0050002001c012908f17422c5c007800d1622000c04f808b03c2007a001c0011742001c012908f162e002c572800f001a2c4400a897b0022000c0aa84e705dd005617d804f07e2006439582d6802300040128ba1000e002c4bd8f1f029604941b28010801f00040128007174225ec009819505f6022c00a812906ca20640074015804a065417d808b1e3d003e12b83651e3d002e0008025000e2e844bd8182800f000400781830002003c8ff802500d6423c5718327000e065403a800a800f0bec003817b02ce059404080118d320744241400fa3fe0e2c0358962801700345704005802e00140009023005a231c42f803300360c2c31f8183204622ec7ba8067022e00040f081c7064e0fd42da86990c7e1c5c1b784dd051606ec957814f0bfd001e01980af06ca024c0398158800b00740bf81a70002005c00e902311763dd403780c7006a018418f86b3095a158480d4001801600942bc8011000e002c000807b001e004c0e38005062e078429c825d0499003e0f08021002a00cc0058001001e013c56540219fca002a00ac00b006a004c00a8fe5001d005601a80130066000402781e11b0d003e008800b0af2005c007401182e6002e0008195006607840084001804605cc0008073006600540108041007e020c044802704a6002c01c801a804f0054011803f006607844664021804600762bc8016800307840004015804600942bc8007802e0072000c1c700461d8416785b50da200bc00081f904b600f405e8007033a03ea003c027038e16d40118761005e00040fc803d04b602f400a8007041a1b44167803300164df403c802104ee09e413887850cba1c6c0188d3d1ac2363c1aa8d00804f008c3b0802f002a00cc0138135046e308a017c3030a2a00540e38007041a16d41678023006605cc013800b00f21e243c280950aca06a4129830900a1009e0e386d1059e4f24184802f05e60eec0284015838e008c3b0858d002600cc6518e671be2016c2ea8d1b00aa2864305807d2702005472b4023813600ec011808d000e0c7c0e3802707b602540ee83e91bba017c052816d002a097a013c31f00860fa4052833504d2009a021c31f07d2029419a802704de060201dc03b0047001c18f808d038e382c1138c6b18ce0a3c77380230c9a092411a8cf31c8e014c024804b06720cdc42981c111e2201c8b680b28047001c18f808d038e382c7738043044e31ac633828f1df201fc02e804d004608cc72381c1100e3eb47cc86f106720cdc42987d511e20194039826501e245c47124065851e035c308826500ca3b64712408d800e00cc18f8011813639c2003c011000d0026046800880d701ac004401f853a007a04bcda70011002e00586730011024e34d801e81230314004408f85d60022043c47f003d02165d8800880ff22d400f40778456002203ac225003d01c60ed800880df06140044017802e007a036d337003d01a679a801e80cf3044004405f88ae002202ec467003d014e058801e809f0f0c00f404d88ba007a025c45f003d0126232801e808f15b400f40458ad2007a020c00b130500fe1898008806f0c34004403382e20022016c363001100ae1b080088047118c00f402182d6007a00ec00b14dd006e1c8800880330c3c004400f80162c6a003c1e10012007c00780e3001a004c00c800702e20fec1538e731a360644011801d1be202b434684ac801f002400f800b001a0fec25a80070032003c00d8171052a239c46387df01ea031c346912e803701cc07380010136144417d81a7268e344c19f878c801f003400c8007096a0fec00780730002026c17d81a719b1003e00f8009001600340b884b5001d0066003800d096a0fec05781e102a2026c00f8009001605c46c981a705f60004039800f8d360a52003c151001a12d41a88423001e001c0058009003e18440b8809b052a15a42c088c111ee017c3268467054e0b1c6e981ff0416069c7118e09026e225a003c009001e05c4008800719c61a3400c826104d6337c1958cec80330fec8974011801a12d404d400f83c20b3c007800d096a0fec35984ad2156157c1bf809b0d3d003e004801f001602bc0068171096a031c07990650faa0a9458f400d801600240078171001a0fec00d802b02a2062c3b080bd0032260c010802d00223f740fd8b1b019a085c3b8402d804200640a8800d0036062c1fd83d9038e042c04a826f05b90086004801f001605440078019130600ac006801b03161d8405783fb02e20574076868b0ab2110422a802d0efe0f6403983c1038e03dc3eb888308d615b458d8fdd07b6005414d802105060c2408182c8805b002c004801b001e054400c8a6f0316003401580af07f605c4308806511f623d43ee888701ee01cc0f281fb0e0a0c4c39f401982a2003400d804903150046004800d003605440c581710c2200ac05780c701e61f7c47e80650d1601bc22a80190ec20fec008809503c9004600485d902e21a0c10c821703be041413b8010805704b4004801b001a0fec0b8818b0f361a3404e80ed237e09bc1118078803700341fd82fb0036022c213401b8012002c00f800d05f600941fd8171001e006c01580af009a0cd4022830100e6276c34d8b1e8057006c102800d0059006e00681c7005a))) (q (q (ReplayFast.packedGroup 3 0x1fac3a2861100c5001e0068007002e2b92003c02b000d003600080030255002e1bc835f000e005c1be8ae4800f001401980370036215c42c8883110e3fbc7918003000a000438280090316069c009805723860a8c0a1804709c601a2002c0010016001400380030f3229ac006800f011e297a007c3790002001c00280030ea22e1400786b314cd003e000800b0f32001c001848f063e062a006c001000e0014001892f0056060c52f400b801600040028003000e299c497800d05c229aa006c0010ea23f443828003000a001c49781c90d16021c8ce8084801700040028007000624bc1c64007800247040b1817b000e) (ReplayFast.packedGroup 2 0x40488f11118e217c45e8f47008a15cc01980bb037206dc19881770c7e016401f80770e0a1dbc4e68071065e0cb44768475009a01b2003c005000200cc3a8800b001a001c0b1800913a607b40bd803f0a6e05442df80bd016e03fc5c8831f06da0e5436387d50fb213740f980c7028e221c0f382f10156)) (q (ReplayFast.packedGroup 1 0x43a881130006001400080071e22231c42f8045006600240c581a7002601ac01f809700ee01c419481e10eea36046bf8ae3057212fa004c37d000a) (ReplayFast.packedGroup 0 0x1e10006000401982e1000206e40db81770c521dbc21a40038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44319 : (runProg 6 (evenMask 217) (s44319,get4 s44319 0) p44319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h60 h64 h74 h78 h84 h87 h90 h110 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s44319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1023 84),Z4571,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u107 Z1827 107),Z5845,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z7460 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z176,Z3668,Z176,Z176⟩,⟨(R u87 Z1193 87),(R Z4964 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1985,(R Z6764 u16 16),Z1985,Z1985⟩,⟨Z2782,Z7708,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z420 1),Z3842,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1408,Z5281,Z1408,Z1408⟩,⟨(R u43 Z2218 43),(R Z7056 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R Z7845 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1626,Z5676,Z1626,Z1626⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7333 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u127 Z3238 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1039 84),Z4608,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1870,(R Z6242 u16 16),Z1870,Z1870⟩,⟨Z2666,Z7541,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1238 84),Z5021,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2038,(R Z6823 u40 40),Z2038,Z2038⟩,⟨(R u127 Z2821 127),Z7761,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u43 Z531 43),Z3876,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1447 84),Z5308,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7141,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u78 Z815 78),(R Z4348 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1669,Z5703,Z1669,Z1669⟩,⟨(R u49 Z2505 49),(R Z7354 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3586,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z4658,Z1133,Z1133⟩,⟨Z1890,Z6438,Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7618 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z292,Z3761,Z292,Z292⟩,⟨(R u90 Z1344 90),Z5045,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2092,(R Z6872 u40 40),Z2092,Z2092⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7784 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4082,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1490 29),(R Z5473 u22 22),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u107 Z2275 107),(R (R Z7179 u16 16) u74 74),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4481,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1731,Z5774,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z7372 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1177 87),Z4927,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1953,Z6610,Z1953,Z1953⟩,⟨(R Z2760 u22 22),(R Z7661 u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u87 Z345 87),Z3813,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1371,Z5251,Z1371,Z1371⟩,⟨Z2174,(R Z6976 u40 40),Z2174,Z2174⟩,⟨Z2882,(R Z7816 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4196 u22 22),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1573 29),(R Z5495 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2326 109),(R Z7295 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z4506,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1774,Z5803,Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R Z7389 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1027 84),Z4575,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1840,Z5858,Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z7473 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3674,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1197 87),Z4995,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1993 u110 110),(R Z6770 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2786,(R Z7729 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z463,Z3858,Z463,Z463⟩,⟨Z1412,Z5287,Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R Z7060 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z2949 60),(R Z7851 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z750,(R Z4324 u22 22),Z750,Z750⟩,⟨(R Z1646 u16 16),Z5682,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2480,(R (R Z7337 u16 16) u40 40),Z2480,Z2480⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4624,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1877,(R (R Z6291 u16 16) u64 64),Z1877,Z1877⟩,⟨(R Z2675 u124 124),(R Z7572 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5025,Z1254,Z1254⟩,⟨(R Z2046 u111 111),(R Z6842 u40 40),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7765 u64 64),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u107 Z547 107),Z3881,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1467 29),(R Z5447 u22 22),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7152 u40 40),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z830,(R Z4352 u22 22),Z830,Z830⟩,⟨Z1673,Z5756,Z1673,Z1673⟩,⟨(R u113 Z2509 113),(R Z7359 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,Z4674,Z1137,Z1137⟩,⟨(R u45 Z1904 45),(R Z6470 u40 40),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2726 113),(R Z7626 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3765,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 (R Z1354 u74 74) 90),(R Z5210 u22 22),(R u90 (R Z1354 u74 74) 90),(R u90 (R Z1354 u74 74) 90)⟩,⟨(R Z2099 u72 72),Z6879,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2868,(R Z7790 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z596,Z4092,Z596,Z596⟩,⟨(R u29 Z1523 29),(R Z5477 u22 22),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u45 Z2300 45),(R Z7194 u74 74),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3105⟩,⟨⟨(R u84 Z921 84),Z4486,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1746,Z5781,Z1746,Z1746⟩,⟨(R u49 Z2525 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1181 87),Z4931,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1964 u40 40),(R (R Z6670 u40 40) u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2769,(R Z7673 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z356 8),Z3820,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1383,Z5256,Z1383,Z1383⟩,⟨Z2178,(R Z7008 u64 64),Z2178,Z2178⟩,⟨Z2888,(R Z7826 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u109 Z657 109),Z4214,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1597 u23 23) u63 63),(R Z5504 u22 22),(R (R Z1597 u23 23) u63 63),(R (R Z1597 u23 23) u63 63)⟩,⟨(R u45 Z2331 45),(R Z7303 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3188⟩,⟨⟨(R u84 Z971 84),Z4556,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1780,Z5812,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),Z4583,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1859 u40 40),(R Z6006 u40 40),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2628,(R Z7506 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1221 8),Z5000,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2017 u40 40),(R Z6774 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7740 u64 64),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3862,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u60 Z1423 60),Z5293,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2229 107),(R Z7066 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2963⟩,⟨⟨(R Z773 u111 111),(R Z4332 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5688,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2484 u110 110) u111 111),(R Z7341 u16 16),(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z4632,Z1122,Z1122⟩,⟨Z1881,Z6406,Z1881,Z1881⟩,⟨(R u49 Z2687 49),Z7588,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3735,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1284 90),Z5031,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2077,(R Z6855 u64 64),Z2077,Z2077⟩,⟨(R u87 Z2832 87),Z7772,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4056,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1471 29),(R Z5452 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u43 Z2249 43),(R Z7161 u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4356 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1677,Z5762,Z1677,Z1677⟩,⟨(R u113 Z2513 113),(R (R Z7364 u16 16) u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3319⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3611,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1142,Z4694,Z1142,Z1142⟩,⟨(R u109 Z1924 109),(R Z6546 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2737,(R Z7642 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u8 Z309 8),Z3774,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 (R Z1358 u74 74) 90),(R Z5215 u22 22),(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6895 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2874,(R Z7795 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z610,Z4102,Z610,Z610⟩,⟨(R u90 Z1558 90),(R Z5483 u22 22),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2309 45),(R Z7257 u74 74),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u90 Z926 90),Z4493,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z7380 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3378⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨(R u87 Z1185 87),(R Z4954 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1969 u40 40),(R Z6715 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2774,(R (R Z7677 u40 40) u64 64),Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3826,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z7021 u64 64),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2892,(R Z7834 u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z705 78),Z4220,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u87 Z1606 87),Z5666,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),(R Z7316 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3197⟩,⟨⟨Z982,Z4561,Z982,Z982⟩,⟨(R u43 Z1789 43),Z5823,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2578 49),(R Z7433 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),Z4600,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1864,(R Z6146 u40 40),Z1864,Z1864⟩,⟨(R Z2651 u20 20),(R Z7533 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1231 87),Z5015,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2025,(R (R Z6778 u16 16) u64 64),Z2025,Z2025⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7753 u64 64),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u43 Z519 43),Z3868,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5299,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2234 107),(R Z7112 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u78 Z804 78),(R Z4341 u22 22),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1660,Z5694,Z1660,Z1660⟩,⟨(R u49 Z2491 49),(R Z7345 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,Z4644,Z1128,Z1128⟩,⟨Z1886,Z6422,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z7606 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3756,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1337 90),Z5038,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2083,(R Z6868 u64 64),Z2083,Z2083⟩,⟨Z2844,Z7780,Z2844,Z2844⟩⟩,⟨⟨Z567,Z4073,Z567,Z567⟩,⟨(R u29 Z1475 29),(R Z5467 u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 Z2269 107),(R Z7169 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4474,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5768,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7368 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,Z4714,Z1146,Z1146⟩,⟨Z1939,(R Z6597 u64 64),Z1939,Z1939⟩,⟨Z2748,Z7653,Z2748,Z2748⟩⟩,⟨⟨Z341,Z3799,Z341,Z341⟩,⟨Z1362,(R Z5220 u22 22),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6931 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,(R Z7805 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R Z615 u74 74),Z4114,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u90 Z1563 90),(R Z5489 u22 22),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2322 109),(R (R Z7266 u40 40) u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4497,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1770,Z5797,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7385 u16 16) u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3656,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1189 87),(R Z4959 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1976,(R Z6742 u40 40),Z1976,Z1976⟩,⟨Z2778,(R Z7687 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨Z1397,Z5277,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7033 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R (R Z7839 u40 40) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z4232,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5672,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨Z2435,(R Z7324 u16 16),Z2435,Z2435⟩,(R Z3207 u110 110)⟩,⟨⟨(R u84 Z1019 84),Z4566,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1807,Z5830,Z1807,Z1807⟩,⟨(R u49 Z2590 49),Z7453,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1024 84),Z4572,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u107 Z1828 107),Z5848,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7462 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3670,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1194 87),Z4992,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1988,(R Z6767 u16 16),Z1988,Z1988⟩,⟨Z2783,(R Z7711 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z5283,Z1409,Z1409⟩,⟨(R u43 Z2219 43),(R Z7057 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2942,(R Z7847 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),Z4246,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1627,Z5678,Z1627,Z1627⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7334 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u127 Z3239 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1040 84),Z4614,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1874,(R Z6246 u16 16),Z1874,Z1874⟩,⟨(R u84 Z2667 84),(R Z7551 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3713,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1240 84),Z5022,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2041,(R Z6828 u64 64),Z2041,Z2041⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7762 u64 64),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨Z533,Z3877,Z533,Z533⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5444 u22 22),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2242,(R Z7144 u64 64),Z2242,Z2242⟩,(R Z2993 u124 124)⟩,⟨⟨(R u78 Z816 78),(R Z4349 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1670,Z5753,Z1670,Z1670⟩,⟨(R u113 Z2506 113),(R Z7355 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3587,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z4660,Z1134,Z1134⟩,⟨(R u45 Z1892 45),Z6442,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z7619 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3762,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1346 90),Z5047,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2096,(R (R Z6873 u40 40) u64 64),Z2096,Z2096⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7786 u40 40) u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4084,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1491 29),(R Z5474 u22 22),(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u107 Z2277 107),(R (R Z7180 u16 16) u74 74),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u60 Z3076 60)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4482,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1742,Z5775,Z1742,Z1742⟩,⟨Z2522,(R Z7373 u16 16),Z2522,Z2522⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1178 87),Z4928,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1960,(R Z6630 u40 40),Z1960,Z1960⟩,⟨Z2762,(R Z7666 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u87 Z346 87),Z3816,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1377,Z5252,Z1377,Z1377⟩,⟨Z2175,(R Z6981 u64 64),Z2175,Z2175⟩,⟨Z2883,(R Z7818 u40 40),Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4206,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1575 29),(R Z5497 u22 22),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2327 109),(R Z7297 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4507,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1775,Z5805,Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1028 84),Z4576,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1847,Z5864,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3675,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1198 87),Z4996,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1994 u110 110),(R Z6771 u16 16),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2787,Z7733,Z2787,Z2787⟩⟩,⟨⟨Z474,Z3859,Z474,Z474⟩,⟨Z1413,Z5288,Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R (R Z7062 u16 16) u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u60 Z2957 60)⟩,⟨⟨Z755,(R Z4329 u22 22),Z755,Z755⟩,⟨(R Z1647 u64 64),Z5683,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2481,(R Z7338 u16 16),Z2481,Z2481⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1071 87),Z4626,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1878,Z6298,Z1878,Z1878⟩,⟨Z2681,(R Z7577 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1267 29),Z5027,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2047 u111 111),(R Z6847 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u87 Z2829 87),(R Z7767 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z548 107),Z3927,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1468 29),(R Z5448 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u43 Z2246 43),(R Z7158 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4353 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1674,Z5757,Z1674,Z1674⟩,⟨(R u113 Z2510 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z4676,Z1138,Z1138⟩,⟨(R u45 Z1905 45),Z6481,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2731,(R Z7631 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z304 8),Z3767,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1355 90),(R Z5212 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2100 u72 72),(R Z6880 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2869,Z7791,Z2869,Z2869⟩⟩,⟨⟨Z597,Z4094,Z597,Z597⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5479 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),(R (R Z7232 u40 40) u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z922 84),Z4488,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1748,Z5784,Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R (R Z7377 u16 16) u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3363⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1182 87),Z4932,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1965 u40 40),(R (R Z6671 u40 40) u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2770,(R Z7674 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z359 8),Z3821,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1384,Z5268,Z1384,Z1384⟩,⟨Z2195,(R Z7010 u40 40),Z2195,Z2195⟩,⟨Z2889,(R Z7829 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u109 Z659 109),Z4215,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1603 87),Z5663,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2332 45),(R Z7308 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3189⟩,⟨⟨(R u87 Z979 87),Z4557,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1781,Z5818,Z1781,Z1781⟩,⟨Z2574,(R (R Z7397 u16 16) u64 64),Z2574,Z2574⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1032 84),Z4584,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1860 u40 40),Z6050,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u60 Z2633 60),(R Z7511 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z5012,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R Z2018 u40 40),(R Z6775 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2810 u23 23),Z7744,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3863,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u60 Z1432 60),Z5294,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2230 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z774 u111 111),(R Z4335 u22 22),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5689,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2485 u110 110) u111 111),(R (R Z7342 u16 16) u64 64),(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z4634,Z1124,Z1124⟩,⟨Z1882,Z6410,Z1882,Z1882⟩,⟨(R u49 Z2688 49),Z7593,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3737,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1306 u93 93),Z5032,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2078,(R Z6857 u40 40),Z2078,Z2078⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7775 u64 64),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4062 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1472 29),(R Z5464 u22 22),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7162 u40 40) u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4361 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,Z5763,Z1678,Z1678⟩,⟨(R u113 Z2514 113),(R Z7365 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z1143,Z4696,Z1143,Z1143⟩,⟨(R u109 Z1925 109),(R Z6578 u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2742,(R Z7646 u40 40),Z2742,Z2742⟩⟩,⟨⟨Z315,Z3793,Z315,Z315⟩,⟨(R u90 (R Z1359 u74 74) 90),(R Z5216 u22 22),(R u90 (R Z1359 u74 74) 90),(R u90 (R Z1359 u74 74) 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6900 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2875,(R Z7796 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z612 u74 74),Z4104,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u78 Z1559 78),(R Z5484 u22 22),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2310 45),(R Z7258 u74 74),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u90 Z927 90),Z4494,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,⟨(R u87 Z1186 87),(R Z4956 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1970,(R Z6725 u40 40),Z1970,Z1970⟩,⟨Z2775,(R Z7681 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3827,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z7026 u40 40) u64 64),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2893,(R (R Z7836 u40 40) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z711 78),Z4222,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5667,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7321 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3199⟩,⟨⟨(R u84 Z1016 84),Z4562,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u43 Z1792 43),Z5824,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),Z7444,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1036 84),Z4602,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1866,(R Z6166 u64 64),Z1866,Z1866⟩,⟨Z2660,Z7535,Z2660,Z2660⟩⟩,⟨⟨Z218,Z3707,Z218,Z218⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5016,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2026,(R Z6787 u40 40),Z2026,Z2026⟩,⟨(R u127 Z2815 127),(R Z7755 u40 40),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u43 Z522 43),Z3873,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1442 90),Z5301,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2238 107),(R Z7117 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩,⟨⟨(R u78 Z806 78),(R Z4342 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1661,Z5696,Z1661,Z1661⟩,⟨(R u49 Z2495 49),(R (R Z7347 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z4650,Z1129,Z1129⟩,⟨Z1887,(R Z6426 u40 40),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z7608,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z283,Z3758,Z283,Z283⟩,⟨(R u90 Z1338 90),Z5040,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2086,(R Z6869 u40 40),Z2086,Z2086⟩,⟨Z2847,(R Z7781 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z568,Z4074,Z568,Z568⟩,⟨(R u29 Z1477 29),(R Z5468 u22 22),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2270 107),(R Z7172 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u60 Z3067 60)⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5769,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7369 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,Z4716,Z1147,Z1147⟩,⟨Z1943,(R Z6598 u64 64),Z1943,Z1943⟩,⟨(R Z2756 u22 22),(R Z7654 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z342 87),Z3800,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1365,Z5248,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6954,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R (R Z7807 u40 40) u64 64),Z2879,Z2879⟩⟩,⟨⟨(R Z617 u74 74),Z4116,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5490 u22 22),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2323 109),(R (R Z7272 u40 40) u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4498,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1771,Z5798,Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R (R Z7386 u16 16) u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3658,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1190 87),(R Z4960 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1979,Z6746,Z1979,Z1979⟩,⟨Z2779,Z7693,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),Z3831,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1398,Z5278,Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z7036 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R (R Z7841 u40 40) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u110 110),Z4234,(R (R u78 (R Z722 u74 74) 78) u110 110),(R (R u78 (R Z722 u74 74) 78) u110 110)⟩,⟨(R u127 Z1617 127),Z5673,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7326 u16 16) u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u84 Z1020 84),Z4568,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z1815 107),Z5833,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),Z7454,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1025 84),Z4573,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,Z5853,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z7467 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3671,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1195 87),Z4993,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1990 u110 110),(R Z6768 u16 16),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2784,(R (R Z7722 u40 40) u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,Z5285,Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R Z7058 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R Z7848 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),Z4248,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1630,Z5680,Z1630,Z1630⟩,⟨Z2478,(R Z7335 u16 16),Z2478,Z2478⟩,(R u127 Z3241 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1041 84),Z4616,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1875,(R (R Z6289 u16 16) u64 64),Z1875,Z1875⟩,⟨(R u84 Z2670 84),(R (R Z7556 u40 40) u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z231 65),Z3716,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1242,Z5023,Z1242,Z1242⟩,⟨(R Z2043 u111 111),(R Z6833 u40 40),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u87 Z2823 87),Z7763,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z542 107),Z3878,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1451 90),(R Z5445 u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2243 43),(R Z7146 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2999⟩,⟨⟨(R u78 Z819 78),(R Z4350 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1671,Z5754,Z1671,Z1671⟩,⟨(R u113 Z2507 113),(R (R Z7356 u16 16) u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,Z4666,Z1135,Z1135⟩,⟨(R u45 Z1898 45),(R Z6446 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R Z7620 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3763,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1348 90),Z5049,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2097 u72 72),Z6876,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7787,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4086,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1492 29),(R Z5475 u22 22),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R Z2294 u124 124),(R (R Z7184 u16 16) u74 74),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4483,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨(R u49 Z2523 49),(R Z7374 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1179 87),Z4929,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1961,(R Z6658 u40 40),Z1961,Z1961⟩,⟨Z2764,(R Z7667 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R Z348 u72 72),Z3817,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨Z2176,(R Z7003 u40 40),Z2176,Z2176⟩,⟨Z2885,(R Z7819 u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4208,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1578,(R Z5499 u22 22),Z1578,Z1578⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7298 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4508,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1778,Z5807,Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R Z7392 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1029 84),Z4581,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,Z5903,Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7482 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3677,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1199 87),Z4997,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1995 u110 110),(R Z6772 u16 16),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2790,(R Z7735 u40 40),Z2790,Z2790⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3860,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1419,Z5290,Z1419,Z1419⟩,⟨(R u107 Z2226 107),(R Z7064 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 Z2958 60)⟩,⟨⟨Z758,(R Z4330 u22 22),Z758,Z758⟩,⟨(R (R Z1648 u16 16) u64 64),Z5685,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z7339 u16 16),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1072 87),Z4628,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1879,Z6350,Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z7584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3724,Z244,Z244⟩,⟨(R Z1278 u26 26),Z5029,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2048 u111 111),(R Z6850 u40 40),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2830 127),(R Z7768 u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z551 107),Z3966,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1469 29),(R Z5449 u22 22),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u43 Z2247 43),(R Z7159 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4354 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1675,Z5759,Z1675,Z1675⟩,⟨(R u113 Z2511 113),(R Z7362 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3601,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z4680,Z1140,Z1140⟩,⟨Z1913,(R Z6490 u64 64),Z1913,Z1913⟩,⟨Z2734,(R Z7632 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z305 8),Z3769,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 (R Z1356 u74 74) 90),(R Z5213 u22 22),(R u90 (R Z1356 u74 74) 90),(R u90 (R Z1356 u74 74) 90)⟩,⟨(R Z2101 u72 72),(R Z6883 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2870,Z7792,Z2870,Z2870⟩⟩,⟨⟨Z608,Z4096,Z608,Z608⟩,⟨(R u90 Z1556 90),(R Z5481 u22 22),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2306 45),(R (R Z7237 u64 64) u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4490,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1749,Z5789,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z7378 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1183 87),Z4933,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1966 u40 40),(R Z6697 u64 64),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2771,(R Z7675 u40 40),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z365 8),Z3823,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1385,Z5269,Z1385,Z1385⟩,⟨(R Z2202 u110 110),(R Z7015 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2890,(R Z7832 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z699 78),Z4216,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1604,Z5664,Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z7311 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3191⟩,⟨⟨(R u87 Z980 87),Z4558,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1782,Z5819,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z7422 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1033 84),Z4592,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1862 u40 40),(R Z6098 u64 64),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u60 Z2639 60),Z7522,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5013,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R Z2020 u40 40),(R Z6776 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7747 u64 64),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3864,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5296,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2232 107),Z7073,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978⟩,⟨⟨(R Z775 u111 111),(R Z4336 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1657,Z5691,Z1657,Z1657⟩,⟨(R Z2486 u111 111),(R Z7343 u16 16),(R Z2486 u111 111),(R Z2486 u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z4636,Z1125,Z1125⟩,⟨Z1884,Z6414,Z1884,Z1884⟩,⟨(R u49 Z2694 49),Z7601,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3739,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1334 90),Z5034,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2080,(R Z6863 u40 40),Z2080,Z2080⟩,⟨Z2840,(R Z7776 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z558 107),(R Z4063 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1473 29),(R Z5465 u22 22),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u43 Z2251 43),Z7165,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4363 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5764,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7366 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1144,Z4702,Z1144,Z1144⟩,⟨(R u109 Z1930 109),Z6582,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2745,Z7650,Z2745,Z2745⟩⟩,⟨⟨Z318,Z3794,Z318,Z318⟩,⟨Z1360,(R Z5217 u22 22),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2876,(R Z7803 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R Z613 u74 74),Z4106,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u78 Z1561 78),(R Z5486 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2311 45),(R Z7261 u74 74),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z936,Z4495,Z936,Z936⟩,⟨Z1768,Z5794,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R Z7383 u16 16) u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3653,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1187 87),(R Z4957 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1973,(R Z6730 u64 64),Z1973,Z1973⟩,⟨Z2776,(R Z7684 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3828,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1390,Z5273,Z1390,Z1390⟩,⟨(R u43 Z2210 43),(R Z7030 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2902 49),(R Z7837 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u110 110),Z4224,(R (R u78 (R Z719 u74 74) 78) u110 110),(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨(R u127 Z1608 127),Z5668,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7322 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3202⟩,⟨⟨(R u84 Z1017 84),Z4563,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u43 Z1801 43),Z5826,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2587 49),(R Z7447 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),Z4604,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1867,(R Z6182 u74 74),Z1867,Z1867⟩,⟨(R u84 Z2661 84),(R Z7538 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5017,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2029,(R Z6800 u40 40),Z2029,Z2029⟩,⟨Z2816,(R (R Z7758 u40 40) u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z525 43),Z3874,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u84 Z1444 84),Z5303,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2239 107),(R Z7131 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u78 Z807 78),(R Z4344 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1667,Z5698,Z1667,Z1667⟩,⟨(R u49 Z2496 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,Z4652,Z1130,Z1130⟩,⟨Z1888,Z6430,Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z7611 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3759,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1340 90),Z5042,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2087,(R Z6870 u40 40),Z2087,Z2087⟩,⟨Z2853,(R Z7782 u40 40),Z2853,Z2853⟩⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,⟨(R u29 Z1484 29),(R Z5469 u22 22),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u107 Z2272 107),(R (R Z7176 u16 16) u74 74),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4478,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5770,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7370 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1175 87),(R Z4922 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1949,(R Z6599 u64 64),Z1949,Z1949⟩,⟨(R Z2757 u22 22),Z7656,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z343 87),Z3810,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1368,Z5249,Z1368,Z1368⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6958 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2880,(R Z7811 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z618,(R Z4193 u22 22),Z618,Z618⟩,⟨(R u78 Z1565 78),(R Z5492 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2324 109),(R (R Z7279 u40 40) u74 74),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3176⟩,⟨⟨(R Z960 u20 20),Z4500,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1772,Z5800,Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3397⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3660,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1191 87),(R Z4961 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1981,(R Z6747 u64 64),Z1981,Z1981⟩,⟨Z2780,Z7701,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z411 1),Z3832,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1399,Z5279,Z1399,Z1399⟩,⟨(R u43 Z2216 43),(R (R Z7047 u40 40) u74 74),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R (R Z7842 u40 40) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u110 110),Z4236,(R (R u78 (R Z723 u74 74) 78) u110 110),(R (R u78 (R Z723 u74 74) 78) u110 110)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5674,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7331 u16 16) u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u84 Z1021 84),Z4569,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1818 107),Z5839,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R Z7455 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1026 84),Z4574,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1837,Z5855,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7468 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z3672,Z182,Z182⟩,⟨(R u87 Z1196 87),Z4994,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1991 u110 110),(R Z6769 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2785,(R Z7726 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z455 u74 74),Z3854,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1411,Z5286,Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R Z7059 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z2947 60),(R Z7850 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4322 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1636,Z5681,Z1636,Z1636⟩,⟨Z2479,(R Z7336 u16 16),Z2479,Z2479⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z4622,Z1042,Z1042⟩,⟨Z1876,(R (R Z6290 u16 16) u64 64),Z1876,Z1876⟩,⟨(R u84 Z2673 84),Z7571,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1245 84),Z5024,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2044 u111 111),Z6839,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2827 127),Z7764,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z545 107),Z3879,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5446 u22 22),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2244 43),(R Z7151 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R Z828 u72 72),(R Z4351 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1672,Z5755,Z1672,Z1672⟩,⟨(R u113 Z2508 113),(R Z7358 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,Z4668,Z1136,Z1136⟩,⟨(R u45 Z1899 45),(R Z6469 u40 40),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),(R (R Z7622 u40 40) u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨(R u90 Z1351 90),Z5052,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2098 u72 72),(R Z6877 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2867,Z7789,Z2867,Z2867⟩⟩,⟨⟨(R Z591 u16 16),Z4088,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1519,(R Z5476 u22 22),Z1519,Z1519⟩,⟨(R u45 Z2299 45),(R Z7193 u74 74),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4484,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1745,Z5779,Z1745,Z1745⟩,⟨(R u49 Z2524 49),(R Z7375 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1180 87),Z4930,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1962,(R (R Z6669 u40 40) u64 64),Z1962,Z1962⟩,⟨Z2768,(R Z7672 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z354 8),Z3818,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1382,Z5254,Z1382,Z1382⟩,⟨Z2177,Z7005,Z2177,Z2177⟩,⟨Z2886,(R (R Z7822 u40 40) u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4213,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1584 29),(R Z5501 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2330 45),(R (R Z7301 u16 16) u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z970 84),Z4554,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1779,Z5809,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z7393 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1030 84),Z4582,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1858 u40 40),Z5978,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2626,(R Z7488 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨Z1201,Z4998,Z1201,Z1201⟩,⟨Z1996,(R (R Z6773 u16 16) u40 40),Z1996,Z1996⟩,⟨Z2793,Z7737,Z2793,Z2793⟩⟩,⟨⟨(R Z481 u14 14),Z3861,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u60 Z1420 60),Z5292,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2228 107),(R Z7065 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z772 u111 111),(R Z4331 u22 22),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5687,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z7340 u16 16),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1093 u93 93),Z4630,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1880,Z6402,Z1880,Z1880⟩,⟨(R u49 Z2686 49),(R Z7587 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u90 Z1283 90),Z5030,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2076,Z6852,Z2076,Z2076⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z7770 u40 40),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4054,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1470 29),(R Z5450 u22 22),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7160 u40 40),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4355 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1676,Z5761,Z1676,Z1676⟩,⟨(R u113 Z2512 113),(R Z7363 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1141,Z4688,Z1141,Z1141⟩,⟨(R u109 Z1918 109),Z6514,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2736,(R Z7637 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z307 8),Z3773,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 (R Z1357 u74 74) 90),(R Z5214 u22 22),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z2102,(R Z6885 u16 16),Z2102,Z2102⟩,⟨Z2872,(R Z7793 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5482 u22 22),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2308 45),(R Z7253 u74 74),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4492,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1754,Z5790,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z7379 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1184 87),Z4935,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1967 u40 40),(R Z6698 u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2773,(R Z7676 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3825,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1387,Z5270,Z1387,Z1387⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z7016 u40 40),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2891,(R Z7833 u40 40),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z700 78),Z4218,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u127 Z1605 127),Z5665,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2335 45),(R (R Z7314 u16 16) u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3195⟩,⟨⟨(R u87 Z981 87),Z4560,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1784,Z5821,Z1784,Z1784⟩,⟨(R u49 Z2577 49),(R Z7428 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1034 84),Z4594,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1863 u40 40),Z6118,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u60 Z2645 60),Z7527,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1229 87),Z5014,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2021 u40 40),(R Z6777 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z7748 u40 40),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R u90 Z1440 90),Z5298,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2233 107),Z7086,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R Z776 u111 111),(R Z4340 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1658,Z5693,Z1658,Z1658⟩,⟨(R u49 Z2490 49),(R Z7344 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z4642,Z1127,Z1127⟩,⟨Z1885,Z6418,Z1885,Z1885⟩,⟨(R u49 Z2700 49),(R Z7604 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3741,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1335 90),Z5036,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2081,Z6867,Z2081,Z2081⟩,⟨Z2841,Z7778,Z2841,Z2841⟩⟩,⟨⟨Z565,(R Z4064 u22 22),Z565,Z565⟩,⟨(R u29 Z1474 29),(R Z5466 u22 22),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7166 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4364 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5766,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7367 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,Z4704,Z1145,Z1145⟩,⟨(R u109 Z1931 109),Z6586,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2746,(R Z7651 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u87 Z340 87),Z3795,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1361,(R Z5218 u22 22),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6926 u16 16) u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,(R Z7804 u40 40),Z2877,Z2877⟩⟩,⟨⟨(R Z614 u74 74),Z4108,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5488 u22 22),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2312 45),(R (R Z7264 u64 64) u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4496,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1769,Z5796,Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R (R Z7384 u16 16) u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3654,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1188 87),(R Z4958 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1975,(R Z6732 u16 16),Z1975,Z1975⟩,⟨Z2777,(R Z7686 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3829,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1392,Z5275,Z1392,Z1392⟩,⟨(R u43 Z2212 43),Z7032,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2916,(R Z7838 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u110 110),Z4228,(R (R u78 (R Z720 u74 74) 78) u110 110),(R (R u78 (R Z720 u74 74) 78) u110 110)⟩,⟨(R u87 Z1615 87),Z5670,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7323 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u84 Z1018 84),Z4564,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u43 Z1802 43),Z5828,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),Z7449,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1038 84),Z4606,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1869,(R Z6214 u74 74),Z1869,Z1869⟩,⟨(R u84 Z2664 84),(R Z7540 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3710,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1236 87),Z5019,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2032,(R Z6812 u40 40),Z2032,Z2032⟩,⟨(R u127 Z2818 127),Z7759,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u43 Z530 43),Z3875,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1445,Z5305,Z1445,Z1445⟩,⟨(R u107 Z2240 107),Z7133,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z813,(R Z4346 u22 22),Z813,Z813⟩,⟨Z1668,Z5700,Z1668,Z1668⟩,⟨(R u49 Z2499 49),(R Z7353 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z4656,Z1131,Z1131⟩,⟨Z1889,Z6434,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7612 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3760,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1342 90),Z5043,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2089,(R Z6871 u40 40),Z2089,Z2089⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7783 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4076,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1489 29),(R Z5471 u22 22),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u107 Z2273 107),(R (R Z7178 u16 16) u74 74),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4480,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5772,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z7371 u16 16) u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1176 87),Z4925,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1950,(R Z6606 u40 40),Z1950,Z1950⟩,⟨(R Z2759 u22 22),(R Z7659 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z344,Z3811,Z344,Z344⟩,⟨Z1369,Z5250,Z1369,Z1369⟩,⟨Z2155,(R Z6970 u64 64),Z2155,Z2155⟩,⟨Z2881,(R Z7814 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4194 u22 22),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1572,(R Z5494 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R (R Z7286 u64 64) u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z962 u23 23),Z4505,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1773,Z5802,Z1773,Z1773⟩,⟨(R u113 Z2553 113),(R Z7388 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3665,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1192 87),(R Z4962 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1982,(R (R Z6758 u40 40) u74 74),Z1982,Z1982⟩,⟨Z2781,(R Z7704 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),Z3833,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5280,Z1407,Z1407⟩,⟨(R u43 Z2217 43),(R Z7053 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),Z7844,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z4238,Z724,Z724⟩,⟨Z1625,Z5675,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7332 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u84 Z1022 84),Z4570,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1819 107),Z5841,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z7457,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44319 ok44319)
