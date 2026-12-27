import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 954855486422417448) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 8560172032700990390284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091)) (node (node (lf 756688309476966532) (lf 864793393975787578) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879637135) (lf 112163071557696) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192781) (lf 140749300826160) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074417)) (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (node (lf 828761849185206420) (lf 122606285078542) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288921) (lf 96768432144426) (lf 6510288921) (lf 6510288921)) (lf 16846315707)) (node (node (lf 10671579283) (lf 16107044892) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695649) (lf 101164197019656) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990891) (lf 17181573200) (lf 1990891) (lf 1990891)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8855274923874838855732) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 140748226986004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639757)) (node (node (lf 11476885643) (lf 14228676692) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 918844281589432392) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 1044949473497514064) (lf 696403) (lf 696403)) (lf 8892402629997261095088)) (node (node (lf 954846693886673028) (lf 1080950779503951900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542185) (lf 14161362986) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 6789203556619568693296) (lf 2056413) (lf 2056413)) (lf 9445872513900345131228)) (node (node (lf 10551960982613777367054) (lf 7084387480700872769566) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 6567707499954620760076) (lf 117111747322053) (lf 117111747322053)) (lf 6778560549) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 116560312827956) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 1153022669609173012) (lf 130306960629901) (lf 130306960629901)) (lf 140203907735787)) (node (node (lf 5301854223) (lf 918817891967795224) (lf 5301854223) (lf 5301854223)) (node (lf 12550840499) (lf 13690994764) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 7231916400593078714404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724904574675183108148)) (node (node (lf 1302679) (lf 1135006070465789980) (lf 1302679) (lf 1302679)) (node (lf 106115288604825) (lf 16376291444) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820701) (lf 8707800048277673082928) (lf 6241820701) (lf 6241820701)) (lf 1153061709118619870)) (node (node (lf 352291) (lf 131951999451166) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 1098966279404814348) (lf 13490512007) (lf 13490512007)) (lf 15638257863) (lf 3244351))) (node (node (node (lf 13355835527) (lf 954849988058832926) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 12483035194) (lf 15772115115) (lf 15772115115)) (node (lf 8191291231262545068174) (lf 828753601639153702) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946225)) (node (node (lf 5436219405) (lf 810731502253277208) (lf 5436219405) (lf 5436219405)) (node (lf 31339638464533) (lf 14227865684) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777815) (lf 134151425392676) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 101715094446217) (lf 13422362652) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244511) (lf 1062937482117349384) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 127555697705016) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 7822284270745919422504) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514274869385) (lf 8707655913298387664908) (lf 110514274869385) (lf 110514274869385)) (lf 128108608430249) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 9371900844932887904296) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 1071944681774759950) (lf 15772262603) (lf 15772262603)) (lf 16040943787)) (node (node (lf 900812294652502150) (lf 13087752250) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040419495) (lf 113262583201856) (lf 16040419495) (lf 16040419495)) (node (lf 6510223433) (lf 1062950677867495480) (lf 6510223433) (lf 6510223433)) (lf 141303419347177)) (node (node (lf 46732801155093) (lf 113259898847256) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296204436) (lf 122606285127700) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564270233) (lf 6789203553321033809962) (lf 14564270233) (lf 14564270233)) (lf 1711436586065756268)) (node (node (lf 12550627467) (lf 6641584558137745408030) (lf 12550627467) (lf 12550627467)) (node (lf 140750441873568) (lf 114358336749576) (lf 140750441873568) (lf 140750441873568)) (node (lf 1990819) (lf 130857722298476) (lf 1990819) (lf 1990819)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 7600923348458071916596) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 6567806583544469602324) (lf 114912724082829) (lf 114912724082829)) (lf 139104127590605)) (node (node (lf 5167620109) (lf 16107462768) (lf 5167620109) (lf 5167620109)) (node (lf 4362477609) (lf 8855392028460266979400) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 140753327358060) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 954862087250813060) (lf 900812289282998300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511056563710483300376) (lf 140752455024682) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1728715) (lf 8560118009296671146032) (lf 1728715) (lf 1728715)) (lf 1139548161054703836)) (node (node (lf 999887088878043286) (lf 7822284265248361283614) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 117111478853765) (lf 9002677717688710758412) (lf 117111478853765) (lf 117111478853765)) (lf 15638241445) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 128105521225897) (lf 1144013269855109172) (lf 128105521225897) (lf 128105521225897)) (node (lf 8707854109071898132620) (lf 17181081620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194343)) (node (node (lf 10671480967) (lf 1143997876691763224) (lf 10671480967) (lf 10671480967)) (node (lf 133603213615283) (lf 139651667968076) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 1153018272636338212) (lf 729159) (lf 729159)) (lf 134706483601589)) (node (node (lf 10330428896601853558792) (lf 927843783054671900) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624193450027) (lf 5239505895649074839560) (lf 67624193450027) (lf 67624193450027)) (node (lf 14832804045) (lf 8781695110963702595632) (lf 14832804045) (lf 14832804045)) (lf 141304359002353)) (node (node (lf 1400995) (lf 7084360464600666636328) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 90169349013516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577781927) (lf 3408193))) (node (node (node (lf 2751668233) (lf 837761900606865448) (lf 2751668233) (lf 2751668233)) (node (lf 3288686605) (lf 138550948364346) (lf 3288686605) (lf 3288686605)) (node (lf 1712209) (lf 1062940782262845478) (lf 1712209) (lf 1712209)) (lf 62129722695761)) (node (node (lf 1225023082331226124) (lf 102264782405656) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 11363446580124630417428) (lf 9372081013107238862932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1827015) (lf 1153055656032239652) (lf 1827015) (lf 1827015)) (lf 2023655)) (node (node (lf 6789122479188201341064) (lf 13690830876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1432179870104240158) (lf 6493992579054663139336) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 942181) (lf 1153049060304551992) (lf 942181) (lf 942181)) (lf 3211535)) (node (node (lf 1324114368224616482) (lf 9371810772940340330536) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107132035269) (lf 97865930522636) (lf 128107132035269) (lf 128107132035269)) (lf 132506789159081) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 1144006672785342504) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 114358739402766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941613)) (node (node (lf 2885804043) (lf 13087801408) (lf 2885804043) (lf 2885804043)) (node (lf 130853696258214) (lf 116561118134336) (lf 130853696258214) (lf 130853696258214)) (node (lf 132505178595533) (lf 13959954512) (lf 132505178595533) (lf 132505178595533)) (lf 141303419347121)) (node (node (lf 99516071190675) (lf 131951596797976) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577405095) (lf 1728672) (lf 16577405095) (lf 16577405095)) (node (lf 761883) (lf 9002839863767970807850) (lf 761883) (lf 761883)) (lf 1711436585663037532)) (node (node (lf 1279072873654468628) (lf 92369580261406) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 581699) (lf 17180983304) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 17181868148) (lf 7315726437) (lf 7315726437)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222823) (lf 900818887963639860) (lf 101716705222823) (lf 101716705222823)) (node (lf 130306155323589) (lf 6567833605142233874452) (lf 130306155323589) (lf 130306155323589)) (lf 1135037413930598604)) (node (node (lf 112159649513604) (lf 17046986878) (lf 112159649513604) (lf 112159649513604)) (node (lf 12953460905) (lf 131954818023496) (lf 12953460905) (lf 12953460905)) (node (lf 102762974726248130400632852) (lf 91270471270436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 1677910023) (lf 11274616860) (lf 1677910023) (lf 1677910023)) (node (lf 12416622761) (lf 1826878) (lf 12416622761) (lf 12416622761)) (node (lf 1663131) (lf 114361021104176) (lf 1663131) (lf 1663131)) (lf 14093884496544902529118)) (node (node (lf 106113677910169) (lf 109961766567966) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 792721504743063564) (lf 125908377182341) (lf 125908377182341)) (lf 16443547845) (lf 3424565))) (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 7600923351756606799930) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465414) (lf 828752502127525924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718443)) (node (node (lf 1006739465) (lf 86871619387416) (lf 1006739465) (lf 1006739465)) (node (lf 8929061900174174208146) (lf 9298113889528636407886) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778263) (lf 101166076067876) (lf 778263) (lf 778263)) (lf 134705544077493)) (node (node (lf 10330573028832560971784) (lf 918839882200645660) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 102816351084699) (lf 6493893499862860808200) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 8707691962986127622194) (lf 778319) (lf 778319)) (lf 141304291885296)) (node (node (lf 88255274414891845003001860) (lf 9371756729744811786280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 6494019602851450667020) (lf 48933166948361) (lf 48933166948361)) (lf 62129453998121) (lf 3522881))) (node (node (node (lf 79791760605869319544422404) (lf 864790088797028387) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315218445) (lf 7600959383852160712768) (lf 7315218445) (lf 7315218445)) (node (lf 53331750412361) (lf 1062942981286101034) (lf 53331750412361) (lf 53331750412361)) (lf 13577312605488510795824)) (node (node (lf 3422724115) (lf 7600923333064909127704) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 17046683744) (lf 134702591025331) (lf 134702591025331)) (node (lf 1630359) (lf 8707655927592038826022) (lf 1630359) (lf 1630359)) (lf 8523833403)) (node (node (lf 7969822190145161576584) (lf 1080977167783411740) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356228145) (lf 6494001586253917896712) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 2097214) (lf 1925349) (lf 1925349)) (lf 3522833)) (node (node (lf 1384615) (lf 8855355982071061905448) (lf 1384615) (lf 1384615)) (node (lf 128107668971721) (lf 9395748876) (lf 128107668971721) (lf 128107668971721)) (lf 1049465172316979368) (lf 3490133)))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 139649252048936) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 10738630676) (lf 59928820162629) (lf 59928820162629)) (lf 8389501005)) (node (node (lf 13624254603) (lf 1144019869408149568) (lf 13624254603) (lf 13624254603)) (node (lf 130853293572238) (lf 131954281152576) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912791199944) (lf 16375873652) (lf 114912791199944) (lf 114912791199944)) (lf 132506789224625)) (node (node (lf 117108257235077) (lf 810734797835190300) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986675349635222) (lf 17181179987) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584825608356753915930) (lf 127554758180906) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224719085)) (node (node (lf 1302559) (lf 7822230222052832739358) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7674485122781442850828) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1153051260938453072) (lf 7315693637) (lf 7315693637)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 927840485727911988) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323533) (lf 9002803822876323872788) (lf 130306155323533) (lf 130306155323533)) (lf 69826438324303)) (node (node (lf 13691363460) (lf 810731499300290584) (lf 13691363460) (lf 13691363460)) (node (lf 131954281685160) (lf 8855365009061525962828) (lf 131954281685160) (lf 131954281685160)) (node (lf 134705007206549) (lf 93469494558756) (lf 134705007206549) (lf 134705007206549)) (lf 68727329300533)) (node (node (lf 1253527) (lf 927840484519739420) (lf 1253527) (lf 1253527)) (node (lf 12416524441) (lf 15571083368) (lf 12416524441) (lf 12416524441)) (node (lf 6510321741) (lf 134152230699056) (lf 6510321741) (lf 6510321741)) (lf 141304358985975)) (node (node (lf 105563922088088) (lf 116558836432926) (lf 105563922088088) (lf 105563922088088)) (node (lf 1630279) (lf 936836692819181580) (lf 1630279) (lf 1630279)) (lf 7047274535) (lf 3359035))) (node (node (node (lf 10134560903) (lf 10939531292) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 109963645616186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131405666967695) (lf 1062939682751217700) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762366017742)) (node (node (lf 5435940873) (lf 7084306412609045069848) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864371) (lf 1135020364117311566) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777875) (lf 107763145932836) (lf 1777875) (lf 1777875)) (lf 1103514964915290292)) (node (node (lf 101715094462601) (lf 12885426204) (lf 101715094462601) (lf 101715094462601)) (node (lf 137451504287898) (lf 792721504474628104) (lf 137451504287898) (lf 137451504287898)) (node (lf 2089183) (lf 134152364916786) (lf 2089183) (lf 2089183)) (lf 141304157569216)) (node (node (lf 125906229436549) (lf 9371783751342576058408) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 6789194529629104635916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13282128667113555558440) (lf 3260741))) (node (node (node (lf 92919001325701) (lf 107214464090164) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315169293) (lf 109964048269376) (lf 7315169293) (lf 7315169293)) (node (lf 6510223439) (lf 882802294725836848) (lf 6510223439) (lf 6510223439)) (lf 141303419363565)) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 14966390792) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 114360350015526) (lf 6510288981) (lf 6510288981)) (lf 16980598971)) (node (node (lf 1946378259) (lf 14227767324) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669808) (lf 1153012773199069192) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 17181474884) (lf 1925351) (lf 1925351)) (lf 3408153)) (node (node (lf 15503532199) (lf 927833888658145320) (lf 15503532199) (lf 15503532199)) (node (lf 7969930299079227113608) (lf 129751768203276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315742763) (lf 3408225))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 8855392010868080934952) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1153035863212032012) (lf 1663051) (lf 1663051)) (lf 15906726059)) (node (node (lf 900803497552822404) (lf 918836589504331834) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040468647) (lf 7822347334334842257472) (lf 16040468647) (lf 16040468647)) (node (lf 6510223437) (lf 11946688562) (lf 6510223437) (lf 6510223437)) (lf 141303419363537)) (node (node (lf 15944596496389) (lf 8855355973274968883224) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296319140) (lf 1004396184921784334) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973286937) (lf 7674638261661448142890) (lf 5973286937) (lf 5973286937)) (lf 16846250171)) (node (node (lf 10671579275) (lf 1144046255204073500) (lf 10671579275) (lf 10671579275)) (node (lf 141300197630113) (lf 8560117987306438590472) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925315) (lf 129757942218856) (lf 1925315) (lf 1925315)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 102266661453876) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344237589254090412032012) (lf 90169885884436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104396091621)) (node (node (lf 13624500363) (lf 131952334995552) (lf 13624500363) (lf 13624500363)) (node (lf 532529) (lf 8855355999663247949896) (lf 532529) (lf 532529)) (node (lf 1745107) (lf 140751448309840) (lf 1745107) (lf 1745107)) (lf 1990771)) (node (node (lf 954862087250813074) (lf 10603446300) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953542169) (lf 14966669354) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 97868346441776) (lf 1810587) (lf 1810587)) (lf 1153060609606975724)) (node (node (lf 88521357615247) (lf 102265185058846) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840344261) (lf 6789068428839538032652) (lf 125907840344261) (lf 125907840344261)) (lf 15906709733) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 1080962874132398132) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898132676) (lf 9932619796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194347)) (node (node (lf 9961593097067773902854) (lf 954846689523630104) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12148170899) (lf 1135019264605683788) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 8560081973902582349860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724936101521842143284)) (node (node (lf 1237127) (lf 1144013269854748700) (lf 1237127) (lf 1237127)) (node (lf 864792845361676440) (lf 16376389748) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369933) (lf 8781587024572645507120) (lf 8389369933) (lf 8389369933)) (lf 1153061709118554334)) (node (node (lf 417827) (lf 138549069316126) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 140748226920460) (lf 15503843527) (lf 15503843527)) (lf 15638257831) (lf 3326271))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 1135009369001033786) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 11141382182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856913489)) (node (node (lf 5436219401) (lf 98966247473176) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864357) (lf 131955623329876) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728711) (lf 17181212708) (lf 1728711) (lf 1728711)) (lf 2023667)) (node (node (lf 101715631349897) (lf 927853678659469340) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956091) (lf 1071944681372106760) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348688) (lf 129754720993336) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 1026919682161262724) (lf 864783493874843688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 9002803818478277361676) (lf 128107132035271) (lf 128107132035271)) (lf 132506789388489) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 1080956277062631464) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980235) (lf 96766553096206) (lf 13758980235) (lf 13758980235)) (lf 16846250155)) (node (node (lf 900812294652502148) (lf 954868685058244672) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040419471) (lf 9371873836529263165504) (lf 16040419471) (lf 16040419471)) (node (lf 7583965257) (lf 140749837697080) (lf 7583965257) (lf 7583965257)) (lf 132507057856721)) (node (node (lf 46732801187861) (lf 9298086838244058185752) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416606375) (lf 14161182740) (lf 12416606375) (lf 12416606375)) (node (lf 119311240331416) (lf 97867943788586) (lf 119311240331416) (lf 119311240331416)) (lf 1711436586065756252)) (node (node (lf 837756402512576650) (lf 6862945487022662680606) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140750441808032) (lf 127552476479496) (lf 140750441808032) (lf 140750441808032)) (node (lf 1597603) (lf 134156257230956) (lf 1597603) (lf 1597603)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 864790090944610356) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871749) (lf 6789167512429386874900) (lf 130305886871749) (lf 130305886871749)) (lf 1135039063399416036)) (node (node (lf 630797) (lf 16107724912) (lf 630797) (lf 630797)) (node (lf 62126769446953) (lf 116561655005256) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 140753461575790) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 1237015) (lf 918826688060915740) (lf 1237015) (lf 1237015)) (node (lf 1405158271937314856) (lf 14161412144) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2056403) (lf 9002839867066505691184) (lf 2056403) (lf 2056403)) (lf 1153060609204256988)) (node (node (lf 999887088878043278) (lf 8855301933377975222302) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 125907571875973) (lf 738678309214519308) (lf 125907571875973) (lf 125907571875973)) (lf 16443613413) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 131953475846196) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854107422429315212) (lf 8781587009179482718228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735759)) (node (node (lf 13892706439) (lf 6641539518842936737816) (lf 13892706439) (lf 13892706439)) (node (lf 12550824083) (lf 954876377143345230) (lf 12550824083) (lf 12550824083)) (node (lf 974937) (lf 6789203550022498926628) (lf 974937) (lf 974937)) (lf 139104664461525)) (node (node (lf 10330573011789929414664) (lf 954865381221548060) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957909018) (lf 720652915320127496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353237) (lf 8781713125362212110384) (lf 16980353237) (lf 16980353237)) (lf 141304359002305)) (node (node (lf 1466531) (lf 810740298346299432) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 7231862344203410636812) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3440961))) (node (node (node (lf 4899151881) (lf 900812295390167080) (lf 4899151881) (lf 4899151881)) (node (lf 7315267627) (lf 139650460008506) (lf 7315267627) (lf 7315267627)) (node (lf 44535523156041) (lf 140748629737510) (lf 44535523156041) (lf 44535523156041)) (lf 62129722695729)) (node (node (lf 1225023082331226120) (lf 9297996766251510611992) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11363716797751741415444) (lf 16107044960) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023647) (lf 6789194543922755797030) (lf 2023647) (lf 2023647)) (lf 2056315)) (node (node (lf 7969714099905612644488) (lf 1135019264605519900) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1432213955031851066) (lf 90169080578056) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 942183) (lf 1153055657374416952) (lf 942183) (lf 942183)) (lf 3375377)) (node (node (lf 10847144904496058220550) (lf 900812290893873192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 9002812825677532119052) (lf 114912455598217) (lf 114912455598217)) (lf 1080992019110461640) (lf 3539279)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 131952670539816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 129751902421006) (lf 1679437) (lf 1679437)) (lf 68727060930637)) (node (node (lf 9597722763) (lf 1135012667535654947) (lf 9597722763) (lf 9597722763)) (node (lf 1071953479747289230) (lf 1080969471202164800) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178595529) (lf 15570567272) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (node (lf 101167016493206) (lf 1826976) (lf 101167016493206) (lf 101167016493206)) (node (lf 1007691) (lf 11409014826) (lf 1007691) (lf 1007691)) (lf 141304224768245)) (node (node (lf 1279072873654468620) (lf 9297915704756752678942) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 1153049057083326472) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8707908152260916215888) (lf 7852597349) (lf 7852597349)) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 109963242962996) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 6789194534027151147028) (lf 114912724033677) (lf 114912724033677)) (lf 1135039063399366860)) (node (node (lf 112159649513604) (lf 17047249022) (lf 112159649513604) (lf 112159649513604)) (node (lf 16174686377) (lf 138551887888456) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 8560036937906308562980) (lf 134704738771141) (lf 134704738771141)) (lf 68727329415253)) (node (node (lf 10268893331) (lf 864790088797028380) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 14161576004) (lf 12416622745) (lf 12416622745)) (node (lf 2056347) (lf 127555160834096) (lf 2056347) (lf 2056347)) (lf 14093884496544902398014)) (node (node (lf 10805821592) (lf 112160789856286) (lf 10805821592) (lf 10805821592)) (node (lf 8412634141899923931268) (lf 10738565132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547813) (lf 3211577))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 2617319431) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 864793389479493690) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100948774286038799349235726) (lf 11007164452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718439)) (node (node (lf 3288457229) (lf 9297870665461944008728) (lf 3288457229) (lf 3288457229)) (node (lf 1482805) (lf 9371900865823608832078) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 8560118002699601379364) (lf 974919) (lf 974919)) (lf 1135041812513980628)) (node (node (lf 88520954929301) (lf 927847081589604380) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001260109995) (lf 78074452492296) (lf 138001260109995) (lf 138001260109995)) (node (lf 1040479) (lf 1153022671622438962) (lf 1040479) (lf 1040479)) (lf 1157564759124345024)) (node (node (lf 99517145063557) (lf 7084387486198430908456) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 93467883945996) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960349040712) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 864790095440904244) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288637453) (lf 7822320312737077985344) (lf 3288637453) (lf 3288637453)) (node (lf 62127843434569) (lf 828759099197292592) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488242360368)) (node (node (lf 10134659219) (lf 7822284261949826400280) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023575) (lf 101166210285606) (lf 2023575) (lf 2023575)) (lf 17114833147)) (node (node (lf 7969822190145161560200) (lf 13825064988) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047669808) (lf 6789149491433807593480) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 114362363281476) (lf 1990885) (lf 1990885)) (lf 3195157)) (node (node (lf 11342766215) (lf 112161460944936) (lf 11342766215) (lf 11342766215)) (node (lf 119311039013001) (lf 107761535320076) (lf 119311039013001) (lf 119311039013001)) (lf 1080992019110232232) (lf 3359067)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 7527109350565335220276) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 87970862841876) (lf 44535388872717) (lf 44535388872717)) (lf 110016824881924623630630988)) (node (node (lf 10403045515) (lf 13691805772) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 138551351017536) (lf 1450033) (lf 1450033)) (node (lf 131955422773452) (lf 2097312) (lf 131955422773452) (lf 131955422773452)) (lf 141303419117745)) (node (node (lf 117110136316053) (lf 864777994168942620) (lf 117110136316053) (lf 117110136316053)) (node (lf 135252279607446) (lf 14161313828) (lf 135252279607446) (lf 135252279607446)) (node (lf 1827037) (lf 129753781469226) (lf 1827037) (lf 1827037)) (lf 141304224719069)) (node (node (lf 10551960965571011592206) (lf 810734800788160542) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 720657313635139596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1153052360450097232) (lf 7315693605) (lf 7315693605)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222821) (lf 8855364995867386429492) (lf 101716705222821) (lf 101716705222821)) (node (lf 130306960629957) (lf 97866467393556) (lf 130306960629957) (lf 130306960629957)) (lf 69826438291535)) (node (node (lf 1171471) (lf 837753097467166744) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 113263388508236) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 8707628904894762926116) (lf 134704470204565) (lf 134704470204565)) (lf 68727329169461)) (node (node (lf 10671546515) (lf 98962489376796) (lf 10671546515) (lf 10671546515)) (node (lf 106115288703145) (lf 15839420524) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 17181311024) (lf 8389402717) (lf 8389402717)) (lf 141304358985967)) (node (node (lf 12886220952) (lf 9298113863140357341214) (lf 12886220952) (lf 12886220952)) (node (lf 5302198343) (lf 1044923083876270092) (lf 5302198343) (lf 5302198343)) (lf 7449927719) (lf 3391803))) (node (node (node (lf 11208302727) (lf 1335324) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1071946882005975076) (lf 131405532717199) (lf 131405532717199)) (lf 1974385)) (node (node (lf 5436219407) (lf 756688306724732952) (lf 5436219407) (lf 5436219407)) (node (lf 29140480991253) (lf 131955220676686) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 114360215797796) (lf 1827033) (lf 1827033)) (lf 9298262528114529304756)) (node (node (lf 88520954912905) (lf 918844280247222300) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451504222362) (lf 828750301493657608) (lf 137451504222362) (lf 137451504222362)) (node (lf 1826975) (lf 17181327410) (lf 1826975) (lf 1826975)) (lf 3195139)) (node (node (lf 810740302977712260) (lf 7379562412976084877352) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99135754527527676485877768) (lf 96766418878476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282160193960348811304) (lf 3293509))) (node (node (node (lf 110511187370117) (lf 12080021539) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879669927) (lf 7600977398250670227520) (lf 11879669927) (lf 11879669927)) (node (lf 7583965263) (lf 936845490254381104) (lf 7583965263) (lf 7583965263)) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 9298023787849274884120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 950356287794053132) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 127554489745446) (lf 5973385289) (lf 5973385289)) (lf 17114816755)) (node (node (lf 1946378251) (lf 131948912312348) (lf 1946378251) (lf 1946378251)) (node (lf 175926222979120) (lf 6789194527430081380360) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 127557308317776) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 1368199) (lf 8855364989270316662824) (lf 1368199) (lf 1368199)) (node (lf 8560226109437932765320) (lf 130851279847436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960491) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 116559507521576) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 1153051256375050252) (lf 5302231115) (lf 5302231115)) (lf 16846282987)) (node (node (lf 900812293645844612) (lf 102265520914490) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040468623) (lf 927847082797678656) (lf 16040468623) (lf 16040468623)) (node (lf 7583965261) (lf 12349341752) (lf 7583965261) (lf 7583965261)) (lf 141303419363505)) (node (node (lf 29139004497941) (lf 112160387203096) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 14966439950) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564368585) (lf 8707655929791062081578) (lf 14564368585) (lf 14564368585)) (lf 9372081034555501134010)) (node (node (lf 12550660251) (lf 16912449564) (lf 12550660251) (lf 12550660251)) (node (lf 106115221553312) (lf 1153022668803866632) (lf 106115221553312) (lf 106115221553312)) (node (lf 1925283) (lf 130857453863016) (lf 1925283) (lf 1925283)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3539313) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 9371783757939645825076) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 7231862348601457147924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057823949)) (node (node (lf 1155085) (lf 1335392) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 7822347338732888768584) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 1062977066146562152) (lf 1728707) (lf 1728707)) (lf 7852679219)) (node (node (lf 7822230218758660702340) (lf 810740295393411100) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 1004417077522071594) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056415) (lf 9002812845468741419056) (lf 2056415) (lf 2056415)) (lf 1153060609606975708)) (node (node (lf 88521357582479) (lf 9297996769550045495326) (lf 88521357582479) (lf 88521357582479)) (node (lf 112713432342661) (lf 81373255860236) (lf 112713432342661) (lf 112713432342661)) (lf 16443580645) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 12080382004) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 129752305074196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203907735783)) (node (node (lf 10671480971) (lf 1080947480969052184) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 131955086458956) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 8707655926492527198244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576213)) (node (node (lf 1253401) (lf 864793387331960860) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 2097363) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1153035865627951152) (lf 6241755165) (lf 6241755165)) (lf 1153061708850118878)) (node (node (lf 1351843) (lf 139648580960286) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 6272631652368769122316) (lf 13893165191) (lf 13893165191)) (lf 16040911047) (lf 3350935))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 1144016568389992506) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125265038) (lf 936839992696242214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856913457)) (node (node (lf 1225005487863463944) (lf 7822257240352062128152) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023635) (lf 1153035864822644772) (lf 2023635) (lf 2023635)) (lf 17114783975)) (node (node (lf 119307817394313) (lf 112156629106716) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 140748226887688) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 134152767569976) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 1368103) (lf 8855301938875533361192) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 1153018271025725452) (lf 114912455614601) (lf 114912455614601)) (lf 132506789388457) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 11275075624) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 7674638246268285353998) (lf 15772278987) (lf 15772278987)) (lf 15772246187)) (node (node (lf 1006739467) (lf 105564055797824) (lf 1006739467) (lf 1006739467)) (node (lf 16040386703) (lf 954868680561950784) (lf 16040386703) (lf 16040386703)) (node (lf 7584096337) (lf 1310782) (lf 7584096337) (lf 7584096337)) (lf 132507057856689)) (node (node (lf 83417800140907063963435012) (lf 116558433779736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577405107) (lf 14966489108) (lf 16577405107) (lf 16577405107)) (node (lf 761931) (lf 9002812842170206535722) (lf 761931) (lf 761931)) (lf 1711436586065690716)) (node (node (lf 1279038238836817932) (lf 7084306415907579953182) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027619828400288) (lf 129751499767816) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8929278100447367282850) (lf 17181802604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 105565196386356) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 93468420816916) (lf 112713566560397) (lf 112713566560397)) (lf 1080994218402152652)) (node (node (lf 5167620109) (lf 16912769148) (lf 5167620109) (lf 5167620109)) (node (lf 7583703081) (lf 1080973869248675912) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 6494001601647080685604) (lf 64327135043605) (lf 64327135043605)) (lf 16846315699)) (node (node (lf 1677910035) (lf 927833887449874460) (lf 1677910035) (lf 1677910035)) (node (lf 1405154423310975000) (lf 14966718512) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1728667) (lf 11811668016) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 999887088878010510) (lf 105563719991326) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125908377247941) (lf 747685508469276684) (lf 125908377247941) (lf 125908377247941)) (lf 15906676933) (lf 3309875))) (node (node (node (lf 7231862348606289805445) (lf 837759151089598488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160329) (lf 138550545711156) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898083468) (lf 747687708834709540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114734831)) (node (node (lf 13892837519) (lf 7084261376612771282968) (lf 13892837519) (lf 13892837519)) (node (lf 16308986035) (lf 8855392031758801862734) (lf 16308986035) (lf 16308986035)) (node (lf 729111) (lf 97867541135396) (lf 729111) (lf 729111)) (lf 139104664461493)) (node (node (lf 10330573028832560988180) (lf 102261024309276) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104751532957843482) (lf 6493884492663606050824) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353229) (lf 9003074054247129382960) (lf 16980353229) (lf 16980353229)) (lf 141304358904001)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 8707601870102859120652) (lf 57729796874309) (lf 57729796874309)) (lf 9076870068535266164902) (lf 3473729))) (node (node (node (lf 4899282953) (lf 92369916264488) (lf 4899282953) (lf 4899282953)) (node (lf 2885984269) (lf 9372080998813587701818) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412365) (lf 792727003643379754) (lf 53331750412365) (lf 53331750412365)) (lf 62129722499121)) (node (node (lf 1225023082331209736) (lf 7379562404179991855128) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 101716973740197) (lf 1135039055815114848) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826967) (lf 96768163708966) (lf 1826967) (lf 1826967)) (lf 8523849851)) (node (node (lf 7969822190145161576596) (lf 1144026463994478620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1432213954964701214) (lf 8560027915313891016712) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 106994141370981130044981282) (lf 15838576702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 10847144904496058220550) (lf 8855337967672552390696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 101164465455116) (lf 128107668906181) (lf 128107668906181)) (lf 1080992019110461608) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 9298239969427482083368) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 17181032462) (lf 59928820162635) (lf 59928820162635)) (lf 8389533805)) (node (node (lf 10403029131) (lf 1135012670153392192) (lf 10403029131) (lf 10403029131)) (node (lf 130853696258190) (lf 12885688384) (lf 130853696258190) (lf 130853696258190)) (node (lf 132505178579145) (lf 15839002732) (lf 132505178579145) (lf 132505178579145)) (lf 141303419314385)) (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (node (lf 135252279705766) (lf 116011631378500) (lf 135252279705766) (lf 135252279705766)) (node (lf 614427) (lf 107763548586026) (lf 614427) (lf 614427)) (lf 141304224768237)) (node (node (lf 10478164980977407000588) (lf 9371702681051725103134) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 6493893502061884063756) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 8781695128555888640080) (lf 7047258181) (lf 7047258181)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289447) (lf 7600977391653600460852) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306960662733) (lf 96766955749396) (lf 130306960662733) (lf 130306960662733)) (lf 1957999)) (node (node (lf 13691363466) (lf 711652306021744664) (lf 13691363466) (lf 13691363466)) (node (lf 16174817457) (lf 139651399532616) (lf 16174817457) (lf 16174817457)) (node (lf 134704738771093) (lf 1153012775078117412) (lf 134704738771093) (lf 134704738771093)) (lf 68727329415221)) (node (node (lf 10671562903) (lf 900818886352863260) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 14966882372) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956932425629850) (lf 129754184122416) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544365527102)) (node (node (lf 105563922088088) (lf 113260301500446) (lf 105563922088088) (lf 105563922088088)) (node (lf 8412670170696942895236) (lf 87970325970956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369543845) (lf 3227961))) (node (node (node (lf 2617368583) (lf 13087473688) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 105565599039546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465358) (lf 882795697656070180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040911055)) (node (node (lf 5435940877) (lf 6641584554839210524696) (lf 5435940877) (lf 5435940877)) (node (lf 31339638579237) (lf 1080977167783559246) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 1153022670682914852) (lf 581655) (lf 581655)) (lf 1135041812513980596)) (node (node (lf 88520954929289) (lf 954868679756480540) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816283967642) (lf 81372987424776) (lf 102816283967642) (lf 102816283967642)) (node (lf 778271) (lf 11945885746) (lf 778271) (lf 778271)) (lf 141304291885248)) (node (node (lf 125906229469349) (lf 837761896110571560) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 8707628891700623392780) (lf 57729796874249) (lf 57729796874249)) (lf 13282160193960349040680) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 864790088998453300) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315267621) (lf 900825485033406528) (lf 7315267621) (lf 7315267621)) (node (lf 5436465225) (lf 11812470832) (lf 5436465225) (lf 5436465225)) (lf 13577312604388730732592)) (node (node (lf 10403094675) (lf 864774697781821464) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 139654083887216) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002143725928598) (lf 8560118003799113007142) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599027)) (node (node (lf 1269787) (lf 1144027563506122780) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 91268592222216) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 127556503011396) (lf 1876163) (lf 1876163)) (lf 3277077)) (node (node (lf 15503532199) (lf 9298077839840896450600) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 114358605185036) (lf 128107132035209) (lf 128107132035209)) (lf 1080992018976014504) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 7600896326860307644468) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 1044923084413141012) (lf 59928820162573) (lf 59928820162573)) (lf 139104396091627)) (node (node (lf 11476787339) (lf 13825761358) (lf 11476787339) (lf 11476787339)) (node (lf 4362477609) (lf 139650862661696) (lf 4362477609) (lf 4362477609)) (node (lf 131955422773448) (lf 17181179966) (lf 131955422773448) (lf 131955422773448)) (lf 9445818464107210014928)) (node (node (lf 117110136283269) (lf 927828389891653660) (lf 117110136283269) (lf 117110136283269)) (node (lf 135251876954262) (lf 14966620196) (lf 135251876954262) (lf 135251876954262)) (node (lf 1810643) (lf 134151828045866) (lf 1810643) (lf 1810643)) (lf 141304224653533)) (node (node (lf 10551960982613777399830) (lf 98966650126366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 6051198665889813790732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 8781713156148537688168) (lf 7852564549) (lf 7852564549)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 113261777895476) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 1153019371074240532) (lf 121509793800333) (lf 121509793800333)) (lf 13503584177088541573222)) (node (node (lf 2080497675) (lf 864774695634042904) (lf 2080497675) (lf 2080497675)) (node (lf 11289920815357093109794) (lf 116561923440716) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 9003002018649834406084) (lf 6789194542823244169252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724936101522781798452)) (node (node (lf 1237139) (lf 1080962874132037660) (lf 1237139) (lf 1237139)) (node (lf 106115288703129) (lf 15839518828) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 8707746005082144538672) (lf 6510321693) (lf 6510321693)) (lf 140204578889967)) (node (node (lf 303139) (lf 1080950779504492574) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 1062937482385784844) (lf 13893181639) (lf 13893181639)) (lf 16040927463) (lf 3506491))) (node (node (node (lf 13355786375) (lf 1597468) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 113262180548666) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532684431) (lf 140748495519780) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946281)) (node (node (lf 3288440841) (lf 92369177608216) (lf 3288440841) (lf 3288440841)) (node (lf 64324987412517) (lf 138552290541646) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 127554355527716) (lf 1777863) (lf 1777863)) (lf 1135041811574325428)) (node (node (lf 101715631349909) (lf 927851479636181020) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126002723126591642) (lf 10738532360) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 1153055656971763762) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227907)) (node (node (lf 1026919682362613922) (lf 7527136365566029725736) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 99135754527527676485861384) (lf 7231916387398939181068) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282160193960214593576) (lf 3342661))) (node (node (node (lf 110512261111941) (lf 12080930868) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879669903) (lf 918839883542921280) (lf 11879669903) (lf 11879669903)) (node (lf 53331750395977) (lf 1044931881311469616) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363561)) (node (node (lf 1220629) (lf 900803494800850968) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 14161117196) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 129753513033766) (lf 5973385241) (lf 5973385241)) (lf 17114816747)) (node (node (lf 3959660571) (lf 786460) (lf 3959660571) (lf 3959660571)) (node (lf 106115288670369) (lf 96766150443016) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892547) (lf 129756331606096) (lf 1892547) (lf 1892547)) (lf 3522841)) (node (node (lf 1892519) (lf 113260972589096) (lf 1892519) (lf 1892519)) (node (lf 8560262138234951729288) (lf 134149814779916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 3473761))))) (node (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 9298113868637915480104) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 10738581518) (lf 13893214411) (lf 13893214411)) (lf 16040943819)) (node (node (lf 7379454317793297612932) (lf 12483584058) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11476983951) (lf 8855365002464456196160) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192777) (lf 1044936279357980728) (lf 62128917192777) (lf 62128917192777)) (lf 132507191877809)) (node (node (lf 46731190542357) (lf 8855364980474223640600) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 116009215361044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368537) (lf 1153018273038991402) (lf 14564368537) (lf 14564368537)) (lf 2072701)) (node (node (lf 12550627475) (lf 17046683676) (lf 12550627475) (lf 12550627475)) (node (lf 140750441873584) (lf 107761266884616) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990851) (lf 17181769832) (lf 1990851) (lf 1990851)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 7527136372163099492404) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 1153011674492731412) (lf 130306155323595) (lf 130306155323595)) (lf 139104396091597)) (node (node (lf 237581) (lf 1597536) (lf 237581) (lf 237581)) (node (lf 925745) (lf 8855365006862502707272) (lf 925745) (lf 925745)) (node (lf 1990867) (lf 140753058922600) (lf 1990867) (lf 1990867)) (lf 16577896691)) (node (node (lf 954862087049461892) (lf 864783491727163420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953443865) (lf 1071979318270083114) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 101166881374256) (lf 1826971) (lf 1826971)) (lf 1153060609606910172)) (node (node (lf 8191075032088930599054) (lf 7600923336363444011038) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 7231790286609372577804) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 1135006070466150452) (lf 101716705222793) (lf 101716705222793)) (node (lf 8707800064226900869260) (lf 134150351650836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192058063)) (node (node (lf 13892706443) (lf 10200776728) (lf 13892706443) (lf 13892706443)) (node (lf 102816485367955) (lf 138552156323916) (lf 102816485367955) (lf 102816485367955)) (node (lf 729171) (lf 8781442902787499622436) (lf 729171) (lf 729171)) (lf 139104664576181)) (node (node (lf 31337759285257) (lf 918836583665713180) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 2097375) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369885) (lf 8707908134668730171440) (lf 8389369885) (lf 8389369885)) (lf 1148555360443678942)) (node (node (lf 1368227) (lf 6862999535715749363752) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 6493992581253686394892) (lf 15503777927) (lf 15503777927)) (lf 16040911015) (lf 3375425))) (node (node (node (lf 1677795335) (lf 13087522846) (lf 1677795335) (lf 1677795335)) (node (lf 3288686629) (lf 131953878499386) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092016033906830) (lf 1044926383753330726) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856716849)) (node (node (lf 1225023080049508360) (lf 8855274908481676066840) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64324987297813) (lf 139652204838996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 1153049058962374692) (lf 1728663) (lf 1728663)) (lf 2089207)) (node (node (lf 119309428072601) (lf 1080976068271767580) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823216705567) (lf 6125057697579801018376) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 17181376568) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 1324080283297005574) (lf 105564391079976) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595147913) (lf 6789203536828359393292) (lf 128106595147913) (lf 128106595147913)) (lf 128108474212521) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1134999473396383784) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 8707655914397899292686) (lf 13893197963) (lf 13893197963)) (lf 9224444023324234301610)) (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (node (lf 96768433111182) (lf 8855392024062220468288) (lf 96768433111182) (lf 96768433111182)) (node (lf 114912858317001) (lf 13154648132) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347153)) (node (node (lf 83418980840614172431630340) (lf 10201333784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416508055) (lf 122606956314666) (lf 12416508055) (lf 12416508055)) (node (lf 1007709) (lf 101166478721066) (lf 1007709) (lf 1007709)) (lf 14020088513050675347548)) (node (node (lf 10478164980977407000588) (lf 756691605259616286) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 134149546344456) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 17181818990) (lf 1876069) (lf 1876069)) (lf 3473695))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 7600959377255090946100) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 9002776801278559600660) (lf 130305886871693) (lf 130305886871693)) (lf 1135039063399416012)) (node (node (lf 9463480452) (lf 16913031292) (lf 9463480452) (lf 9463480452)) (node (lf 7583834161) (lf 13422559304) (lf 7583834161) (lf 7583834161)) (node (lf 102762089264516544363790356) (lf 6789149506826970382372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 2080579607) (lf 92365419511836) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 14966784056) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 107763951239216) (lf 2056395) (lf 2056395)) (lf 69827243663423)) (node (node (lf 999886538786652302) (lf 9371810767442782191646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747289221) (lf 765699906978791436) (lf 117111747289221) (lf 117111747289221)) (lf 15906676901) (lf 3391797))) (node (node (node (lf 1105927) (lf 864780748853870616) (lf 1105927) (lf 1105927)) (node (lf 6789194545579406164104) (lf 139650057355316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028331806735) (lf 792723705108496420) (lf 61028331806735) (lf 61028331806735)) (lf 16175194319)) (node (node (lf 927828394254614662) (lf 7822131139562495524888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16308920467) (lf 116562057658446) (lf 16308920467) (lf 16308920467)) (node (lf 680007) (lf 1153019372147982372) (lf 680007) (lf 680007)) (lf 139104664330421)) (node (node (lf 10330573028832560988168) (lf 12482723868) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104749883086422042) (lf 76974940848136) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 794719) (lf 101167015591986) (lf 794719) (lf 794719)) (lf 141304224686273)) (node (node (lf 3557105701) (lf 9297969753449839362088) (lf 3557105701) (lf 3557105701)) (node (lf 44535120437257) (lf 91268860657676) (lf 44535120437257) (lf 44535120437257)) (lf 1908841) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315218469) (lf 7527172407557188288576) (lf 7315218469) (lf 7315218469)) (node (lf 5436465229) (lf 11409817642) (lf 5436465229) (lf 5436465229)) (lf 62129454063665)) (node (node (lf 1204243) (lf 7527136356769936703512) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 16912449632) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023623) (lf 8560081975002093977638) (lf 2023623) (lf 2023623)) (lf 8389615675)) (node (node (lf 7969822186296669536392) (lf 113256140750876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 1153011673687425032) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 16375513150) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 1324114368157466630) (lf 918826689403387944) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595131529) (lf 9002839847275296391180) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 138549740404776) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710733) (lf 8707800029585975410702) (lf 59928551710733) (lf 59928551710733)) (lf 7584194637)) (node (node (lf 11476770955) (lf 1135012667535679552) (lf 11476770955) (lf 11476770955)) (node (lf 130853696225422) (lf 1135012667535917120) (lf 130853696225422) (lf 130853696225422)) (node (lf 1080978823360118984) (lf 15973220462) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419314353)) (node (node (lf 99516071190661) (lf 756691601501437980) (lf 99516071190661) (lf 99516071190661)) (node (lf 135252279705750) (lf 134154579869812) (lf 135252279705750) (lf 135252279705750)) (node (lf 1007643) (lf 114360618450986) (lf 1007643) (lf 1007643)) (lf 139105067245805)) (node (node (lf 1279072873654419468) (lf 6862999530218191224862) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 78074720927756) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 8781713142954398154832) (lf 7047258149) (lf 7047258149)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 112162266251316) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510062301325) (lf 8707655917696434176020) (lf 121510062301325) (lf 121510062301325)) (lf 69826572574799)) (node (node (lf 112159649513604) (lf 756688302966538264) (lf 112159649513604) (lf 112159649513604)) (node (lf 132504104607913) (lf 927853679867445324) (lf 132504104607913) (lf 132504104607913)) (node (lf 134705007206597) (lf 6494019616045590200356) (lf 134705007206597) (lf 134705007206597)) (lf 64329148440629)) (node (node (lf 10268893319) (lf 918833285130780700) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 14966980688) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 130853695766576) (lf 6510321749) (lf 6510321749)) (lf 14093884494345342271550)) (node (node (lf 12886220958) (lf 954849988864278558) (lf 12886220958) (lf 12886220958)) (node (lf 8412670172895966150788) (lf 882793497290637324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449944167) (lf 3277113))) (node (node (node (lf 9597689991) (lf 107214463729692) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 9371810782835944980538) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929432590) (lf 1044925284241702948) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114718415)) (node (node (lf 3288457225) (lf 6862945483724127797272) (lf 3288457225) (lf 3288457225)) (node (lf 31339638579221) (lf 13825212494) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 11006361636) (lf 974871) (lf 974871)) (lf 1135041812513849524)) (node (node (lf 101715631349911) (lf 1080969471201902620) (lf 101715631349911) (lf 101715631349911)) (node (lf 137451504287914) (lf 738678308946083848) (lf 137451504287914) (lf 137451504287914)) (node (lf 1827023) (lf 129754318340146) (lf 1827023) (lf 1827023)) (lf 141304291786944)) (node (node (lf 125905424130181) (lf 102265856147496) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485877828) (lf 1153014972490792972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 108807456308923179341512744) (lf 3195205))) (node (node (node (lf 110512261111943) (lf 98966986031156) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315267597) (lf 8855337980866691924032) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192783) (lf 96767761170480) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107241)) (node (node (lf 12013707411) (lf 8855301930079440338968) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 139654889193596) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 1153022670817132582) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 2080612379) (lf 1080980466318344220) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 8560036922513145774088) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 129755526299716) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 11342766215) (lf 7822347321140702724136) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443769540) (lf 127552744914956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976939) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 837768493180338228) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 1062937482922655764) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873101)) (node (node (lf 13624270987) (lf 13826023502) (lf 13624270987) (lf 13624270987)) (node (lf 401449) (lf 7600977402648716738632) (lf 401449) (lf 401449)) (node (lf 131955422757064) (lf 140750643003460) (lf 131955422757064) (lf 131955422757064)) (lf 9445818464107210014896)) (node (node (lf 810731505810817156) (lf 954849988058529820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 14966636582) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 17181261866) (lf 1810635) (lf 1810635)) (lf 139104664527069)) (node (node (lf 10551960982613777399822) (lf 9297969747952281223198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 6493920523659648335884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564517) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 9298086853637220974644) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886822541) (lf 101165002326036) (lf 130305886822541) (lf 130305886822541)) (lf 13503521126143666995278)) (node (node (lf 2080497671) (lf 900803493189877784) (lf 2080497671) (lf 2080497671)) (node (lf 11289920812058490978322) (lf 1080976068271931468) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 96768029491236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936101522781667380)) (node (node (lf 10671546503) (lf 12080021532) (lf 10671546503) (lf 10671546503)) (node (lf 101716973658265) (lf 15973736558) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369941) (lf 8560226095687728234544) (lf 8389369941) (lf 8389369941)) (lf 9445881521099734106334)) (node (node (lf 319523) (lf 10603986974) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 1071944681640542220) (lf 15503794375) (lf 15503794375)) (lf 16577798375) (lf 3211583))) (node (node (node (lf 11208351879) (lf 954849988058570782) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 116560715481146) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 792724804620124198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946257)) (node (node (lf 5435924489) (lf 7084360455804573614104) (lf 5435924489) (lf 5435924489)) (node (lf 64324987412501) (lf 139651802185806) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 129753378816036) (lf 2023641) (lf 2023641)) (lf 2023543)) (node (node (lf 119307817394325) (lf 1080973869248479260) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 1044923083607834632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 12348538936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443)) (node (node (lf 1026913085091496068) (lf 7600923341861002149928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147973) (lf 7674638245168773726220) (lf 128106595147973) (lf 128106595147973)) (lf 132506789404873) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 13087703092) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468651) (lf 8855355995265201438784) (lf 16040468651) (lf 16040468651)) (node (lf 5436448841) (lf 1062946279820984368) (lf 5436448841) (lf 5436448841)) (lf 132507192074449)) (node (node (lf 15944596496403) (lf 8855337958876459368472) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 14966423564) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 17181229094) (lf 6510288969) (lf 6510288969)) (lf 17114816699)) (node (node (lf 3959676955) (lf 138546787385372) (lf 3959676955) (lf 3959676955)) (node (lf 141300197695665) (lf 8560081958509419560968) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 130855843250256) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 15503515783) (lf 9298086847040151207976) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 17181016076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p31113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x532785c1851b8337047814f0986ce36e62a98db89cc7154c7314f0785120c4a782c11d022a0082781c55b028206140d74f0182fa3b0a77fc4f109de0c5a77ec54b0e513bee3a78ef9856a0e1a77bc6e71de715647794ef5880e14d2779ce390dfe3bb43a34ef182260082777c30906160c1a776c64d0eb13bae19981ba9dd30d5418ac27b06270c4c27983149dcf1e1c400883c9dcb1d341c44db99b72067276ac6e71da93b8e09c850702d93b562ac874b1da93b86290852306b10de672683789c97392c1bb4edf81fa064273cc5230a3639e275fc3371d7d1eee41b87ba9dbb194476dc6e10dca1632260c50709811f463e987d08fd3208c3f44ed99b4a3b5e28a81929dab1bcc3a04ed38d9e152c3924ed181fa1ac41824ecf855e0dea766c10702993b2e08d84c09d8b37647624ec985ca052a2aec4ff090e1572763c4a70a693b161ac835b059a39aa761c10503213b06035814a9cb316a40ee4e3f82ee1bb41b381911c7e396275fc16d02e200ec2ad8ebf00ae06b275fc55b1cf638ec0c080209d7b13fc244855e9ccb14f47324e8d8c6a0a523c5c7c70f9e210c400878b0ffe3a340ce4ebb9cca04bc401819d0f271f4c3c94eb9990a32641718c529d6f14cc3924eb58a7a14047328eb3829a3ac63fd877b905a1dea757c6f90e493ab63e387cf108620043c587ff033a14442b04e4b9c962102755c55b1b5938f62ad8e3c9cfb39f43c54ea98dfa1bec2c64ea78082047c00b80b69d4b129c37d86ae9d47156437f87469d43128c2a484c09d3f128c2604e9d874212f274dc5a30c553a6625184bc9d2f20043ff4e9582fa0642749c1910ef3393c3bc4e4382ee04bc721819c811704bc41c4089811200140454e918ab21d02747c78b10861f1c1bb4e8d899a1582745c6510ca61632744c28906a93a1e326873e9d0b041c72bc4a11cad3a0e2d286da9d030b041aa4e7f8dde1c2a322c2c106b1190632086450b1939de2a98e769cfb210c3fb4e598aa6396273dc55b1cf305040d44e778ac21fdc4218e598f16210472c4e7586ea1ffc40087ce9ce7210c4204e7185820c5a737c54d0c4e1c9a734c55b1cd139b63fb8da89cd709842c64e69828236b2733c1fd0639399628085609cc71ccc42088430f8e0dd241ac837106920e62aa836102fe06723f7c8390fde12c2730c7f91b51397e3f88801107a1c2a72ec70b1cb737446d447ef905a1fba2eec4a109f212c42ee8da89cb3067426b87329caf12c43f7882d0f06064272ac70b0ac237466e888349ca704e40b6479190021e42728cdd30321393e41b87809c9b1e2c725c8430f8d392609c8e478dce0c5a722c6ed0e15390e0c88e418f1638fe421877e9c7b04d46d64e3b830606a22e5c549074212fa2e4c5cb0b9213d271cc6ff1c6f1b9c3a04e358b02161407c82d09c67010405b4e318b4a17b2717c603012e09920f4c5bb03d102e60508534816b02d400380b89c5b03dc08f4e2b8d1a168c2e182350bd9389e0e58e269c5316c436a4e2781ee0bdc6f841e9837a08140f4442d8a6a026421680b68fb71fd43ed4e258f3a1e52711c0b71c4310bc22085349c3f03dc70ec041023d386e2df858c9c330f04010439d871e12b41ce4e178a0a13d270ac5a30bd9384e2fe862a9c2306240c380209c1f06fc2dd81e89c1b07c412b4e0b830e0d623adc75b000538262d7862a9c0f19942ea43b7872610fc1db4e05871e1674256839e8f531414260477d887610ac29a4765905e1ea2395c14f0eca1df2391c7230a421caa701c393076d20a63ec881b105118ce0e286328f3b20bc3ce4e01838a012c2da81e0901716f42f647638ada1d8c405445d872a018422e85c5079137fe2ff86010a6907fe2c6802103fe163401086e902860c6a6fec6ab0da91e9e41887a69bf71ea441788269bf31a443154df78726012c2da83b28eef06fc0f44761821e1d843bb4df58c0618b23d5c8310f551136270831a888f113428f84469be714241ff4df18d560b420f7c1bf03dd37be0e2804b0b6a077a6f6c60d01460992319c5b30d560b4400481e28c5f18bc2b8863283d7070402a81ea9bd7210c3c54de98b7a17aa6f3c5a70bd537964e080c115b5378e35582f50db137866f08de3154611bc5534de3890a11ec54f4de1891611fc23a8ab89bbf238c0358a328803014c20047e190461f822fac6950be717d42b785f296db083c1018b6c9bbb155c6e443ed812e02ba1efc3ed07be13d26edc6050cb1376638187010b19375e6da81af0c0f060c01044018b7207b21fdc40109ba0fea302c6070c0a14d23f6c50902dd17763fc85db906e1fb22b3c5dd0ace176a6eac53d031e157c6e9c7811ba320dc3fc4dcf880a108a6e6c55909ea1ce429a44d189ae13443994dcb8aae0ef4203848f08c137261de84649b8f1bfc3a14dc58df21ca26e1c407088537062ac86e70dfe1d1c6dfc28b06b536f637f86ad05a136ee5b88b7b04262dfa6dcc7330f222004424435782fa0d2a0b9c60d0a6905a60b984e102d10d561ab853306a936de2db85fb0c7d36d609d8181035d36ce2d285ea9b631884314858c9b5f0abc24280a901d136b60c281a890ff21fc43e858c9b57198c32f8d829b53153c27c85370ac1369e29c84830ac5369629c84830845368e2a7848d0a0215926d0c5390a9e120c6cfc5010ab9026604a80990a69) (ReplayFast.packedGroup 6 0x3fbe37387469fdb02ec0d74feb80ae020a7f4c7e90f1d3f9e37b85349e831ac47a04fe586623d72796c44301263cb27f1c041015d3f8637182c50d5d3f7e28987309fbb145c3994fdb84be0d6a7ecc09901653f5e0c281ae9fab005c08f4fd38af61b4a7d9c13d1f653dd600780828c0b1ac47ba445b8c0a116c2084fd1881611127e7c4e1035d3f362d5862a9f97024c05b4fc9825e05dc0cd4fc78c9e118a7e2c53d0ac205dc7e1c7f71bd6066a7e0ce4103353efe2ed87f90ac13ef63fc855e9f7704ec0104fb98dda1cca7dbc53108cd3ed679c870a9f670b0c07d4fb18b620eca36ec40708bd1b5e36e85730dad3ebe28a84529f5b04ec07d4fab8b4e0eca7d4c5471cfd3e9e0f882969ebb07c418d4ec3812e02da75ec7591c713ad630482649d5b012c2da81e29d0b10142284e5d9c9e202272bc53d1f49390e160831288431084289870c9c7f01241d94dd783e20c4a213c4270a6937561de83f69b4f03f47504b6d807600fc25f41438286017427a484381fa130a41bc047098512f625184bc90630c8c7ae482f8a9e369a416c5411cad20ae29d8e5c9047151c71f481d8a9e3ad240dc54f1d5915562aa8e4290331504742478b8a9e1e2a40bc55b1bad20562a78dd48bbb14dc2ee48098a8e3b0a400c54f1d7915961068b6c88030854200419f8aaa067a0f3c1bf03cd0afe2a785648387070c15f42bd83860af212ec1c104b90e6e1c7839a873f0e3c1cf44538aa2114a258c4a10961158e2a785628e67154c399419b8aaa066a0d0c55503411cd62a987348e63154c39844578aa2115a228c55108a111562a8845483a306f40e8478790021e1a001c82b00051ed641587b48ebb20c43ae475b90621d6a3ebc8310fad1dce41887728f2f20c43cb48079062205a3f2c8230fc91dbe411876e8f6320b43d847e3906e1f8a3d7c8370f5d146642185188f73210c3dc47c58f8a20723fac7c510291f763e287dc8ecf1fd43b347b790361eda3bac81b0ee915b6417856c900b20bc40c456d900a15b23f9c8090ad91d76403856c8a331fcc28c40038eba000a784c6f102fe3c220f6c1bf03d915762a7855c833b15540ce4fa58a02157e2a7855e9f47005c1684e9d8a0a152474e47378aa61cda791c54b1e4537262498dc89c77156c71d4e05806a38126f1c5b31bc537c60e58df08c670bd43194dc78ab2371a6dec1cb1b79078e0e281e283c307140f043b587260ed2357c4a70d5d03ee25480fa83bb07140ee41df838a077a0edc1c503b5131625184c4897f128c25f44c38946130a208c39708210ece1c983b288c3155c23043c9872a0f22132c1c904c9118e2ab846288bf155c22f44658aae1192233c55708cd1d1e2ac87468e7f156439f47438ab21d0a168c1cb05a106b62ad81ac834f156c0d341ab8ab606aa3a2c5590e893a963708ea49c5f07247174ded839237b26dac55b1b693e8606380209f3f05040d7c55b035d3e761df84f49f3700440924d9f8a02153c0a78eb11b3d3e6620384488e571cac4014f9783fa17327cac03901013e4e2bd85ec9e47128c3658f229f23155c1de84f49f1f0b941738cd09f1b1eec3c64f8b82820c5a3f7c6bb0fdd3e2609c87ec9f0f151c74a4f7d8d763df23f7c4a10a8e1fba3f8c7f110793e160bb81909f0716a42f74f818dda151c3854e558a9e39523f7c70b02161fba3a0c5590dfe1d02732c54f1cc93dfe1fd83f90b4a17042f64f7d8a8e395a2b0c54f0ac13a4e74981489ef70ccc08d8ee29ef31554097819c9eef15040838e949eaf11c47ab4e59838a39627bac0fd1d3d3dce07e816c8def1bdc37a858c9ee3148c29987288fbf20b43ef4f6f9d62052230ec6230c391f4e7ac83728f131f4c3c4461d8c3a16326e4c64f1b913a1e3a486f31d0d3db636386cd0c812106421855310821cca795c6f31e553dae3738e878ab23a1a7b4c53d0de23d9e0be83671cef39dc6dcc4cd099636e27b2c6f30e923d8271bc5591c6d06a62ad81a89ec7125434e4ecb8a0e3b2a7b0c55b1c6d37262ad80cd1b9112be25084ae9ebf120c60144bd897a3a741d3862c9ebb041479a837a9eb701b40764f599c9e1f227abc3bb07b53d563f3876a9ea707141814f51808e04827a7c10b03213cfe1818f3f0609395e0858e568ebf000c3fa875e9e9b1be47954f4b8a7a05dc75dc5551d753b2e3678eca9e9304bc0a644c18946152c2604f4786ca0dd27a2c2c106053d0e1148b6e9c73156471c4f41894203f425847818ff220dc3c081929e7f011c0ef4f3d827213d23b6ce4f0ed93ca62a28f288fe320043f847718fa61dc23f3c8430fcd3cee37c864482a300e4057414982a213340a44f2b8ab23caa79cc5170a1e064279bc2df03213cd60a68f338ef61f2a798c4790a7a153c2028f2f0ed61dbc42188230fce1ff422984c90abd3a762518e9c9e5f02a423780e88b97128c2e54f2d808a02ba795c7490c9a1d0a410c82310413ca605481969e4f153431387209e4b0b047894f23874e12f23d4c4a30a961b3c3d44f21828236b278fc175032136b62ad81bb1b593b3627e8ecc9d97128c2a58eca9e3b0a1c18d4dbb99de08a46dd4f1b8a9a1c9a3ffc7ff10021f3c1bd4f1985520dea78bc6270a9a1ca278ac10703213c4e1998e489e23128c7654e4d86c204bc1ba8e4d10713c3e41a87c89e1b151c0828ec30ef2)) (q (ReplayFast.packedGroup 6 0x2a9e5538aa308e22ae254fc48108ee121c54f4aa788da11f455346478c8e0f0c22f517d8a92101c248862522f70eb42214fe78a9a3f9a8bcc3ef0b4e00fc1da517789fe11c42af484981ea026c010484789fe0afa228c4770c6e211c39884cb09a6157c8088450908f211c42487e91d2e1144264855e9ceb14f473a8560a2eb2f6c65f82791a6945ce30185af0c5945c602180b6a2df20843fe516d8a961534701516b801600640574b7189de137c5b851318b5a16c43914b7189360fda5b3cb710436083c1138b6696e344c4110820916e145a68b48d3aa26344c45b4516999c609cc5ff51679a3233741338d32a2cb33745fb82731a65458e2a686290e4d45865af8c67040e315a8a1d14319c5457e66d826d17e944e68af913917a609bc5e4513984e244e28afcbf919be09b468d515d84e235f28adc1af036545662d78722a2af001c00b8120a2ab00140088120a2a70cec82751518412083c65f514f8cee3852689cd6d1a2609c45f8514d82b602028a5c5af03bd2e9e0198037005e2e9a8a4c3471a3d451e3b88802a28b06c40d450ab89f242aa8a1cbff228309b468f513f8b66077289ec0a70156251a89dccdb17ea09cc698513984f232e26a8c04303b5332e053894e97cf099c1358269199635448328be6a26f02647f151359c9e0632416c17d10593ef67278fbca26701e40398020a2630854656512fa11a3c02896c23d03b544ae00b8126a25302640d580aea24f16bc0ee51258082049a0cbc00b001a3b6a0c6c18d0a22065a481c483091a240a390c54b0c461b2c390512388aa4486286855ea23f14e42af511d8a7212042af511b816a2f0a88cc0451f953b663fc87e31c9e14f476c5117838e07141295115808e1312889c047009612fa888c6ab221f16ac36a51079d32441c74f510d830a06ca885c6d50b6212fa884ce9f1d3203dc883c049023d4416290852306b5440e24e85cb0935103e20780208c0f119423184f10a6206ba2e5c5050b9506ae0208045097d04fe87781ad035604fc30351019db61d1287fcea91dbb3a4476e87429b3f12246cf50fd8a02158287dc52f088543e60c281aaa1ef138427883fca1eb320c60c82db18a543ce3a78e6ea1e30a2c0d74f8d9f1a0d2a877c181027606a2876c6bb0bb93efe29b8fbe8fbb1f741cd4fad83023eb2875c12f103943a63fc8e64a1cf116424d50e58df20d62871c52f0e8543860828c18a1bf041c60c4fbb827e3eea86dc61321b5437605485450325436e377870ca1b316043164e5f9cbe12c286bc26505161bf43a350d38c321c32866d0cd21aa434c68050d584ce09cc5e950d384da2f6a866ccbf219a32e2868c26704ea346a867c26f1a6943361348bc89f3700147cd50cb808e43262d981e29b3f01ac6cf50c78a1e1582862c3f107c613d2861c5c10b7e13d247ed0c109f713e427e84fb11f94306486850115c1195632a8462a17f36446ad82dd19c542e685c8c98a17b189c05950afa15e157a759c5af03c536867598da08fe31fc472250bb9d2e157a85ccc8305ba314a85bc17d0a8e064a85ac48d0ac53e1629e8f84903b041440e50b382fa064a6e1c6271b8542c61608ee0a15f21043fb50ad8f0e1ef2855ce7d20dd42a603481489cc3393c73041298a9a189c22141238252002409150a7890602a440a50a5820e2072851c0cd1b9542860348e92a13f393c7c350898a8242246d4509d866a413a774c32f1dd138361588e0ca137010c0575099813a008284bc0cd08cd42561978f0305820c4c1438354a1271bb43f7456d8ada1f52848c6031c11394608385411ca1423e7c3908d9ba63992845c1070a823994844c7f91c9e3e12728ce511cc9421e3739076a10b1dec0a550838922118a840c05b1f2941fe1cb8534a0fb16cc369507b8676095a83cc335056e0e1a83bc64d0e8941d63a6864d1b8d41ce03680eaa0e3200c3b880eaa0df14dc2af506d8d7639fa835c4f3035d39c627084df1ce141a60c28f3a9ea30b0479d8305060603d47a8506782fe0d9c3788e76a0cb16bc831c04303c54186158905f83e2094282ec25700ee179e03e80208bc317842f3858ca0b707cc1274ee985823ba41c347f38fe61f6c1cd50598582415e37f8358a0ab0aec6eb50078182401c22a505384c20d6a828c0c10335413e15883869ef305fc7bc47dd8fba1e6a826c5ad0765412e0bb819ca0930f2427a50478d76042c623500f8efe37ac3f3900f03350f7625683dca08b15ec36a50439f0a41066e98560a07f3a5c2b0503d8d521b5281dc6270c460eca81cc093015d40de09c8170a06b0ef422f50339b621bdc3904f8980fe0ce47c44fb58ff2393c41a8fb48a27144c2125031907a40be74b8562a05b137c279816aa05713cc0b650298a621122813c0c1033d40961dd8e849f7f3efc2585023835e408606280c90041407e05d8fc78922101c7e34dc38922370a80ec1f300c5406e16686aea0331374278816ea02f101c23350158b6a380a809c4f302e140463f487fca01f1354229500d87320ff2805c6372013115c22a84d5200f14540cd5005877a126a801ce730fce1bb431b873109a6115a800c5fd0c593ffe02d82509ffb13bc2334ffb80ca03927bcc3671ef13fe602283b287b31f7c1ec4ff78a7e042435d84b09c8f05047234ff583f21ba42e64ff3807e020a7f8c0a50895) (ReplayFast.packedGroup 6 0x99292bc2ad1a4d3eae1f48faaa4ab03dc1ac5253866a49461588384a49f16bc0f0524d8cae3a8a925c4df09c20c5a924c6a90e09491e2b885810da949160608452a487015c0404c1f983e3222920c5710b021b4a91fc5b32399307e60f814716c148f615689caa47707c491cc313063604f41685051825e414291bc6e70e89299637786ed14c9136e26d8534a46b07c414752338d56482a918c5ab0b5a1312917c5b303c148b62d586d2a4571ac415d8304a4530f1423352278aae0ef41f05225813a0a5a911c0cb0041020e0418258a443374473f521f839e338a90ec45b20ed3ffe37790d2889b137c22640839ffe020a90dc45b0e9a41da90cc32f242f0ad41c2521580d203b2843c74d210d484e30c80ab084940161fe900507f548460cd80bb08cd483e119920d80b60212905c5b30da9482632b87470a5e481e2318467077a127a902c5e104ad480e81e86d5059a0d62900c1c50601383619a8e0ca3ff01f40e9824ea3fb1ca425ec505097941760e482b103e2098412f85e120b93ac67a48eb121f93d7626f84e11eb947ee5b6816a9e1f3c3c1bb51f99e1e0dea8fbc2a306f5144e386850f0a2547d6309870888cb0d8423251f39ada346c1a38d56a3e315c40f151ef8c2e19c28f6ce150b4646f28f5c2830e8d47a613d831a97c70b1c07d4b9f97c612b45cf40fb826603ea815c4df2055018e09b8062a03b0f0480e51e78396071c18c51e58d060a528f1cd2f1a7212b461a51e180ae00e404251dd8dce475e09c83391eb9436e0a081aca1af150c86d4aa7813a435a415c6bb10552a7e54f8aa6a3a31694405514d807645328c2c6032309461e1729186a19f099c8674b018b622c02840c2332101453e2de914ea28b04d48a25171812e45c2896c03d225939c61978e709fef13f47fb4641826a1902865c2ff21953c8e2828f22a1131be47694ea585923a9273ec10b211139de37683651ced1e461a587bd0f761e444228e7c88cb3a3c0cf440f88ca118c1e2840ea37f157424387fd104219d2581c2c103aa074c5814e178e9a0e1a320c1b11d55116e37286e11d5219043a143e18946385a04fc535013e116a02ec05d07c20f228d8c30906021aac369519f9efa145c3f7519b830a156c37c854d0a6946462029180a177358c6c582e319bd397e35d8e5ea15742ec41e5027867a0e126cac3930b0e15d428384bf1d32046c36a4d939b2634fc3308d949e7b00342ba8b67847a077a593c5330e4d15965b38b270aca32cc10c8b769cfb05fc5a1c367167f1ccc59cc4d703392cde37c8726966b1564252839516631b9c79e4b2986ce409a094c49107260e5c0944b2796ce2dfc661820719dd2c9629b878120dd2c7e11f91ce963b395c6e98f00961f42ac0ce4b0d82820c6a582c09704c92c0e18981f703f238446ec8358960312ec1da481989fa2062388c2a716011c26384850f0e212c0630a867095f30cbc1c24a8b8ac639f40cf4a5183e2466a4d7c8cd2392475432486451c5d192659691d716450ede02285ad076d190e32486430b19269e0f88318931b2c345a184ad1669233659891bf0ab22c042ab88cd1516156c4d7898d23222be2466cb01131a46fc2ab85270a4a156c4668283050209ec1ad8b03164e29448f083671652269c34d844f164923365828b01237e13ac276855b0a36136c18d831d06660bbc1788e9f036a2332582cb01237e0d9c3228a54960326348cd827b161e0e0c5944af9960209f4587498da362149c292825b06b6474427584ed131a2c1418d831d05da2c7c14c8af9163a467c1368afe963f096c58f8b1d23ba082459c4b05a37e149c292825b06b647442ab855b05060a045828a51167e0ae48f18367134e2d1c227869b166d478e2ab85590ab626bc0608a8aa3c3155c2ad8367134e18dc4d54a518aae156c4d080c114a1474627584ed04020ac48e851df85e60d628e0d1c115fd0d760e581c906b94776591826f167910060df840095f32be458e8207163d476e02d8080a3b3072413285830041475e1338b1ca3ab2cf459682751639474e021914aa3a33d74198898ca39f16a48e6c04303bd472e3ff8da8a38b16a48e251bfa37e2c4a8e4caff238f2c741398b2ca38b09148e1c03d03bd470658e8279167946fe1b79190a37b15e431651bb8d221d5a8dcc24b0d320ae28dbc68d057146d62e18b08a3670a3c2e3865896131a2470a49a987ea0212466c55b123626a4466810716112c060608b008ad315a40e151b1968e0e0c58951af82223eca8cdc4eb09da466a6dbc44f1b6d191629385250c8946b601d80849c4b38944ec4a7383e2093a4f4c4ff14e5274e29d9066932b14dc833498d8ab2156c4e985590ab626544c6836713d126562ac855b06c20d8c4ca4f678a8e1bbc7b351ab80a646728d4c3470579469e02981eca34b15643ab519f8aae156c8d24b39a33e2ce28d2c0932311468e33291a18b6e175a4ecc0552339079e02a81e693a7274c4c5836513b1467e2de85570ab217f433b8658a33b16ec0f6519b865e0c6a8ccc1770a7a063a4fdc479091a27ea8cbc563057e14342648452a0df13e483751958f02158a8c9cb132323156c0db518f83da46362eb918b8fea1e928c4c057019d461e1708ce0a30b16bc8b9874f0c61460e1f58df6a3030eec2388452a2ff03347814ab189fe2ac27e5c0391f95))) (q (q (ReplayFast.packedGroup 6 0x2c0e0e28b02a253128c8944e778a7639da973d2e708893ff67fe87448c1f102430752218a764884955538785ea1aac36d4b4382fe39cc6f586f11685491635d8a5e9fd3030423c9387057e144428684c9033e3fa492247eb899a1faa9c5c5110ac51fae06087eb08a9401e06084790ac61fdc3a38deb0fce18d480352c3a586200a268c4791f5d06860cf81a10a2e13429c4c489108d4e1e23c85631f5e1fda9c2c6950d12111a9c1c3bf07ed210642087c68e6b37ac73987350e6e145c59c50c78b661b6a40dc3650f8e1f3c40d8e731d2e431c26851bf8ba246fa9c0c27717914dfe35d8708a6fb03542b1537b8fee158a9bcc04703c54dde301862aa6eb432c9308728a5e34bc45675373a6e234ea964d0c92592078a764c6ed0e193036764814e97332e6406e8c0ca1e71be4879537184ea338a9b7ce9725554db66e5828525114dae1ad853504fa09fc2718466a453101c9144f6b8e9a3daa758c5011d613ebe3f38deb018206840cf84d51f5d4da628092aaa6cf1b9c98092baa6cb4cac76252938bd24a4a9b0c4f106354cf619f933c8bc7178c9b05363863e0c5a9b0c5df0b194d7e98386c70b1a1b34983507f894a41fa9aec6e71d420eb427093011d51420e3448f968c97192c841535b82b6095a9accdef0b6a3e241da507da0fa0c029abc48d057d29c623c8a7094ef12242468a76a6ab362c68e826b1a714d4e039928ca6a314ec722534f8c4e1254221534d859603ea9a5c1fb1c8548060e59200a69301ec3f65347880e118a9a2c6ef0a764aac9a1cdd10e194ace20392b308cd4d06377933f8c2a1c3299ec07f0fd94cee032816ea107101c84151778946155c20384910c8e45da77ac5571de94ce61d784bea66f030480553358b96389c74e533387060962911c0c724454cae0fe8296a00f4cac80353318bae0e6c997c7d7101d401e23c9006a0130304804532d854e47ba995c4d508ad19d630a82a70ce94a26203848f206945f603580eaa2431e3c6f587e90fee44842295177a2fa4a22763c58d1bb23b1a891c78f1bd61fa43fb912287b311c41ec9176a62707c49895329a3d60c6a820c53d20824662031c1fb00c507960f2863505250f0e1e184f4a64f430c2f650438a7a410a809c4df20253f6e7088fdb00413db637987491cdd3c9e37987491e4e3db439f47218016007408f445b8de61d24390845b1d214c961d784c4a4cb0a8493253238ae60b42990c26f18dd4c7e73192ffa5fe0dd298ec0f7008e049a98dc79d03d92c060248b00a63309e463f53178f160dda98ac487057d4c262a69308a627095c12785e503c54c463e287a4a61f12fc7d88e9ea61b40fc3e7530b808e076a984c6271b894c1e7f093059b621ca25f1c11117c54c0e284811925793b7e76f8e9ea603072c0e3831ca5ff1f247278f38a5fb0a147f752fba2de19ca97cc6c520354bde10691aaa5eb1d5c64d52f386e231d2978c0bb1b954bbe0e581c906a93bf636292ba92931b3c77e446d929211b44a34f278e921bcc79347e18fc21ff2976c5ad0b563a62975c0fd1f094ba602081208fd71fac3c9819aa5cf16b431552e58a8e186486e92e39dce1c32970c52124f14b7e35884c2a5bb423485b4aa98af218aa552caa5090e11c45664aa5955211dc5524e5f8a7e397a96dc6c91fc13aee29d8eba9d6314ec75852d986624ae296bc3771eb33d640c952d5805207425f1c18717c54b4e15d834aa5a30d8473a52cf8a6649e2966c17f0f211d860788760a4f31b9c93c52cb8da24b261d684c4a58f1d54962c6ff25514b0e3e883769ca70abc1bb47ad8666394a3b0c7610f592ca60bf8b28a5830a8c1bb52bf814e064a232c2af01821192384c6150e114af61d48b6d0356444c0264e8f9d1e0672812c6130a8e02a424281930a271e143c487e5107e144a235c46b20494aee7458feea57307c495bc6e706354ad618f80fd1dc54ace27185349e1f1bbc787870a87b30f643fd52b18b1a187c957c40904c2183a956c6d70a5e148481e83ad0b56110a955c53b0ac14aa63268feea54f195c7f744178fee1fe472788350326150c28c84170e194a963aa8c9a9c5312fc7148e9ea547086c6494ebd86de3af2210c54308414a867738192a01f0304202900f032540361dc900ca53f117427a529d8a8a02a415781931eb20dea94dc36519394a66155837aa52f20843c252878cf23a8a1e0c405250d04de09b83c0a52b07c415982969f3b1ba47ce529383e20acc12b529196da05ba947c6e71d454a3609c833902dd434e2a190d2a5171b34363858c86f30de40cf460d8c1a1042944cdd90a690f5e1cc83d6a50f11bc2294e19872a3862942c33103e2390a941c2af1429109624280ab0c2e1092940c5e90d41397e0848e5ea4ff099c6714a578dda1bbc52b527d8b4617aa7ffc5431ffd46c618485ab236149ee36686c71d1549e67488eed0e8d3a163658e9e8c471b2c3118728899f10143f38519099e3a1293bc5770b121b52822c56f208949d66688d4f05b630fa939c5750b0e1b52938c5eb04a149be11e923ea4db04e418d526b86360c4c37182d0a02b012c80a526985f2499e02381e0a4cb185c33a526387ea17ca930c0471d65497e2b885730e09497607b82d0a4b715dc2c2862c8107020c03b825887c3185c15380ab17c10f061e083e0a1b315cc86c52598c06) (ReplayFast.packedGroup 6 0x1cd61b28734a8eb14f40be9195814e4652a39c63708a94d8e0be9362a8e30d8c64e546f8a0a022288ac04b222951b673d85331fdd51ae0dd944b036d15562a0810706c21552a34c337256d519e0bf8e8ea42710149095465814a4ceaa31c4032301451e8a39072a8c305dc747837709ae1f1c3e48e731c9e3ce43994fe18dea3f82a2fc53d014e0a8c99d545d86ca3d2a871d0dd0a2e434a0a4c1050646438c0c687831c9e1dec3e4814901c60dea871c0e101be3cce1bd8f3302913ff68718ffca8b70cec928545982ee4372a2bc0fd031951562a08107031d1db63b6818ca8a7152c29a4e7782ee39daa28cee71f01513e3bf8e4f1ce61fe4a26c73309961582a25c1351fad51262a692b2a88f05dc1b281930efe37ac739904b09ae3ee2950d2a11c89511677381949eb70a7c7ad544380f205ba99dd3a30ac503ae1bd80eb063e4cea807c177015211bc8075441895a1c2a975c7f91c9e4baaa1fc3271e313aee0bf8ebaa72f10cc88c53278b524c9a933c5b324cd17be0e581c7062513a62ca939689c7061437f835a87cf13a426e84f109c6430c12583e70bdd50f60f6918b0ba93d562028f5508a550ee2a483a1088550e606687470a5e14cc23384f1035d50de1c38283246d3dbe7b78560a86b2c0c7a254179c86505c1aa54339bda180c05c8264829703440a5543189363a7424e5245a48a29a2a17c4a705a12796151829f054e2792a16c99d25ab270c35d89b89663156459852418412389265bc271196d2aa62b78aa8a1a349047e64dab95362a4435d8a2c9b0b167c96a4293838e07241494d7f9afe36ac6bd865d1af935fe6bf8d850cd23622867d42d21a2433c680542d997e337c1358cb8a857359c671820519fd50a605a854d0131509e631821116b9509610e82111961508e21c80b49f1f3e3c61f4d4f9a9e0b641718ccc9a9f334416e8d4e9f1f3e3c6b25421847e39627a7c5411e9d507e3db8810a83b4cbc2ec541b82ce055c27a533f8a8e4cfaa0cc38118e9505e13d8384a82b12042b1511f865e0e1a6e8cdd1223d4f060a081b1228a0e140d693c10502137c18d47918de205fc1b38790a827041484754118dde0d5a986d30d06ed40fe265903ea81f1ac47c0540d86de49e2a05c32125313f761468f0290371f1c40d878b1ce6132c7ee54099b1a501e671940584de347a6dccdb916861fda835d06b0e8d14a627384a90a5206bc2218449008a4082a01c09721355006312858c87b313fc1dd83d8a61f2db498753ff82824ff60dd81a88fe70e3c3f952f3991a4bcc64253fba462131474f843f0a0a3fe29fccc1919320b9464246c38b3a1b0a20cc419079e0e6a414c68d087e47b2361c4ad073a20a436146c1895a0e7441486c0a7ef32341a38c6e9c4b38940e841a7815e02540d34a7594ea11d454253f5801e001c0424d599ab2308c67082df199935666ac8c3b05ba311a6acc2e705b635629f9c00f000e02029f8c03907d94fbe1f885f283871a940e153ed8b3e0b9c01981d0a7d7165c0e853e9840a07429f3c1411fde4f9629981aea7c7195c0668606a7c3142470c802100ea0fe29efc0cd27bb06ec86d53db8d1a17ca61ecc3d05c20b6c6a94c3d98820b5461e410d81e204329eccce318920b6c6ad53d797220f4c6bc53d58b4a1b529e9c63727514f460bb8fc30ac5466682084cd1f8305dc7e09198a79f14f48cc93cd9c9e1fe42b14a8b82ee2a2a9e5c48301564f2641793a3a28e03a2639cc73274543c60c287411b8e13cc87853c78f3a1d948d3856b03854f166e98f86a78720f474b906ea78305c40b68057007621229dfc5a903c14ef6140838ca7770a041c253b9826a06c40d651fb8a0e04648fd4fbd8a8602a47de90b6a4cf0bfc93353b78b2216e41ea86690bad4ed62ca840127670e6c9d8c7d70f3d4e86123816301014af623c9340a2eb45d49d043db899a13541ed5225a44a09926dfc1850dfe36fc7514f118a0e3c42131c505257907de58182c106aa0c4c180830303f207dc78286d10d92098c2c6477784161dda9d7c60b04c94eb66ac8ce105aa35929d5c1cf18a54d8e3fb88030f721f441a5837505764d8a420c6ed06ca05dc747837709ae21029d4c7e71ce611529d3c32f0711442e283854922163a82612cda91ba23ea25e5c6030bfe0d6a5d3c2fb245d021e02d822d010d2e765d38c25173a00d45e54c25805a00c461253a5997a334c1078caea747313c628822518ad45d69d1917504e62fe29d1c27904ea2f6a9d0ccdf270245d2639cc730436085c6434c7398fa087c639539f8b9241229cec1050aa937562478dd49eab3d54797539b81ea047a8bec48922f93f7e24a83a508861114344803907f5115622b845509a63f7a9c5ce6510061f443fc8e4f0fee1ee429e86f106c605f41a6837704d2064a3f5c47920121fdc9c587ea8e7f1bfc39f5399804a164420f939787a60e6a53bca7714ea122c5495395855e1ffc85a507da0fa0c129c9c53d0ac14e460bf8361033d06861b281a0a42304ac2789210a71f032c91451239d524aea6dcc17f0de236e415f41a19ce637ac0d050098fce37ac8045073855241ca264c78f22461fa426484568fd7158c15f850d0fd54d0629d85629fd30d947d7c4791f5e1fdc7f4501d8a764d0203bc07720394e361918e4ca69b061c9a6501b8dc6406a8e8c67d23a1)) (q (ReplayFast.packedGroup 6 0x33ae128816304a532ce24193c8995f0d84a334cada28e20025d5c177257d2e0e0bf853b262d2dfe0fe831a96f71c0480d42f9808e0be40ed4b7784ea09dc5d54b738a924ce2105c20b16e636ec112822316ed2dce1058b7319d6089c67a420b84162dec106820f17052dee1058b7b042a34a2105c20b042608445bf4203995a080c9d2820b0426330a656ccad2932085c10f8cee995b32bc65682251965080e101820929612ea65c2820719a906a62ad853509ce06a236dc5710db5006e0e480070036027409f4ba383ba076c2b8800704c92e865d18ba905b22e828ffc1d323fe49c26ccc46f242533966018d9904f233929bdc14124d53e4e2b98f92951714f45454eab9d5613cc75152958cae50e27fec657019a3ff4a1c873920d53ede32b8135019a50e40d784ef1f6d44d619e800d0b0e15d485882c11b2a1b4c181928503bd448629e8fb4800703fc00150d3814e03a27b9c31f1ee50bfe74c82ff097d41f617982f50989402e08f84c4a0130e4c006801f023e49cc2614fbf820e3efa72ec54b29a9395e1998e4298970b04197907c96d318dc625489fa7524dea41dc225043e2da23f2c7e51076434a44dc8030ee2039a437d46b21f12156083818c8b0739743fc40cf895a311200ad4f11112033c433949f019e219c00a8855114e227c23c94f111120e5c2528583115e466ca6a885d1136152c72b80a911421fe408391348b07215445384790a763e94401877110ba160c4378069014e039a2c1c85510ba00342c18587003e006c2be8575250a047c43f80af020a029c5d24fc3854e2f6a067c01510aa229c44f8479018204bc42e81771f86395a00ad4f11112227c00d801529ee033c43388a708f2030442e853d099218d480484cd09aa157c89087f7251e1f9c459900b11564a5443780a7053e4cea804c8a70a7a11e406093d0899314f40bb8479018213248049494a9ef229ca7888890c82224444f84791e062174a7ac0bb28bd53ce07e94a4a9e3227c42e88a729df11e4a3a4f158a7a3c52a76c1b1028251a4a75d46d051a06b288ec0fd0d624472a74c32f1c2d49a61219268a11b42347bb511d8a8e40467c38789107e39fa235d11d202211aaa73ce4f257d539668f8d3b04d63632a71c5491b29538625283950a0e2cc2a6fcf65259d53760a092d8a9b73d849f2c14127c94eb614681ae8f03029c3c04d4f9a9e4eb2a6cc6b11cfd4a661939298a9ab1be4a6a54d78a0e12faa6ac55b030a41faa69c0a71765528e28394a2a91b523462954d19c9e5162a67c52b0a4a13d27abc4ff1ead53369d1855e964f148c59354cb8326039c7f6c1751fd9532600187c0a98f01bc7494b1d8a7a2c72a62c54b1d31530e6ff8e9a9b0b0b8c6c24fb59cca04147da53878b664e1aa60c0d318294f0e2018635240d41b629d93c320d952fe08d85caa97b1234a3a54bb880a14643bf90dca9734aac2658fb8a96f380485c515985f645640ef4f3f9ea63cfa799ce971cc90ffe0828f32874b0ffc1fd83a51c3152d60668fc6a9670cd404454b1840a34a27f0c6c71fc14b3637892cca95f0aec1ab54ad85020c6aa55c531088552a60828f84a59f050496793fca94f1b8c1668316a937526c41754a5815220bc6e9818ca947046c2614e6d8e6a39b2994c6e726513a2694782c1065e3a2472154a18ac2133441c549f81763c0aa4ec65728d9505e160832f282d3b062818ec09c83444c864419d82ee3e14720819ca937374c86e417382e60d7a6e1c54d1b85319e633821f189939ae73582949d9b15ec37482d1062d1de67bb87791d9913a601584e8a93333d410d8ceaa92f50945ba549583361fdca42c4cd0abd45de2a49176a87b0ad41c553b7a24e44fc3915321a27e44540ed500f8a8a403a786c177025e3c327aac3bb1ea94c6e2d186770c5546a62ca83cd0cc60e6c8c6d32f0ba50566990815918a53eae2198faa885b0114216518b8b72084ca1e46c18d824eda0acc15918de09ac308947f191e31d42da8def16ce080411f822b16ba324c63185b900a6209c64893b726362032013c147004e01c2413c43301691d9618884f48d7b16e435e46c38b6e175c360d48510191af62eb918b03d515ae2838e98880308542004567807240e20accc6f04d64c846298c7502b2080411e823f04562d746498c63080316e41e9802b0b324ed4200861723190566308932118a651fc0218c6f03b6473c91f8c930ace056460c439d8d360ae20accc9905a6056401a8599073a1b0c36087db0c2a15ac40985d28acf48fc64c8043239e324c0ed82d305f20bcc6428c830ace05661e583d302b22d722b3c6a504d631d42cc91a90ace185435e8765104d159e2b385d3042616dc6318283192d46a6352880d0ecb1d948d48c8c873b00d41ce53c781e24f1aa49c549222905669fa80ae80b301640ac8080a31f08242dc8055231d52462dc943d80aa50f2a47c79d234d51fea3f8bb2a91b4c8464a548b8b7250f25b3c03d16cd413601f904ca91331bc1368c528db7160436d548785f608ec89354858f3a1002a41c0ab014e2302a40c0a7015625a2a3fcc9504e231baa3ec0b518ff31d45d9826918dd31c62c0863098db31c413b827118d931c6638826918fd2ebe5d88bbd04d62eba9cfc1fb273d51ee8108816a8f33a7c25f928d1f1200fc7d8481d86462072a3bcdef0985) (ReplayFast.packedGroup 6 0x24fc41587b101f626740e1878d0ff220e426692ab1489070e2a38e4f0dd605f43dd834d216e20d437582710e1900b6078802d0ec2070a415c6ff01f6288a3d8c6ff01f6288c1b0899c85d706d464d41cd85ae312207dc1cd01f61bcc17584ab0d76247a175c2eb06de1ec437992cf03691ec617581cd01f61bcc37f86fb0dd614843d88d5f064220ac8ee89309057357c379882b11ca247e36b8d6e91cb1bec37986ff0a561484283860524ba3bfc598482b8df61bcc37f852105ca0b644158a5f119f181445dc6e70f5d20ae7c390ad28211ec618f815d06ea18143e387c914be25e43dc8e4f106a05f41a585471e6e3ea2387ccb119f50bae64681cd8a6620ac73d88cf039a03ec37f82eb06c2247c1918f0d0a022982175c0fb0a8e1bfc37d88e524ba03f445d8533105639ec0e686e706de1bac29088d1064632141a189a31f0e1e0c3c481f10f6220fc18e84e1027a441c08f86b100820bac387894b84f22eca472c533105639ec0e686ff1832239408288d1123f0d8447448e58a6620ac73d88cf92461bfc1b0894e917714cc4158e7b039a03ec37986ff0246233c36b88ba919f247c87088cf06c2239245dc6bb188e042c08488bb06c222d248fc94b06c2247a415c1cd06de14cc9ff882a93ff0a3491b482b86de06d20e6c6e701f61bcc37f86fb0dd614840e687af13fe283c30286d7188e298c18f8339105625e42a3870b174e2812415c6eb1056042c4be4ba7855247e2531cc4724723e3c6b2832106e234e41158a05021624c2507c6bb0dfe1bec37387af0de614cc290860525aa2b847fe91dd159e281495e832105521ffa4ffc6ff0df61b9c0e687af0de614841b08605248a0d8437f86fb0dce07343d786f30a42181436b8c4713fe042c4a749ff8dfe297a3d7c13924ba057418b41cd8de61bfc37d8521039a47744eb8321190a1ebc64c86d70daa482c2d2860518a6324c0b0822116b91ebe35892450a0e181474c925d296d07362998e7b0de61bfc37d852106c2073492e86050dae4b5464c46058a0e38a20e6c3610a6639ec09c86e70de61bec2908317039a0c721d5c54702fa51147d441cd8672073464c86d5241616ac6298c9504ea0eaa0e6c6b125aa42e42838e011d31059e2a386eb0a42393c41a81910c0a1c2a07dc0fb0de6059c0e689c28757320c63a827b27ed073637986ff06c229a20b3c6ff0de629a4a3380fb05d232340e686fb0de614848ee94f11abe05740b38c4302162b92174c6f3138507369c6891282cf059c0ae8e2881f714cc0a081af28d21bcc1b780c527fa477407d8dbd001252641b786f30dfe51a450781410a664ff407d8dbd00121bec92e82bb23ba3ff400a81af019202ec373930128ce14ac2ac83ab2472059c0b1941b039a454461a89ff02163cc4503910b13e9073637386fb0dfe48e400a93010dfa1bcc29585210ab2298c0e68a170aca178c86183c8839b0c7c29e81cd174e4e0470081e1098a15bc1e483fb08d2158c3fc87af05d2042c1548a0694c70aa494143ab9b7a002437f86fb24ba1bf40fe830b050e16341d581db219d0eae2d785ab1f1d03ee2998ffd002a05040d786e726021bec37e86f30a5614842ac8317063a059c0b1815d03fa0a041468287273e03ec2c6923720421d6413183ab0bc61b5c1fd8d590d1e010c9ae4a0f8a6605040d786e70dfe1bcca3594af063a07c4140828714c6283c1548d00a95f14cc3798141035e1b9ca57831b25720a04a5854f18642285aa58ca0f06420aa469354af9b7a002429986f306de51a40a081af018a0c2c9fe91dd02c6283c154915129330a1491b87590d2202bc0ed949584fa44e28a8cdbd00121bfc37d925d186a2df4676821522a24e04699535da6ba2f32973d2e70c5d51ae2998141035e1b9ca3386ff0de61baca3591dd14c6283c19082a906e634b43e382810f7252bc18e546b8a660dbc9ff54698a6639ea9eac7b90f8d454637d86f3197e45441738d3327aa34e2658c2211961519e37989849a03348c1a38d00a85f12a4a174b3986ca2ce47dc503f8de20d8c1ba8e63207e1f3aa1ec33302dd50e6184871923614f460b18088a7931edc3d053b58bfa16ac38c862a9c0f16dc2c982251c0d4e9699785d6a703090c9df53658b2e08242dc85d6a6bf081c712531187a63efa65dc21f139904960ad812489b71394273831a89b3136426d4bd58b76276431fd3110c7d2f3669a8bdb04e234025e2cbc504e609dc1348cba978b2f145e6826717a92f16135827517894d7636b9355054636aa8c3c69b093d2a8e244848d15452a86242848d15413e3e7c7918718460b8c6234e1b8dc6386a5eec0f702412e7e5cf8bdca0af061482b5359854e434a9a7c68721cd206e1b2881aa6731bfc76e4fbf80564ed27dec4831f7936e61b08db89e4f04a47934d9989f23efa2a1c5431b314cde2a38ec8a65b1d3ca1e531b827251a220cc59908314c5e13a938099df16846774d85843a36126ddc5fd2635021e01e80868e031c046dd460d81461832094c12900294c561c9935c85270a4c9b253078a9a4d7a97cc54d260d417619a905c83ff17bc0ff51fd8a9647f2964c47b266d133e2a884ce8107001404152b380964d62938c5492591484e2ab92b2a28f1214996501b8a9a4d3a733c4ff262936ee37192f899eb1ba473346238a96188a677c037073d)))) (q (q (q (ReplayFast.packedGroup 6 0x239490586ff03860f6c22b838d0df6497429081230de61bf443f80150dce03cc2ac88e50d6203f455280a507552a9622e86fd071a1bfc263873d84ca44e2079c1230b1a1b540fe910701e60c7222ec7390dfa1bcc315861108ae070c1ed817d0a8e117407e819108ae070c2a386eb25c51356749806f1e9226c222ec61108ae070c2a386eb0a4248c49718d01071a0f6c22b81c302fa3d3c404890c8747340407d86fb0de61bfc29983a308ba443c26a8e7b028248dc6de925d070200247c792b9249d11761d1845d0a6603ec26a8e7b028248dc9f38dbd0702031400492b9015e076c8ba445d81f614cc73d8383246d0e8e00a8d0110fe0f6c37d86f30dfe1cec74593e505160e8c88785af119e3644671925d05ce31221d1c0fb27ca0a1439d828b071a0f6c1d188cf1a7636f484e80092486038c5c843a38386115c1ed80fb071a1ce437d887f002a3a2c9f282850e760e2c0d2845d0e7a151c297852b0a4215646c0849b218a0e8c22580a5216e393c3fc8d871a7636342b1866b15d5117639e873b093a1174a67850b140237846c04a018a5e14848bd49b7954a26dc50083251e192a965528b1c9a030e3447181c308ae0f6c1c68d011aca041c5204d9f8df61bf474591009acb238c8478a449a0329141c688e30e7203ec22b81c307b6292c280817d0a8e1bac4ae8e650f5e1fe472788351f0e064c73f870d01fa02943588611146e112629084c509be137437d86ff0a5e4c5422481fd0ca648e42e6833527dd21fe37d86fd0aee15fc43f838d0e4207140e586fb0de61484373930109c238a436b8d58984b3f3431585af1a9d2dd67c7925d1a9d233e6b891491ab522ee0e381c9052113ee27d8f7c8e73421c07d43dd820a0c94850438d81f6421c0e1845707b603ec1ee838c8a27335416b8cce87bb144c37d86f30dfe1b9c09c83371b3e0c5c283925d0dae4fe21c6c1c308ae0f6c07d8513071a1ce452283dd1176141c6cf43dd8a261bec37f8139066e367c18b91dd09ee1424283925d139a17cc9c98a33148205a43fd84870ba2309403287df07b91ebe2408dd121ad0e360e1845707b603ec1c685138a261ebc24687af0df61bcc37f8521119e22ea3d7cb750a421bec37987af0c0a1b5c8238ae096eb144c522848d149522ee0be8a4b141e2b8a3d7c6fb0dfe22ea289cd650e720e0428994751489144e37f86fb0f5e1bcc29086050dae411c7c7817d0a8e14bc5708ae302720c5c2b185131b7a1fe455e80091c9e477485b8e01249e3fc2531c4ff24411c3e3878b74941f13e47be41f983f20c6a4aec16721d11e1e085810511e5131e0038fd4882b04e49cf831c81f7115c0e183db01f6257437d86f302fa151c37585210f0e181428380fd02ce06443fc877f0f1220fc3868fa90d622a542a792ab2682131c27f851914f2105474e8a8092bb03ec0e1845707b628b454a941311f11e1e6d58a2d152220b427c8a948a27151c86e86130152144a1edc0fb0dfe29541ed86ff210e299a1edc0fb0dfe295437f8a230386115c1ed86ff14c10f6e2a386f30dfe14cc29786eb0a421e1c47481051cca3ed43fc87fb10061ac49228e4f106a1f7c3bd87711f0a063438689a3014a1844309814114b606bc74e8449017629642348ec122fa01ac33583da8f0f1bec37986ff0a6614848a287870a8e1bac385870d0d62491430989a30a0e296c0bb81671d3a1fe42ae8a588f0f20f43c389a31cfa3e1452f80fd0c09115e37f894f08ae231c507893f1a02070c297838d1b3e1cec26e85090a0e298c4be895d20da25e24aec469090e11dc22f895c94c7283c6808d9f0a0e142426e838d0e9a1cec0e1893f0a5e25ec4bb895f20da11a4238845f14c50e361c692369b3f1bec37f8139066e392492e816c9a0324fc68081c3141e1bec37986ff0a421b9c3d786051b3e1d344c0897d12f212348364d9f9a02283c6b2c337286e4c6a680c457118d32c608490ec88af115c4be4c0d866a41825d3c3352475298e8438970941f03ec4ac491f8212255222bc0fb12b2115c49f44d5828239ec3738a63062e0e0491b445788ae0c9449886e7063e1bec37f923a88af070c48f85010a761bec37986eb174e1ac46068a0f09aa4aac3fb87f90fce20d438686110a6605040d780bb0a5e14847fe908712e62604a1883c108f225a422b84490cc25192606cba7123e14040e1853b0df61bcc2908923025e3ac487e80fd0ff638a43bd84e10a0a30344b0806f1262311e19a92b8974f1bfc4a785012442070a507c5010a42367c4b085051d3a38a44b480fd1b41247e49f850103861bac72f897885d34bb42d3869e83871bcc4c28533174e070c8a2891e83871bcc57781c305d1169e2d385a51d31070e5d381c30df61bcc37f8521123e1b9c09c8337062e497430286f3141e4e4c3fc8e4f02ee3d3c5724ba7974e1bcc0e18aef0de61bfc60ec53d21d2393c7808a68974f1bcc489490b8cae242a531c141275a0c721c6c33726360a0c1c64a0f89f22b9248fc0fb0de62a6a472c56f0a5614848838e99002203cc1d39048907314f489743dd87ba3072415c00901091ec62828e2883871bcc52640fb8de603ec0e18a4c8ec305f429d94e6838703ec379836f03861d8496786ff144605f42a385331cf61b9c37d86f30a421ebc522860514821e063c08da88ec303ec49f41c381f6) (ReplayFast.packedGroup 6 0x393c0bb880915c926ee4dd92d51f6927de4868abd2182297c0a08ed50a9a1be487994d5030a39a4781906925de0d641ad80bb059a43841c183811cca1fdc3f38e7322fe0a1c18d86e91b623b1439485b30b4a303410189f71412280c4fd9472a1c31be42a68eaf22c61b62860ca5f2182435e0d99416a18326e473287f91c9e52a452050b9870630d2806c48d0e213e1e95f8517267d3cdea0c8d3a933304144cc4e91814e06326e7c8030ee21da25ecc2a7014e2f626acc1410dce0cbc18d8e91246e14cc9d647e580fe0962016c17d2822151c7d48f87216e3cdc01645438fca150a1e0c3c1201a373a4fac61713e921b66c18cdd04f22fda435c6190c2a2b122b2c1c5038e445c1fd856510d61224436420b8406082c01e924e923f010c9df48bd839607146ac47878f0e247c45e507f9722338c1108d86a0df2ffc6c68d6b84e2347a6aec64f0c0d354e00a855720fd333e6708d3904e62ff2500d06f19b50b7616e8d53199e0b8c6ae41cd839a356a16eca0119aa0b746b550ad9d66432439150aba3a60cec83250a184d23462847cd3b16472c8c68f50719f260a42837cd1704ce34c2836cc5318de099c63a50619a3e49fc69d5031872a0e5c22f8014a04b090c8e750119a4e2fb413b8d62858f0b1c7054ffd812e38bc9d787269fe31be417d82ed1dc21c927eac5a11c493f4e2a586f50d8a1c92753cea727f53e4e32780150c853e3669c8bfd04d234725e9cd27186a0b5c6914b2384d22ffa323c52f0c8e1bda57fcb2d164609a457f4bcd979a2f4c7c6826917f13e3668d8bd384ee09ac5e94e2d8946514a711c5890dc6008416786ae803b002c00e81269a2320e448a413fa04204fa686c1f126f534262838c32978b49ac18d80f720552ef67c982d096ef2f145bb8c5904e62ef25e2cc4f26322ec20d3c0390ace069a5d3cbc5174d30e606680149867152c7568e41298930c62a584c4985f09a46188c3905b230ca615c13902de137c18b4c29985230ac68882df1a1130a66148c2f05ae3432614c2e505b230a2683d0631eb64c8a664c0471c5932de7208e98987b07c412793f118792f466838cc8974f2e9c5e88279196d2f465e3826f17a130f61278567051d309e00480f91c45144e61e8513184d3de6378817f06ce3e347bc4fa39cca23a27bed0c30be13d6e00b8009015d341e683826d17c93d665a1877e9e63001c8954c4182b600ec08f42e785ce0b8c1728c2685cf31041738cd49e1b15c42b98fa304c9139627384e5062d3c061178e589d8307c4758c03d03b53a4e1b389229d0b0a6c07180d7173139fe2b78fd29cbf0bec89f4e338b5217b26e8c6530dca3a8a633cdd118ce31826e8cdd1190e081462b4dd18412084c6284dbd990a2d741148c929b5712348388da29b4b12349d18da29b431b9c0a094eb06351ce66b787391d72389c6b247398e7235be6428c8305aa0b6416b8c9918a6499c60c4d65990a314c1708c189abf123424189f08e7307849fc8df100121ce20f0c04724ba15cc0f04d55891a42aa621cd5f19ae355417182e11ade389c6214d559abe335c16a8d549a530cf4a594cd38df23f6a661ccd3043a088c6614cd39a5208646694d05825e39947e290410ff603448424b398a8e210459c94470f1a20d413b9336967305dc59c4d018a76435c24090308ed3029c7ad40c381861d6c3b44341868244cc0b44ce98a7a4afc7f6945e9137226c8374c6d8ff220ba5f0d4411b492ebe3b5876f1bd61ff4a42819a974f2f146628d0504da2f8258ec3770f8e1f3c7398e9729712a967ac8372941f29846d48a5e94030b5416c8ce8936f048c5ee8302920331b45d748fd813238ca472c629089521fe2a58e848fbf0cfca2147b18282408a39cc2f5245d00c62cc8031073513ee3a386851d211176169812688af15bc8de44498b5208fc2f643dd8a9a11121edc01521fe19621ebc53d279a06321d1c17d2049070e3688e9e81e703cc32b85331ffa340407d8739071a115c0e183db02fa151c37d86f30a5e14841d18a0f2826243446889110dce0f5c0c890b701fa029427d8e292442239426e86b10dba1314218844887af1dfc7278deb0ff248442ae922712010e8e1c68d0101f6115c0e183db02fa151c37d86ff121e1b9c5d383dd141903ce68080fb071a0f6c22b81c30df61bcc37f85210dce2e9c07984fb10fe117418f85210de61bec1c686ff01f61b9c5d380f309f60e8c680873907b6115c0e18e290a0a1ec41eb890f1e1a26fa1ebd2ab2442504c3fd86b11202237448487df098a121c1dd85d107ad1ec64e08f0d1221117637f86fb01f61b9c5d380f30de6148422e87b10a421bcc37d838d09f634041ed8457038621fe0be8f7d15c2504c48644fb89ee38a426ad0c109f213f4487445d90fe005437380fb0df61bfc91c81fd1d522e9c079845d0746340439c838d07b6115c0e186f3174e148427d8e2909ee135424e8a0089ab05f42a388e5020a3c043c1877b11fa283419284d491fb2a7c58e48e5920a243c3d7891089f705f427d88fd136e2432079c38d02461bfc37d925d01fa1b9c22b81c307b6151c29080f3062e138409e91070d624042079c38d024603f422b81c307b605f42a3831f01e613dc2828f871c9e1fe4955890f141a531c55740f3871a048c37f86fb24ba1b9c00a887f0dfa1bcc290855901e6)) (q (ReplayFast.packedGroup 6 0x934121810701f604ac18e82ef1831093625584d50636390c09580fb0487243c46892d111d103ee852877880fb0dbc02681b500fa0cc407d8c74847337ec15e40fb81f6244415588dc81f703ec15589c121162baa07dca0d2116264203ec36f009a06d4979404d809a0dbc8ca81bb050a436a026c36f232a3c849ff8651030609943739295002a0dbc9ff81810a6614b48ca86510ca64b3c0a093011e4201342ac84ab0376436c09f828d063a2c3407d8239066201f40918df10096440211cc343260e51f203ec07d04a503ee285929e809b0dbc8ca836f246e03ec026814124720d0c994404d8cae005432885bd06de48dc25581230ab23c8437393ff02824c042968181177a0c7c1a18239049a0c7416885730bd60f7c121836f27fe060c0c0804d04ca0a3a026d021009a02948fc8e4f0f921fe41bd8da9055e2baa5dec6e725722ef418b4f2186de3c8291cc249046a2c3291bc36f232a0dbc0dd94dd229e16f471892cf1cf21bcc3944b0d8dce2c3209fd49d21de005409f51019832323c2568c988e8b1d1488087468ef31de453051f98a8247e2908c18506bd47e60c690b3020e23a28d4c429086e14d28a3c163193504ce0088133209143b62db91a8a13f195c00a8e8a9eef087465f4f4981fa427a6d7c10b21d92b9e15d8f4895c7374c7bb4a419fc24a2c30e8dc490bf2b8c486813915c214f45678a9110be12042b188030ee21f443fc8e4f14822b9c8a390e114be527c6d7514795c2451c42f4a41a3ba2814a058a411e4a430452f51bd82ee0d8496b51959fde48dc880c6f30eb12a9e0458deb0f8e0d84729490d921a44045678aa715c239943fc8e4f037639a48a3d45913714406880890ca22f05f494e5101954e2b848808a5e805b1eec0164ae5a28e109405d93c2959f25e457291170c822b3c4dc517d8dc60c5a567cacf15c22af441794d10ff1458e567949b1579445e52f8ae1216f2b3c55e848328e942a67ac90b69fe30cdc72444cf88de133a602c61918092b9657289789dff0c948544cb3815232ca572c90d222e2b945678eff0e9e3bec15a80b5066a45a47f893b69ea3481c24d4eff95c22b9488b8acf157a2b8c77f84811482041405683d69dff4bbc160832f1d02390c77f917b1ea209840fe82870512119c00a928a95cb24348b18ae4a2f714bc2988358a2c72b3c55e8ae11cca45463fc90e3906a393c871451f8a3e14bc392514981e638da88bd11714bd44c60d98c9aa22f25e44868ae1159e2af4880ce650ff2393c860c17d21b9370e377817d25c9191e2488dc32262191a504c13914113b9e6b1827519a12ba63318d3295a7029c5e14ad18a8e4cfc77392be959f104c553c85f15c107366b38c49039a0b946f88d9090bf04b44bc438d96861fdc9ab84cd09963c22096c12d2182217c880838d154d2b369ea834a954f2a9c7db8acc954f2a4429e8ae706c6095c571438da182440409a885f025a0d1455e8acf0dce4c0495494b50c9a14cc37d838d002a4f9c8d78333154e1ec418d81fd0502308475481d9219d2b3e5679117026a2ba4a5a8ad115a52b3e88b81351eca52d45674ad3a9de2b4a568c17d0a7a0d8ca2790e10326158c23c80e1163a2b42567c53d15ce2b3c87084790ac544ce877902103592b365669474a25f14f485a512b814e0a8c96b5117a96a53bc5415101825a217c54889b9151705f429e83610f160ddc87f819301c2034c54550ff8efe393c6f587f929412286079927890bf430445094ed157a228476a885f13713c660798f6a914304b48608f19066e17bc45093c0a1d30cdc77d50e18fee39cc37883630e661b7c9b150c1825a14f44868e65205f1fe47278fb582fa4afa78ccf1915cd3d26138834e9e333da44dc4ef7a5a60c12768c7f70ff21ee4727802d906a00b2574c6f10dde2ba2722c3831a5904b6096897886db30f48ba4257855e4b0c85a412d94be0db409689b91e0602ec8bf8a9128be11e4567407980f2095a625c2a726752b3624684791599308630f9400955701e4127412d86da04b455e813915222aac79283330bde30844508a0895572a445558ef718432b9c73b8ae495572a44555928f1e56477432b853d14822b3c5028ae3281611dc81787ce95572a4409c8199036e2aac19c8dd71eba05b40b882cb00f2049a60dc04725192aae29e8a41140a0c845738a0510363c62504c6f9058233d41aa8261260d26660db8c9a86db04b455e836d0c8226e2430c021022e312a1b6c36d10bf05dc29e8ae517561dfc7278deb0ff24e4c9a09389099a11e455592f103350db6879836c9013119c00a436d82ee14f4571814d891a4652098c495250104b64bc8a5f101224340968f211dee04c2096c8091e4220244868abd036a04b40a692f5251e3a0430492ef0df2374432b8015260d04b640481b5121a048c0a68a9106da1cb40968a4086db2a443ab899915cd05367a6813195222b9ca2e89b8825b39943fd877b0ff2393c280853d020a0c8c60d818d029a3dbc7a4819106da0094096813110c2217c0bd94c8933351744cc8c2093f711dc9d448099012297a4fbc7f9272520264868809212a39943fc8e4f148226ee0828e90901327dc486880913763a2457349bb93720cbc1608e650ff220d4727853d15ca3e147688e44901324344fb88088007040c00148099482399429e89bb0ff2) (ReplayFast.packedGroup 6 0x41478f482d820a0c8c309ce6306ea135c2658f34884312042b187f91c9e1f8c41a91f50d62184c210870c8fff3ab441b442188423ce41cc8842874f0e9c261459f992e2d7464c8c6318a6301c5d980250b3e4d7a3b0c5cb223a3a7239ac06f07b115560e381c9051d142e6ff862a88a329ac5648af70a162b7a15ec99d0646234214ec3631ae106861b28c8c833f2104942829d11b9013615e804d1b521fe4228810b1c9e067c0c681a11995114615e804d08a2067c5de8a22857b01340cf8ae283431bc41b1810b0a823a543bf87b906ae393c3e48e730e660dd426582d91059067e0268451033e36a43fc8e4f057a0dec6d487f709f215044ce83651cda0684986863501760a6c7d3829d13990af60cf84511e4204d46d487f91c9e45fc15e837b82163a4215ecda90ff2393c15e8a3c833f01341bd89bf06ca114452281771e9e1dfc6f5904b09ae067c05d810b0aaa4c7c39a829b064218d47d38a0c86f71144522810b1e0645fc05d8ad70546029c0bc818d15d61e14727876f0f9203a4072837b08ea019418f8321155e4a4c506404d809a2bc42288349149d133e267830288a31ffc2288bbd0ec236a43fc8e4f0fee13e42a08be117ca2c3c5928a0f13452f962a082c10df20d640ba92be97c31ffc2288bbd0ec236a43fc8e4f0fee1f9c2a0836f20d22f825decda90ff2393c3fb87b909f215040be86f106c642cc1a6826926191d863ff8451009a0dbc3aa8be5036e36a440187d10ff220d42a08c81177a419c3b089c299030a8c64e837b19020d9418f89c31c861bb4386827b02b12f960a0836f009a1d5422887ff1b521fe472787f70fce15048708bd117c34afc4448887028205d428a93ff035e0ccc8d780bb019a408452e811723024d2452c4bd182820dbc1608f03030a45fc6d682a3002a0ccc5f18e430bde408c1438281022e30ac01c803d17a12ef64d18e7714d12c961b1836513452c3e0bb817d134511463ff845115c729841b1854102fa44aa228c7ff0a822b8c22889be95c701341b790690eaa2b361b78e6903760ccc7218185235e3c0c16088a5114e4a143d882810546045c0538c2b17ca01ec8f04a0f8342064c069930c8f0315043c047ff809a2bc42a08da90ff2393c3ff8fb514d51ffe0268af106de36a440187710ff2393c16087ff066604e402685411756029c15189c5031a3c0c92580fd01763fec0b747ff95e213e448a81bb020e341473489c48fe33e4c1cb909700291f4e35888351f0118ee3e98e948c7318e431d87628ef305f437883630ef23a523efc32306f51dae2a6903288a305dc1b2912a82f311ec3b540c38a2a145c0bd817908a2030a3bcc0fd1ded031e37c854d271e384401080c724251dae9ac863727521daa3b6c135062e0c6c16181fb28f515561b2810b28c1133e7a0830089630334a2544a184fa347a20bc1bb1935095e1b1825686ef050487043718fe212c2095c0f325510136026812b0693042c20b412b86e204ac522899d06922a2c511434986e204ac4ce8a4501e61504373928f0cae401c51e404d86e20d24095804d148a26fc0bb8f4f1c9e1f2437391dd1d0e2834a058aea86e30dc40858377082f36a43fc8e4f1d210dde1b8810b069201342a0813506de3d947db8aeb15ae11ec1bb8a611d2a393c3e48ecf28160c7c95c8a0c86ef3d94575886f0176029c3b6935886e304ac2a0804d0692291409a8f65149642d424687f91c9e33a21a4c12b068703cca0642438d762bba095c371048601341998541068615540be86f30dce04e456080a921ba1dfc8ee8fef1d0e4ca409586350cae0c6c57592d715ae126c1448485099e0d246814371809a3c94121854106e215540268f2504860dc40be86e70a822b0457790dd01520e8c3c28aeb0ede47743268a0d055246f420b929527ce2b5c05d8f2e86e315042558a61141e296c53483710ff2529405485150a2e1f8c41a8be0848715042508da90ff2393c7da84a11b521fe47278377009a04e419986e723ce3c9c792854114ce123495f8ce9048512860268377114e12821bbc04d0a820d0c1bb855589f2154681785608a9f0dbc3ac813906661b9c8ee831b0e8a04ac1418d3a86ef05f42a78aef0dde0dbc8ee8f13141a0aec1548551137e0d8456683768aa349e409c83330dce479c453831b1e260b0c299852f0a5614848ee8a0d0c9a41dc2ac8fb70f6236849f38fdf05022abc9cf806d02ca2df22a7caef0dde05f45688aea8687013479284ab141e1fe47278a610a820d0c5d589a2868704e47db834289431bcc09c83330dce479c7f786510ca64c1a20bc541094226fc4e189a31366153c27c85610dde05f420b450b82fa1bbc2a894ba89f71b1c75244d584ee1c321b8c48301522c921a1ca5d057b11e467442ab9ae20dc46b34253822e1f7a121c177134504ae15782a9142503ee37386ff09f5013609580fb11a2243c0268a8b11d10136962804c81f704ac02684ab09aa4b1407d412b809a01f61b794de809b12ac026807d024604ac121424d937e26742b083230ffd090e48788d11cfa238a095c36f036a437a07dc24d0a8226fc4d18ae30ac101f6373804d06de1d1432b807d04fe0a0c74080fb063e0c6c0958243121e2444468890911d205dc23b8361161d090e121824d8aaa422c5304243934626fca5e89c081f70dbc0da84ab09aa))) (q (q (ReplayFast.packedGroup 6 0x393c9ff8175032203f429188350eaa050445988b114d62bdc7d486b1098a06ec9ef8b1922660ebc22844679e42298403e846595e20d8c1b7845f8eaa35c212bc5750b0e1fc203ec07d04ae0134486814908ca19349548f2b0f16117c4748a8b11a1117e2978b0f1cca1fdc4018deb0ee21c2c4ae867309ba1384282845f08ce4b6423480bb1f9226c483989908e1729a404589c28ce71bac290853d161e39943fc8e4f032203f441a87f71bd6140c4ae870b09c2141435892d9098a0e642a7808b136a26c439a89908a9f297452c873513ad1196962814884af01f44df836f036a0524962867314c101f603e814986de1194026885f0292095c5758af50a7a153c4e0881b06ca27dc1ba80fd063e06dc771454f84ae2bac29e846515ea0524026885f026a153c533817d141e4384a4d80fd0ac22b142e58ab08a9f512c25880bb15b60e8e23c945e84af013442f814908ca0dbc3ab8257074614f40db912f0ff24e54727831f1dc603f474843a395e226fc16ec3651ae1095e1b784650eae013442f81490a0e04d41d1825705ba14f42a7848d055e44bc9ca8803063e1f443b8816f0bde03ac05d8db5035e49ac291818303f612fc5b68e768a9f14f409a80fd0232044c89793950ff20c7c72785ef24d63a540fd888928f50aae09a8c9b02ba17bc93582ab03f634eca3d8283050210861ca839710110b76578829d14c1095e026885f029211941b787570746095c16e944b017604d4283848d055e44bc40187d10ee203aa16ec4b1002a04d408c811305ba1be45f0425789620054a25836f0eae22945788ad715c60abc31b847b2206095c6cd43a3826a141c765811b074614f45e8842102fa44bca4d87f921c22b2441a8af729b23a82210ca6b14d210848978a5b0ff21f4c75043a395e22b345778a61055e0e8c2a383630a9d0b76a258e3d15c605740e581c524ee0b7443e454f9e1e2f9456044658f9a11945758a670a9e2a2c4e0454f8292119445588a9009a217c283836f027e23f493c854f01e511963e6804d10be052428388370de604e43738b351fde4c0432b88fd01fa04fc58784650a7a064472787f90ac611dc4da8ea514b911962838b3502721b9c98088fd027e2c3c3798fef0cae29844df846515ad23f6379854b10fe3bf474f413f82721b9c9808507166a04645718817027e07ec0ae8b0c906f0dbc450836f0eb2013442f81490a0e046c09c86e7166a49e49808521038620c66cf8edc8f9b013442f8ebd0292152c28381390dce1c049808e6d0d964bb46e24257850a35120cfc4ff136105261b7819f029206d497a419f833e052412b83ff0f170dbc0da850311a223a4339c3611919140e29e8b0f1cca1fdc3fc8deb1c9e0644082899d0116288a1ffc90f137e29849c68a4484af095c29e8149033e2c3c1ff88d1122223a41b0878b1ca50ffe12b853d0292067c587836f036a013442f8e650fee1fe46f58e4f07fe022c37387450a061d6464d4503910e1b3c7f0909f21ba064452d80fd075a30c21ffc2571cca200c3e887f91c9e14f40cf8149009a217c1b7886710ca268c74a867301fa07c496c83310dce0c4c2708745058a3a2c43f92e10385095e0cf814915d6243c4df8aa714c1067e1b782570eae05240da819f11a24a6c48a419f8292095c1b7875707fe067c28187cd28ba207640e8a4e8f9b399440187d1057a3b3a0cfc04d10be42243e688d1122a067c48947cd9cca200c3e892850ce6517457a9299143119ce4e0929913210ffe1b782570eae05240da89bf25362bc212bce390292095c1b781b5009a217c1b783ff0eb1140e4e0881d14950ffe380854b251e195c00a86e71ba24bbc73686cb1e4637146d88a9f092e324212bc36f029206d448789bf025e2bac45288a71ba21bfc026885f281a095c522870125763c8c5578503054a20c212bc8a5114e1bfc2ac84a30a961b3c27d89491b622b040568bb311fa4fea0a4c36f02921d5c0dd8f2107fe19cc29e89151222095c474467386de06ec0a48f210eae0ffc73d81751cca1fe4727853d257d0ffe530947115e105261b781bb029214f41ff8911272a465486d831f17790ffe76f836f1db2052429e8e650ff2393c7da883682930dbc026885f1db23b7c07981bb114a2bac4878a61148a04fc0a482af06463b3c88b83ff232a436c3e68ac100d618d497e828d10420ebc3398c5f1f7e31e276fc36f009a217c0dd949d002a050473d92cf0dce3f8486d8e3b0a661b3c980936701923c1461883b1027d3b660dd886f1d560a2c27143778a7a0dbc73287f91c9e20dc41c8377149d20de41b8a229da3137c279884327f91afe35286be82e737640b9858c9d4b14f487f8e948c270d949ce8323020a143c3094da78d62369a735cf931cd5108629e84209d0f04645b94e7787260082736d09f1d4527de7c2819d1c9e13344fb481d825e2072725c3611e9537ee72587329a0b20bc67494a50ff20e6407e8835281e130a5f0c18517c1340e41794a5293633a43fc80fd0a2e0e6441a92df0e1533a60548ed9105d2f963588ea097c30d748114bbd851a2c32571c113023240820b3c53d0ac61fdc3fc87e708a6128c28a840302ce14d21d4c3a90985283e1b1853d0de2513c74a402d8dda14f41b18ed1289e52e401688449087148c0ba8ede905b1bc41b1882c90834bfc3094837a7fe) (ReplayFast.packedGroup 6 0x152c0be8507158202a42a28aa5063e0c840b78a0d00fe4c3a0b3c0eb009a2b8409f88a7114a116c0a4413f81d601f4530813f08c9053e1b1845e827f0d0c2ac813f01d600b40268ae10a0e128c45388a506de04e437383331ef605bc0db8b0d1f6e1db403d939e827f03ac577854700fa29840268ae1005a03f408d8e95148a1dfc72787890f721f2441f813f15e20d8c7c0837505b2504209fc0eb009a2b84016811b068503ae03e804d01d642dc52f40eb81d600b4283807d02920af409f8887111229a40b38a6b1a0a296c2a494b514ba4af43fc88351f021ac47888e9f04c6053a0b3c07d027e0af4534836f029200b4075855b0a0e128c59883b924f23edc32685210a6629749f384790176059a155c1c30b1904fe15e802d01d604d4283836f05562cd43739301027e49e429080f3097e0ccc3b6803f02dd04fe07582ab027e00b2155c36f005a0af4283875505560c9a1abc39907b10c9e0be949b1ae20d8c57b8ac91d42172c3588a6315690aae01682bd06de1d54075807d0232046c08982aa857b03ac01685070a7a01f40a4854b057a0c9c25f839919d2296c2e58a59296a29741ec806500da4a344eb432780fa03ac0a482bd1112221c016853d01fa046408994a514b6068452c88010ff2393c0c881750f610af601680eb02923d942a585070a7a05f415e84bf07320c9c1b1949b1592172ca5a8ab515be0f64032806d251a2862193c02d0a0e152c07581491eca0af425f8399026a14f419386f1289e42cc87085610ac6132c0708dfa864f05f4a4d802d01d604d4283853d02922b242e58ab509fe39d418f816f00ca52d41ec8ade857b00b429e814901fa046474a8a0f294a393c45888b315921fe40d088011569098e09a811902260574a3d81fb24d50686313819d892a0934a1d40eb81d60dbc0db802d1ef622840a7c36f254903ae03e802d06de06dc29e814901d6221c44489a308b629ac40d8b2513ee4ad41ba40eb82923cac016850706de06dc09c80eb0a7a40fc7b98a0e81d701f4587836f036e14f40168149138a0d8407580fd1dc60c7c19c8a1905520de455280bb018202a456f8fc7159103ae1b0853d1d2a06743bf84cd1bd61344853939115be407c56440c78aae1ba41e1407d834214f41ab807d005a04e4075836f036e053c131854b23f60c9c0d0814910ce21944da80c713660af441740c78c9e45dc0c380c686af0c9c0d080eb06de06dc0a492c5005a04e40a789c5116622c456f81770c9e526c564854922ee4e3c8fd8e10864f068429e80eb06de06dc016814f08f2158c15ec8030fa21fe47278e91256a47da131c0eb06de06dc0a492c525490686075836f036e05249628af1034226fa075c0eb1e0602ec016814f09620af413183271576120ca2f432781d611e4a7a8f02857b0e8c44e42638962005478181850a0e2b8c9a68b730f6103ae01688a5114e3c0c05d8185029e141c2588ae315ae4d343d88b73158211bc0758aef0a96098c55782a31ea903ae01684b115ae3c0c0a788a7114a2b8c2838185269a1ec45b98ac101d61bb42a140eb829200b40a782bd0a7a3c0c05d81850272141c96284b1116622c456f8ae308f24d342b187b10fee200c5b987e70fa21dc456480eb23220aa455a8f8914310af60a492c515e1093620585cb0742125408993e08473061437f835d1cba116a0a7c02d009a2b84096853d090602a409c949b294a20bc0bb80fd0ff2200c4dc8e4f0ee23c0ca6580bb00ca4cec1548a0506723d74946407d90360d94960402d86de01f401681b5029e23440d08914829f00b40a782390a0600b40a783ff0473053c0168239049a51749c589a2849b01344868239005a26fc0a78a6101161e4c4258b3915de1b3c2a586f1161e2c943c687bb069a3de415d8e4f025e39347848e8f063e0c9c36f8a0d134e138413494571d3d08e60a7802d00fa2bc44e28e4b14d5053e016814f04720d5c29e850128ba399412682bd133a1fe40828e4f1ede03740c643578472053c0168a450c2626fa11cc34505a600b4160836f036a013448683570e0e1b3c64c8c830d4a08e435f435786ae053c73288030fa21fe441a802d0a7a0dbc0da807d0eaa32021abc14f005a01344868149137e05dc097836520961e343c98e4f10962ce4577854b0d9e371431390dd1581053e016807d15e2271440e807d15e214f487e88030fa24a14233402d80fa053c48789150a7a3c84474903f06c61bc4507802d11c60b5c1ab87bd0f763a5c422944c805b14f447483630de2513c50780fd207e0c7c026890d005a152c3678e9f09ee15843fb87b90ef100b6474804d005a244a0a7c07d1e420ddc0a78e650ff2393c2288f2102820134486836f09ae43849ef93ff02ea14f4367814103223b4442180fd1fca141461883990a9d135e1b7814f1cca200c3e887f91c9e14f4026890d08a21b3c0a0807d1da23f94233d43f1431053e03e8af11e422984378836308a205040a4836f029e0c9c50682b303760a8c63b414f80fa2bc4026890d06ea210473187cb01fa1b7c26b84cb0ef61ea47f2814f155e01bc50644519e4201f4228837786ee01f45788a61105a2912228c4671cca1fe441a8e4f0a7a3c840a0807d009a24341b793ff0a4605d40c880fd08a243845348f810d623a7c76884c50a0a0e647f293df0a9d114629e8e650ff2)) (q (ReplayFast.packedGroup 6 0x20fc5d2494b820a0e0c60c483fa80630b240ecc951296314a075c83f12aa065407587c9028a029c5ff80b5133620742e5499b828a28c40358b9100723dd4057495d8c063f324aac83f114b00b4515483f832a05140758789820a312427ec4c71fc62392075c0eb1489114630a8619157d03ae3aa819501d62b3c27e845115e103ae3aa8195020a051457880a7031a1e2441f80eb098e3f8c5d9838107062fb45ed8325141a2bbc2a386ed0e1a375c664931681d7051460c8ba5070206cc05a8c3f0a920c9450688a5114e3d74075490f8376029c60c881d1765227615390b9183121e61c194d290ef4bb4285481d898e3f8a3c7ceb103b6011c0b44785a27e1da63ff81da88a3424c57743ab8ae631c20cac81d0756243c3c78af1066e06542288a1f06ce4b3415d90e91bae290c6b8923d0a5111460538877016a04e419b81770df225748798451008200e45218acf0fda05bc2a08a3109be064c24591d70f0a272c3b7876890ef2ffc5d9874f07063f0c52144518a0e1be48798467148625741538bff17660e0c43c4195903a0eac487878f15e2029c2288195159e152c43b419582ee150408581951eb2298243bc90f1372243c578878f075620740538451066e310c1b38a6088a30cdc22880b517fe2ecc3a7838317b60a9c57544518df205dc2a690f310ee2b3c0858f4f12aa2bac3bf82a71bd61f9c9648ad7080e22741c18451176630640c39124913b2f6c4258c3490ef153437c85071372119c43b895d113a2eca4aec0af012e02541ad489d97fe2f241c182e322ea1c646674879965a1afc5ed481d8f1e243c4df8139066e06c440e484583620cdc2f78139035a141c61c884490ef2cbc35f8bec87572bc41d589f712ba243c3c789bf02720cdc40ec64121de06b49dd926a87570eac57743ad839e0a7c62743ab814e243c3c78af10dda0eac0bb889d21522b44358881d159e538c2a4856b075a0cdc09c89b087571e3c1d5899b10f221dc1e143ab814e1e3c4da8acf0d76042c1d589bf0c8229824dac50729c626fc452884492bb26d43c7890f12ba2bc44fbcaef02ee1bb49728ac0936b2bc43c7890f12ba05dc4da8acf15de207640e8a44936b1e3c487895d136a2bba4dcc5071d5a39042b549b58a92538c28380a702ee2bc4376889d21522b443588e9f0ad605740a983ad136322945308aeb16f60d344d3c6e916fd25760d889be92ab2ffc4258c4891cb029c5ff48b38d7e45d2458c02d152122ae66f82d51aad22a607b9124913b51441ba4867a2ea43349768df490cb056c989419d88ce0672425cf5b224921160d881351d7d21060168a9a906f00b454c482d805a29e240ec6bb28a23d3a404d3bd26f51f260a287c88fe300b451647e980d601a44ed47d3805a29523e6c37f0f970df464d47c9959e048c0838c488f7b1bb43778a6a8f7713f48cf4605805a26b2166c6e3059a3e2a18bc5070272181474f86e30d560c5a3c9c3351a191e3e0168a948f1b00b447c478b97da349c1398cd083f31ba40fc4779808a110a397c6cb1df9153e2a4844a8a3315348b944fb89f637442a68db11b8a49ec28c928a84a704d47f284df04a60ccc2f787350a9e1cba39ac11105863eb2399c27d17b51cbe9a9947a8a9f0ccc09a811702221db42a7902128f613bc0ad806281d7156c7ad86bf035603aa385c18520451b0e133826918a641945d946bf816a1524894467382ba4d6a2d3c5a70bd90aae37e852129c2141c08d82aa8c873a846fb463b8dda4cfa309c6f3254d183631b89fa8a9f04d4899407780ee51ea2a2c3611705150e2448cac8a5f45640ed4331866250d2294ce45191914761988b02881f40c420745198e064aba286c0cd1ab9140e2a688e487730b5c1dc43958cc636da12bc39504ad135e37f921083c30bcc0f04031883e00c2268c6792769132e17a9232883300ac20c446b959e2552233c5071d0d11960228faa88bf147429444518aae4daa1ffd2ef1fb507de19881f687b3085436143c3866e4f021ddc4ff08d50ee610893c68747165c8c743798e9a486a1bbc55728910dd62a38baa86e73e4c9958e6a869b376432192b08697113c5ea43438312102c7634327827250f218cc5a70bd50af608e8b7282cf06ac81c41498c1a0d6a09fc6e7252903ae29987b080fb1cbc28c404d82264d32016c07d01d629840b38af10de20d8c0268ae1005a04fc765854b02fa141c45388a502920dbc09c831910fe3a7c3628643057a172c5b98327137e06dc771816b063e0ce4506808505524e3c1bc80c115ad0c9e45388a50c8604e453083430f761f24151832706e50d0e1a6834b04b60aec7d6902128f607ec14c4327948a0c8450682b31a590af618c802d027201340758ae1027e152c28382bd055251e4506431981d6059c578804d15c200b409f8ecb00fa298445388a5029203f408c811306322b040d08aaf04c626fc1938ad70c9e3f1c9c78fa0864f2ca4060847507761e343c78e4f0fd23a54286845284c7046409c826322650c66016813900fa03ac530816715e21bc41b1817d21ba1dfc3dc8e7306960aec19382a9141a0ce40f883190dbe1cca193c07d01d629840b38af106c61bc40be90dd0efe1ee41a582bb0a8a00b40268ae1027e3b2c522863b063e0c846eb8a0c857b01f40758a6102ce2bc41b1804d15c200b409f8ecb148a) (q (ReplayFast.packedGroup 6 0x2e4433087631a3e07041388bff00862c7c6c385910b6e19744038d7927ae0e7c01587f3040208a491f81db1ace364417686a51ab5201e58f8d871bde10cc1158d8119fe0f661ea83d88ec72e446c685f70002055c209827b19fe201c6c385910cba08541cf88c117fe1d8c56f480780022c7c5708bfe8cc32e446c78d8d0bee00040ab841319c6166c13c826f17fe347c3308cff040e201c6c3865d12570e7c460c43304fa2ca46c048079b1e16ec1038d8d04de347c13c8bff0052166c2fb81570ec6305471289d90f3e201c6bc84331b02197c1a548078fae0b4c6c6827917fe166c0de85f708260e3c06c8cef0eba360425586b70d4610dc6c881951d051f1604b82491ace0b847f18c488ec709f400046619b1a338c13782931a3d0e7e5c8839f1af115b66ad83db9c0a1a942b6437184961a64931429384f600060ab84131a760dc433087c51b020a4c01e85af07b6361c0ef8201045a33fc0008d79087e2302000c5b90cde16541e680008cef16e4000c5d7101a203c3ce87d703da00041cd43db852647141b8429385261f146c086611a76055c67183db1b0e19bc8b4906105120a2c21f8cff182a35e41e683a287b7198414985fd02ae168c2de867722d241846dd828b088238bc0e486f907b61c946e58db285271f146c0866106e234ec0ab8d8f2062199c149803d0b5e077c100822d19fe201c68f908f0bf61d8a403c5af007a077c11682411d66201c460c0e117fd201e7218e2e8527363c69d841319c645a4830843f1af200dc2d082931b0e086c1e6839b265e468a149c2930ace0a5a149c5a30392016c14380391c5e384414947c58cc2055c21c8bff1a7653041b887c50cc216bc01e81df1d66055c21c8d3b1646027494292588f8b19840ab843922d11d8e1a586b38ace3052330cd8d1a760dc431ec3d127e25392122c3f50489186e13c8bfe8a7f09d469d43719a762e441b885d302ae10e453143719a7636341b883d184ee2ffa1b8cd8d118234eca728b910ba6025c5c88157082610cc6bc83711b1e1824144826519fe4c446c385a9204a390c83143719af216645c8815708260dc46c38227073f4f5c274932f161d0dc62fb8661005616641c78157082616a48e7902520c608bc6b382d319fe06fc97b85bb0f3e1e943b188070ee61f5c3e2861b07360e7c31e87070d660f44255853f1b220dc49c38147021a356a460cb9102ae2cbc8b48d3b0872174e0718d8082af055c2e988c115b6230405a8bff19c624ac6c0826d1a3e09f44b5c0d518290e561ca8ad0925723040ab869319c618bc2e9849f07d635e405a8bff04da02ac68f8df50b563c8c6c88abd193612b4624803b02b626dc8aa93a09183174c20f803d02ae16bc0ef8241016a2ffc69d80ab05460e1c4a845d582c606ea2e9cb91016a2ffc50f8157151617542d786930c5e18b42ff85d3202a3b4c75645d39516055c34985d50ba6115c22490050a122a2c05a8bff29062e440558069193624ac15881ba8bab2a2c05a8aec8ba72a2c0ab8693093d107e05a916882af363405a8bff02ae360420e896882af2cd405a8bff1b1a055c5928d870b221754671823d007a460c6bc841f125623041e580310fb609c44098b671a3e16cc13d872319fe25ac2dc86150ba52306044808500b633fc1098b2c8bab02d45ff82791b190fa63cd87f50ba9055e05a8bff17222b7c5c88b3502ae361c1f4821514090fa659a934f1b1e055c6c385b71b1a16441f483cb166e2e4405a8bff161e2034407879d0fae00c46bc85b50096077c11591a719fd0fa659a80b517fe3634553849e82af2cdc5c88b35016a2ffc6c68b45168e08fc34c8281154a33fc1f483f11af2107c49580690422326c4608d6702ae4c9a59bc0b5141f2ffc5078d8c966b02d433fcbff1b1a09dc69d42458cfe0912597cd3b26e23632596d1471acd2ca61a58c14964b1a641fa849e87e7016404283e507e61d924d4c03913512a8e2418aa2961f19748d04b038506363a576cbff19c62e441368d1f15c309f456fc0d118292b6e2d78b6695a30a0460a4acd879a0e6a122c5bd048a3e0a561c28518292a9e32d8b9101be360434c86871b1e361c5c88aa70b6e16441e9918d27312a9e6bc8df7141d290e047808d14852a9624f8a1e953f16b47fc4a8b9a762e4405a8a6381ba2ffa521c4a11829287e06f8d80941f09e46714a05850233fa45bc8b700d624a24fdc2091b0d27de01e924291db037c5c848d981a22e42036c8ed00da23624dac8db00d627aa4cdc9810c6e25ca4aac26d17fd252e1418cfe921f127c6c0445188a22bb430b8ac2914b1644a4547c997362edc2568bc08f1315cc2c0862a8c17182c382401b8036496227ec5472541065659b8d8d1ffa5012075c78901d606540a284fd114a1f240538bff016a172c4cd478981d606540a2878881d703ac522489d823e4e6c92a487982b2325241fd17b1bd903ae0ca810501d60514487874f107e048c44e8aea907f06540a2810501d6243c2a5883f098e3f8c43c894b0e2a1c6493090cd24b225540d989b198ea2ecc1398c5292ab152c0a28e69030a0e041ac910909be138478e8fd692972f348ba93750df24eba43cc19501d620fc0a284c71fc6041443c890e907f152c0a28105121e252c61a883f188a1c6461893fb1d5a2e941398c22907f09d413b826b1846) (ReplayFast.packedGroup 6 0x10c81c8c150f8a24ac32e8d8f038202d2495c5b90d7a175c68f880d04fe1e744ec8d8e8f8b2e449eb83d5104e3602092cd8719fe338c3e2865d024a363a3e2c591040202d413784130382347c6c785f7125512866c684a11a760f442508b2f0c37500ca7244a19b1a065411f8ce30c3633fc0ca87c5094206546c6823f15411f1611f8ce304962e440148d8d0b36080460a826f1a3e09fc6c787c51c492b7e1d08de695a3010c7ad811f24e1201e4038d30914b345c8ae8bf48c7b2ecc0688c06832b065467f8ad11b0e229469d863d1b19229669d8b91041e014c6c6866b11492b460ca8d3b1b1a09dc13a8bff239e338a566c523295506560ca8ac397fe029c00048df8f96359a3c3d101159d1a963c388de8cc3148c81441958d4a363413f8d8f19fe025c1f680b52136011401c827d082606546718d791722305498882070cc2361a549ca93005a25ea352c0b52812104c67f8d8d163e37bc6c38d79262207043524aa78426359a0cac7230a9a48fc0ca8ce2954b06dc43c4aa184de338a545c1b72919298e24e9229093d1d0e13f8dc70e85287e2458aa0940b2814a4b8cf2940b2814103942519a128165b582051701252e4a58d7507aa2e1a4a5c3cd079e2e2a46cc8d91b0523064608ccd05ae308a460c2d505c230ea405c80b1af91c3e460870e923b335c6b6827917e1236666e826f1a3123064608209042a2daa460ccdd1716081c67d4743a75e1d0a409cd7d19b609e45fa480b9a2e09bc66d480781b2302a2fcc16502aa13d22b6c5f90ad92016382924924be1ab418290628fe716a440547db837221e23b1cc53180e324c1d18c628d833eec0d745f981c603745fa415782ae2e2406d8b528b3b00f48ed456d969e03845c443f396822ccc2568b0a87b70f6c5c582231ac10f6e113822517010e7e13a8d8280b7016c01c83f2872b0e545b5822719b90e5610d821917150a4e6298275192907ae2db85bb19f5055e07180d7182104062dd863f235500060008101052619ec0f58adb17220e7c6c38157042a252a0abc001052607ac56d8b9102ae0e545ff83db02ae104c0008101052607ac56d8b910cf60e7c6c382830d6e33fa1cfc5bd08910e5656d8b91082610fc58f91d31af2361c11584e919fe1f542dc948e83d70404000829319c607ac100828319fe08248a78d8683d7338c14981010002055c2ce8b910ada0e7c68f8955050633fc671842f050a30541f38d870b720e549d881ea87cf17f433d85a30b7a092c8db8dbb07ce3b5423086588b3b0404000859d1b020364561459d99c615b6149815708722ffc1cf91408527055c00081011b1a0a4c6c381c10b3a2ffa0e0c591082609fc68f81c10bf2049467180430d82080491f81db1bde36446bc838f050633fc2dc856c8d830494671827f1a3e17e420986c117220a0c67f85b9047a37bc6bc926f1b220a0c67f827f1a3e159c60a809103d61e7c3d387d704ba38141a288cf03c23122360c28319fe1d8c3608d808ec7104c21986b7a62235e2149cd8d020200041498bff000204042cec27f1ad50e7e000827f02010a4e6c68b1f19c6049613f9404820300040ab84131b1e0e7c0808adb172204946c3829319fe08541cd8bff262235e41edc431143d0e6e2db8b91082610e421f8d811af24f5c3318595274a13a2149c001073e040456d8b910456474c5ff80d115a10496000839f02022b6c5c885af1b1e055c2098b1f047e39645ff81df1bde290c01280471af231241c786b71a3e07042fd812519fe16ec02980f10f3e46ac1088d67290e0bb46c88d5b0b3a0f6a078c1c1071e1e9c3eb875b04ba381407883451b2218cc6ad4125873e38ac0004101873e363c000815719c61d8c6c3829319fe040460a827d1a3e09b45ff8439087e0e546c08d790fb6198c1e6881326c9040667187631b0e0a4c67f82090b2e06f41cf8d8f0002055c209805513b21e7c3eb839517fe290c01788d91c4a03541698d81193610c46bc838f19de1d6c25580ef0202312401d8124872b165c2098439087e36046bc803715990a4e6c787631b0e338c2cb839f0002055c20982931a3e09b45ff8439087e36046bc8037079a0e6c3ea880507291d8e671839f1b1e00040ab84131c5633fc35b8d1f04da2ffc21c843f1b0235e43ae86a58d4a2e423aec5a1006e081c02983cf2766467235bc001073e38ac2d1868d0c0609f474d8c150d6e2ffc34680d101aa2e446c0824b24c51ade0ab8001073e09f460a81c91b1e2d145a38439085e38bc6c09031268e466c99c86f9089e35c4710835112ea24741b28c9b12a60df418946a58ace0a621cfcd8f0002055c2098d8d0bee0e7c35b8d1f038209c41378bff19c6010c58f926f038a08f479e912d16ce361c6c88def0b1e16dc6bc838f0d4a1acc2b68cfe8d6736346c78d870cba016c1409081010a30549448139102e3d8c6f246a59b1a363c6c3865d0eba33fc35280550d651d7602d80851ec6284a35bcd8d0bee104c351823d238a44b45b3827b1bde361c2c785b319fe35e42db827d1b2206fc1c78c1500aa1a942b6c2131ace0be4176856d18911a9632e948a8d473634671827927e22ffa330c0550b3617dc209919d0f3e19846bc88c10866197c6c046618fae16ec0de838f006e33bc3ae8e2509561adc35182d31d0636421cfcd8f1b1a17dc00081570826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41a42468e6510061dc4a5e89d719960a8490a424d8cc60f6211bc0951425016e11b805a83430e5c126412982520682323c6471cdd0ba615a82e882231b2c088459d845a1672528cecb1a11162e52891928aab10fc54f42578b16095a1e0c46f07810dce2aa837297ab1554735434380320d0a131c11b04c51db6199876c839b0b4c0e644a5802e309a22fc4a508bd0936233824c8343119c0d046478252191a099c4a902651596234856497a3161c711420b8402082a5e1c14129d51ce616987389783083ca484bbd8a8e4afa597c6b10d9e2cba5d5cdd7058607c40a089a70bde3e9c1489225120e15c48ff4a6da12a2eac45d94bd14d92eae4818e650ff220d431d94bd14d1241e066801520411c0e381905292072eac48848ff9206122423c88ff2146241a5dad0cd24b245d25d5cbab20d22ed25dbcfa703e23ad41474bb5a97a23a25d5c7511dd21234a3a8b9b917623aa5cac75119352cbe6cc8ace961f14f4053848d2999123e203848f1b963cb47cc43b18a122c3a088c3b1186101de09a933d0222045c81080768a1f26b47b48a9c887b4304597436586ca143a216c43d08592e0e016894e90ab36a43fc8e4f11d2253c66588548fc3526c540447188e23d5c3f08fa4967f2ca440dc905296a51d423c89088a2313e45c1450f8f8e206c6f58e730a22143c59f4b8b890249925c1c10717034f149554b5991f212c45444b538a763ed44c04b4b9176261a5a4c657240d27a661b8d3d095a3532440c4f913d1135e0e581c909ae22025a0c1c92132205a59cc5370c2a4d0c6d44b359cb64072599c53b1ca92cbe096817d1e290ea6251850702360ea49cf46b39b524e243594b2d85464c32594d0e318d92c9608d8b24964706c46d048bb8a8e2c8a418c53b1aaa40721d4c505075119360ac8ca885d3193445d874d0c9a3dac83b88310a420ba21d3c505074d2c962a492ca964744bc3fc8e4f106a3e1a58fd055069d1d0e04b8742961f0ccc09c811700f605ba585c0ab180922de0a28069116d1a96255802d020e1a9252fd4811785290e0168968928b00b44b0417f82fe2512420c841130926860a08fe492a746cc14a45f980ba17e21b3c3671769207e801881e92a305dc4d0467586ea4a5c33a490d930e3a4c4a7487796b231f41108c4e906f185460f475d894621da35bc6b711a11c4614590f88d6f24541b388e88d6729642e58a5e8c6f18dc23d87108d1711ec9e945d3825e32ba28cc0db01c22d22235c0df17290e6e486846a85f72d845ab8279169509b64a9846f12a101be4b0806f118d04960168930800309b40008025057100060128b91000200b40928519182a0e6c17d8d8114ee037c1fd8bff087e44621cdcb9104da146460a8025000200b412482fb1b0229dc06f8c9b17fe06ec0db81a501263f8c3f642fb824a0004a1188e484db00945c881251a76037406b80e317fe30546c08c9b087206dc066849a842b024c84d4025842a00941408836842b00945858c151a7604941438d1f070e09a41978bff20ca4182078c12f0a023f12012c025056a009467f8b91024a34ec10680f11b0e1acc6c780dd073503c6092868b0ba5009667f8b91024a427417d80251b0e08540788d8f0a32305413e8d1f04da0e6e5ff839b016909b6000826d19c602b46f786b681e30a1441b402585f642745c88cff00a604942d1883704fa347c1428d8f0bf62c3c6c0875d17fe290c012826d19c6077c6f780471af2312420d80f119361e7c1be91ab0422359a3aec12523a640e405a8ce3008a104c3ae8d78961f049413e8d1f0b460004016942317fe09b4671942103be0b4c0238c4919360df46b38211028e46ac9e48328906f2e4460a85198a3203646c04519824a508c0688bfe85f7427467f8b91024a34ec10686b31b1e4bdc07187a51b021fd428c8d8705f6163c2d693d72345146609285a305f70494a118125211e45a4848851905f51ace5878d3b024a20dc14590610d662c8a41bc83702492c3e5c88d3b01ae3052585cd3b01ae2e42576c56f15d91d961878764960716bc31842e989be0ba2576c5790c612236237848315092166446885895c32a64561c02d13012a8654a802d12f9284e7ad818a91bf345461684ad1a3920de1c38335229d201e41b880711bd24ae1348bf4911b00b44464837906e2e5a46fcc0b01aa34c241bcbdb01b62fd217dd12703be001c92c838705f63aba403c0e101a630423e2cb1b165609cc57e46b3a0ca41ec8e9463d974a2fcc2568bfc8adb15b45be8bdb01be34c22bacba505ae2fa229fd16b1b6202d2250d489176504966c68125094214fc13d8d3b04ee500c5ff453f99c6363429f84a104f60492250d4e52812128468f8d8d024a2c0c32e8d87163e09c45ff44a1824a1284a04822b29c91286a7281250506049425094091b1a347c15a827117fe2c7c02191cd0aea237c6c381c7142608a405a86b31721128609281f10942539230dc5c31c65128609282832812128441b80008943347c000802d1b1a09c45ff8b1f00861a740ed84691d022a54a3a8a5487b70f6c6998d2704522df21cac395197e2df41108d3282af055c4038b7c87a308bc1fa803d2419070631e8b5c832b001400780ae824b36340928d3b07a2049430d8d8d26e6049656184a11b1a0654092823d00720fb4a0341259b0e164467f8201024a) (ReplayFast.packedGroup 6 0x5e4420853d02f200b444085610ff2393c3fb87e70006512c05d814514f215745ac463982f20ec43e941a1a97e068230ec53d1a0517ae29e802d0b0e158c3fb87f90fce393c41a93510d62130c750839919d229ec537855d90aa46020d0c509025212542a483a11d3a068422292ad0d7d134e19984ce876305e4016888f076217ac2ae817d02f2000c01684d302521f82269c3b10bd605f40bc802d293621043b08a80876305e4016888f076205f40bc802d09a6458c0858a2c8763000c2f5802d02f22244031c3b10e6a04d43b6890728f613bc03a80628bd705e401687f114f1161e2448a708abb05e401694bd1531145623c8a8689ab072c7a944d38a7a06447309162887b157424385d125f50d2629e84891b9e20021a0c65d1a8505e60018179108a0d24567417980060cdc2f7817904ae0f0a0c6c2b7070905e600181b1026a06b473c90ef066e17bc0bc91fb120d05e60018179066e06c487785ef031a049c00683c2831b06c409a81ad0c820cdc877937b00be3b3473d85331c7617bc0b681690a12492c1688df10ae6161c5e885eb068200f41408c73139905e6001813503620cdc0d690ef0bde05e4483417b836248620bcc1b1026a06b457c8117066e40aca5640e5835a43bc3a893a71011000e00181bb005a03940bc8e690c3905e6001878c81cb10f4001c0e5030a370400140e5800605e407281411cca1fec3bd81051dfe20e462389d680cf0e04999400382f2019c001406b9b663e3a001c00300d605ec3a78357031a43cc229d3b7016a0ad48b4418d800605ec1ab82b500d61d3c0c683918a964edc1b4d0611ffa45a21abc74f20f106363a781791cca1fe4727806b0a7a2b3c0838d991e521ac43918fb50c4e286a0bdc17900d6039478180bb22fe39943fb8357149d039629e806b02f239943fc8e4f1f6a288a001c0e5000601ac5264003800603960bc80679cca1fe472789ba800703940358a4f1e0602ec8bf8141068a05e403586ed1cca200c3b887f91c9e1fdc3f38501033214f401680a7177a063428a817b147a11e4a65845300ce0e4426990af06d21f0443d800286af292c3068a3c81cb05e403580e5183a2932072c1791cca1fec3bd806b01ca041441c91210f763bfca5286b1159e275c52d814103e20cd42a483130636137c88440e581ca01ac0bc850109aa01ac0bc8639159e288c07e8e650ff220d42808fbd1f521ac40358a3706ae1d846ef43578a7a28dca5a87610a9228f45198357098903960bc8e650ff2393c4dd806b149e05e4280806b01ca13565c08a2281cb01ac0bc8639159e39943fb850101fa039426a8db50f26273226ac141017603344e6833503e21e4c6eb831b059e137c714854909aa1a2c52540e5828205e4732806901c90ab603482ad1b551ad635a883914d51ad673287f91c9e14f47da8a248c7314445114179903606146e0891510363c0c05d863922fe14f448480a702f211e499d8911053e1d3c83c88dc8c732454489881b1e0602ec3d78345033214f4016885110a645fc4848479113e4d043fb87f90fce39cc72788351f021ad435c86390f860da47dc84d308a6215628a8bbc903723a442a817d2936206a42ad4bd12211fc624494748f5f01ac471461d9072295226aca3f147628743d78a34887b1fc4035c43d09aa3d9421e806b259d10f621e818500d64ffa21ec43d00d61f4a21ec88710aa39943fc8e4f09aa01ac29e817d087a0644367854b01fa3a7c26e84df09c2095c9ff8fe126023dc447b861d0cf2420a443c06b0eaa105a26ac4d529ba221a47bc5231d6d221e0358757193601ac0dd485f8d621b3c6cc885e89ab1354035814127fe148c0ba853310aa3f8429e8e511cca1fe4727819121ba03f409686cf1da62524618875724620e4c9b34855805a01ac47c44d589aa01ac42044d580d60ae442a8e650ff2393c41a806b0a7a00b40a093ff1b5a05d43ac92cf032634ec52b84d490ab00b403588fb117623da1cbc2c522f901ae197806b072e3bec84a853d122639943fc8e4f1f6a29a21cbd095072d210e6f7907c872f01ac15a94e9072d11c60e98308872f01ac15a8257072e23fc19781410a024aac40187710ff2393c44387bd0a7a2ccc3588855159e11c44d08dd709be0b0c42187b116520af452d44718a7a275c034847114b6120c05494ca88e3275c03494b51d3a297452c808908e2173c1ed40e590061dc43fc8e4f014e2ef414f8fed01c923fe19788af8a7a1bbc73287f9106a1c343fb87b90a022e0407e8b330d624b740be8ae706090e5e4748b3f00d70e5c76a806b15e60e5c45788ff1cca1fe4727806b120523fe03588e711fe51d24ffc32f0609240e5a98a66915f061482c48ad85120a1c9f34889961a36841c189ff29b51ed63e68f368e6f0e0c012406b872e52f439b912f10061dc42468ed5117622bc45680a714d20a9c9ac80ed030a1bfc82b84e307b202ec032806b00d20b24878906b1566285c1c083830c120a2490247379daa42545cd47119176244a1ecceab0e22138a1cbc397120639943fc8e4f0a7a42547da8a66872f0e5c84a848d28ea29aa1cbc90314da0f641cb40c38a7a030a1ecc2b10676080473287f71ce62cbc0cc802d028241a44d085ef175607e436f86350e6e1cc437586f106d21f043da82d3005a222419592f9016a2f621cbc90314da)) (q (ReplayFast.packedGroup 6 0xd76028876106ba141c085837515621ac48978ea11e921fe21aec19f1ece021c29e835d01e60dec41c86e71fde401c1cc437b810e067c7b3835d00a203cc3b0853d0dce401c7f787f10cae28ba1aecd11149d067e00189a30006270c1ae80510a0e000c3b0819e86bb021c001899d10722342043c35d14d20ec41ae805106f6021ca718f6900a20ba457b43b187620d76043837b00a2538c0288507164a046c2e5833d2402108c22a835d0d6511560288f69021613fc1bc8ab48847014408d85070b96000c4d18003033f067c085437b810e000c0d99218810f021c1bd8a68874b3da457b437b810e52f4579408780a2152404385071e22046c35885cb06ea22ec533437582163ea4558883d1d2e44ba043c08702520dd41ae8e6486eb2e6c473408786ea014400181b3065e1b9c1bd8c850ec214045c0810b244203f40a384e10d622d7418d80871ddd0dee388891086eb000c1a4c1b31729052e4d3912282932b9c386410ba442369c5c040e984ee34c2062c5831cc9014603b802b0e9e000c9968ef9066e06ca015cacf09f214f42b087f91c9e0144015837b149500ae56784f90a7a15843fc8e4f06f62b3c03b80511daa00ac27c853d0ac21fdc3f38deb149e4b2451e80c5146e14f42b087fd10421fe43f182a715ca2c3a062c051159e13e429e85610fee37ac3f3802b00ee3b5452792c9147a031447183370272123429e856110061dc405382a7161e410407680bb01fa01946e5816f14663d741a489cc805701445678003133a2704085802a80a301dc0288ed5029100ae567853d09f215843fc85db095e200c3b88e4f00ee3b540018863138a12341c7853d0055030e5ef83831805014656784f90a7a15843fc8e4f074a3e140a58a6701860cf40a580fd159e13e429e856110061dc409c848d014e0a9c07680650fda0c9c52c84df06923f944eb402b814e0a9c07480ed031e014401540c3959e13e429e85610ff2393c06180c5000614f47da89a281872b3c27c853d0ac21fe47278fb511d10046008882a80ef2b3c001807705a6042c73e942d0bb901de03b80c30006267c0bb8781159d030e56784f90a7a15843fc8e4f06ea01dc06143c180f60ffa03bc077078210169778be3067a04e489a934b1d020e5c12f886087830f040a58a6887832b3c1d284f90a7a0d742b043b18006270a1d2c0031346052e56784f90a7a154203bcacf09f201dc6d480c50296068447143998cae24220a5c077159e36a427c80c50ff2393c29e814b06bb1fe4727837482973ed447540c58ff61dec3fc8e4f0fee37ac0bb8107025e3f240a5945480ef01dc0018acf0342232ca168d9880ef2b3c00180c500ee2692062c003018a268a164c54d2609030e001899c805700ac0614149959e13e429e8da90ff2176c0d0833d02920b047388e430c8a42c4740813909ca133c14382890b9209ec21083870ea2282413091732516371211cc03d00760c220d0c00321ad05260e581c5099d04c63a68003226104a600189a2818b000c28888d080ef42344694003800618e4258853d0e6a11e42b187f70fce05e431c80c510de02ec0988129047201dc07983b1005a135c0c280030a0e128c2ad8a9b0c3a2a042a481a10a6a518c53c40778262000c76580771e4a18e2098c12902623d940624131826205e40168a91153636bc51641318c72000c792807780ee05e401688990ab904a60bc863910de02ec016853d014e2a64074c48d1895039e08b8470818b05e40168a9d00ef18e43b68077018a17ac001818501ce156c37c8e2d1b920522073c6f906ba04a2062c07700061db42848639030a156c2f586f91c5a100c062854b0a7a20bc24180a90ff21f8c211839929e612fa062c0030eda01dc2f5854b260618e472e86f9026a05e401684b117c2044c2e5910314fe123435c4077800618e425880030eda142431c81790a7a00b403b8a83025a11e4202882f0152512c3fb87f9100602ec3f387e30ee2109465980e7151e0a7c03282c913c101de6d487f90fc6393c3fb87e70c7203a437c80c500061db4284818502f214f40168131289602ec1ae80a706f60e942418cb311360a7c032807714522724164c5e9078101de0c2835d289602ec3fc87e30fee1f9c00a850900ee0d6438189df0592178c1e043a5802a29ec513847900ee4cec14f89dc826336a43fb80c50c721cb40bc8003005a126c3ab944b016a02ec0538f5f14f61a2c53f40e98e5a05e4016855d111636a43fc85db09a5031631c80030962104c0968da90fee39cc3fc85db09a618e42a694d50df2200c3b88e4f0fce1db40c28003026a05e42ad802d0f1a512c05d80c506ba029c9ac80e911360a6c14f806515c21254313845f233610241d2837b1452272422a863502610e9624a850917c64c241d290c325151e360bc84790f19134e27c872d02f2000c29e802d0aba22540e581c50dda1fbc26988728edb18e400184b10ed91e360168a888edb00b40bc86390b0e14f42b180a70006512c05d87f70fce1fe47278735105a3b5c8c04735805a05e454446b98006141c31c85eb0df21cb40bc855b0d7e029c3ab8c028bd718e439692ef0abb05e40168a9d02f2157431c88410006512c258801515c602ec2838179005a17ac30e85cb150115760bc86391082000c2ae84b1002a05e40168a9109f2424c0318a2c8abb) (ReplayFast.packedGroup 6 0x68221ec6350a761c1c315850512620eb421e462b8d7e43345bb86090c5e18ac2a492ec8a2f03cc7f786350ab214ec1fe83a90a0a12d421e43c187820cd417381b324a112d675c84b51ac90f0603d80f31fde45242ac82e703660f043da851718a63ab417c9127227e131464a854910d5145e251827304ea2ecc64a80b5087e1104268913709890f0603d80f305ce06cc1e083fd9fde1b9c7568785261644fc262844d0a920a248f5947c87830b9c03d80f31fde15640d9853b075213dc22692ab05121fe40ac8e4f106a1c3428b948903250ea635f8385074f09fc250407b85ce1c1c1a44075809a01d403d815b062e148488283ff04fe09f4210435d8a7624c44b089810c2a46fa173c2e70a0e04e4251835d074e04c437380f31f223fbc31a83a8874f0b9c38386390e0e1d441ae83a700fe00021d3c2e706ba1c1c3a883c10a0e1e141d384fc87831c1c3588e9d0c5e02d45858968874f0d7438387511b22013419b8139294e141c8229273221e38c436a85b1074e338c6c69405027209ec8f4831309de0d4c1fe807507810d76283813909460d742ac81310dce4c6c07992a7273d0d761ae868b8e0e1a2a326caa3121d0d76173870706ba18e60e184fc86bb0b9c3838751066e0d74358864d09fa1c1c31c87fd104204e419b94a7009a1c44283876922163e3c0fb876c874f0cdc1c3435d8c721fe441a870885cf04e41738c4705ce1c1c3a88337209d0b9e383808702960cdc2f7804d0272529c0e1835d0e0e1d44283876905ce3a743178b3685cf1c1c3a883a70c9a17cc17381f71b0d0b9e173871198820002326c5f319161e3c6538c5d05c607da1aec7070ea21ac41d3835d0e0e1b542d885a5221e1ac42839351107a3a5c9a084691efe0fdc03d8e1904be19340ad910b0e210e9e1d386ed06b90e9e59988bb1561052e19b85ef0272529c0e185070946156407986e729c23fc498d814b251e4ca435f865705124e7c3d78e9d074e18bc9858ba68f5f132c8878ba68f1b140427f88be8f030464948443d927a249449a82a108791c26384877ba6a2260a3b6c93d126e2e2c492476181d624ea39ac139178a0c4a398c8c7121a248c75d894e8e571c6418145bf8fe638cc2df87468df715242b546f192323fdc45a46df91923fdc4a145e78df64b6a292c52b0a4a430c37b432582f226046d187f71ce6253c3788141127e0c9423881f10f260c6c6da86df019a266c39840838bc2096404185e689d7141c7009113245e15aa167c5071d96152c09c89a70bde375c0f8926b0636007c07b82cf01f213ac260887f097e3e24389858d1c5a10240048fb08c8f25cc32389688e2344bc4178ac48da3253c4c0838d130d11fe5518a1f155a11fc55f421d99ee2de410e8cb48d73021c4c246b5928201dc52346b3984633642568ce08d171d4484e4643861203dc1814639a7124d04246895e8bd7248c0d888c68bd348ac7d445518aa22c322c1c20516dd15769a092ab091a14044624325864a495a2a8cfdd251d14466738d69043a2e4a27ec97d130a135e4a7892313a6261a1ccc39912f505c626e84f102e1134e4ce8a4b071a293a266d09f0e8d12c604380ea895f014407542ad918e0ab44c04497890612344b3421b90ee086c5ab822718ad11c650680031261068624b8de10341117e01d889c87632b3c36b8123076201444c2893f1962231a22aca0d1322273449890eb11b9108e506805112610ec64be8aef208e29121d4c923074b1fac4b9421b90ee086c10c8b5e873325c43f5892086f71bfc73483811ec10dd68848e0b220d07de4e68a4b0ba228ca0e1c33d0236480428382c1216244d41938301038607dc8e1410b82160144043833d0236141c16090b1064e4a1418081c323850d765a58af483433284632820f18f5067e280812f0e5643f20cdc2f30c86130a094c2f328ed042e0d08086818b0cbc1c48e890ea1021e085817d018a021ca4d8ac6821729a4062c10b018a021c0018dc31365042e09480c5818a042c0438f6702ee066c78c949b1591066e7b38177033603cc373874729363d9c0cd853d200e195c55d419b95ea340456440c5818a021c02885070c3a296a062c10b02ee288c06288e88293100c5a4410b821605dc04381490dde4b947b3805102622b220a4c10b010e296c028813102ee1ef49724131867a4c6c09c8397023648042838559094617241558fef064e1b9c0a194e10296477432b86d1074e0ea4042410b8262000c197819b021605240cf8d011221067e043810b120a052637781770a7a140496e8e65170248843fb87f901fa1ac43dc8835029227fa0cdc1b31dc904c6197810b1ece22bc48a410b821645447d1410b94b6021e0858a690262021c0798f6b06b904c6098810b14d104c6085819b14d6067c0bb80c50216021c02885490a7a04c447486b1066e0c5c74e80fd14b23e146e9880086bb066c0cf8177018a042c04380510a92299c474912f066e4bac18b419b8216021c511413182ee14f4376935109fa2ccc419883d099a37ac74b937d0335042e04381310216014428380f30ab21524251833702721b9c7f8931b1fde0c5c7138e9d0cae4e7a085c0870262042c0cf80f30a7a293441c86e71fde401c485413182160e940cf410b833e3d9c04380510ec20d740988507021613fc78c8ab482633d9c09886b51229))) (q (q (ReplayFast.packedGroup 6 0x5040bc832f033a148c0d78e7902520e0c4fb8024833b0e9c421924a825324c44a788c7053e1404034922116fa1ac4044859d0a0a04a4189419b80f60ad4098807b009e05ec84a8179065e0636498894f118e0a7c28080691a4e32fc9108b7d043e1ac404493f30472490c69983f502a2201a037c06f20f104c6098807b009e06340cd832f0e0e06cc77284fc8263013c0c6819b0e0e04c427e419b8e0e070c86b418d809e042e383810a809f01ec78c853b0e0e013c043819b1d5a067419a82b7031a06641c281b10bd6253c28085610ff220d47ff83170c2209e45e682931bda153a13ccad1016906760cd804f00f6076c8938ba300860ad45e6419b809e1c1c043807b1e3214ec0cd8335056e06340cc83850bd614042b087f9106a0c5c308836c8337066c3e68707009e06748ba90cf016a06547ad80970a9247641328fe3075e491c262419d83361c1c027808700f63c6419b8731033214ec3088317107a3a5c0ce90fd0bd506760a0855b1cf60e2c00d85330d1e19e434490cd0d7e28040d380b509ba11e41ca86dd1259066e03d82b50e0e013c043807b1e3214ec0c68199070a17ac4a7850124424aac35887f9106a0c5c3089175219e02d40ca8f5b012e15248ec8fe326490636383804f010e01ec78c84d6809f01ec383804f0c823c0c0c68ead03360cd413c819d05cf0a1c226429386ba25b20cdcead1e061904734878503b6449c89f8e590a0a00241738549033611341c0837d0d3e0a2c0ce419b9e060a0414686a122fe12620c6c04f1e06050403d92ef031a0cd415b81f920f20b341b6868f0cf21a24818825104b230841438fcb219906360278f031cd206341c0837d22d2159c012418d80f60ad402782cd1e0619040bc807b1e32066c0c69175219e40e41438041089a2dca0c6c53b0e0e184488783171d3a20f43c6936e809f1c1c0278335052606347ae827886bb1bb429d870d0c3225a218bcec9130d0a4e027807b20f2013c19a807b056e01ba13ccead030e148413c419f9d5a3c042f2844d26f20d720cec355220a0b2c1af406f80de0db20c6c07b009e0adc19a87070272141ca53818d033a3ab490584c30ffe21920cec18d009e0cd409c94a700f61c1c83c80e5866a04e40fc85ef056e067c8ba80b501ca06720cfc5070d1e19e4344910f20620964610807f02b64134261418d809e0cd40c6807a80df1a2482f404f80f63c640278337062e24c4149806f0702338c758802480df24c40cf87851d6214140378b5c833f24c4149819f18b90a4e0e7893e833f0c7c1bf819f04370a4c3da419f8d1214ec49888c7043601940cf8922862f06cc3da853b062e1e140ed913f09ee010c88a92ab0a921fe441a90e315923b2421ec27717650c5e3da829b07161ed46298275192a0c5c34492a287833b9c693435d897e130c29185a524050c5e29d8a191d9220f479988dc83370e1c05a870722ea4334576868f1612201c143820b1261013e03d804f0366485a027c07b056a01ec0cd92170272529c1c385070f0a013405a865b0e0e45d48668aed0d1e2c2488786790c0640c48b28ccf0c624bb42d68521098604640ad83950b260ffc02781fb2902522c5e7419b80f617bc3838549033606cc09c8317294e056c072873706b90396a7180e486bb152409c94a709d60676233819d057b45d41f690ce833b538c28381390bde128c610910f0dd2031c37d831b273e10fc8e4419ba42e01ea09ed13f05cd03960ce910f1d3901ee03d80e5027a5374072813d0e0e1d448a9413d80f6039484a832f028205e4383813d256e2224723819b0c5e02d44568bcc83374cd41ae413d80f6039484a832f02f21c1c3a8911f027a18bc15e819b0a0a19320cdcdef0282156c25183a7264e148c0d780cd05020c6c1898b7103350af605a91391bda09f413f8f51092e339209ec3c10a9205044d385ef057a169c1ae9335074237541898015050207ec40b40e580f605040728c470d15039603d81410e0e04f407286e701e645247f7851707020dfc5e190ef087a0c7228bc141256e2224723828d1b6a10f616885730f1207741d440e582f203941bdc931053e1ed2072c707028205e40cc80e50bd6253c2808831130104f603d813d02cf0dec2a8413d80f639a478181790e0e1d4409e837d07821e148309169013a02d481c8fe316e504f6383807b02f21d441e085ef1e0619043c2813d070e09f4882816722710f06282835c83370bd40cd43a9a19e45d404b8265275e19447f743a79bde0bfa1aec93113020a841ae435f89960b9e88a900a84f33b8426584c30ffe22720d0c5a91bd1061e7568cb6827b18bc2a490090f122aa488792ed2212441c2c68dd9030e180c1af40c58be6022410d407b80f60b9c0d9813d28b61c1c06280870aba1fe441a8af9065e1b9c13c8505034237bc17f85210a924ca497e85bf2412126c27883f684f317cc49880891b79068638385590a76068429086eb0a661bf43ae948d160a314c5d982790e1906862ac83a91fdd04f603d82e703661c1c1e081a1066a0e9c09e844d04560e1209ecead066a0e1411592b7062604f426587ff023e130a1d3c1a1066a03cc7f783a7096a24fa1d3c0f3070a156435f83a6834303cc7f791490dce156428b837f087a3ab417c878503b6449c89f8e59098a141402189010a9224c4144828b2412) (ReplayFast.packedGroup 6 0x3b8c1c2873501fa09ec39c84d31442265c2469489279d04c603586b8819301ac04380c882533d7461941098be607dc64940e58702086a062c381063e4eac22a406f80a22b3c091893f1f1e1ac42ee8109118d01ae035806f018a0ac419a816703110316035816700de06cc0278ed50dce1d0450b80c506fe0392062ced50dfe4a3c74486e70e820e148f58dd104fe03141fe913f26164fe435a40c5a91a2c24633406f80d6477498d8337251e3a2483a8ed502960a0c0bd406b80d60cbc84a8e811c860a1c144842100de435c37c82c71fc20cbc16084e525de19147218e811ce23b2c09c8acf0b9213e429b8da90ff2176c267934b04c2334c0ec858c80df01ac84a90d700d6070c202406b825201ac879874f20f2114a035c0c5056204c4062833502521be40378385221a06cc1ac8141059a0b2c0fc806b1e064bbc8bf8703120e00540eb858c80d70cd41c281b31e0602ec0a081f9059a4434977806b127a215c45c82a72796369449b80a51b6245d2035c6f906b20b2c19a814103f20b341c292ef22fe29cc6068703002a31042f0806a8263031419a8129026204f40c68383225a08ac856844d183506360378129018a0cd409e8a51159e294409c94a703f24bbc37c8dd71bc63ab44c0885d054e0b2405a896929020f849308b9e827b031415880c5066a04e40fc8a73187a303403f927d22e904c692980c5827a03140d98f03017601bc1568930818b01bc094893f031a03149db913f26160dfc9fc40c5831a0a6c3da806f027a04a449f86f90712359475c8131098e117c38c81fd1fc60bec49880c5039e0844626418d80de04a449f818d1d5a44fc0ed81dd261604443c3418d875a24c209ec12900de0cdc09e818d276e3ac472c838307b624c20c6c13d00de06341c1893f243e24c20c6c13d066e04e4a53812900de01dc49f898108460a9c0e78cbe827b04e419b8129134e1e3c037893f02630e2497786f91aca35bc75c80fd0d621c6438d85dd291a2b3c1a886cb1aa63b12094c06f0193013c4c2406f800603240d9806f265a000c06481b300de013c15a8385066a285c072c29f18e90326028806f01921be43a7807a81930cdc09c94a700a2141c03780c9056e41e41c280e51d5a067c0c3920b0df6441426180b5014e03f40ad8673050e0f5c5a780d9172d032603782b500a2141c3c283370272529c026806f009e0e1c064851b0a42148c2a486bf014e45d4347910f0cf21a245e590310c6216b426180fd0232000c1ff81fb04160a5c4c980bb23310326037833700a2141c3c281391b2a01d415e92ed294e17bc4d38bd50b1a40e413090cc818b31446b28eb908be2d6c1108207190e31842e18e3080df01bc0648129063e0cd43e680510a964c8400181b3071604c428280030366031422a41318a961be43c2837516261c6445941298192000c03781b3070a0ac400181b3070a0144380854b0252137c270924b089a269c8f482cb05020a0c21081311d5a04f2098c5050be612d4a46948903ee14fc5dd4129800606cc1c480510a961be43c283750e322c4c35f881c8193000c037834880eb141c3c0406f80de01d402886f9066e04e4a538077070601ee2838b470d7e239203bc54b14a20cdc2f7850702720e1c03b816f02320af438c856b0726269c2a5853f1b62219a03bc54b14a2141c0ad8b6d09821c6415e407580de1be4028850716261afca69406f8ea2014419b8389070e04e4a53802502b601d4885847f121d013e03d806f009e3c643a68d58809f01ec03781670e0e013c5678077052501be098812900f6063415b832f019201ba0c6c04f03361c1c03b894f0dde013c5678131065e1c1c0cd812900f6095c27c807716661ac421188c7053e01a415a818d16fa37bc2ce823923c62f74189419b8e0e01ec12b804f159e01dc84a819a82531c1c0278077159e0a4c383807b04ae013c5678077212a36a43fc87fd0bb620d441086df025224f431b917f1271095e19b81b1070a0e2415a8b230ea101ee0278acf0e0e01dc03d832f04ae06cca0b83171dca0a4a18bc2570366013c03d94170e0e01dc26b425780f6013c567870700ee095c74490870527260459a894e84af01ec027870700ee101427e419b9b521fe42ed88350dbe095c9a8407b80f63c64098c04f159e1c1c03b8da90ff220d412b9351130d01ee0278acf0e0e01dc0988da90ffa208403d80f31fde18d4806898080f7013c5678da90ff220d42ed870700ee01ec36f4131833604e4623813084af1aec49f419b809e2b3c383807704ad04c6027870702620cdc1d84131809e2b3c38380770a76066c1498123036636a43fc85db106a1bc409886e701e6401c36b8fef27f2195c49c42938272095c079932883370624383819b009e2b3c03b825701e6392498d8fef285e0a2414991271a0e2f32149c559075243343178279846e388212bce5b0261066e0278acf0e0e01dc6d487f9106a04c40bd818983660e120bdc6d7251e03cc09c8e4926360b2c14485c706b606240bd912721362f320bdd0cf219a3854892815122ce3e3c3f681f6826324fc094c6bb26fe1dea03dc6ed26a22ce435d893c809f013c197813100f604a415b817b019307540e98141072e17bc12b81f11bae3e4c8388297058603245a0417b809e01ec09482b7065e01ba094c19b026201ec027817b212a)) (q (ReplayFast.packedGroup 6 0x644666826f23e6233c1bf87191a9d06460c6887d0392072c1aa81c5068e310c1bf8d70831b21f40e481c50396342c65c82d51a1e0dfc467418383920714867925b0392071486690cf087e21f40e588cf0e32007645e87210df600720bdc52121f505e60ae81c9213105ce5168167805a24fa0aec8a7002a21740168890829750240a1d0cf027b0e0ca46413781263f8c84d83068267056464a8c6f0d8631d2098c4091bfe110a092c3651e8d04264d38ec481934c6c3a840c583660e22051c1bb0359027e3e387cf0fce3a5c8cb400d8536003403a405da9c204e437980c500b9018653e802d12c9017603081391e465384379805d0e024d9a02ec6f31fde1b9c2ac8061026e04e49138f230a0e53840268f2b1daa00142a584a31662477447e872f213e098c2b58e9d0d5e2f4402e81091c5a027c05180c882130014373855900c204dc37994e1009a3cac09c92270e5e3c8c7f7909f17a2128c2838b310a9615ac02e86af11fa098c8ee8ed510920284064c0c9036e40da064c30b05720a3a030c613009a3b2c251850716621b9c2ac813902660f249cf806101923c0c58681ad082a05746f884c08193128c2838b31009a0f243738559028604e49cf94e11e56152c18c80c90de63b5476591dd11fa3fbc275831b0c6a057408491610ba204764a28a788213279c0168917125e1fac49640c99e563b5457040c797062952062c5890aee4d9a03bc12513cd013606380c9018a01341df857b0afa15e42bf85e300ee1ba42b7811d02121a1c7cb411d8dd219ec7cb41099f261a72064c57b00ee01341df80c50afa15e42bf85e30dd21a147cb40c58946141c09c804d1f3a4694251850702722d1c7ce404d8192031c765854b018a13ac03b85070af615e400282b9009a497416884bf002e40ec7ad873c809b15fc2bd856f00ee031c06282b91f2607f4374857d000a152c37c804d07fe0f1c2e68697236e1c9a064c13919e9031e19b8139134d031619c813903f101de374813916fe294419b807723aa156400291c90c922d1c04b90bd0ead01de52880c522ea031400283370946141c09c8f9d00ee29442a580c70df21c4c7fe90ce818f031400284a30a0e04e437484f5078e29442bf857d0af2152c04c8021009a099486740c5800a0cdc251850702723e7437484f5078e01dc2bf857d0a961c5c062855501323bc425f40c5800a0cdc251850702723e7403b871914a245a203bca510ade152c260856b1c7e0af4313843f219a45a403b8dd10ead02260448d3f1a8e197c6a44089811219a43318d4a81130d046a040759b26199c3368d9c801b19943378d96800b0464088854b2606128c09c850700ea0ce40448f7d09820cdc88981ab16da119c006800b1d96001438c80c522ea21b434d80c7024a249c4f189dd13b602b423e8bf4818f03240168a2d005a073c5b58cdb018e0f5453740c9927e073c5b58cdb018e0f544ad40c79792337c20e8cda818b1c4c3978756800b119c08c81110982152c98184a30272141c03a833901123df419b911303562db40048ecb000a37c49ec80c5127d001608c854b027201d419b808923f6002c0028185036d0316016907f17fe02b44ee40898a9604e403a83370ab2152c283911303562d1c8e091bb239100162a5930308ce001c0028507097e0e4c43f87010df204e42518e2d011216340b9840d061a4122044c579018e1042027c32112610056027813100d600541978337066a0dec3e680510a964c84044800301921d3c06280e502121ed4629871900ee3a7475390d481930e44028408986fa0e041b44015819202240288015003e01ac92881b3059e4272044c06b129e022400ac0c9003e0d5c0bc8981003e05040358015035e060c037c2b1176d005605d811d036205e415393cb019a231c0a0801f03e20c6c3718015089a0ac46eb80c900de07e42f7817900d6368c6d587f700ca18345398e0d12c616a431985250591047600f806b21de516c3c9406f81923b540bc8986803f007c0bc80c91daa261c00f814102f2032477d806f035a11c405d811d055901be064801f02f206c40a089a71df617bc23888c710ba26041508501055a12349ab80690176200c0d7877101da520409e8383164e36c47f08fd3276e01ba09ec01f019205e40d88efb130211c415088c700d21234280935710061dc40769481014a050415680bb035e14c4291885d134e17bc03583251fc236c48ba8def089504762f7807ba772033400a83c2803f01ec00f808981923b54035890d130e248c42d86d120ce3ebc3a785390c8d01ee00f806b129d01de2a584a30e2a38bc0a5401f803e06cc1c4806b01923b54028801f0e9e01dc2a5819d0d9e0c2408e80fd03660e1414d853d190a01ec0be81910a52393c3fc8e650d6d01ee0d9807b11ae262c0538501208101ee03d8505011217cc6de407b8a96531403d8c6703f602046de407b8be6169c1f78e9d0b8602d489e91ed05f608445d6407783661ce452594bd1445007e0648efb01923b540288ecb00d6007c2698a22803f01dc1c485ef00a2032409c806b134e3f4c765854b13722dd4365807b004a1bdc0ad801f039901de064874f027a01442a5813900ea01ac1c1874f0a0e3b2c2a589b9094601dc15e85810dea1b1425e94c50aaa43340a5d1c9286504f602880c91d96152c4dc8ed500d6) (ReplayFast.packedGroup 6 0xb40968a8c884f10d4213431d8dce0c72247c227198511f622d851488bf0b3c751445b891a11ec542404f805a013a089c1130041115623d881f0c6d114e7428b9901a22f7a221ca53005a25321cfc265030a0e7a210c3631e06253220ec5af1c2502260c2835a80eb0614872400d811200343358074883315e4204830c882b16541e685b726611046570840d802a2baa1fed43305310f864118b430f2203f441985e887af25dc0168a8e878f1c1c43c862f0872534a1dcc2f505e60ffa194c2b1003d0bfe29685270a66025489b815102d10be6912829084e7130c1eb41a7832a02bc17d809706b501ee56181a700f626f400a89aa80f7000c451807b1525069e5618957002a25ea086cb211656099c58d40cfa3c6237c13580cf1aed03ae17f818680d7007c0868cbf00d602948ba80eb0f6a349c10f820522ca46d467640eb814a45a2035c01f014a45a400f810d014a1f148ba90cd238e1c6438e871528663b5400f806b0f6a24bc7a280ea821b029400f87c5219a45d48e381a70e9e1c7438a810d28660d4414f8ed51e7601ac01881d7125d069e052801f22d1043613980a5003e45d43a78719034e00c40868d4e834f007c181810d8702314a018ca4b054200544e5401f86de0be400f90cb0b6644fc3678de303be470c8e682d3004604443a7871907c240440d3803104ee355c622810d171900c68088def06de348c61a8d2f16fa051c01887d50fb20ee43db8ced0652186c1ed40319a6a4e6401884191a660f2c2fa8d30834f007c2d991cd227e1b3c6f18be905f2007c08887190b6647341f0901103be008c89f82d32386432c1b78bdb174a2d3c086c14704460ca43d98773021a069c1e343e1803e044438c85b3239a44fc3678de305f20e0c18a947e8223007c2d98081a386009200fc1111bde02042d781df008e30c400382f9003e3cfc8e98acf07fe0b261609258822302042d791c31bde077c0238c31159e1cdc8804081838a1c8c7b88081239a15bc2b8857302220e0c1f086f9059245c41ad43e1960a21e2088c111078700545064111878614843918081239a15c42b7857302222c148e780430e9e1d2c17c83db0ace02d40ca8085091e254a1e1c081239a15bc2b981c5059202d2088c1c50df237141649171220902067b8801f1bde044404086f91292477c1eb4081822237bc0408047078502060888def01020f0e61883d68103007c1798111179a077c2b88265001e37b46f785030e460f0c17c874f229a3c1c5e681df0ae2099404e8ded240e3d4400e8b8907c2005404043e1982e035c6a043c382220be41c241118e461d3c7b8801f1bde0e0c088804705e6077c872947f1bde09fc13e8ded0a0607769038f51003a3242088cc310f0d007e0ed930b03ba044489393b71aa20be46f78acf003e0efc1c183c30f92029c49d42f99bde0be472f83e1224e35441fe43e185f237bc72f8c3107c22b3c1768ee11d5e0e0488043e185f237bc72f8c3107c2001c02183fd24b22b3c1ff837d22010ffe7c691e30c7a09a461684ad1a290ff6618872306fe0f5a1f0c2f91bde397c61881df0a5e15c42d7837f070221e458283d7877e2b3a1e4c313089a0bcc3d643c385a64edc3a5801504c5069e19e83c322d6029405a83c9036204d40d3816887933b2c0288acf0a82263c0bb81930efe3b545088b43072227521e3c01511b50f0e7658051014e2ffc3a78a0b054e2f6c1c18bb2877f478c31e8277188a35dc2568d8a876335f466d82751a610ebe64a8c5304ea31d20aec609051d04260ae81088107057404143ad82ba488a164c15d0591018e0ae806285d3057417443a782ba14fa1cfc15d0d810e5e0ae84fa84a70574129437382ba0dca1a1c15d06850d360ae834c872b0574a3d439382ba29021c8c15d14110dee0ae8c2086f305743d8437582ba408a1b6c15d0e150d960ae921c86bf057470d435d82ba1daa1abc15d08b50d260ae837886630574198434782ba0ffa1a0c15d0a390c960ae93e08643057495d431982ba4c1a18bc15d20b90c360ae8fe6860f057442442fb82ba384216fc15d0ded0b560ae8ec4859f057476d42cd82ba3aa20ffc15d03fd0ade0ae8dd8855b057440b429382ba36c2147c15d0b1900860ae8020847308e456d89b72361098e0eb897c84af00540eb420b802a24ba015c20b00562bac2e88aae843b144410e821f04422e1210ecf4319a9086e66e839f1a65082e4c085d112c1075e16980ea83871d646e34069985201a40c841ad81e61d420cfca4500a224fa0cec5a1006e087c1e687dd27d5066e2a4910f098901a617282df00d106466178ba0831b08745d482110b05060e4aa8ce281032b0430b8aea80d32f9c690401d80d200742378479157d01a623d8485091a2ada00ecad509062ae2005c00b0033223c016885a802707240e290cc801721f400581c9039616140e285770032004c0c68191119e33341378df923e500660e481c5219a433c2bb8585001618c421f887d0b12443c00e400b8392072c1aa806900162214034874f0392072c467400b8e9e07240e588cf0392072c1aa874f0392071468f9409038a002c00c8627217a220c5da84830d26457a034c87d030607240e2801322d64332009c1c903960d540e2800b00260ac443481cf0bde0cdc426808100d22daa0c1c87d039207140e58183031a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4426f87468057004408690cd0c92050c0b88377038206241e780b5087210fc37d83e70aba02bc2d186290132459c0d6830902b6019c1fd802b08450f9e00890cd06ee010413343cf83820f1e0088384831300440e08188878b0ddc6ff850b0c5a1c5471041c1865e07021dbd0cd04734ba411c41c1802207020b8c01102e20e04099832f02e3050c00890cd016a187c21f84410e9e1d34086864902e20c2418191371d02130a0b8c0b502e605c47c786fb10950e0e1848f8f02e50dfe00a8a4486ef1c74220862e84cf43349fd8239a19a2b3c1db91e311be099c35941c1870204ca0b8c2d31a9e387c7c7416987aa0f3c6004159891a11ec4b740f5895203d43be413d962a2c1c2568b16804711a400e8ddd08fd004615a840d004611a40e082b1056a0e0c1bf8011003e1d2c09e948d02d205c4245862102b212344f54159a91a128421f936d02b20fec2b382990cb2171422683f682b35234250843f1c2a453c0ac416986fe0e0c1588011003e04f4a4684a1004611a40e082b518ce05a470a914f105205662e082990ace11341fc413d80220dfc1c181c100460ac400f813d056a09fc13e847b02b208e463391ed02d24db42468ad682b311a40b89347091a27e209ec65f02b209fc64b4011804611a4158838306ee197c30a8159027a072413f827d01aa036423d848d177e2d8c56c803900210dde01181c105620ad41c1837f06ee11ec246848b078a27ac9b689f8878b0dfc1c182b505620704011846904722aa41e38e1507890f1e0e0838306fe05a46338adb1b790f166338def15b60fea1bbc1710c5e08e66448c690a9e158410291c518b105c66af8aeb090a27ba065c3c501961182064c0c908e6121c51c40c9946211dc51740238046070415882b507060dfc0b88577019205a41fa823904fe09f430182131d361c6475c859e84730ac415a83830942007c5548b08819305c4011838306fe03242508adb1b7a05c4064857705620e0c250801f056a285c1e38930819315dc01181c105620ad41c1837f04fe09f430182131926319c064871d0e321c5475c8423094612f4a18918703ee155c1bb830306a20ff2064c2b50046180c7e685770c5e10d41c182b104260dfc0e08c6707ce12f475c843101921d4400a92b7139608e487b43e7856a18bc13e827f06fe13ba109c01f2121006e13e90f9003505c61c1802302db508c648416985624f6a064c02303820ac415a838306fe084c064852507da02bc81c80b528460a64205843f09a21bec0b884db1e6205a49fa83e70a120fdc278816c89b71344466830909b617f405a84410aba44dc2b7873b0cb105c62058dcb08c24fd40b840c9819214bc13e827f06fe0e0c15882b51922324c2b5850907ea40da064c52f0046180c1bf83830562084c0e082b50b9e15b463380c90e321c548fe84228193070415a80c88aef0e0c648456d8a5e0e0c648827d04fe0ac415a838306fe15ae24e8a63230e405c26e84f102e246b40b6452f87060dfc15880230942084e56d855502d1008e297802303820e0c1bf856b238a084a2a7c54f1911084e6428c630426324a2b5d427190915866448c6904222d822a7cc6904263292297c2b10046007c0e0837f0a5e132c189452f86fe0e0c158802303820ad4297930b05e60c4a297c54f003e15841828c951bde14bc50a861913e215ac8808a028a5f37bc29786150ad64404503456b8a9211aa2b0c78f1d6223545258837139d153e169930b227e4fe209ec27f04fa3022011c383103a153c209813d04fa09fc0e0838306fe025c1f681511fc6008c0228561079635945028c950ad6166c6318c971c4a301a2b5cb5718b6313462a91ab0b324eca2b0c13d07060dfc2a7827d04fe0ad464884ef893a405c27884ef23d1153e1c1854e8383070413d838310f107061c1827b0ac2070456d84a083830e0c2b082810381158615891d305060e0c1bf8c85192e314c2b08413087210fc6488c8f0ad638ac649456b806e087c20a45618562474c1c18c5316220dfc6428b13056a18bc38e87190e2a46d475c913719263bbc65d455d816a02bc220809501321c5428545558b5e011c0ef45518c5e180428f85ab0c59153e05a881c8a830eac916453f8c062c0a0c1c18317ad14be30a89f48a53059c499451d8a3a4182292c039008205a20b9c173002a3c643b0451da9ca4194847451b802a1d8228cc3a11d3a406c79186c508120a3a28bc539282910563318414883315c420c446b90864c8219fc6ad08d5017e0e3805e82bb07240ae40e7867e039a26ac4d500151456900800a85ab4bbc16a451183961aac14742ab8bce0aaa252c4a9094907e633c868906f63fd427881f88a07065415644fb808613ea27ecbcd2136433a036c06d005a22dc46344fb807a15b227bd0cd0d2244e227ac2f324c1131e9f98150893300e415e406d8fd201b2235c3530c15103e58d8b3b04ea2caa137cb21167609bc58d40119bba0044207445388a62e2424c84c716a1114e229846a89d72e345be827516d513966c088ed17fd135e07c830489a7000c493405f8126017c01044cf92b2000c54a44c79d0a14620aec5bd02b90c8e0168323118d0d96167928706c9130e3568704896b2af4241846f1595126606d80d51699114e06c845288d72e64071846a892f10c424f448f9986123c1108cbc825b) (ReplayFast.packedGroup 6 0xbb418e416180da0714003801706f1028e03681c5056a010c7ad909b012a0de4552406d8146002c1ed81610d221a5c34d880b00da0cac15a82b30272071c05a8f5b032a2a2ca5a82a10729071e03681390146002c0b0869107b61a6c19582b5050207ec1c180b481470584348869b07b601b419582b5014604e41938299038e07ec1c1ca8b1f3e0ab429185310ef10a66195806d064e058434283db05310c9e19982810126159c2268fe3064d05861f381610d2619ec346832b0146104c21f8d8720fe2e446718d8f1af23604014841482c30cac2b3806d056a05840ad90db133105861f3806d02c20cac1c1830b0d5602d42d584410c4e10fca6b86d2861707cc180817282c30cac2b383e70cf60f6c036816102c60ccc0b990f506160a621f3d40907b709f420f83e70d2e1a641ed42699afa09a45c443e78656025c057804507f2107c13d83c700da0cac04b80af008a02d41fc841f04f609f415a865b0d36102c2a683e7289606dc648894b0ec50fe620f827b04fa01b419582b50d221a34717944b016a06dc1fc441fa7e20caa20dc9911432279c5068fe913f9103602686d888170ad43aa927901f64eba1fcc413087e327c6538b65262231aa051c0b5065501b603682b505d601b415a814101460fe40d18c9a87f30ad49ff406d86560ad4159869b0d221a5c1fc8065037652341f6804507f601b21fcc32b056a0acc0ca81bb1f2a2d721a4c1b909410cae15a83f90d0a1a6c34884f7102609f448e832b069204d4a2581af0c0e1984136d3e700c200b4200842106c611b2030c26d00062234030440192ea11bc4b643fd836e12821fcca0f0d26450c13e8bff12d636021fbcbb3180e035464843f58392098422f436f896a0dbc31e42a1807201141fd82a1005a1c3c4a5892887cf02d41f68ded0ef10f6e6c08c1501b22e421e3cd8d1b0e35e467f840117210ee65ff914319c609f413d802f0b2e30549208cfe871309f4051436f86de037c5c3436f81be106c5c78b55095a2af21a4c1b710390cae0dd881c85d30c0c0b942d7836e134c4f142a18b0e29d2055c5b90bb2203c3eb80ab09d10a466c193111aed09a667c8d73080235ea117c27f227107ce460927483bb18242fe90ce83830f1c1c4419180ae00820c4cb2115fa09a45954183959e23cc01688c282e3128ca1982e90c15030e1728ba480d301a46148191018609a469282d71a55030e03480c317dd05a6008802515b6450a088c01512f901aea40806a81070ee4866406b80d602d408880830cf619e484740c380d22e8416b8bea8107060c088806b016a020c344908e8107030c04181c502220d2400a80b500d6060c5fd8169066a2fb4100836f17ee2f6c1318173068205c47c686331bad05c6703941f065505a60c1806b02e202d40b48381211d05a605a806b0306020c06191c31bde044400a83870d1e1a241fd8b4f06ee0f6c0b489ea83070ad4088c62f0822030c041801f200202d408881890562060a0c4cbf70cca2fea0c1c0b500d62bfc3178083003e030c800862d038a05c457d908f07021c7438c8dff05f63acc148829503e6068c0e041118186400431784570106112400f822f00d60a42041c06b016a020c05a806b2199030e2d7806b016a43342d7806b016a020e008818280d702d4301806b010618bc31882b50311020e035808300d6030c28f9481016a0ad413e82a08187180c2d5862d056a180c2d5863100d6020e1c38083066a0442041c41f00d7180c03585ab0e3218c2035c0b502e20e048c280110f16520403581b10ab6180c0e483e70e9e1c7438a90d90c5a10442d1916503ba11c4153825115f60a241439433018636d412f8083093d0f9e00880b502e2461466783810f16520403586030c5e18c4344868f0b5a45945e48bf317ea201c171819d08de03342418ad680d70f9c03591850c0616bc318907902210f9e03582b502e202d41fb80b500d6180c8b480b50f1605c40d9874f0d1218c48b285ab0706056c0af8259045227cc4988a0d142e1874211406b82e206cc30180b50c5e45cc31685a307ce01aca4083f480d745941448ceb00d60fde1c0916887eb459420881b322d2030c1c0849f0fca01aa1f3c0b5002209f42a89481054309fc7a880231805030e5fd86650cc6030a035c41100d62fb41e181dd8542087c5e341898b5e45a20b8c1890c06077431885af016a26c40ee817087174fcc01241dd83124cb41f3838b04fa154413f81dc87cf06249969173016a0eae00889b086ef345c4958d30860f0bb4183433b83c60cec0ef4307866a449a17dd0cd222a012c023823787fe2b3a0e0c2fb01360c1c26b818a83130624a3e41ad866a007a0c4c011016a297a0b8c2b50c5d050e37493610b99042e1058a0d0216285a015c1ad031205c40a1801100561c64822874d1d020702114c229107507068668aed0af615e408686490e0a09e20d6c143005616ac38c8011021a433432486d30a821aa43558e2106aa08da0c4c01102861924866810d00561c640b88189035a02d4364916b06f506b62d5910f207a38841d541898022050c0b8868f14021a24015810d219a19242918533226e062421f94d7035a06cc09941ad8b56187c28885cb0d920c041bd8d290ac9062605a90cc82e30044866814300561c64317843f1f9a17fc1bb84d1021a192489b90d1097e)) (q (ReplayFast.packedGroup 6 0xcd4567898d022e0f742038eb3007a00243a7874b08222dec00a8109062e383409c81a104c6032449d8a39149223840838b68822f109c27381088217026c072800d00d6007c02883308137039438e800d010601ac38a801f039606b492c80071d66188418c89a70b16139ca19408380220034035805101ca042c1c0818915fe188438a801f0e3a16bc17d8eb301061df407c82c503fe026c91a410b835a0e12041c11701062b3a072c00d021637bc07282ed00d6072c16281f9001a1d443a68e09083a17fc7f7410b801a01ac072811705e601442d781cb00222b3c1ff86032122042c14786790c060b040fe82f8822f152483e410b858a0396035800d00a23acca4992611d5a004411b80679d6600f4893832b1c19014686586ab05ea1c648638ead0335003600880e5001a43348ba86030e3201ac26885ab00ce3f3428884130f161a243478e7f208a45940b8854905ee2e7425f84dd09be17340fa810b044a087c6988cc121da331a006c0e500220034028838500cf1c64178911080a300441d7800d816a0e0407286ab039600442098123219e4754207809702560d4c1a8842d23520ec40988117001a16940ae8511082217042e186dd052e159c7f184eb049e17cc2e5815900a20f0423d89f8801b00441d890cf012e0e0410d8fe302a213ac03383fb07aa0a6407189ed1a5e165400641178022048c86780e5070204f414481170cfa09441e1413d8e9e004409190cf01ca4754207812b06a60d448d486a10b4a0b046fe4131881204c2095c0110246433c04b840f23aa0e0407286ab039637b458293af0ae215e4098852302ea03e40c581a31c6a4ee400a83a9187a04ac0a884eb027a1a5424a821b053226d209ec01109d60e043588751129217b4567821b053224bc40c88da826315c429a84190a921b4a091c0e500221c642d58441087e10e40918e2f0c92043409e8e210a1604c43a69248827b38bc015801109a2068c14a412382460f1c0c2802a824703942d58719179614441609044822f08048e8820281cb039403580110246128c2a481170ab604f4866843f27f6010489b8e99207214cc7e7413d827a045c1c080e500d6048c2a483c702e23a6427082e7035d05c61e3860300d615242518011087e10ac21891c90a6a1c541a986ad02e24b9a08bc117036604f6072806b0246045c008819f027a0e120cfc43f136104f62a484c501ee0bbc70e89b082470394035819f087e10bc2208123159e045c0d4802b1c5e0d4c1e38b13094a14d4974813c83530394035819f085e11040918117002243bc1db83c71c5e0d4c0d4419f8756048e08b80e50702067c09182c90611048e091837e81930324189419f822e039400890cd1eb608e208bc0e500d6004408b871d088210ec2a490cd0c0605bc00889b102d700441c0816a82df4e1474d416b82d6056c7c78309033d05ae3c582590451045e07282ff039600440b590cd0f8a472408b8715067e1d3407994c315520cf41559027061247743c5815b0451045e072806b05fe05ac00890cd23921f140e584270efa50cc77a83a10df626c41c0878b02de2f8c184815b022e0d1c192905b04524e142f94229a2ca08a4211416f959e00446678015002205bc189893b14720a9c053847b17bd05be121874b04c505ae07282ff00d610bc19b8e2f012e0d4c26c816f1c4213b40b5416f89ce05ae0a88fe302d60e040b7433785fe451401542ff8022148c1e3802b219a06c419b82fe878f14cc293852d0a460d44a1943a1812e3f42164d157059103960728011219e45d404b8fe307410f061e082231eed0e86184837f9f1e0dfa1ccc0971fc50e5601e8eb2804711a4223802281571654055438988fa116c57543838a02231a1b9c24703dd0dbe209931082ff12540bf435b8c4e01aa0bfc5050a320e842ef9382823304640be8950823305fc48d41138232044a195c68921210ae634b824905710c9e3a48a950a1e256218ec8b112f10c4e0b98a4a856b2bac1cc802d150e1fac4d542b394862a02150c06d0eb100d60ac802d08b500361e6800d0cd20a2c1448c37181e33146788035041201542dc93b303d90a66114848e84db0c040f98a4a84d3137c07540ab87a602aa0fdc09d01262e9a0f7c06d057107862ff8704838f349c16c8d2282f707140e490ce82c313cc26f81511fc605ba095d175057a1de405a40fb8cde478a051c37300db0acc03680a30d262b6c8e9869109c9028e03680a3280604ac051827b056601b415a80fb174604e41998313089a0f240f0816f16ce15c413280a102c206da07dc0a304fa04aca25827b056601b46f782b51cae03eca108eb1036e05ec9db869b07ed05ee3aa83c68257028c13d827d04fe0ad432d812b037232546038c9b18c6325c2fb869b0b76015464881ef089e18fa095c1410711028e15a80a3050a04ac9ee87da8257028c34286810d0e0a1414182b300da37bc32d8d1f1b1a361c1e38d7919fe30546c08591225a0f3435e8333154d028e051906f00c31a5c34d82b300da37bc15a8061154a44140c2850d06aa21bc1ad8e8108d60a040bd80a3227e3ac4985836f04d1018643c869b01462294159806d1bde111c15a8aa500c214c40d18d1308c609b2030c2b5037604d4159806d1bde111c7cf8281019a344c030802d025610041b189470906110a095c12b161a) (ReplayFast.packedGroup 6 0x2360718d7c806f304c01b8d35011a035c5c6410385c2040a088c14702073f8c62240d580b6358a046c08d00720af401bc63501aa2e34096808d0072304c0f78037040208cc1258d7d1afe33f41a585fb07da346a01bc0d5171a02346098cdf017e02d441381ef06e6104c6bb82010466358c01b85a119fa2764712879f05a60b8445587d7188a22a42558cee81ab02346098cdf005204b40f78f5b016a0804209810301aa209c6c18d770b2e16dc1e9941d09d10356100823519fa27643cf87970fae119406a8d77188a1684677804103a212ac22e4103982603646be40d58402092411a84651ac633f46bb82e11fa902366098bf901aa045c8ba8371227245d466f8d83011a0824081408d97f2045c89c917504f604446bb838f19be360c2cb8bf9005e023489c9175037a18d467e805513b238943cf82d30eb603bc096837303de358c85d82e1115631146f8803b06a24a3c1a981431b1a1a6c16a834700e63e6c3658752822345d40888121171a0fac12393d1192904be0f7812d80223632090c0d117f1044666f8d830b2e2fe401791751ac6087c088811781a22e32088cd6319be00fc1f5920f19fa389417090bb1602311206acc1317f203546be410384f633f207fd1c51b0503d61e583d3076635da05ec20d017902fe05f84111b1a00441538d34817f363405f8b8d0222004469a80a717f2159c0a88c13012e036c8f28d7c817f04440088d35014e038c06b8bf91afa304c05a8695272e024c209829109fa02f61438cfc80a3045c6c5404980a202d48b58049017a189430f8364817b012402881951eb63c2c37f806d068e010c0cf404980a206547ad8f0b036e02fc02486ff068e010c64d82a1075d012602880b508263c2c0db8b1122d602fc02486ff0ab21e242209137087e0264a6b8151025a40b473685ab2201014678581b7017e02f402880f5094210740e140f580a2424407a89b080a30144a3f80f584fe0a846e340bd9e1606dc02480bd28fe128463f867b0d222b6c0f7873f0476404a05ecf0b017e3bcc37086e500da06dc05e81f500a20dec29f40bf809200b437f85591e9a02fc05a854d01ea06dc5889429226e426c0a8902d1d46493431a8389056a0a9c07f827f02da523207fc1b7033e508c63d40f590de1b9c6df40bf9e9a012405f819910de138c03d80a7054e1cca05fc1b729a502f60e281c9094101260dd83d90c0a029c024802d017a23d407f93cf005a012405e88f501fe02fc0c186a509f203d207fc48d090624447b688ee81eb00b405e88f50a7a213c024855f0ff2200c3f187711e9a0e5c48888ef26b2403c21280bb029223c205fc02d11ea14f4427817706ae053448840bd814e01240dd802d0dfe02f442c80bf01fa041c0828a8d1456152c1ab89490d9e03d205fc0bd02ee00b437f8e910efe37ac82892a7150902f60978177014e14f428080bd031e3f0440a878301b2421205ec0a7005a0d143968105017e21c443a80bc817f029c02486ff020e03f40dd802d017e0e6c42f854b129203d63d484c527f629dc24b8bb8817f3db43a4911a809300b40dd83d9135a00b447c80a7005a06ec1a2872d0092225c4498a97017b1404016904101e23d2c07f8103017a02fc3ad87bf06d501260bb80a7005a2ef464d8bb30efe393c3ac80b51bd61fe47e490511cca02ec3258a84802716ac86581ab002643348e487c50c0607e47e686310452093c12182510dae0bf41c383851cfe1b4c34786890cf208e415b83430d4e2c0402480f52512386409085f91be5094686581ab03f208a4121916901cb03947704243849e08a486581ab219a180c2d581f90c621f148e48013176a0274121843522ae45a4018815b08a5093e86581ab219a180c0fc8fcd0b5618c411484bb097245a411cc68f01ca20fc2224229a19606ac866860303f23f348b4868f0b5618c43e291c9002608a45da82390486148493c87548487180c2d5943302e239fc1664239897612e41d04229a19606ac866860303f23f348b486790b560fd43aa41f9a19606ac38c916883eb06dc4d841aba19616ac02081f503f21c5c38f822908ae18b40d586030c923f62114c1f90e2e432c0ff8fe284371924086913683ff025c04a8649021a38820fcc1f521960e643178fcd0c92043422085ff226d07d61cc90cb035241820d5c4a7021a0724301828e835319e41cc8fe301260a520d0c1b720d9067e0db83ae8323353c1744127870200c208fc11f0df6049a0c5c039012606420c4cd3115d234da0bac433008a3b0a0b8c265249237b405c415d857a06ac8ba413d814e2492098c4af127d04ae4ac8a95135a39f45164123806e4faa08bcd3904ee2ff2085cd351b0619946c4408397ee42846994031802231d40418011022e00840858385024643d419a832f02e600c2091c08307320f3a08bc083079e025c008909b075d042e85583848107004463f801100a200844d885af00d620fc041810b21221a3c7708445070a012c19d410ba4a6007a041c01100a226c42d79259000e077ca2d8eb280a3325421e8c748043014407c800d0106010c0e58095032a0082028c083001a01ac02884f508824fec21f842f20ca474c85585af0582162c56783f3078a14d46ff874d0e9e201204dc2631489020e03580e5001a042c75681cb0b5e1c5404183c70136007c02884f51862))) (q (q (ReplayFast.packedGroup 6 0x1ec15782d700e60ab201bc0291a6a00cc60980d317f2035c24c8b8c8067009c6c4828b005e009c6c48d8d0d06439c0148bcd086635dc1468cfd012634d422c849d0796104c05f817b0066360c1488595041e2e3433b818b23120abc09d818121de4ff403f82d6806700bc0138d891b1a1a0c8738429086e116424e80bf16762cf42de83e307e232540db81a3034a37346ed402f805234d46be80e117f2036c60980e3171a05ec7ad818a805304b401480271b1207bc0178b8d047a08ba017c02917f2009c6c480d1050a304a014c1ef005208fc01b4029805e2e3401e81ef006633f46b1821100a6009c6c4827f1a3606fc59d8b3d19be095401485bd050a304c04880d903ce35f43cf87a308ca1e5c6bb8d85071e16846c5875f27d2169407782d305c222ac6f8800b188a441415b9136807b00dc12481ee806f02d40178b8d006633f40138d8908260a14609829101b210cc6be402f804e362401780371afa009c6c4803319fa07bc1b98285040208f41258c1319be360c02a85970b7207b43d287f5007a122c2ec403d9b06165c67e918b1ac500de03280a5006633f414d80271b1211a414280ed182607bc8dc876f0ee208f46c187fd104a337c33883a3108e2baa019c02705063622017c6851b19009e0198d35004e35f401780e101b613ec5fc9039182500ce0198b8d004e35f401780df01b22fe410a8c12806700dc017402780662e340138d3501ba2fe406b8c13042a00ba019c0bf005e009c01f8bcd006600f481c4033804e00fc5e6802f007a34d40198b3b167a079467e822d0b3a48341e8805b028a0f2c1f58d831ac635dc2ca91a310221edc76082d3065900fe01780271a6a47146c185b7007e09041168d6319fa012c6c58e07101a1e743bb404b805e00f412090c905ea375a01fc0270c6a00bc8e2810b1b0600f469a81df03b615c42c78c95007e304c0258bc119f9012e0138d3513ca00bc01e81db0066071459d859d241a05941f2849300c62cc420d403f80ae05e4921828717c64892013c02f004e2e3401bc23d025d009e01380371aee05d45fc827d007d00de0178027025a07bc11f8d8304f633f41b7802f004e04b40f7823f1b0609ec67e803322e202ac5fc4027806600bc64a812d025e08ec11e823f0456358c5c68d8319fa07ac02991ab0f461e943b387f5006e009c6bb859500e1009e019802f009616d47568e0301ea009c622811b037500de0178d1b025e08f45c6822b19fa00cc8d5879f0f4e08fc11d85fb08260a44756843317f2023c01b825c807f0344609403785a600cc8d587a10f6e358c01791f305e631140a3832c806700cc017803f280600dc746403f806e304c69a80d317f100de0178037171a00fc0198d35017a2f3201fc201007e04bc69a403f8086024c1008b3b167a088c113820d1ac6360c67e85a9123e017c2e1926906220c3c7d985f1218a0f7c56680b0806f00bc1008037025e34d404981c5031600fc8e78d82807f080401e924300ae02142848b3b167a08941078d6319fa058c8778765077a462201bc02f006634d45e6828719fa083c07f4033840204ba017ccdf006e00bc01f8033171a015c046949522e902361008b3b167a26a46c18209043e035467e40338432081c019403f807e433c8ba808d27e22e32046c08d19fa325401b803f03f645d48678d35005e337c59d8b3d00524bdc3cf93971fc61e5c6bb8c4527da16846c581d105a60b6c6ab80b3034602d47ad91a906a637c2059c0bf033d023601b803f050e433a01fccdf007e2e34014802f006e0a0413e8cfd227246ac049879f0f2e4e5c6bb85a103a2040c66f803f171a00dc1408cfd235600bc13e9139272e1e943fa85bb1b1a35dc00882b91b06165c038c3d30bb100fe01b8057005e00fc6c1824b1352525201fc037007e358c080812d005e337c6c6839d046609f467e913903d2024c01c80b30f3e10cc3cb81231aed00be0388b8d005e00fc0388b8d093245d201fc12d06e500be01b8cdf1ac600bc10b8205006734d41408cfc805f00dc0388b8d1ac6040402b8cdf005e311401980f7021e02349f681d11b1616846bb83ef22f200fc04284b70966092c0ae408d806e0a1c0468cfc821f03dc66f802f188a00cc01b8071171a358c08080571afa18d46c18d7f0b2e16dc9f583130f321e6c18487750fea175c1e583cd1aee00fc2d883b51fe605e4255814501de043a07bccdf005e31140198515006e01c45c68d63020235f431a91390072062c07781171b0635fc2cb85b727d60c4c3cc879b06121dd43fa85d707960f347f58d77028a16c41da84ab021d00be6b18071171a04446c181210f2a045c0388b8d007600dc0808057050e05e467e80ef01ee355c707879f005e1eac2b441218222360c0388b8d006e358c66f879d022e0a1c0f48cfc822f433c096824b03dd044601b8071171a358c0808d7d19be165c2db866307d200be66f81d1005e159c5fc410180ae337c16988ab05c2002c622803b01ee05e40c59138811b337c3ca879d03d101c60468d351afa00dc08b827d19be00dc1408cfd040e00a468d9139012601c40888d63049204ba038d1ab0f461d9c2fd805300e211d42458100822f023469a8cdf005235f401b86351b0635fc2cb85b704420f542eb880f0f2e4fac09681ef04fa44e4126809319fa08c4081c1031ac5) (ReplayFast.packedGroup 6 0x7a015c021024e001c000800d00960c040158ed50a3500ae0008021009602fc0068127000e00ac04380368097004401cd0cf073245d201bc30b060209b4019c615148d00ae00080bf004200448679175012e003409380071fc60c2c180826d0c2a2502010c021000200ac9b980be805700040108029a9ca500c33f402180420004015906f008601b4158801f016a065481c80bf004a3054263808527724db46f28615005100ae010800104fe01b405f80251b1e47146c3865d0821008600094090037283c00bc09702a20092003c00105a602fc0038025002e44b43519408802f147469d867f04ea2c1401c91f119c5001e0088127000e433c8ba800d073207ca003c127002202fc1698ead000e078c8648573003649741688f0d002e2f349aa80b7019e49c4567401b85a6001c0f18571219200245829355038e09ac68782d91a1500268088051038e0b6413b8be8800f0b4c00380090086011c5e6901104ca16041688bd304ee15d2000c01b000200440938021001e00dc019400f83e6004c6a7400180360b4c01280011c5e49640078007002e3acc8b4829b0562326c3da914d0399000600d8b45168e0094169806b0a3a05a40a88adb0882000404a80991bfe03cc92484c3217d006e00d802b0096015402bc06b082600945a38b4502d2054456d843f0872110404a8ce31af236046ff87cd1ace06746c3868d1d350156025802b0036180c717827f00da382474d8d870772363a025c02b009638bc92c809d1a7653045ff404b805601ac8479061008610e481c8d3b182a036c6c0402b803600ac019c0330d1e008409380111bae13ec8a54033806601ac025843f08821d4470485ff083a1d1c13490d0809700cc0258e090bfe16bc9bb8aa9083a004403587510e8e434426f854901d610c456f8377031219bc041404b95d6021c4c040338042049c008804b006616bc9bb878900d60c14756819b046d00ce0198554809716bc9bb841d0042418c09b8011052900ae0108031024e004400d806b0096433401584411eb606c402a878900ae0c0c70e826680af16ac00983010da901560d4830a809700840938011003601ac3018e2f24b2012c2a48435087644ec0b7916500aa004c1858fcc80ab2b3c18183131e6203ea025d2590142004471791c90f8a37b43018021024e14d4025895d0f120c0c07981e08097049c3a681710321006e035854d0036004438a8037006a38bc92c8ded0f8a472405c4041824e375a01bc01f0067049c017c0211bad006e035854d00360da40d68386803701ac314835b006e0cd41be81ad006a104413d801b1c5e496400380a1005e0cf41c5402f9daa0cd4020802f15a6253a017c02f1276250c1c68918805f06b401a8ded03920cd42578025168e2d1467f803300b20c34861802e8083271c4e8813d06ce262201bc32900d618a401a82b104f6072471792590382010401b88e5041606349f98155134d0106a15813d17fd00de2a682df006e1b1c392403785be0a4c78d4035806a00dc01ec031193500de01a8037219a00448a14037806e00d4000803f007a0d540e586f9034e00e4012403f824e0084395403d806a00dc000832f1fc200fc01e89af168a09e201fc141134e0e9a01ec0011fc200d41978037087e18a44d7854d0a5614cc38b864309aa0c241ae8041007a4ba474c84e12072456a01ec6e902a6057c2e4831a806f052c01ac03d000200dc3ab8035219a07bca6e83fc806b00f401b875700961c5438c86290c4200044d7854d087210fc02a8035036e45ac588839704f100d63ab93e303de0a6c4d7916b007e129c89b80990aba4feca1c815101ce0c7c15c81bb07f6324453b803507ae472c575405584364feca1c8eeb20d900de4cc804b228610e401e80011b02015437a803680ab153439286c7006f10e41d38411006a033401b404ba81200f4000854d0eae1bcc39486cd0d8e26bc13791390132012c3ab403fa13e00fa025d16b015e427c266860f032d00f6313803c806f101c32a40018096017c737854d1e36015401b8057000202244cc4001a2862d1c0008b4506e644dc710851301f2073202fc04b006e1be437a940922861c5c85f8f5b05a10156830804b80ae012c313805480b70d7c8eb404ba19e015c02588d90d2e0152025d0cf00961a14030404b80b6202c025841080b7016c313869b219d016e02b8054806f015c0b9803700ab01543ab403780ae00dc4cc40578296017c38b805b00ae0154313854d22862d1c09884a301320544000405f80b6450c02d851f00ae052c02a84391b0210fc21c854d02624fec74e94c50082032426e903908c1016e0a5854d0e32004438a90cd03fe3f8c13340578296015c38c81270042353a02bc14b0c4e1044314800b228610e42178d8100ae00945a38b4502a2159c0ac8095268e11842e2830c80af095c02aced500ae01540d0405780aa4334867810d0ab21bcc710843903fe43340a881330346055a02ac6f30ab2002c0f792fd1c6e3fbc8ee865327ba0d240dc948d0e320a4c2538b7b04f1014e2b7857b0819012e3348026807f0b3c3a2403d80da433a01bc52902ce000c51540338a0e51ba017c9fb19c500a656e80c11385009e0138d89005205ec69a80bf005e363434180331826035c0698b8d192a2fe401c8037048a360c2ea81bb036e358c0aa8199044a)) (q (ReplayFast.packedGroup 6 0x2a240608baf21a5007e0008013005a133c0db801d002e007c24892f4803f000463d806d0eae328a00ec0010036004c0168469152a120c540847909122a2420390350021006e0008635002600b400b8a9d152a0074544864f15c21d5c2468001005a007c540853d0ac61fe43fe8835104218ec00d401f890247bc8b78516803b0004009802d099e26b454a86350991006e3388a9b0c221be478d401780020124009c00112b2005c0098922802f00040168f0b130e21bc05d80cd12e6005c4c2875508aa34ec0368ae0802f00040c2802d1e16005c09a897d10de02ec066897308f2027c42d86f900ea022413e828720d20b2c0b3836d23ee34ec698831f009e1d5c34a8078802f00049ff4013805a004c4c386ff12fa4a3c95386350749004e016897d024a1cb416e8001063e06643ab81b7002500560008007099d003e00694dd02cd002e3a486f31da6002c1ab4007802e1c1c016801112fa14ec0038135005a25f40078533035e02ec2a18014800f0004016897d091206ec0038c910eb21a0ca364017805a25f4000802d002200644c286f31eca2b8473388030fa2465409f86350ca2194c4b983bb12d20c640b3940b001a47741918ece802b4774006401380da4bca008c0010239003e0008f611dda3fba006c00100ed00260008998800f105c000c007002600440938031001a002400a800125de0d548bd86f921ca0284886801b00d6180c314800f0e3200fc00b801d02d6016c2f6835f0b8649b200ec4c10df647f408984310196032489d40178026005409380310002001c00690e5221a0d5405080168037004c01880150002001c00690e5221a0d540508127002245d400bcfe302a230aa00ac0070026049c0068011001200c4000875106aa1bfc82b83590366028400a80b51fc602bc0a8816120320c0413681f3008a119c3a386b5159e1b5c0ee82890cae18545558017054e27a200bc0b508723a6c6f9820303ee03244c48675124900560098031000e00340008127002200243a8905703660d548ba806b0c0625749bb8e9b02d616b437d4013802600f41be800722d2005c00380130f964182009c0070026502400980070035004e0e08015000e0074010801f0026180c13e8ef912ba3a6c18482b100024bbc00383c304be087401d815b073e06ca00fc015000e450c00a801d004209f401291110002001c78181b30046007c7c74025803a00041aa86031df23094011c313127e291445d8a4c8043001c8b4401d80d6001c00e8387062a00d200fc15b00490076000806b0a9a3abc003803506a20e1c79d800100d618a43108511000e00d413e86ab0db23c0c02681b28027004c00ac001002a0d5400e806b000e005401a9111070e359c6718d9105c6015a00ec0011d02005604b8fe3070e1d0c77c860300d610fc2208007002a3f347c784c5061204c200ac09700d60e1c13d8e2f039210bc3148015233603140b0926c802b139c29681088027001c8a14009861606440098038800f002401080151bde007c0008027003a00a4109802300221d44770917b0dfe112c1638007038a195c1fa920703b20eb2011c009004e00740148021042600740008def0cfe09f413f8ee122f6008c2258f511b0100a61aa8000804f0084a0180011d0200566a880148013000401080270022002484a8021005216cc013801f0996470c8658127007a30ac0d940298042009c0088009024e00040e280290056148477081a7003900ae0138127004200440048029000200f46f781c500561314a518e99022a44340d984e106e900266a88008805700ac0008021003e1012015c001007a42540d940298086011c00e8304804f008401385af0101009e0368028804342740088021008640e4a019234804300541a08000803b00541608000800f126c00340158012004489680248013009c00a8009159e3ab49c3931d07fe0efc0338307070d00260138021002a2b3c756800100124984893801d066a1b5c01540098cfe02fc09386d7001100ae0358069070e039411c4021802a2b3c013817306261ad430a80bf003b3ab493090911c121b6c1ff4015805619fc01580271d5a00040939011005e02fc00a82cb003a00cc4bf81d71e32132c22880212926047a019c0bf002a049c30a8aeb1c2e026a010c05105ca008413b8c34805f049c0008ee12496061a015c0271d5a0004035839524c2066c2a484c50f12132c012823906a9009e00f8335070e007c19a802f003e00045e68335004e0d446eb4027803e000437c8ead06b204a498e8acf1bc60efa010c0c300a100760198312800f007401380e917e9000600a897d0042010401b802b0096096c0038015024e00440008aef14c2151c532817d014e3ed45ed877f053e1ee458f8470806f00840038015024e00042588af115de26fc1f08a60800300840008015000e00da025c04320722c1404b857100de4732020c007002a00ac0008021002205ec5e680430082012c01bc74d15d600dc577404b979a02945308aef15e242a44df4041a072050428140378c2a02fa003c0010056007c010874b0022005400381d3009600ac010874b002a001ca018036800f001c3b04037800200ac01b86331ee2008400f8031024e00440ea81d305e60b0c02081f1089a09cc8b68e9f256606ca025cbcd207248d2020c17b06f100de010802b0082) (q (ReplayFast.packedGroup 5 0x2c0168003000a031c004800700022282004c0010016004c016800f124600240018841000a031c00c806304a60054006898705520d8c58e400f8002000c4208005018e002c00982a30a89002e0008005018e133c4d680031082004c4ac8f67153a046400486ef0a76006409c927901e60ccc78989a705760aac18e84f91b524d143fb87f90f72393c1a782710325002600080130006210429d8005018e00244ac84cf023223e40da850119364e4c9a287590ff201b47278c7504ee064a004c001000621040098005018e00b446393690fee37ac0458923259e001e0a7898680070004009800312b2001c46383830012248c005801115c2005c09f897308ee0afc40187d1287e1f7c0074017800200440018959000a031c4c3875705390046000800b000600244918959000a031c0368f65130e0d8c696400b8002000c1518958801300040018007118e256400280c70332174c17582a500222b82003c001000625640028013018e002418e853709f2001c49183611659001e0008013000a000c004831d09f214dc4ac80c7003204d41518b2d23960d8c18f8987000e4ae4031804f0a5100260008959000a031c7658a510a5201744c383631886335c19c81cf0019000e00080050026031c016853d000626b48338a9d001236a4897831d00162b82004c001002e00b400280c70026000c4d6853d20ce2a74379817d00321fe472790dd00123fbc02e86510ca60c7418c812a802f00040168005018e004c00189ad0a7a419c54e86f302fa006447c82eb0a0220e47288749208628b418e80fd10be3f842a58949098a16b4190401180021d240098005018e006400d802d002e261c491831d20ce36e429c800902fe1224008401b80020c9a00bc02d130e2654491401380022a82004c00105650016000800515c20a9c00940058002004c15184cf0012000400982a3099e005c0028fe10e0204ac54840058002004c1518959002e006c54080ad099e26b454a8019000a2a4427c812b20820b0474081071dc2098447c839303fa395a002c00100260a8c4ac801700362a0405686f9099e26b454a829b0c46028c24180bb279e03c407e88f909822944002871922ea07ec05b401b8002004c15186f9099e26b454a895900323c5c358801b063a05fc31186cf00220d3451684ff2086041402988f88037000400982a3099e2a544ac8019025636641c888f8802f000496340138002004c016801d150202a426781b7135a05dc54a853d0036005c54e8553105e32cc3fb80bb01822a2400f8757240e2c646558c9d080601f200fc06d016a2ec200ec001002600b426789ad02ee2a5429e801d003e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31113 : (runProg 6 (evenMask 217) (s31113,get4 s31113 0) p31113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h95 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R Z5403 u112 112),Z989,Z989⟩,⟨Z1889,Z7017,Z1889,Z1889⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z188 u72 72),Z4514,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1180 87),(R (R Z5765 u60 60) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2063,(R (R Z7342 u16 16) u64 64),Z2063,Z2063⟩,Z2873⟩,⟨⟨Z469,(R (R Z5026 u60 60) u124 124),Z469,Z469⟩,⟨(R Z1354 u94 94),(R Z6108 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z7569 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1670,(R (R Z6839 u30 30) u94 94),Z1670,Z1670⟩,⟨(R u113 Z2515 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z5604,Z1005,Z1005⟩,⟨Z1964,(R (R Z7187 u16 16) u64 64),Z1964,Z1964⟩,Z2768⟩,⟨⟨(R u65 Z237 65),(R (R Z4684 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1214 22),(R Z5791 u112 112),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7383 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2889⟩,⟨⟨(R Z507 u78 78),(R Z5069 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1424,(R (R Z6414 u30 30) u94 94),Z1424,Z1424⟩,⟨(R u109 Z2316 109),Z7633,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3205⟩,⟨⟨(R Z749 u16 16),Z5258,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1768,Z6906,Z1768,Z1768⟩,(R u49 Z2532 49),Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,(R (R Z5640 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1989,(R Z7256 u64 64),Z1989,Z1989⟩,Z2815⟩,⟨⟨(R u8 Z309 8),(R Z4913 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1281 91),(R (R (R Z5829 u60 60) u112 112) u124 124),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2204,Z7427,Z2204,Z2204⟩,(R Z2970 u60 60)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5125 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1456,(R (R Z6594 u30 30) u94 94),Z1456,Z1456⟩,⟨(R u45 Z2336 45),Z7674,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3260 u95 95)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5307 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R Z6930 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2604 113),Z3609⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4231,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2044,(R Z7310 u16 16),Z2044,Z2044⟩,Z2844⟩,⟨⟨(R u8 Z369 8),(R Z4986 u112 112),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1321,(R (R (R Z5854 u60 60) u112 112) u124 124),Z1321,Z1321⟩,⟨(R u107 Z2230 107),(R (R Z7459 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z605,(R (R (R Z5162 u60 60) u78 78) u124 124),Z605,Z605⟩,⟨Z1575,(R Z6775 u16 16),Z1575,Z1575⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7736 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3326⟩,⟨⟨Z933,Z5376,Z933,Z933⟩,⟨Z1867,Z6978,Z1867,Z1867⟩,Z2664,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z5407,Z993,Z993⟩,⟨(R u109 Z1924 109),(R Z7065 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z192 u72 72),(R (R Z4544 u60 60) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1187 87),(R (R Z5771 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2067 8),(R Z7358 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2877⟩,⟨⟨Z475,(R (R Z5039 u60 60) u124 124),Z475,Z475⟩,⟨(R Z1359 u94 94),(R Z6172 u16 16),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2277 107),Z7578,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u109 Z664 109),Z5195,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z6850 u30 30) u94 94),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2519 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z5610,Z1009,Z1009⟩,⟨Z1973,Z7216,Z1973,Z1973⟩,Z2777⟩,⟨⟨(R u8 Z262 8),(R (R Z4710 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1218 8),Z5803,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7394 u16 16) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z511 u78 78),(R Z5079 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1434 u27 27),(R Z6448 u64 64),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2322 109),Z7647,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z773 u95 95),Z5271,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1772,Z6915,Z1772,Z1772⟩,(R u113 Z2552 113),Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1033,(R Z5646 u112 112),Z1033,Z1033⟩,⟨Z1993,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1993,Z1993⟩,(R u87 Z2820 87)⟩,⟨⟨(R u87 Z343 87),(R Z4920 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1287,(R (R Z5836 u60 60) u124 124),Z1287,Z1287⟩,⟨(R u43 Z2212 43),(R Z7433 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2982⟩,⟨⟨(R Z586 u16 16),(R Z5141 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1481,Z6713,Z1481,Z1481⟩,⟨(R u109 Z2360 109),Z7679,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3292⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z6937 u30 30) u94 94),Z1833,Z1833⟩,(R u113 Z2616 113),Z3615⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4270,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u22 Z1098 22),(R (R Z5750 u60 60) u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2049,(R Z7316 u16 16),Z2049,Z2049⟩,Z2852⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5009 u60 60) u124 124),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1328 u30 30),Z5862,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2235 107),(R Z7488 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z612,(R (R (R Z5169 u60 60) u78 78) u124 124),Z612,Z612⟩,⟨(R (R Z1593 u23 23) u27 27),Z6781,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u49 Z2492 49),(R Z7762 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3384⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5381,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1875,(R (R Z6983 u30 30) u94 94),Z1875,Z1875⟩,Z2673,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,(R Z5411 u112 112),Z997,Z997⟩,⟨Z1939,(R (R Z7139 u30 30) u94 94),Z1939,Z1939⟩,Z2734⟩,⟨⟨(R u1 Z206 1),(R (R Z4580 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5776 u60 60) u124 124),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2078,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2078,Z2078⟩,Z2881⟩,⟨⟨Z488,(R (R Z5051 u60 60) u124 124),Z488,Z488⟩,⟨(R u91 Z1395 91),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2301 45),Z7595,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5205 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1020,(R Z5620 u112 112),Z1020,Z1020⟩,⟨Z1981,Z7227,Z1981,Z1981⟩,(R Z2785 u86 86)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4726 u60 60) u124 124),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u87 Z1232 87),(R (R Z5811 u60 60) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2178,(R (R Z7402 u30 30) u94 94),Z2178,Z2178⟩,Z2946⟩,⟨⟨(R u43 Z521 43),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1441 91),(R (R (R Z6572 u30 30) u94 94) u95 95),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2326 109),(R (R Z7654 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z809,(R (R Z5282 u60 60) u124 124),Z809,Z809⟩,⟨Z1777,(R Z6920 u16 16),Z1777,Z1777⟩,(R u113 Z2556 113),Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4109 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1037,Z5710,Z1037,Z1037⟩,⟨Z2017,(R Z7297 u16 16),Z2017,Z2017⟩,(R u87 Z2828 87)⟩,⟨⟨(R u8 Z354 8),(R (R Z4934 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1305,Z5841,Z1305,Z1305⟩,⟨(R u43 Z2221 43),(R (R Z7444 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2992⟩,⟨⟨(R Z591 u16 16),(R Z5149 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1509,Z6736,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7693,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z907,Z5351,Z907,Z907⟩,⟨Z1852,Z6959,Z1852,Z1852⟩,Z2647,Z3619⟩⟩,⟨⟨⟨Z165,Z4429,Z165,Z165⟩,⟨(R u22 Z1105 22),Z5754,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2054,(R Z7328 u16 16),Z2054,Z2054⟩,(R Z2864 u64 64)⟩,⟨⟨(R u1 Z414 1),Z5014,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1337,(R (R (R Z5867 u60 60) u112 112) u124 124),Z1337,Z1337⟩,⟨(R u107 Z2239 107),Z7508,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z616,(R Z5174 u78 78),Z616,Z616⟩,⟨Z1630,Z6794,Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3399⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z5393,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1880,(R (R (R Z7001 u30 30) u94 94) u95 95),Z1880,Z1880⟩,(R Z2678 u124 124),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R (R Z5416 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1955,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1955,Z1955⟩,(R u22 Z2754 22)⟩,⟨⟨(R u65 Z227 65),Z4586,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5783 u60 60) u124 124),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,Z2885⟩,⟨⟨Z500,(R Z5060 u78 78),Z500,Z500⟩,⟨(R u91 Z1410 91),(R (R Z6289 u16 16) u64 64),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2312 45),(R (R Z7600 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3195⟩,⟨⟨Z724,Z5241,Z724,Z724⟩,⟨Z1731,Z6895,Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z7839 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1024,(R Z5633 u112 112),Z1024,Z1024⟩,⟨Z1985,Z7236,Z1985,Z1985⟩,Z2801⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4908 u78 78),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5819,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2200,(R (R Z7414 u30 30) u94 94),Z2200,Z2200⟩,Z2964⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5120 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1447 91),(R (R Z6584 u30 30) u94 94),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 Z2331 45),(R (R Z7658 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3238⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z5300 u60 60) u124 124),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1784,(R Z6926 u16 16),Z1784,Z1784⟩,(R u49 Z2579 49),Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4170 u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1041,(R (R Z5722 u60 60) u124 124),Z1041,Z1041⟩,⟨Z2032,(R Z7303 u16 16),Z2032,Z2032⟩,Z2834⟩,⟨⟨(R u8 Z360 8),Z4942,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1311,(R Z5845 u112 112),Z1311,Z1311⟩,⟨(R u107 Z2226 107),(R (R Z7454 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z599,(R (R (R Z5154 u60 60) u78 78) u124 124),Z599,Z599⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z6767 u16 16),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7703 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z929,Z5372,Z929,Z929⟩,⟨Z1859,Z6972,Z1859,Z1859⟩,(R Z2652 u60 60),Z3637⟩⟩,⟨⟨⟨Z181,(R Z4452 u112 112),Z181,Z181⟩,⟨(R u22 Z1114 22),(R (R Z5758 u60 60) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u8 Z2058 8),(R Z7336 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2868⟩,⟨⟨(R u65 Z449 65),(R (R Z5018 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1347,(R (R Z5996 u30 30) u94 94),Z1347,Z1347⟩,⟨(R u43 Z2243 43),(R (R Z7533 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6805 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3433⟩,⟨⟨(R u91 Z971 91),(R Z5398 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1885,(R (R Z7005 u30 30) u94 94),Z1885,Z1885⟩,(R u49 Z2688 49),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z5404,Z990,Z990⟩,⟨Z1890,(R Z7026 u64 64),Z1890,Z1890⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z189 u72 72),Z4522,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1181 87),Z5768,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u8 Z2064 8),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2874⟩,⟨⟨Z470,Z5032,Z470,Z470⟩,⟨(R Z1355 u94 94),Z6120,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2251 43),Z7572,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z659 109),(R Z5189 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1671,Z6843,Z1671,Z1671⟩,⟨(R u113 Z2516 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1006,(R (R Z5605 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1965,(R (R Z7193 u30 30) u94 94),Z1965,Z1965⟩,Z2771⟩,⟨⟨(R u65 Z239 65),(R Z4694 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5792,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7387 u16 16) u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2893⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5070 u60 60) u78 78) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1425,(R (R Z6416 u30 30) u94 94),Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R (R Z7634 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3206 u94 94)⟩,⟨⟨Z752,(R (R Z5265 u60 60) u124 124),Z752,Z752⟩,⟨Z1769,Z6907,Z1769,Z1769⟩,(R u113 Z2549 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R Z5643 u112 112),Z1030,Z1030⟩,⟨Z1990,(R (R (R Z7257 u30 30) u94 94) u95 95),Z1990,Z1990⟩,(R u87 Z2817 87)⟩,⟨⟨(R Z326 u23 23),(R Z4915 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u91 Z1283 91),(R Z5830 u112 112),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2205,Z7429,Z2205,Z2205⟩,(R Z2972 u60 60)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5126 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1465 u124 124),(R (R Z6596 u30 30) u94 94),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2337 45),Z7675,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3261 u95 95)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5310 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z6931 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2605 113),Z3612⟩⟩,⟨⟨⟨Z139,(R (R Z4241 u60 60) u124 124),Z139,Z139⟩,⟨Z1088,(R Z5745 u112 112),Z1088,Z1088⟩,⟨Z2046,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2046,Z2046⟩,Z2846⟩,⟨⟨(R u8 Z372 8),(R (R Z4988 u60 60) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1322,(R (R Z5857 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u107 Z2232 107),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z608,(R Z5165 u78 78),Z608,Z608⟩,⟨Z1576,(R Z6776 u16 16),Z1576,Z1576⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7737 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3328⟩,⟨⟨(R Z934 u86 86),(R Z5377 u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1869,Z6980,Z1869,Z1869⟩,Z2666,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z994,(R Z5408 u112 112),Z994,Z994⟩,⟨(R u109 Z1925 109),(R (R Z7109 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z193 u72 72),Z4566,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1190 87),Z5773,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2068 8),(R (R Z7361 u16 16) u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2878⟩,⟨⟨Z478,Z5040,Z478,Z478⟩,⟨(R u91 Z1388 91),(R (R Z6198 u30 30) u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7579 u30 30) u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z665 u78 78),Z5197,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z6851 u30 30) u94 94),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u113 Z2520 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,(R Z5612 u112 112),Z1016,Z1016⟩,⟨Z1975,Z7217,Z1975,Z1975⟩,(R Z2782 u86 86)⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R Z4712 u60 60) u124 124),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1219,(R (R Z5804 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2155,(R (R Z7396 u16 16) u64 64),Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,(R Z5080 u78 78),Z512,Z512⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z6458 u30 30) u94 94),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u109 Z2323 109),Z7650,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z774 u95 95),Z5273,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1773,(R Z6917 u16 16),Z1773,Z1773⟩,(R u113 Z2553 113),Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,(R (R Z5647 u60 60) u124 124),Z1034,Z1034⟩,⟨Z1994,Z7280,Z1994,Z1994⟩,Z2821⟩,⟨⟨(R u87 Z345 87),Z4924,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1292 91),(R Z5838 u112 112),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2213 43),Z7434,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2989⟩,⟨⟨(R Z587 u16 16),(R Z5142 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1489 u30 30),(R Z6715 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2361 109),Z7682,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3294⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5347 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z6939,Z1837,Z1837⟩,(R u113 Z2617 113),Z3616⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4278,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u22 Z1099 22),(R (R Z5751 u60 60) u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2050,(R (R Z7319 u16 16) u64 64),Z2050,Z2050⟩,Z2853⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5010,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1333 u30 30),(R (R (R Z5863 u60 60) u112 112) u124 124),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2236 107),Z7502,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3105⟩,⟨⟨Z613,(R Z5170 u78 78),Z613,Z613⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z6784 u30 30) u94 94),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u49 Z2496 49),(R Z7768 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3392⟩,⟨⟨(R Z959 u23 23),(R Z5385 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,Z6990,Z1876,Z1876⟩,(R Z2675 u124 124),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,(R (R Z5412 u60 60) u124 124),Z998,Z998⟩,⟨Z1943,(R (R Z7141 u30 30) u94 94),Z1943,Z1943⟩,Z2748⟩,⟨⟨(R u65 Z221 65),Z4581,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1197 87),(R Z5779 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2081,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2081,Z2081⟩,Z2882⟩,⟨⟨Z489,(R (R Z5054 u60 60) u124 124),Z489,Z489⟩,⟨(R (R u91 Z1407 91) u95 95),(R (R (R Z6260 u16 16) u30 30) u94 94),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u45 Z2309 45),(R (R (R Z7597 u30 30) u94 94) u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3185⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5206,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6877 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z7833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1021,(R (R Z5622 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1982,Z7228,Z1982,Z1982⟩,(R Z2786 u86 86)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4728 u60 60) u124 124),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u87 Z1234 87),(R (R Z5814 u60 60) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2195,Z7406,Z2195,Z2195⟩,Z2952⟩,⟨⟨(R u107 Z542 107),(R Z5117 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1442 91),(R (R Z6574 u30 30) u94 94),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2327 109),(R (R Z7655 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),(R (R Z5289 u60 60) u124 124),(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨Z1780,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1780,Z1780⟩,(R u113 Z2557 113),Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4111 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R Z5712 u112 112),Z1038,Z1038⟩,⟨Z2018,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2018,Z2018⟩,(R u87 Z2831 87)⟩,⟨⟨(R u8 Z356 8),Z4935,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1307,Z5842,Z1307,Z1307⟩,⟨(R u43 Z2222 43),Z7448,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2993 u124 124)⟩,⟨⟨Z592,(R Z5150 u78 78),Z592,Z592⟩,⟨Z1510,(R (R Z6739 u30 30) u94 94),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7696 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3312 u124 124)⟩,⟨⟨Z923,Z5363,Z923,Z923⟩,⟨Z1853,(R (R Z6962 u30 30) u94 94),Z1853,Z1853⟩,(R Z2649 u60 60),Z3620⟩⟩,⟨⟨⟨Z175,Z4430,Z175,Z175⟩,⟨(R u22 Z1107 22),Z5755,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2055,(R Z7333 u16 16),Z2055,Z2055⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z434 65),Z5015,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5869 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u107 Z2240 107),(R (R Z7522 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z617,(R (R (R Z5175 u60 60) u78 78) u124 124),Z617,Z617⟩,⟨(R (R Z1646 u16 16) u30 30),Z6796,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2508 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3413⟩,⟨⟨(R u87 Z968 87),(R (R Z5394 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1881,(R (R Z7002 u30 30) u94 94),Z1881,Z1881⟩,(R Z2679 u124 124),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,Z5600,Z1002,Z1002⟩,⟨Z1956,(R (R Z7180 u16 16) u95 95),Z1956,Z1956⟩,Z2755⟩,⟨⟨(R u65 Z231 65),(R (R Z4640 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,(R (R Z5786 u60 60) u124 124),Z1201,Z1201⟩,⟨(R (R Z2099 u72 72) u112 112),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,Z2886⟩,⟨⟨Z501,(R Z5063 u78 78),Z501,Z501⟩,⟨(R (R u91 Z1411 91) u95 95),(R (R Z6314 u30 30) u94 94),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u109 Z2313 109),(R (R Z7601 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3196⟩,⟨⟨(R Z746 u16 16),(R Z5242 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,(R Z6901 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z7841 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1026,Z5634,Z1026,Z1026⟩,⟨Z1986,(R (R Z7239 u30 30) u94 94),Z1986,Z1986⟩,Z2804⟩,⟨⟨Z300,(R Z4910 u78 78),Z300,Z300⟩,⟨Z1254,(R (R Z5820 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2201,Z7419,Z2201,Z2201⟩,Z2965⟩,⟨⟨(R u107 Z551 107),(R (R Z5122 u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1450,(R (R Z6586 u30 30) u94 94),Z1450,Z1450⟩,⟨(R u45 Z2332 45),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3239⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),Z5301,(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨(R u43 Z1789 43),(R Z6927 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2588 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R (R Z5729 u60 60) u124 124),Z1042,Z1042⟩,⟨Z2038,(R Z7304 u16 16),Z2038,Z2038⟩,Z2840⟩,⟨⟨(R u8 Z363 8),(R Z4947 u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1315,(R (R Z5847 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u107 Z2227 107),(R (R Z7455 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2997⟩,⟨⟨Z602,(R Z5157 u78 78),Z602,Z602⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z6769 u16 16),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3319⟩,⟨⟨(R Z930 u86 86),Z5373,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1862,(R (R Z6973 u30 30) u94 94),Z1862,Z1862⟩,(R Z2653 u60 60),Z3639⟩⟩,⟨⟨⟨Z182,(R (R Z4457 u60 60) u124 124),Z182,Z182⟩,⟨(R u87 Z1175 87),Z5761,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u8 Z2059 8),(R Z7337 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2870⟩,⟨⟨Z455,Z5019,Z455,Z455⟩,⟨Z1348,Z6054,Z1348,Z1348⟩,⟨(R u43 Z2244 43),(R (R Z7534 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z627 45),(R (R Z5183 u78 78) u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6819,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z5399,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1886,(R (R Z7006 u30 30) u94 94),Z1886,Z1886⟩,(R u49 Z2694 49),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z5405 u60 60) u124 124),Z991,Z991⟩,⟨(R u45 Z1892 45),(R Z7033 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z190 u72 72),(R Z4534 u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1184 87),(R Z5769 u112 112),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u8 Z2065 8),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2875⟩,⟨⟨Z471,(R (R Z5033 u60 60) u124 124),Z471,Z471⟩,⟨(R Z1356 u94 94),(R (R Z6136 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2270 107),Z7574,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3153⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1672 u94 94) u95 95),(R Z6847 u64 64),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u113 Z2517 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1007,Z5607,Z1007,Z1007⟩,⟨Z1967,Z7195,Z1967,Z1967⟩,Z2772⟩,⟨⟨Z247,(R (R (R Z4698 u60 60) u112 112) u124 124),Z247,Z247⟩,⟨(R u22 Z1216 22),Z5796,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z509,(R Z5075 u78 78),Z509,Z509⟩,⟨Z1427,Z6428,Z1427,Z1427⟩,⟨(R u109 Z2320 109),Z7641,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3207 u94 94)⟩,⟨⟨Z755,Z5266,Z755,Z755⟩,⟨Z1770,(R (R Z6908 u30 30) u94 94),Z1770,Z1770⟩,(R u113 Z2550 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1031,Z1031⟩,⟨Z1991,(R (R Z7261 u30 30) u94 94),Z1991,Z1991⟩,Z2818⟩,⟨⟨(R u87 Z340 87),(R Z4917 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1284 91),(R (R Z5832 u60 60) u124 124),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2206,Z7430,Z2206,Z2206⟩,Z2978⟩,⟨⟨Z565,(R Z5138 u78 78),Z565,Z565⟩,⟨Z1466,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1466,Z1466⟩,⟨(R u45 Z2338 45),(R Z7677 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3262 u95 95)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5311 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),Z6933,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2613 113),Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z4242 u60 60) u124 124),Z141,Z141⟩,⟨(R Z1093 u86 86),(R Z5746 u112 112),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2047,(R Z7314 u16 16),Z2047,Z2047⟩,Z2847⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5006,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1323,(R (R Z5860 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u107 Z2233 107),(R Z7478 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z609,(R (R Z5167 u78 78) u112 112),Z609,Z609⟩,⟨Z1582,(R (R Z6778 u16 16) u64 64),Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7739 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3339⟩,⟨⟨Z936,Z5378,Z936,Z936⟩,⟨Z1870,(R Z6981 u64 64),Z1870,Z1870⟩,Z2667,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,(R (R (R Z5409 u60 60) u112 112) u124 124),Z995,Z995⟩,⟨(R u109 Z1930 109),Z7112,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z195 1),(R Z4570 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1193 87),(R Z5774 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2069 8),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2879⟩,⟨⟨Z480,(R (R Z5044 u60 60) u124 124),Z480,Z480⟩,⟨(R u91 Z1390 91),(R (R Z6200 u30 30) u94 94),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2299 45),Z7586,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5198,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1676 u95 95),(R (R Z6852 u30 30) u94 94),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u113 Z2521 113),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R (R Z5614 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1976,(R (R Z7218 u30 30) u94 94),Z1976,Z1976⟩,(R Z2783 u86 86)⟩,⟨⟨(R u22 Z267 22),(R (R Z4722 u60 60) u124 124),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u8 Z1220 8),(R Z5807 u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2175,Z7399,Z2175,Z2175⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z516 43),(R Z5081 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z6460 u30 30) u94 94),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2324 109),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨(R Z775 u95 95),(R (R Z5274 u60 60) u124 124),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1774,(R Z6918 u16 16),Z1774,Z1774⟩,(R u113 Z2554 113),Z3560⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,⟨Z1035,(R (R Z5650 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1995,(R Z7293 u16 16),Z1995,Z1995⟩,(R u87 Z2822 87)⟩,⟨⟨(R u87 Z346 87),Z4927,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1293 91),Z5839,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2214 43),(R (R Z7435 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2990⟩,⟨⟨(R Z588 u16 16),(R (R Z5143 u78 78) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1490 u30 30),Z6719,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2363 109),Z7683,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3299⟩,⟨⟨Z883,(R (R Z5349 u60 60) u124 124),Z883,Z883⟩,⟨Z1849,Z6942,Z1849,Z1849⟩,Z2626,Z3617⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4294 u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u22 Z1101 22),Z5752,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2051,(R Z7320 u16 16),Z2051,Z2051⟩,Z2856⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5012,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1335,(R Z5864 u112 112),Z1335,Z1335⟩,⟨(R u107 Z2237 107),(R (R Z7503 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z614,(R Z5171 u78 78),Z614,Z614⟩,⟨(R (R Z1598 u23 23) u27 27),Z6788,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2505 49),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3393⟩,⟨⟨(R Z960 u27 27),Z5386,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1877,(R (R Z6992 u30 30) u94 94),Z1877,Z1877⟩,(R Z2676 u124 124),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z5413,Z999,Z999⟩,⟨Z1946,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1946,Z1946⟩,(R u22 Z2749 22)⟩,⟨⟨(R u65 Z225 65),Z4582,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R (R Z5780 u60 60) u112 112) u124 124),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2087,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2087,Z2087⟩,Z2883⟩,⟨⟨Z495,(R (R Z5055 u60 60) u124 124),Z495,Z495⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z6266 u16 16),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u45 Z2310 45),(R (R Z7598 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3186⟩,⟨⟨(R Z696 u30 30),Z5207,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6889,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z7834,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1022,Z5625,Z1022,Z1022⟩,⟨Z1983,(R (R Z7229 u30 30) u94 94),Z1983,Z1983⟩,Z2787⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4904 u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u87 Z1236 87),(R (R Z5815 u60 60) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2197,(R Z7410 u64 64),Z2197,Z2197⟩,Z2953⟩,⟨⟨(R u107 Z545 107),(R Z5118 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1444 91),(R (R Z6576 u30 30) u94 94),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2328 109),(R (R Z7656 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z5295 u60 60) u124 124),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1781,(R (R Z6924 u16 16) u95 95),Z1781,Z1781⟩,(R u113 Z2558 113),Z3583⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4112 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,(R (R Z5714 u60 60) u124 124),Z1039,Z1039⟩,⟨Z2020,(R Z7300 u16 16),Z2020,Z2020⟩,(R u87 Z2832 87)⟩,⟨⟨(R u8 Z357 8),Z4939,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1309,(R Z5843 u112 112),Z1309,Z1309⟩,⟨(R u43 Z2223 43),(R Z7452 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2994 u124 124)⟩,⟨⟨Z596,(R Z5151 u78 78),Z596,Z596⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z6755 u30 30) u94 94),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7697 u30 30) u94 94) u95 95),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z924,(R Z5368 u112 112),Z924,Z924⟩,⟨Z1856,Z6967,Z1856,Z1856⟩,(R Z2650 u60 60),Z3632⟩⟩,⟨⟨⟨Z176,Z4431,Z176,Z176⟩,⟨(R u22 Z1108 22),(R Z5756 u112 112),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u8 Z2056 8),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z5016 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,(R (R Z5870 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u107 Z2241 107),Z7526,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z618,(R Z5177 u78 78),Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6797 u30 30) u94 94),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3417⟩,⟨⟨(R u87 Z969 87),Z5395,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1882,(R (R Z7003 u30 30) u94 94),Z1882,Z1882⟩,(R Z2680 u124 124),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z5601,Z1003,Z1003⟩,⟨Z1959,(R Z7183 u16 16),Z1959,Z1959⟩,Z2762⟩,⟨⟨(R u65 Z232 65),(R (R Z4662 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1212 22),(R (R Z5787 u60 60) u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R (R Z7376 u16 16) u64 64) u95 95),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,Z2887⟩,⟨⟨Z505,(R Z5066 u78 78),Z505,Z505⟩,⟨(R (R u91 Z1412 91) u95 95),(R (R Z6316 u30 30) u94 94),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u109 Z2314 109),(R (R Z7603 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3198⟩,⟨⟨(R Z747 u16 16),(R (R Z5244 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,Z6902,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z7843,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,(R (R Z5635 u60 60) u124 124),Z1027,Z1027⟩,⟨Z1987,(R Z7247 u64 64),Z1987,Z1987⟩,(R Z2809 u23 23)⟩,⟨⟨(R u8 Z302 8),(R Z4911 u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1276 u27 27),(R (R Z5825 u60 60) u124 124),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2202,Z7424,Z2202,Z2202⟩,(R Z2968 u60 60)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5123 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1451,(R (R Z6588 u30 30) u94 94),Z1451,Z1451⟩,⟨(R u45 Z2333 45),Z7669,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3248⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5303 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6928 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2602 113),Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1068 u23 23),(R (R Z5735 u60 60) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2041,(R (R Z7306 u16 16) u64 64),Z2041,Z2041⟩,Z2841⟩,⟨⟨(R u8 Z365 8),(R (R Z4949 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1316,(R (R Z5850 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u107 Z2228 107),(R (R Z7456 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2998 u124 124)⟩,⟨⟨Z603,(R Z5158 u78 78),Z603,Z603⟩,⟨(R Z1517 u94 94),(R (R (R Z6770 u16 16) u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2456 u64 64),(R Z7732 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3321⟩,⟨⟨(R Z931 u86 86),Z5374,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1863,Z6975,Z1863,Z1863⟩,(R Z2654 u60 60),Z3641⟩⟩,⟨⟨⟨Z183,(R (R Z4458 u60 60) u124 124),Z183,Z183⟩,⟨(R u87 Z1177 87),(R Z5763 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2060,(R Z7338 u16 16),Z2060,Z2060⟩,Z2871⟩,⟨⟨Z459,(R Z5024 u112 112),Z459,Z459⟩,⟨Z1349,(R (R Z6066 u30 30) u94 94),Z1349,Z1349⟩,⟨(R u43 Z2246 43),(R (R Z7535 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z628 45),(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1668,(R (R Z6820 u30 30) u94 94),Z1668,Z1668⟩,⟨(R u113 Z2513 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3439⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z5400 u60 60) u124 124),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1887,(R (R Z7007 u30 30) u94 94),Z1887,Z1887⟩,(R u113 Z2708 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z5406,Z992,Z992⟩,⟨(R u109 Z1918 109),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z191,(R (R Z4542 u60 60) u124 124),Z191,Z191⟩,⟨(R u87 Z1186 87),Z5770,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2066,(R Z7357 u16 16),Z2066,Z2066⟩,Z2876⟩,⟨⟨Z472,Z5038,Z472,Z472⟩,⟨(R Z1358 u94 94),(R Z6170 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7577 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3158⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z6849 u30 30) u94 94),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2518 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z5609,Z1008,Z1008⟩,⟨Z1972,(R Z7201 u64 64),Z1972,Z1972⟩,Z2774⟩,⟨⟨(R u22 (R u8 Z261 8) 22),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u22 (R u8 Z261 8) 22),(R u22 (R u8 Z261 8) 22)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5798,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7391 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z510 u78 78),(R Z5078 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1430,Z6440,Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R (R Z7643 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3208 u94 94)⟩,⟨⟨Z772,Z5270,Z772,Z772⟩,⟨Z1771,Z6910,Z1771,Z1771⟩,(R u113 Z2551 113),Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5645 u112 112),Z1032,Z1032⟩,⟨Z1992,(R (R Z7263 u30 30) u94 94),Z1992,Z1992⟩,Z2819⟩,⟨⟨(R u87 Z342 87),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1286,(R (R Z5835 u60 60) u124 124),Z1286,Z1286⟩,⟨(R u43 Z2210 43),Z7431,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2979⟩,⟨⟨Z579,(R Z5140 u78 78),Z579,Z579⟩,⟨Z1477,(R (R (R Z6600 u30 30) u64 64) u94 94),Z1477,Z1477⟩,⟨(R u45 Z2339 45),Z7678,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5341,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),Z6934,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2614 113),Z3614⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4244 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u22 Z1096 22),(R (R Z5747 u60 60) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2048,(R Z7315 u16 16),Z2048,Z2048⟩,Z2850⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5008,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1327,(R (R Z5861 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u107 Z2234 107),(R Z7482 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z610,(R Z5168 u78 78),Z610,Z610⟩,⟨Z1588,Z6779,Z1588,Z1588⟩,⟨(R u49 Z2490 49),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5379 u60 60) u124 124),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1873,Z6982,Z1873,Z1873⟩,Z2670,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,(R Z5410 u112 112),Z996,Z996⟩,⟨(R u109 Z1931 109),Z7114,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2731⟩,⟨⟨(R u1 Z200 1),(R (R Z4578 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5775,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2076,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2076,Z2076⟩,Z2880⟩,⟨⟨Z483,(R (R (R Z5048 u60 60) u112 112) u124 124),Z483,Z483⟩,⟨(R u91 Z1394 91),(R Z6244 u16 16),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2300 45),(R (R Z7588 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z693 u16 16),(R Z5203 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6854 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R (R (R Z7795 u30 30) u64 64) u94 94),Z2522,Z2522⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z5618,Z1019,Z1019⟩,⟨Z1979,Z7225,Z1979,Z1979⟩,(R Z2784 u86 86)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4724 u60 60) u124 124),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u8 Z1221 8),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2177,Z7401,Z2177,Z2177⟩,Z2942⟩,⟨⟨(R u43 Z519 43),(R (R Z5083 u78 78) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1440 91),(R (R Z6536 u30 30) u94 94),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2325 109),(R (R Z7653 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3226⟩,⟨⟨(R Z776 u95 95),Z5276,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1775,(R Z6919 u16 16),Z1775,Z1775⟩,(R u113 Z2555 113),Z3564⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,⟨Z1036,(R (R Z5651 u60 60) u124 124),Z1036,Z1036⟩,⟨Z2006,(R Z7295 u16 16),Z2006,Z2006⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z348 u72 72),Z4931,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1296 91),(R (R Z5840 u60 60) u124 124),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2216 43),(R Z7443 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2991⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5145 u60 60) u78 78) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z6722 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7688 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3305⟩,⟨⟨(R u22 Z894 22),Z5350,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1850,(R (R Z6950 u30 30) u94 94),Z1850,Z1850⟩,Z2628,Z3618⟩⟩,⟨⟨⟨Z161,(R (R Z4304 u60 60) u124 124),Z161,Z161⟩,⟨(R u22 Z1102 22),Z5753,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u8 Z2053 8),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2859⟩,⟨⟨Z406,Z5013,Z406,Z406⟩,⟨Z1336,(R (R (R Z5866 u60 60) u112 112) u124 124),Z1336,Z1336⟩,⟨(R u107 Z2238 107),Z7507,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z615,(R (R Z5173 u78 78) u112 112),Z615,Z615⟩,⟨Z1625,(R Z6792 u64 64),Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5392 u112 112),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1879,Z6999,Z1879,Z1879⟩,Z2677,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,(R (R Z5415 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1953,Z7159,Z1953,Z1953⟩,(R u22 Z2750 22)⟩,⟨⟨(R u65 Z226 65),Z4583,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5781 u112 112),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R Z2096 u112 112),(R (R (R Z7367 u16 16) u30 30) u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2884⟩,⟨⟨Z499,(R Z5057 u78 78),Z499,Z499⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z6286 u16 16),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u45 Z2311 45),(R (R Z7599 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3189⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5236,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6892 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z7837,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5629 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1984,Z7234,Z1984,Z1984⟩,Z2795⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4905 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1245,(R Z5818 u112 112),Z1245,Z1245⟩,⟨Z2198,Z7411,Z2198,Z2198⟩,Z2956⟩,⟨⟨(R u107 Z547 107),(R Z5119 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1445 91),(R (R Z6580 u30 30) u94 94),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2330 45),(R (R Z7657 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R Z5298 u112 112),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨Z1782,(R Z6925 u16 16),Z1782,Z1782⟩,(R u49 Z2576 49),Z3585⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4140 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1040,Z5716,Z1040,Z1040⟩,⟨Z2021,(R Z7302 u16 16),Z2021,Z2021⟩,(R u87 Z2833 87)⟩,⟨⟨(R u8 Z359 8),Z4941,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1310,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1310,Z1310⟩,⟨(R u43 Z2224 43),(R (R (R Z7453 u30 30) u94 94) u95 95),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2995 u124 124)⟩,⟨⟨Z597,(R Z5153 u78 78),Z597,Z597⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z6764 u16 16),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7701 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z925,(R (R Z5370 u60 60) u124 124),Z925,Z925⟩,⟨Z1858,(R Z6970 u64 64),Z1858,Z1858⟩,Z2651,Z3633⟩⟩,⟨⟨⟨Z177,(R Z4450 u112 112),Z177,Z177⟩,⟨(R u22 Z1111 22),Z5757,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2057,(R (R Z7335 u16 16) u95 95),Z2057,Z2057⟩,Z2867⟩,⟨⟨(R u65 Z440 65),Z5017,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5872 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2242,(R Z7530 u64 64),Z2242,Z2242⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z622 45),(R Z5179 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6801,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3418⟩,⟨⟨(R u91 Z970 91),Z5397,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1884,(R (R Z7004 u30 30) u94 94),Z1884,Z1884⟩,(R u49 Z2682 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R Z5603 u112 112),Z1004,Z1004⟩,⟨Z1962,(R Z7184 u16 16),Z1962,Z1962⟩,Z2763⟩,⟨⟨(R u65 Z233 65),(R (R Z4664 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5789,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R (R Z2101 u72 72) u112 112),(R (R Z7382 u16 16) u64 64),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,Z2888⟩,⟨⟨(R Z506 u78 78),(R Z5067 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1413,(R (R Z6368 u30 30) u94 94),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3201⟩,⟨⟨(R Z748 u16 16),Z5245,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,Z6905,Z1756,Z1756⟩,(R u49 Z2531 49),Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,Z5636,Z1028,Z1028⟩,⟨Z1988,(R (R Z7248 u30 30) u94 94),Z1988,Z1988⟩,(R Z2810 u23 23)⟩,⟨⟨(R u8 Z305 8),(R Z4912 u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1278 u27 27),(R Z5828 u112 112),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2203,(R (R Z7425 u30 30) u94 94),Z2203,Z2203⟩,(R Z2969 u60 60)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1453,(R (R Z6592 u30 30) u94 94),Z1453,Z1453⟩,⟨(R u45 Z2335 45),Z7673,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R Z6929 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2603 113),Z3608⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4229,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1082 87),(R (R Z5740 u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2043,(R Z7308 u16 16),Z2043,Z2043⟩,Z2843⟩,⟨⟨(R u8 Z366 8),Z4981,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1317,(R (R Z5851 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u107 Z2229 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2999⟩,⟨⟨Z604,(R Z5161 u78 78),Z604,Z604⟩,⟨(R Z1518 u95 95),(R Z6774 u16 16),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R Z2457 u16 16),(R (R (R Z7733 u30 30) u94 94) u95 95),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3325⟩,⟨⟨(R Z932 u86 86),Z5375,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1866,Z6976,Z1866,Z1866⟩,Z2660,Z3654⟩⟩,⟨⟨⟨Z187,(R (R Z4460 u60 60) u124 124),Z187,Z187⟩,⟨(R u87 Z1178 87),Z5764,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u8 Z2062 8),(R Z7339 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2872⟩,⟨⟨Z460,Z5025,Z460,Z460⟩,⟨Z1353,(R (R Z6068 u30 30) u94 94),Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z5185 u78 78) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1669,Z6824,Z1669,Z1669⟩,⟨(R u113 Z2514 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3451⟩,⟨⟨(R u91 Z982 91),Z5401,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1888,(R (R (R Z7008 u30 30) u64 64) u94 94),Z1888,Z1888⟩,(R u113 Z2712 113),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31113 ok31113)
