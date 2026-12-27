import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s13659 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 96768029491236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128107132035269) (lf 136905708437720) (lf 136347495694364)) (node (lf 14027202701) (lf 1098999269854716100) (lf 3522881) (lf 7379472340983537303592)) (node (lf 2751766537) (lf 15369543845) (lf 13087014940) (lf 9298059832039456702516)) (node (lf 133052988022946) (lf 140203773485263) (lf 1117005970372755534) (lf 1117009263874277460))) (node (node (node (lf 10000343173) (lf 96768432144426) (lf 10000343173) (lf 10000343173)) (lf 8634004080183119200394) (lf 208915598884972) (lf 1080956277062172702)) (node (lf 1237015) (lf 2023575) (lf 3539291) (lf 92365419708456)) (node (lf 352267) (lf 136905372803303) (lf 138551552344094) (lf 1144013269855109172)) (node (lf 12148056213) (lf 1085498367919587504) (lf 4295213084) (lf 90169080578056))) (node (node (node (lf 1384585) (lf 129754184122416) (lf 1384585) (lf 1384585)) (lf 12322920481182758551566) (lf 3252619) (lf 1144013269854748702)) (node (lf 1288046537603203086) (lf 190223699492890) (lf 3482023) (lf 1134999473396383784)) (node (lf 11068532859376786292748) (lf 16846282987) (lf 1116991674574110772) (lf 113256140750912)) (node (lf 16980025517) (lf 112434528969722038816768052) (lf 1134999473395925020) (lf 8707664920497642422284))) (node (node (node (lf 13758472325) (lf 130857722298476) (lf 13758472325) (lf 13758472325)) (lf 114912858317001) (lf 3408159) (lf 116554675683358)) (node (lf 125906229502117) (lf 1990887) (lf 3473791) (lf 8855392013067104190508)) (node (lf 1450033) (lf 139104396091597) (lf 139651063988288) (lf 1144052852273938496)) (node (lf 117111747322053) (lf 2023543) (lf 6442975260) (lf 93468420816916)))) (node (node (node (node (lf 1597573) (lf 129753378816036) (lf 1597573) (lf 1597573)) (lf 8560226109437932765320) (lf 2056315) (lf 1135039055815114780)) (node (lf 3422724115) (lf 729159) (lf 3244363) (lf 8855211866882985787432)) (node (lf 7046766601) (lf 16577798375) (lf 139651063988252) (lf 9371864822732938641460)) (node (lf 1482805) (lf 1144045712696983758) (lf 1117009268907638868) (lf 9298239993616737894484))) (node (node (node (lf 11074117765) (lf 1392682) (lf 11074117765) (lf 11074117765)) (lf 44535388872717) (lf 16980549853) (lf 94562295316510)) (node (lf 1237127) (lf 8120901717) (lf 3440993) (lf 7822338313941447966760)) (node (lf 1053936882281627786) (lf 136905372803273) (lf 92369916264488) (lf 9372080995515052818484)) (node (lf 1098977826827436180) (lf 16577896691) (lf 6442696732) (lf 129751499767816))) (node (node (node (lf 2885787659) (lf 129754318340146) (lf 2885787659) (lf 2885787659)) (lf 936862535504150670) (lf 3293453) (lf 116553870213150)) (node (lf 303139) (lf 137453719077018) (lf 3424633) (lf 9298275998224501112872)) (node (lf 11879686309) (lf 9224444023324234301610) (lf 109962102112320) (lf 1117009263874179136)) (node (lf 16912908460) (lf 139104664576213) (lf 1080958476085461020) (lf 129751768203276))) (node (node (lf 2080497671) (lf 132505178579145) (lf 3522847) (lf 1144030862041055262)) (node (lf 8412526040113556504708) (lf 1990851) (lf 13086474268) (lf 9150666019036560490540)) (node (lf 7583703081) (lf 139104127393965) (lf 1080973874818842696) (lf 9150539933640156676168)) (node (lf 8412670170696942895236) (lf 974951) (lf 139646432968732) (lf 1212436)))) (node (node (node (node (lf 1204363) (lf 134151425392676) (lf 1204363) (lf 1204363)) (lf 1663051) (lf 1040507) (lf 1144052852273938460)) (node (lf 46731190509587) (lf 581655) (lf 3457359) (lf 810740296198815784)) (node (lf 97318121808009) (lf 16577781927) (lf 113262784528414) (lf 954862083492184116)) (node (lf 29140480991253) (lf 62129722695729) (lf 138551552344160) (lf 9372081013107238862932))) (node (node (node (lf 13221798021) (lf 97868346441776) (lf 13221798021) (lf 13221798021)) (lf 8707854109071898132676) (lf 210015244697710) (lf 1144008871808172062)) (node (lf 1777801) (lf 14564368585) (lf 3539297) (lf 9298086847040151207976)) (node (lf 26941055131685) (lf 9150666052579048063176) (lf 1135014319756378152) (lf 1144024264971190336)) (node (lf 532521) (lf 2007157) (lf 139646432690204) (lf 81373255860236))) (node (node (node (lf 11476787339) (lf 127556503011396) (lf 11476787339) (lf 11476787339)) (lf 53331750412365) (lf 3326229) (lf 138546787123230)) (node (lf 1368227) (lf 193520556769360) (lf 3391869) (lf 918828887084367916)) (node (lf 3288686631) (lf 68727060930605) (lf 113262784528448) (lf 136347495694400)) (node (lf 565315) (lf 136905641205941) (lf 918833285130780700) (lf 96766553096206))) (node (node (lf 11879440525) (lf 1080978823360118984) (lf 3359035) (lf 139646433230878)) (node (lf 126455112851618) (lf 7852564549) (lf 10939269148) (lf 954862082686713908)) (node (lf 62126769446957) (lf 1957999) (lf 954875282128011340) (lf 954875277631717452)) (node (lf 6912794631) (lf 17114783987) (lf 1135019264605519900) (lf 134150351650836)))) (node (node (node (node (lf 7158066364012550996100) (lf 96768163708966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 15772262603) (lf 17114816755) (lf 900812289282998302)) (node (lf 14295408787) (lf 2023641) (lf 3490135) (lf 9371756729744811786280)) (node (lf 1044931881915957384) (lf 62129454243913) (lf 6442999838) (lf 9371900851529957670964)) (node (lf 7852171285) (lf 13577312605488242360368) (lf 1135043458626453624) (lf 1135043453861691488))) (node (node (node (lf 13356032135) (lf 134152230699056) (lf 13356032135) (lf 13356032135)) (lf 8707854107422429315212) (lf 17114808558) (lf 98962489376798)) (node (lf 253979) (lf 1777865) (lf 3244397) (lf 9298113868637915480104)) (node (lf 59926403964941) (lf 1925227) (lf 107214463828020) (lf 1080976068271767616)) (node (lf 8120705077) (lf 68727597867093) (lf 954855485616750620) (lf 6567806579146423091212))) (node (node (node (lf 42334217805837) (lf 129756331606096) (lf 42334217805837) (lf 42334217805837)) (lf 62128917192783) (lf 3473693) (lf 954875276826345502)) (node (lf 99517413531813) (lf 106994141370981130044981282) (lf 3539325) (lf 1080958476085624876)) (node (lf 7449485327) (lf 139104396091627) (lf 131954482479168) (lf 1135039055815114816)) (node (lf 1663171) (lf 139104664330421) (lf 1080962874132037660) (lf 9002749779680795328532))) (node (node (lf 1712271) (lf 1531287650886656068) (lf 3350935) (lf 1135043453861691422)) (node (lf 2751782949) (lf 15906676933) (lf 113262784528412) (lf 1144013269854847028)) (node (lf 16174686377) (lf 140203907735787) (lf 1117004870861127756) (lf 8855392031758801862734)) (node (lf 8486430125394151096454) (lf 13872496543863466164312) (lf 1117009263874179100) (lf 91270471270436))))) (node (node (node (node (node (lf 1106053) (lf 9002812838871671652388) (lf 1106053) (lf 1106053)) (lf 128106595131529) (lf 1121531563521933528) (lf 138546787385372)) (node (lf 1450121) (lf 990910679573102740) (lf 3547567) (lf 7527046293573482151976)) (node (lf 7046766629) (lf 1892455) (lf 131954482479132) (lf 9371846808334429126708)) (node (lf 1089970077883973778) (lf 140203773452495) (lf 116559172075604) (lf 1135023662652194900))) (node (node (node (lf 11074084997) (lf 96768432144426) (lf 11074084997) (lf 11074084997)) (lf 1679437) (lf 208915598835820) (lf 1116985074618007582)) (node (lf 253975) (lf 135254427353238) (lf 3318163) (lf 1080956277062369320)) (node (lf 876587) (lf 136904835915945) (lf 139651063988254) (lf 9150666023434607001652)) (node (lf 16443154597) (lf 1085498367919390896) (lf 109955994861596) (lf 91268592222216))) (node (node (node (lf 1646729) (lf 130853695766576) (lf 1646729) (lf 1646729)) (lf 12322920481182758518798) (lf 3326211) (lf 109955995140126)) (node (lf 157232243359766) (lf 1810635) (lf 3178869) (lf 1144006672785342504)) (node (lf 11879686315) (lf 16040943819) (lf 1116999922052169780) (lf 1117005965339246656)) (node (lf 1474732) (lf 139104933028083) (lf 1144006672784883740) (lf 97865930522636))) (node (node (node (lf 13758734477) (lf 134156257230956) (lf 13758734477) (lf 13758734477)) (lf 14027448525) (lf 3440927) (lf 1080980466318344222)) (node (lf 6641602578041397330052) (lf 1892547) (lf 3506559) (lf 9150539918246993887276)) (node (lf 4362477613) (lf 139104396091565) (lf 918844288233209928) (lf 7822347338732888768584)) (node (lf 125908377215173) (lf 8523817079) (lf 131948912050204) (lf 8707655917696434176020)))) (node (node (node (node (lf 1204359) (lf 1343524) (lf 1204359) (lf 1204359)) (lf 8560262138234951729288) (lf 8523849851) (lf 1144046255204073500)) (node (lf 10403094675) (lf 974937) (lf 3342667) (lf 9150359772062875484200)) (node (lf 92919941079177) (lf 15638257863) (lf 10939269150) (lf 7822347327737772490804)) (node (lf 3557187621) (lf 62129856946281) (lf 1144030866671910996) (lf 9372026969911710318676))) (node (node (node (lf 13221601413) (lf 8560226092389193351210) (lf 13221601413) (lf 13221601413)) (lf 59928820162573) (lf 1139548161054703836) (lf 954857684640038942)) (node (lf 1237141) (lf 6510288969) (lf 3473761) (lf 918826689403387944)) (node (lf 1053936882281627786) (lf 136905372803241) (lf 107213658783784) (lf 918844280247222336)) (node (lf 532533) (lf 16443662515) (lf 131948911771676) (lf 6272559594774731063308))) (node (node (node (lf 10403029131) (lf 134152364916786) (lf 10403029131) (lf 10403029131)) (lf 1071970524325265550) (lf 3326221) (lf 6442975262)) (node (lf 352291) (lf 14832804045) (lf 3449251) (lf 9372080988917983051816)) (node (lf 11611185293) (lf 1941613) (lf 109964249595968) (lf 1135023662652096576)) (node (lf 16912908460) (lf 139104933028069) (lf 1116987273641295900) (lf 134149814779916))) (node (node (lf 5301854223) (lf 14027432137) (lf 3178789) (lf 131948912312350)) (node (lf 335911) (lf 8929278100447367282850) (lf 92369915805724) (lf 900818886352961588)) (node (lf 7583834161) (lf 9298240007368016167116) (lf 1117002671837872200) (lf 9298113886230101524552)) (node (lf 8412670172895966150788) (lf 16712130803) (lf 1144024264971190300) (lf 107762072190996)))) (node (node (node (node (lf 1335435) (lf 93469628776486) (lf 1335435) (lf 1335435)) (lf 5302231115) (lf 17114833147) (lf 774711497837576222)) (node (lf 46731190509573) (lf 974871) (lf 3391829) (lf 810740298346299432)) (node (lf 128104447385737) (lf 15503777959) (lf 116559171977246) (lf 8855392017465150701620)) (node (lf 64324987412501) (lf 62129722499121) (lf 139651063988320) (lf 1117024657037197408))) (node (node (node (lf 7231862348606289805445) (lf 8707664940288851722288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8117504253868195217548) (lf 1720444884832141422) (lf 98960341893150)) (node (lf 118757323341960) (lf 16711885013) (lf 3162467) (lf 954855486422417448)) (node (lf 26941055131661) (lf 9150666052579048063144) (lf 107213927219244) (lf 927853678659469376)) (node (lf 991297) (lf 68727597867123) (lf 774711497837576220) (lf 6272631652368769122316))) (node (node (node (lf 11476885643) (lf 129755526299716) (lf 11476885643) (lf 11476885643)) (lf 62127843434573) (lf 3375389) (lf 139646432968734)) (node (lf 1400995) (lf 193520556769360) (lf 3416479) (lf 927836086473326636)) (node (lf 3288686607) (lf 62129722466349) (lf 116561319460928) (lf 138546787385408)) (node (lf 614467) (lf 136905641074869) (lf 927840484519739420) (lf 97866064740366))) (node (node (lf 1171593) (lf 1744981) (lf 3391803) (lf 1117024657037197342)) (node (lf 1035920284480454790) (lf 16443580645) (lf 13086752796) (lf 98962489475124)) (node (lf 62126769446953) (lf 69826572574799) (lf 954875284275494988) (lf 8855392030659290234956)) (node (lf 13893181639) (lf 17114783975) (lf 1144026463994478620) (lf 6494001601647080685604)))) (node (node (node (node (lf 1409392645) (lf 1359910) (lf 1409392645) (lf 1409392645)) (lf 13758980235) (lf 17114816747) (lf 918826688060915742)) (node (lf 14295408773) (lf 1777815) (lf 3359067) (lf 900812289283194920)) (node (lf 1044931881915941000) (lf 66528037642313) (lf 13087014942) (lf 1080962874132398132)) (node (lf 12148170917) (lf 13577312604388730732592) (lf 1144052856904466556) (lf 1144050653250650208))) (node (node (node (lf 11342520455) (lf 107763951239216) (lf 11342520455) (lf 11342520455)) (lf 8707854109071898083468) (lf 17114775790) (lf 1080962874132037662)) (node (lf 10403070090) (lf 2040025) (lf 3309933) (lf 9371900844932887904296)) (node (lf 26941055082509) (lf 7315742795) (lf 927848737702264884) (lf 1117004865827602496)) (node (lf 172631513251866) (lf 68727597867061) (lf 92365419511836) (lf 93467883945996))) (node (node (node (lf 9887797121270128132100) (lf 129757942218856) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 53331750395977) (lf 3490077) (lf 112156629106718)) (node (lf 95119098552453) (lf 1925349) (lf 3359103) (lf 1116987273641459756)) (node (lf 2886000655) (lf 139104127639757) (lf 136352529055808) (lf 1144046255204073536)) (node (lf 1613893) (lf 9298276040563618513108) (lf 1116991671687872540) (lf 90169885884436))) (node (node (lf 14027202703) (lf 1531287650886656020) (lf 3375425) (lf 1144050653250650142)) (node (lf 3288670247) (lf 15906676901) (lf 116559171977244) (lf 7822320306140008218676)) (node (lf 1466419) (lf 132507192090831) (lf 954876383787122766) (lf 9150539936938691559502)) (node (lf 40136939708425) (lf 136905775554793) (lf 1135023662652096540) (lf 93469494558756))))) (node (node (node (node (node (lf 1138821) (lf 97867541135396) (lf 1138821) (lf 1138821)) (lf 8560262142083443769540) (lf 136905708339416) (lf 139646433230876)) (node (lf 1712305) (lf 1098999269854716052) (lf 3342661) (lf 7822194198753371848744)) (node (lf 3288670217) (lf 108203214782563847118569510) (lf 136352529055772) (lf 7822338320538517733428)) (node (lf 1089970077883973778) (lf 1144046262788374758) (lf 116561319559252) (lf 1144030862041153620))) (node (node (node (lf 13221568645) (lf 8707664936990316838954) (lf 13221568645) (lf 13221568645)) (lf 44535388921869) (lf 16980599029) (lf 1134999473395925022)) (node (lf 188423) (lf 1777753) (lf 3375457) (lf 1116985074618204200)) (node (lf 94569476931722) (lf 136905372803301) (lf 92369916002344) (lf 9298239976024551850036)) (node (lf 16443154581) (lf 1085497268139327664) (lf 112155286552604) (lf 96766150443016))) (node (node (node (lf 13490266249) (lf 134152230699056) (lf 13490266249) (lf 13490266249)) (lf 131405532717255) (lf 3350935) (lf 112155286831134)) (node (lf 157232243359758) (lf 2056413) (lf 3228021) (lf 9150666016837537234984)) (node (lf 11611234469) (lf 16040943787) (lf 1144013272338382900) (lf 116554675683392)) (node (lf 2064564) (lf 136905641320661) (lf 94562295316508) (lf 107761535320076))) (node (node (lf 1171471) (lf 14027448521) (lf 3473695) (lf 1117009263874179102)) (node (lf 8412490009117514285188) (lf 1990891) (lf 3539327) (lf 9371900847131911159852)) (node (lf 7583703085) (lf 132507057627309) (lf 927851487487967304) (lf 954873078608461896)) (node (lf 117111478853765) (lf 991351) (lf 136347495432220) (lf 96766955749396)))) (node (node (node (node (lf 1335431) (lf 129753378816036) (lf 1335431) (lf 1335431)) (lf 8560262142083443769480) (lf 8389615723) (lf 1135043453861691420)) (node (lf 12013707411) (lf 729111) (lf 3391821) (lf 9297933724652820332584)) (node (lf 97318121824393) (lf 15638257831) (lf 13086752798) (lf 9150512901047276126260)) (node (lf 3557187605) (lf 62129856946225) (lf 131954482479200) (lf 9298276022413756923988))) (node (node (node (lf 11074183301) (lf 129753781469226) (lf 11074183301) (lf 11074183301)) (lf 59928551661581) (lf 210015244730486) (lf 1080958476085461022)) (node (lf 1220745) (lf 8120967257) (lf 3490145) (lf 9150503887250951602216)) (node (lf 128654337392778) (lf 132506789159081) (lf 1116999921246863400) (lf 954873077803057216)) (node (lf 434217) (lf 16846315699) (lf 136347495153692) (lf 6493920523659648335884))) (node (node (node (lf 11476770955) (lf 1704016) (lf 11476770955) (lf 11476770955)) (lf 1712209) (lf 3178773) (lf 131948912050206)) (node (lf 417827) (lf 16980353237) (lf 3187075) (lf 810742495222071340)) (node (lf 15906218149) (lf 68727060930667) (lf 112161125400640) (lf 1144030862041055296)) (node (lf 21475369008) (lf 139104933028053) (lf 1144008871808172060) (lf 91268994875406))) (node (node (lf 113259295359110) (lf 16174948557) (lf 3457325) (lf 136347495694366)) (node (lf 6912548903) (lf 1876069) (lf 107213658325020) (lf 918833285130879028)) (node (lf 35737416605737) (lf 9298240007368015970476) (lf 1135017070347386952) (lf 9371900862525073948744)) (node (lf 1630279) (lf 17114800375) (lf 954875276826345500) (lf 127553281785876)))) (node (node (node (node (lf 1597579) (lf 96768163708966) (lf 1597579) (lf 1597579)) (lf 99740291179273090748661770) (lf 16980599027) (lf 810740295393411102)) (node (lf 46732801187861) (lf 1540295949652901910) (lf 3424597) (lf 8855247895680004816936)) (node (lf 792726454291169416) (lf 9076870068535266164902) (lf 116561319460894) (lf 9150539922645040398388)) (node (lf 3557072917) (lf 13577312605488510992464) (lf 1117024662070427760) (lf 1135039055815114848))) (node (node (node (lf 11208302727) (lf 97868346441776) (lf 11208302727) (lf 11208302727)) (lf 8707800064226900869260) (lf 140204511772910) (lf 900818886352863262)) (node (lf 2080612379) (lf 1777877) (lf 3228003) (lf 8855392010868080934952)) (node (lf 59926672416811) (lf 8855486620552901755048) (lf 1116999921515298860) (lf 954875276826345536)) (node (lf 991273) (lf 68727329415253) (lf 810740295393411100) (lf 90169349013516))) (node (node (node (lf 13624500363) (lf 134153572876356) (lf 13624500363) (lf 13624500363)) (lf 53331750412361) (lf 3391773) (lf 954873077803057182)) (node (lf 1466531) (lf 23623114840) (lf 3441021) (lf 954857684640202796)) (node (lf 7449485355) (lf 68726792233005) (lf 10939531328) (lf 139646433230912)) (node (lf 1614019) (lf 139104664461525) (lf 954862082686615580) (lf 129751902421006))) (node (node (lf 11879440521) (lf 64327403610133) (lf 3506491) (lf 1135039055815114782)) (node (lf 126455045701766) (lf 15638241477) (lf 109964249595932) (lf 1080962874132135988)) (node (lf 11879686313) (lf 8523751535) (lf 112163273048140) (lf 9150539935839179931724)) (node (lf 15503794375) (lf 1144050661371822310) (lf 113256140750876) (lf 91270471270436)))) (node (node (node (node (lf 4630618117) (lf 129753513033766) (lf 4630618117) (lf 4630618117)) (lf 15772278987) (lf 2072701) (lf 954855485616750622)) (node (lf 14295670933) (lf 2023623) (lf 3391835) (lf 918826688061112360)) (node (lf 1400875) (lf 66528037642281) (lf 136350381572126) (lf 1116991671688233012)) (node (lf 12148170901) (lf 132507192107241) (lf 92361661333532) (lf 1144052852273938528))) (node (node (node (lf 13490004103) (lf 114361021104176) (lf 13490004103) (lf 13490004103)) (lf 12322920481182758551622) (lf 140204511772910) (lf 1116991671687872542)) (node (lf 156132597514260) (lf 1007691) (lf 3342701) (lf 1080956277062631464)) (node (lf 59926672416805) (lf 7315742763) (lf 107214464090164) (lf 1135019264605519936)) (node (lf 172631513186330) (lf 68727329300565) (lf 1080956277062172700) (lf 6567833600744187363340))) (node (node (node (lf 81000834017453136196747268) (lf 130857453863016) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 62128917192781) (lf 3522845) (lf 1117004865827602462)) (node (lf 99517145063557) (lf 1990885) (lf 3383707) (lf 1135001672419377196)) (node (lf 7449436175) (lf 139104396091621) (lf 138549404860480) (lf 1135043453861691456)) (node (lf 46734412161093) (lf 9298276040563618513076) (lf 1144013269854748700) (lf 6494019607249497178132))) (node (node (lf 1155209) (lf 134704738771093) (lf 3408193) (lf 1144052852273938462)) (node (lf 7046766631) (lf 16443547845) (lf 116561319460892) (lf 8855337974269622157364)) (node (lf 434227) (lf 140203907735783) (lf 113262784675918) (lf 9298113889528636407886)) (node (lf 99135754527527676485877828) (lf 1121531563521933528) (lf 1144030862041055260) (lf 96768029491236))))) (node (node (node (node (node (lf 1204357) (lf 127554355527716) (lf 1204357) (lf 1204357)) (lf 7969930299079227113608) (lf 136905574121688) (lf 1117024657037197340)) (node (lf 936845489046913160) (lf 1098997070629994644) (lf 3424585) (lf 774711501327269928)) (node (lf 7046832169) (lf 16040927463) (lf 138551552344092) (lf 9150503893848021368884)) (node (lf 133052920774802) (lf 1080995317913796814) (lf 1080980471888609364) (lf 9150666041026793046100))) (node (node (node (lf 10000375941) (lf 129753781469226) (lf 10000375941) (lf 10000375941)) (lf 59928820162629) (lf 16980549869) (lf 1144006672784883742)) (node (lf 1237139) (lf 6510288981) (lf 3408225) (lf 1144006672785080360)) (node (lf 128654404575394) (lf 136904835899561) (lf 107213658521640) (lf 9372062981116543303732)) (node (lf 134702322458773) (lf 7852679219) (lf 116553869934620) (lf 127552476479496))) (node (node (node (lf 13490266249) (lf 1458226) (lf 13490266249) (lf 13490266249)) (lf 1071971074416656582) (lf 3244301) (lf 113254932676638)) (node (lf 157232243326990) (lf 2056395) (lf 3252619) (lf 9298239969427482083368)) (node (lf 11611234445) (lf 15772246187) (lf 1144021519816441908) (lf 1080980466318344256)) (node (lf 2064556) (lf 136905641320629) (lf 94564442800156) (lf 114358605185036))) (node (node (lf 2080497675) (lf 16174948559) (lf 3490079) (lf 1135023662652096542)) (node (lf 8412526037914533249156) (lf 1925315) (lf 136352529055779) (lf 1116987273641721900)) (node (lf 4362477609) (lf 139104127590605) (lf 109964249792584) (lf 8855392028460266979400)) (node (lf 8412634141899923931268) (lf 1040503) (lf 138546787123228) (lf 9002812830075578630164)))) (node (node (node (node (lf 1597575) (lf 130852890460196) (lf 1597575) (lf 1597575)) (lf 8560262142083443753096) (lf 1024123) (lf 1144050653250650140)) (node (lf 1220629) (lf 974919) (lf 3359055) (lf 9371720700947792756776)) (node (lf 128104447402121) (lf 16040911015) (lf 109964249595934) (lf 9371873829932193398836)) (node (lf 7852171315) (lf 62129856913457) (lf 136352529055840) (lf 9372062998708729348180))) (node (node (node (lf 13221666949) (lf 134151828045866) (lf 13221666949) (lf 13221666949)) (lf 12249124497688531386436) (lf 210015244730478) (lf 1116987273641295902)) (node (lf 1777813) (lf 8120901705) (lf 3514795) (lf 9371864816135868874792)) (node (lf 1417261) (lf 136904835670185) (lf 1134999476013858856) (lf 109957605818432)) (node (lf 991285) (lf 1126035163149394098) (lf 138546786844700) (lf 8707529812508821061644))) (node (node (node (lf 13624254603) (lf 114362363281476) (lf 13624254603) (lf 13624254603)) (lf 44535523156041) (lf 3227925) (lf 136347495432222)) (node (lf 1351843) (lf 16980353229) (lf 3375485) (lf 900814488306450476)) (node (lf 8707655931444491223180) (lf 68727060930637) (lf 112163272884288) (lf 131948912312384)) (node (lf 1597507) (lf 139104933028021) (lf 98960341893148) (lf 93468018163726))) (node (node (lf 1171597) (lf 16174948553) (lf 3457327) (lf 138546787385374)) (node (lf 92370185240710) (lf 7852630117) (lf 98966985670684) (lf 927840484519837748)) (node (lf 62125695672361) (lf 9298240007367613317292) (lf 927853686511222860) (lf 9298276015816687157320)) (node (lf 5302198343) (lf 16712130791) (lf 112156629106716) (lf 129752305074196)))) (node (node (node (node (lf 1597587) (lf 8560081975002093977638) (lf 1597587) (lf 1597587)) (lf 13893214411) (lf 16980599019) (lf 92363272028190)) (node (lf 10182981059645083369476) (lf 1777863) (lf 3424599) (lf 9297969753449839362088)) (node (lf 1044931881915957412) (lf 1908841) (lf 6442737694) (lf 9298113875234985246772)) (node (lf 7852171301) (lf 13577312605488510795824) (lf 1135039060579942512) (lf 1144046255204073568))) (node (node (node (lf 11208417415) (lf 129754184122416) (lf 11208417415) (lf 11208417415)) (lf 8707854109071898132620) (lf 17114808566) (lf 954862082686615582)) (node (lf 237595) (lf 16711885001) (lf 3539303) (lf 9150539916047970631720)) (node (lf 59926403964965) (lf 9150634525732254580904) (lf 98966985769012) (lf 112156629106752)) (node (lf 4362510377) (lf 68727597867109) (lf 92363272028188) (lf 91268860657676))) (node (node (node (lf 1155085) (lf 127557308317776) (lf 1155085) (lf 1155085)) (lf 62127843434569) (lf 3440925) (lf 1117002666804314142)) (node (lf 88255274414894044227608610) (lf 23623114832) (lf 3506557) (lf 94564442964012)) (node (lf 3288653839) (lf 110016382146554406048989228) (lf 13087014976) (lf 1117024657037197376)) (node (lf 1630403) (lf 139104664461493) (lf 98962489376796) (lf 6567779561946705330196))) (node (node (lf 1450127) (lf 64327135043605) (lf 3522875) (lf 1144046255204073502)) (node (lf 1384489) (lf 15638241445) (lf 112163272884252) (lf 1116991671687970868)) (node (lf 16174686381) (lf 7584211023) (lf 1080976073842098252) (lf 9371900864724097204300)) (node (lf 13490512007) (lf 2039929) (lf 1080980466318344220) (lf 8560036937906308562980)))) (node (node (node (node (lf 4630683653) (lf 6567833617236861780010) (lf 4630683653) (lf 4630683653)) (lf 15772246155) (lf 208915598884980) (lf 92365419511838)) (node (lf 954862087049461892) (lf 1630359) (lf 3490139) (lf 954855485616947240)) (node (lf 368683) (lf 62129453998121) (lf 136352529055774) (lf 1135006070466150452)) (node (lf 134702322573477) (lf 132507192074417) (lf 98959536406556) (lf 90169080578056))) (node (node (node (lf 11342520453) (lf 127555160834096) (lf 11342520453) (lf 11342520453)) (lf 12322785372643846045710) (lf 3227907) (lf 1135006070465789982)) (node (lf 156132597514252) (lf 1007643) (lf 3457393) (lf 1116985074618466344)) (node (lf 59926672416781) (lf 15906726059) (lf 1080971125033140276) (lf 1144026463994478656)) (node (lf 1414197356559417370) (lf 68727329169461) (lf 1116985074618007580) (lf 96766418878476))) (node (node (node (lf 13758472331) (lf 134155988795496) (lf 13758472331) (lf 13758472331)) (lf 62128917192777) (lf 3359007) (lf 954876376337989662)) (node (lf 125906229469349) (lf 1876163) (lf 3408255) (lf 1144008871808335916)) (node (lf 1360147563826987022) (lf 132507057823917) (lf 138551552344128) (lf 1144050653250650176)) (node (lf 97926681115943859833552900) (lf 9150688575524852891828) (lf 116553870213148) (lf 8707628896098669903892))) (node (node (lf 1712269) (lf 134704470204565) (lf 3506497) (lf 774711499179786280)) (node (lf 3288670245) (lf 16443547813) (lf 10939531292) (lf 9150485879449511854132)) (node (lf 98968060313746) (lf 140203907735759) (lf 1117005968225271886) (lf 1080980466318442580)) (node (lf 114912455614661) (lf 136905708437736) (lf 131948912312348) (lf 8560081973902582349860))))))
set_option maxRecDepth 524288 in
private def p13659 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x122a238c4dd08e110fe23c843e890b11e424242d9899a0b62182c4b706090b6625982d8858312841604497893e0b02245c49b0581122624e82c0852b125c14a444389320a5210ac489042910fe24582148003110c00041e3887e00020e8c2b1059623220cfc2cd03c505fe06a817e803f007c0e84185833e0612439c0d310e503a606780e881cf033c07341e983aa07a2072c0cf01c9038e06780e281eb034407a412581a60492079c0d101e503c606880f081df0344077422183b208820f3c1d503cd07e60eb81f8825b034c096412981a604a20c3c0d5030d060e06a8182830303540c0486581aa21921d7c3f1075d11060698440922f09741a788588da72464369820d041609ac0ed89170da124660f982650419245e1a78213045d245610b823687fb0ca41fe41e387aa078a471c3d507920df21acc35911c5244e472846084f70efc13d4911854e117416a490f877e23f2486c0b50d1109ee20f809504f50f1e1f68401080a0f1c446490790d618a2478c3b911cf103c473461388ae071a256c2d5095a12bc23f81cc882f0a9c3094415882e105417544878996121a44cc4130971117625888bf0906117222bc5b30362115a44ac4dd11e1184e05b84110c260b5226dc4dd09b6240a343c4111131115e36b8895120e0fb415d80b708020ec41e783cd0d9a1b543438456912b1b7c44a86d6920710444534895921618a2239c3e71166240c44a847292171044448c0b710e32244146828b10e1115e1538456916710444594687811e025434386d492130f3c17849078db606d42d9490586fe10e222ac4a709a6115405f43d9856a0f62481c411085922be15688ae9203221c23e48ff85661a1a47ec09508ad23ee1f6840091eb025405e43d987b223d2247c4dd091d220e15f80bc897f130425f429b8536220a47cc2cf06c210aa47bc2cf0855078e0f182808d0f0f3434348f5859a21ba237c4c108dd23ce26a847c91e3136c21643bb8776239a477c4ad095e11fc451489b8816226a476c45b095e135a475c3bb083d21c643880c2898b13140e648e9919a129c2698455011e22fa473c2ad111d2396269847291c70fc41f982ea8d170afc453448189061202248c4c1092119fe1b0826d046d16ce2d9868b036619fa470c2d511bf129422fc4dd08be013a466c2ad05a922de1a7831b10b522be1f28411113710b445782d490df0274142468f85560b4612f82d08d1b102c4534689881621bc0274687859a0a12342c4dd09b6229a341c47b08fe1374257845f095a1a0645b80c288d3120c2344613894a12b426e84af08e2136c23f81bd085e05540e645b38d0e19fc44d82f111aa1a3c2d9868d0816229c26d84dd094a0e4c16a868905561a022d9c89b057616cc178861310d6117c26e84a510ce0b5416b8685055623341668683050123761f783eb05d5236e20888d9918e21be43788a691af11fc25784ad05a9131626284da91ab226c469c3ed11a30aec20048cf86fe091a466c25d04b61a24340c3290d0122d645a845e8833106c20c82ea875f10641d748cb85960a12464c1e10501231e0518494872711ec25284cf039a0b5c1c98420918b015c05f48c3869e108a460c4af095905fe046817e917f02dc05e488d864a223245ec45f09ba22ee23d81cc916f0a3416a43c387da0f0c1e58413116d119e05c804f02fa119c43684af08e9134625384d309a222e6207841e916f10d41bec37906fa0baa45ac4dd0949224616a84a509ba117c26d8890916705f443648b1856e0ca420248af894a22b626e84da91570ca41d248a9812a21f2453c3e7085907261e981c88d071a040f0868291330dd42174407880e2264268828b09a6129c16a48a58172103c051817d037611cc26984610185228e0b581cc914307cc10644d589a6134224ac0b9018509ee26a849504f5227e2538866913b103c20f887b10cd125626584949137071c1e781c290fb0a9c13d887d10cd22662058407085a225e268889589a6137a449c40b080e1344269846109be224643b80c288af09ec24a84cb08ae02f2447c41f05aa21ee43d84d0911b0fb419082eb08360de421a488b87860f2c1754889895e119a443c4d308a9221604783fe91070a8420044c589ba11ea25cc3ed086d101e205841e87ff02d443580bd067f117c26e8452866b0fb4189c3d305661002188c2cb03c20a0a0a3c31306220a8a095c2f306650136069804d028e04aa093c33f024d07de0fb801885fb0bcc19a402f805e0bf2178c3ff0532101a0efc4c5098e12e20e8c1d105e209dc0ef4881819e00b40d080e8897b113c263844689770b1c11b41eb83aa07aa25ac0390545128e1838334888b111425e4301819e00c418080e6830b033c0c2423b83aa00c418081e8846b08ec16182348893017425d84a3089111061a380550255061617f83ab030a001c074436f888212d416c436d86da0b6c1b7446389ba117a1a1c29508c6132c24b420f80aa0b22104c20f052e082217ec1d504fe0bf40f5434186860d04164487f857202ca43ec4a70927134c249487b89a6129a43cc09d016521de149842c90eb07cc10b8261049121ce1a2812c90e310b4437c467095e138a436c0b703750d9e179833086b70d6c1b382ea90d702d40274869853a0a64023820a90cf0a9c16a404f8146030a025c04b009e0b22432c08d0305) (q (ReplayFast.packedGroup 6 0x7ae106820705ea07aa27dc4fb09fa00620fdc0b903f5132e13284ca842b074c10a46cd816a224a071c02301c5069e0d386cc8933025424c43f1917a03121cdc68f04be12ac25f839a86fb0fcc1f8841906fa10e213dc90f057e09ea158c1d705760fb4151423d882208f2102c1d503ae0b8c16f82b1040924be1508402840b08141038045066524ae1dc885e924b0fb427043dd84d6238a140c1d505d20b7c15a8283050202741ee47d98fae062c3ec491f870a092a2b3c5670b19247613788e2841707540eb82b90415241e14980c28adf09b426c45658ade094412d85648adf15bc12a856289b307540ec84d891c707540eb80430572081a459c267113f07640eb88ce895307540eb84a888ab11543cf4895812a0ffa448c3cf11a521f61918924821f0c3407840e585ee044c01180e481e7043c079430f861e03c2079c035061a03ca438c2ab0e5920d62078890821b0434403c035061e03ca3d3c4a50f3f0a9c16944e185761012084c109020604043d34109900e04243cf420385660b341e68280804b080c17a802503d10dce155825505a50a4615582d2851f0a2414882d3116a030a11ec25906e61384219828b051e0b4c48e823c89c313842718491118208f414482d2901b0c9c20141e7804a0bd410181e69007140c18d84f4810312fc255407180e2020412445678b1e0c6c2b34577900615dc2b4825d0ac515de12f825b0aed200e2c6856704ae15f23fdc835031e06340c588450fca1b34400411190021ed409f880c81c7044407147e78022027a3ebc7e7100606643eb47e7832e06543f343d5804e027a1aec2cd06ba0f5421547a984ba0b4a0e8c3b103a100c6016803105050e1e17182e7070d136e26d84a488ef11dc16a435991c60d641d143bb855a0eea36fc26f065a0832188c2b10621127e013802b05050d662098359093d0e5605180b5072a030a028c05110e51b76231886a8db708c416388f8809f0e5402746d9827a1fea36bc2e507bd08260228208877f0efc43e46d586961082368c34f081e1082367c35508410826196826f04111b36016830b85fe03a2184c30b06120a8a309c3e70c260b4a314c0b7017d184e44a84a48b8b221c44f44d9859e0d8411844a9856e0ca4102449b861a03d224cc867094e221c49c448d91721354230448790d62224271868688ef1b4c252442383b20b221ddc2f905a90e5645a886687070f9c44d4381877e22e21b6c463118d0d6e183841885f302e446f429581720312142c0b9048710444384029805203a2117c38307020baa100c285050210ac04d82f903cd07fe05a80c283f307e415141fb881e11e2060c0c108ca0ddc2488242833f06ec06bc47709b102160fd85c50dae021436782ab03fd02160fd80ad0daa026c06b85c508ae0f6404282b5033e0cb4074892e83f707ec06bc6d70dba035c36782ab120e0b520e5c0410165035e49586d7010a1b5415a832d008e072c36d82ad05aa129c44385c5123e035c36683bb1106023c05941cb9256011c042832d0dae1b5415a85c5123e248c04781cb110e129c16b88b1049a0a7410641ff85aa129c443808f039724e431441c983e6091a042c6d50392072c36b86d50b8a07241ec86cd0db20ad41e688fb0dbe0214367868f094a11c445941fd86b6105421540858daa0ad40e483cd03fa171422b809b07b2067c197804701d2100c08d829d010a08320fec1c903f71b5447f81cb8db60f640d786cc83931b540e4809d0395072636b86d90dba1b5415a85c50c26072436d82ad05aa129c25484ab0916123424384bf03fe1b3c12f831b03fa1b441b6834f10b20e54138837100820a5c3d4829500f207ec117824a83fb0b2c46582830762076c0fe41ff8b8a1b5c36c86dd03921b6c15682d5094e135424586130daa0ad418880470da20db412e834f10b207fc1d8842283ff0ad4143820103fd07262e286130dae1b6436e86d5056a126c367868f094e13540e486d106da0d3c24c88630fde10040cc82a10082035c36641c9856a07244654939816a02f224dc6130dae1b6436a82b50622126c368825d0932135c49bc8c105ad00ee01d80a912450d661ae8358926b084c23c49338656242224ec1ef093924c615d832b080924be0bc811a925b07a417c82368dab1b5436b4295816602841f2829486770cec23c46d58daa219c483c4a508c6241c2e2492b8c261712494c8b505a5249e209843f87da10d214bc297053e02ca000c43f0001249619382ea92470aec0594921808e21fa48fc2b9053e09bc106491d892212aa117c211045d246e19582f0919312442324879857e10b2369c463115a1a2e345804e89bb0bac10e837b048d0f8e20583e30865134e20884cd87c610b2265c1f30491086e10d82328993129423180c0898f011415b832f12311306205842c896f085c12344b3861e03d21fcc413087107fe158826f050e1b640ff86d283fb0fe414781fc895f0dfc250c4130869127e4718434893b084c11e449b865e0bc224cc3b1079a230c36e40df845e0af421040dd81be03740f54021804200941414483811e0a1a1e3c2bb078d049e069812681af0ad443c40c98192035a23bc48308ed125e2578496888712bc221445b895e116a0f1c4c703c5113e263844e88db1304236429589960a52246c4cb0991122626984888917134c246447989ba) (ReplayFast.packedGroup 6 0x157c0c3854b00860f7448e820b0a9e156419782130a4e08f42b08891035a14e20c3c1d5002a157c101818708c6231c28641878aae09543d38552802b155c00a854f07ba152c1558255002f061c16940158aae13cc05b80170029061e17c850c802f103c2ab82ab126a152c267891d0da2156200ac50d05f224fa004c1df002a13e400481870b26005c2c6896d036214aa00bc0170a01061e2088213017213ea004c0150aea00540ef85010012163400bc2e90172005c05188c711b606ac0c3849d08c2164c29e81b102e2221c26a88910a5614cc2c880d9117e22e404781a88013077c00a8501123a09b426c85910012076446383ff114a1184234808f0a7a221c272898d0c521a3402b859304660fb41b341df8a36005627c81df03aa005429082030a2a219c25288ad1132240c291401589f2077c142801507da0ac4050849508c612940f9857c802b02e40ea859b040600520efc3f706e6028c0ef43738a1e0dcc26d85228a1f0ac405083ed07ee077c1b984a709aa22ec45c437386e60b5c2bd850e83bf103c05c849512f6118423188e509aa12941c981bb037a108445c886705ae0e9c0c7833d026a0bbc12883c103be0d5a2c0c251126a259a2bec4f906e615b416b857b849a238a2a8c8e309e913ee244868a895309bc25440158b26013c2c5400f83aa002400b8015001e13ec10185068a2302e402744f98afa13e4288453b89b6219a27cc9770b02154427c81d5016a06ac29d804f0af6266e1e9843092ef06cc2a84431856a10c23ecc7d7031a1f62387c11312ed13f612a870e88ab016422a44d7828a066c27e438189ae0e024ccc0570cfd265e020849a932b03fc40c449b822a126c08d499382f20cac1d2486986ea10442624431813a0a1a0acc1590861137604e898c898b1314217433f853a0fac26e4147896a051a10dc0b512720cfc061406180c2086a211c3ef06421012017c2a110d2011c017887e86f30de41a4435b87da08d41ad84368177005400b80bb08452646165886e8617068c18549019202228a4c7c0b5129d22ee1d888d08d17137c230868a8da71b4c45d46cf92820afc367498d87a625824c5c32f129911e605b8478885b114c44388ad094e10b414582d493130f3c468498789be239449d494d856e0832487c539035e156a470c94d03990a3605a890f11ea0a34470845281c70524071498584ba0b5a44bc687112e1b4249dc0b71275260e01b881a9303103c49d486d881e21b24bfc8b9011e05ec0d4c3b1035125f62318471123d235e34384e50902228a0cfc40f02fa067a43cc463072510ee23d88d70d0622b4145887885eb0dd4218428f80d6255a11fc431117508d61f6843a84370bd40f4420786ca08d20fbc089012d078617a8336807b0ae40fb8019007a081a02fc06b018a0a3c11f402180860ae416581e1062209ac0108207013207dc02f821a92f702e424e424b843a092a1c7c38f07222182045c08b0175132605a84c905ad034606780d1022925e60b4881489af135c460879e92ef008c4bac2f701cd0eae1d5818090df0ad4437495d87de0fac175888b12b9060e1bf89268023066c0a280070306004427e4125828a04920a3c14703f125ce26284d28fe30b34209842a82531fc40ca8810800f001c002814502520b940c1497192be1a1a4b7c0a3016a12724b6c3ed1261241e1e186dc818f22b423180c6868f0a9c13c432d84de0cb2157c2ad055d01561a3805484030b3410047fb83121fea43bc6d312cd031e06280c7057e21da218c463115a10bc21882bf120d25ae456839292d30fbc2024967894a0b5a11cc1d903aa08e24b2c40b0841258e035870c92c30acc465495f926e138a4aec32505e1256e38582590e2525660b181cc90f721ec2104351881e09861a884208393085c13081c892af03140af846f08c9233e13388ce8cff0b3c33f48df816a237c169439b86360e6a4a9c95309bd2556209890486bb104c1ae837d86fa10da395c25f04ba1caa4a9c8e5037925460b881cc929f1a0c0e645cd82c617321b4c2cf00c60da4018494d855a235a010c2b901360082476c8b51199238623184948dbb104c47c42578dba12920f7c0b5055a2382060c25703de01ac0604367858a10da196c29d05320cb41b3435586aa250447684208ec71d8c12f82550ef11d8e3b382590ec50376022832d041205e406e4913922606f2496c1cd120202fa119c92d0465252e08d81150152126a4a0c059017d12f625e805a893f09b411a41e582f606a2019c2ad12820b52018c21704c608da010c1e50042127c01880329293059c2de48bd82d623ca24ec8bd0185093e127849c928f01ac0b583f0848301ac12049458d06228a48fc91f0189107e20788c9083d250625284b108c611c42408940928711f40e649418172103c06281cd123f054c0de476581b2046a0f9c413086d07ae0f9826503d5064642387e90322202a0fbc1d703ed0d9e022820c833f067c45c41bf85be0b8c19840ef85c6075c17381d9123d033605480f48197032c06681be806f03bc0788037028d015602a812c822f046c08a830d06cd00d608b803502350abe15482af0ec924fe12882d285f70bec074493d85fe039a01ac03501e91b5e16d86d69277047c0de48f38da2232647981cc847f232411f489381b2045227ec12905b603a206ec0dd0235))) (q (ReplayFast.packedGroup 6 0xeec3c744c79216131a012c26d06ca081c01283a487af231c33240d781ae24ea1bec6dd07ae104c2b7837c847309b41b2820700c605dc45583a504760094028c051029d011e33386690d1a138c1c181b111820aac30e82d70caa0cac12688b1008e08e2263c669115e19920dcc63703721992169c779065e0b4a134c269008e262a260c259098e197a25cc1ab0c6d0dd61ba8662892324dc23f448f835621ac4768714891b06ac389432184da0c82235c03b01b2265a1c0c789070206c423186b9094a0b5c34782590ed6131c3be446786c20b3c136867f00c208c222ec16b131d0c861b0867f074a23e410c8320870321ac33341b78e6a06dc32c423f86ea05ac11f43378652010c1c041b78bda1dc40db890b0eed06de3b881b70ee605ac4c785ec836f06dc0d98774836f25b435485710ae60f1c0db870483c3096c148419781e603f20c5c18b100a065c425410581e616ca07fc2cf066e078417986da810f076404340fb9036054441440f381f603fc07980f9132903ee400810501f61e8407987f888a303fc40081050f4103fe08080ff0f49091e0eb81d9048e0022222c70b04a21c1221fc3a3060e0e92043c1d7087e002200ac25b002901460438051074510fe1338248826f002c001809e826304c409b443187b6022a216c8dd0801106e20889530999103609f881e87fb0ff409981390fc50ff63d681350f5d04de09b87fc87e3011c197811a87cf221c46243dd86120cda09bc837026e20821edc0050fcd0c86190888a825304a40cb81990fb504f605c8913118d04c609e88090262209a09ec1350db100a617f8028827720e40c7883082230584088813d02761f221e1c3b111ed090604b82410d2d0c4e21688be812f025c30f859d033e06cc30b431191de219a0cfc62305760c4431380b7062623ec30a83b1033d0c4e1f682bb11f60c4c1d8889d0c390c4605b840f07ce13040c38383085a137c15582a7117e18a424486190c3a023c11283110c35025e04b83c30d7e06cc35043c591ca21b21e1c097077602e405185bf0436231c027808f08c2118c1e2888709aa12941e180be878b0eec35b43c3919a103c45c82d505ae10841d882a50456232c3564387923e040a04bc41d114a0e1c05181c7025e0f0c04b85290a561a84435846909ca1a3436181d1078e1af20e8c86b08c611ec4514097816a1a2404485270a4a1a9c04b83c70d45025e4638463094a118426a80b50da21a3c02788b90d3a1a6c0e8869e8113028c10d88c708c223944368089110e18a400d840f016a06f423184a509aa0e4c16b804f11721084115809705de0cf41ab844508a10f0e27684eb0b7616dc2078285092a170c23183c7072616f21c3c8a50d260a1434c82bd869a12e2120c5c10c4a1b0446380a308ce119415e84090822086c24886cb012a1ae4298852f124a234c17983c5087e08bc44683710d621b1c12c824087030ae448c42b787860ada19dc40d067610821bcc6230d7e144435b418b8316063c40842b7856e0fb41fe42cb859624521b9c0b508be114a1a8c8c908410d3620981c4863b002c07a4319805a25d217cc12f026a22043d542e9826a04f43d942d38572011c4504229816a0fc2113c2270f8a213c1158852844f089c42c82290f91089e113822d0f8d0b4620d8378855f15bc483428389ae001e0cd800681df03bc0044281913e002212ac8b30011080615a8200808b011436f4081873202043cf4107891a231a081c0b9129d03f608180f901f603f43ff4103820e03fc0818816820f1fcc08387f6849f194432483b90c9d08f6020892284730a744a6405f8426094402f416f863a05bc1cc4209816a03120e7c04310fd06a6155824f091e06a20dfc8b505ad032617c82d6801308240d980c9001213e42c7891d0b2a096416b83dd09490326004823d019206fc16681cf0472163c2b582ab03aa0ad42828283011e11741684239836608220e7c2cd0b2a16340ea82b50a0623a414141bf841208f40d9800909f2163c2ca858904b223bc3cf40c9801208f40df84f9039e08e412a82810b1e139c2b585990b120964148840f0702129c2a1888709aa22e42108351077a0ed41a68535055e0c7c18c838b0a5a0b6406c846b01920e1c40742af83aa214413b88bf0a090a0617482df001208f411c83db037e0a042b3859112561612140c4f90012082411e823904aa096415788ef05a509562b485950b1a165c2c382550f3e0ee42684239801213e40ea82390ad216542c6859704aa103c14884a709aa22e447583b1086214fa11cc00909f20a042c7856b0b320964148840f094e1354368842106a215e41a585350596018c11c428180120a041b380b7001206fc27c82710aee215c2b3831b0ada158c2078580850300240df828105961404401856504e2215a140c009050108f61048009047a06cc2b5423d8412002427c823d05560dcc49f84a503660f7623188c70a3d0dce104800906e607542b78207038d0dce0d98578840f09b4031820686cf0b2c140423d801208240d9858e841300241048527036a156a104c0090ab613e42ab836703aa08242a582550a1a0ab411e43678012156c27c8557055a156412c850d047b0b4c119c4a508c6082e0358294818302e406041df8fb2063c3eb41a9894a24fa0c3c95f1205005649481fe801313e40048557002a) (q (ReplayFast.packedGroup 6 0x296021826f1299027e04f81ab0c29027e49882a10576108c195827302f2010408d8119016600b418e809e812700bc06b8273012609a405281fb079e0704484845706520b1c05a886b08c2221c4a081b1050a1aaa134c093005e035c49981fb014b24340174093805e035c139809303f60f3c4848329058e242419489330362187c30c861b04b6061a049c41d01ae024c0e3809582ee0cac134402f81ae0004052809504ea0cec017889506210cee0d58640814b000406b8273014a0f3c4848329058e24cc0e08457067602d41a3834d86e625021a3c1b10d5d0b1e1b088f7058e119a19dc9330362189a052c001014a0e543ce828d90d6118426a88e5110e0f0c0d881c701b2025a052c0010cfa19c4000840f10ce129c26a8421110e18a42528471054e12b41e181b1027e067c06c8630805f02d4153893112360a7401783b111fa15142a3870312ba237c12d828d049a1c241bd84b6812b09d404a867d014a190204ac33b012a09d219dc8950e510256052809484d301043b2402f853a0cac134802e862306c434c427b910e240c26f88e509aa09ea114c92d04520732146c4fd0e4109ee1e180d9038d035e146800101ae105c13d428d8002035c14642fd83561c6a146c27b11b619aa13dc797072a19da06bc3110002235c06b867083fb0b3c0fe403f807e126a13ac721112a19c2114c47b057e1a120fdc8db0a7619ba0fcc40105fa101206bc1d10f2d025605a8095009e1a2438f4095809e1c82000c1fb00020254488400183f600040fc80d7069a18f405a845d0e4624144b1870d018a017c230870709261b741d881c3068e076c10341fb8002035c38e88950cd907e606b800103f202d444a804f0e3907e631e866d014a19e20f8c16b02ce1b120f1c46100cf221c472806682470a840e540d781ae000413981c102460a9c16a84a5094e06c42318471110e13541bc886b01b20f0c33c41238cda1e6443584610362221c47284d507ae1afa06bc00102460a9c16a84a508c6035c098c1630959048e33686e7016a058c09041058cf2103c314813f0841035e435862e81a70a9c25640a7914619ca000c00101a60af2005c00b014e07e2069c0d701460fb44b684e101ae09541e380d3019e08d405a839d073e04c40ff810508c20f9c0a740d792da2244049c1b101ad019e26a83c280b706c40d586928003000402d806711320a9c13d80b5054e0b5424c84a50e4a118c238840f070d024616a84a508c621ac034c1ab0c75019e1f682a705760b5425284b108c6120443581b1039a18840b08163008218b444980d9093602a425a405b8002016c38d88990f2a0a34335405b80022244335879510d606c423081c70d7a221c47284d507ad000618882bd07da26240b5800112de19ba000c3ed131205ac02d80b502460244049894704520734033806908f611f426a833b08e202d420788f303f6032c0e98000824702d405e88871285016e28b85190cde0734207847d06a2221c02d88be8243028c24e40d7812e1892052c095077d016e049809101ae05ac20780b711460f1420f847b08fe09d41da83bd08e206f4091812100b6111c0f1836f014a0fa40f88442887f240445f427b8cea09ec31d439982d609741cc435182d60d3c1a843d781b20f0e436897f117d0e961b083c2836f03fc331878703de1dfa07fc3a50f021d240db825d01fd0e960d983a4878b02dc49643a58e8a06dc32482ad0693095c3d4421d843a0d220f5c2b9008607aa1c9c25d04b61d9a129c3c509bd094612882530efd0e2626a88870d9d0e0634385fc84c302dc4a042398eda24343b54219860e101206bc40f01ae09820f9c411130e1a1a060c0a3018106de0db8047043217dc0f985df04720e042fd8891035617521c0c40f0b4e0dd643c88c6853325f4252421983e6177c10c8239836617e210cc23911a907ce2fe8411114e138c44488c70b4d03fe24888a2811323343a44047836e03fc0238089037304bc0e340898372062410c81f30366022414c878c83e7198c333840f016e0e4c23881bd10da02dc0b588a3024224b423e8887117e006c0f9429981120e0210cc1b9031202dc324874b118e028c2078461043604f444388e5017e21b400d804903e712f40fb41b9837206ac31b80890e2d06e632486f1114a1d2a023c0ff008e06e444c83d703e611fc0d981cd0f0e05c437141b9913207040dc41f38c9207bc3a440ff808e086446a81b9038e0d8436e81f3034a0a6415083f3016609b40e581cf010603fc1d24219825e08e40dc8189038208640d9866501121e3210cc64907761d220dcc219091e06e210cc6f1035e1d22023c0470712086421f86630cd218ac0b8841106ea131221fc0b712161a0c3c589510dc90e260238219098e06c41c481c71266070a1c4c61d12161aea023c047043210fc0d881ab098e04bc22f84cd0712022404b84c10cc513361b481c112b5117e10c843f035604bc3b1836907120224266825f0cc510fe05b82d7030e129422f866884331924485874c808f04bc05b84c7057608641c4843f0312011c22984a5099e02f416a88b9011e0aac1d884cd039e0ca449744cd8e5a022432a4047898e118c45688c71206011c329443f843207121c4c7911216199a10cc06302ee09b41b283690cfe0e8c21f821907110f5e4608889119a0f5a263c4c70cd2) (ReplayFast.packedGroup 6 0x2143a9864b020e0ee43a281b50d4205d404f404d836601342f381ef036d01360d9804d07761682026c1b9010a23342538887094a11c41fb8189081e02dc1dd88e711e207a445f862910da032c0de81f10c92142c28683b1076607ec1db8057003605ec0fb811d067a0d2c437804d075e1134161864d05b20b440bb809306060baa0f4c1d303d107fe000860283f70ec44c8824e83e321ec46641e9881e11e20f3c609047e16ba0f0c0a307ca0d0c46341d18c1a00043ae41cb8eb2000430441b78ca200042d74025838e05dc103823b0049067e20881bc82fb236c2d041798c9200042d3416d8c8600042d1415f800222f42d2415986a20afc24e4105820a13fa0a0c7570002181a091c88b08590416000855481af075c0ec80d6807704dc01d40158556005206fc2c50975037635180010b79036e3a780010bfd029e17b84a2812325242f1404d8c8a0d3c328402b888208c411b802b03d20b6c026408d84a6240a02cc059120500fe04683d48007000c06d803e80db000437984730ea9016e020811a80b3019c26f405180b20d4c0a0402586ca00940318050808b0f44406402f827e0ba2000c1b3000100861f7833e80270a041ac400d80ca057a000c02f0042016c000800d008e02dc06e8665050a017c3c789550ef5003615a800d01be029c022400d80b600841ec809104aa0d744aa800d01aa004c28e857f0a8201b4035817d0fa5024605b80910486016c0d5863c808b016c08283ff011e008402d804101660a5c0508045092a118c25282d5055606ac37f40a780b6029c082c1b1012e1b22053c05b01be027415a8021014e072c050849508c6129416a82ab051a1dba06fc05b0cf206ac31e80df0362067a06fc05b0cf20084053865705560b5425684a7110e1354033810501b218ba06ec0b70002011c111805b0f1a06ac207871506aa06c437186b701b203740338769094e0782017c05b016e00043c080210cda21ac23088e503621afc0bc80df0f320f6401740df914a260438e809f0dcd02a61088999017d027e04e82b5013d029e021809d056a0a5c022409386be09ca048c05b03561c9a010c00100b606dc15a80210f2602dc33980910d06023c0e6895902c207c43748041016602a40d5849b01b21c8a048c0b7017a0ffc443847d01210086000805b036e0084049805b03a219b2010c0a70356016c31e854110d6118c25282d70d1e097437f80210e0d029e02d802e8127000402d81b707b21174049409f83960364020894a81270ad402d851d0cf2027c0b5865d095a008415586568123016c0534069882225ac481405b80b601a404888ff011e0ffc1e683d9123608e2048c05b00d200040488093097222640d5804704461c6423b88770556111419b86fa8127079c048c1c11266115c04880471132024c063c0b50699024e02380590c3a05b41148668812306c4359406980b600040348091018e23fc04783ff012623fc04781230675031e049815911b60902048c069012212e405a8945091902460f3806987b201a404880df018e06c435a40df83621872048c0691122011c04880c70f1621dc126825105a60e4a063c047012b097412b82d68123011c33180df0cd101a61ec88910efe1984243878480b707fc04a806903f60244063822504f6016a112c27b04e9031e04a806903fe07ec149822500b7016c41a80c6844b0acc195840307621b3411280c7887607340638453094a24e416a808f055602940d5870085270254034809103f607fc120886b03560ffc231808f094a029416a82ab0e0509ee1508885047909d60d5831084d300241338246848306ac39041ff83f60254034809102b207fc11cc1ab047107fe159833b03fe06ac31f41ff8656101c1d8840307c20cb444d82ab035618d20acc1ab0c71031e0ac80c6814b010c19482970149024619a82bc80d302540fd81ff00d20acc22e81ab10d6024423181b1055612941ff86950dfa0b5c0478043065e09341344069857a01a40d588d70c8108e60d8861483ff07ec17e809503a207fa112c1ab0e3d07fe335866f081e05ac21f841f06a2023c1d889610cb507ee04a815587a60a6c0aa4095800202540fd81e7097206ac0d88717048220d44b6871883f7000404a81fb0919079e0d58710812b00040ff81e7012a011c05b83ed04aa10dc204823910d611842318469110e129405f82d7044a0b0211cc513078d079e0ff858503ce08e43c2427381c2053a11cc583078d025615d8047012a0ffc435808f08c6129416a82d70556093411c8043065209a614b820c812b199c334868d0362137c30e8389012a18aa0ffc1fb0cc61dfc1b98939131e059c0b1808f02c21ad423586e083f707ec0b581cd08fe23044b789850cc107ee0b5804712de19820f3c783120606c40d584df0d6609ec388415587a602744cd84dd1246079c178412388220c4a06fc25d12e1027e12e82d7094e221c24584d511860ec41a7809f0841035e1248008813f037c44181db0905024e15983cd11f500be0d5871c8003000420b8001005e19b405a84110d161b4c47281bd02aa10bc0a984e311120a52000c001005e1e6c01780010a2219ea017c093005e035c04f8285013e02d409188f508a6118c23888ad03fe08242088293037a05742194123813e0ffc047812303621a4a091c2bb024624c204fc1b1013d)))) (q (q (ReplayFast.packedGroup 6 0x7cc3aa4031854210da012c01b0382009401883d9112206cc00085cb0bf20a9c098403180620094000801b0382010c01b88af0b9900de00080368087006c1ec8031004a00040e6847f1182219c47085f8806f058c2e54031803600940008031126607041ec8909008601a40e6816101e6170c29d85b88063006c1ec80250002070401885f7054e00dc25640318062006c1ec802511460094000847f1182219c46685f88063006c44883d9004a0704000803700620732021c47b08fe22b44608867120617f201bc00102c605ac2e4403188f611fc45688c110ce0e042fb4025803600941ec85df054e0b542528463118e1682015c3d9079e242401582c6804b009400d81c1010a00c41ec8043121600dc4aa8891009a098444384a710ce0222026c73b0e6608cc46640378e9a00dc39f40438c8a00dc0bc4031816e009400d822306c209b41ec8047054e219c2538887092602fc02b849f01be076c1d28278804b009400d83d90382021401887390e8e00de2e282608063006c0e08085016e0f640128037121600c4448851101fd00c639f80310e9900de326864502f200c612e8454804b006c1ec8223008e219c2528463118e02dc00d83d90446011c43384a7110e02fc02b8037059e0704042864d0c9e010c32382170062049c08f8165004a208c03b84ca8087096405b801b07b2088c0238867094e221c05e808f095612fc0e08085023e05941bb8081004a05bc18b82b9008609ac30b820d053e248201bc01b11220f64111804710ce00dc252836d0ca500de00d83d9044614ec023402b86522422012c08502ca190c18d825f073602041a583530c8e19141318217059e00ac48a823100c220aa00dc025003600dc0338025006e006c3b040378036104446c81b6803700dc012801b0122009401b801b0ea900de00d808d11b616a2019c5010002155a010c8d105e20c94010401b804a016400d8033004a006c02c804c8037016400d8025009e00042d880370bfa027426e80a50be6231c2f5825b037d00de08180b9081e00da027c02500b217a4329801b009e027426e80a50e7e028c00a8730809f016401286530172013a02cc05900020a1405388af0b59029e02c82850002006c48184e31182219c0bc809d09ba02942d2818704b6168a02cc059050a168202cc83500b222bc3274059906a006c02c838303420aac052816c813f260c07c880a812703c40cb406983460684178829b01ca248a00dc025003601a43aa809180021812034c01b11b601a2046c90d00d3192c00085a88037009400d80690036023400081e6811b06dc48585e680d31d84033c0010c21006e012801b00ce01a448184e311820004457814102aa219c2fb40698036009403480678002182c00080930b6100ce00085b10066183a00dc067004a02340c4801b0bc6242c326401b803605f2046c65301720554027c04f0e99006e48184df09aa259405b88e5033e0cf427188c1110e225c046840f030e02fc05e886704b2012400d81f70912113c10a4067804a013434684e3111222bc2f2886b0c9d01363af83bb0ca50096033804d03fe0092026c04d0122019c012800109fe14041e3409180ce00940e380db012200042dd8173012f16a405c8120812300042d480db01b2028c207800112f6231c09e816108c2047426a86d10bde018c36a814e809b019c0128001009a1802033c067004a0004048896d04aa0f1c0d884ea8123071c012800100ce02442d781cb0002144446385fb08c6137425289850be1024604b80010206024c0b08091013e14442fb4097800216ac0af84dd02d6034c0bc4093881e0dd2033c025009a074400081b90b96103c2d68103017205840b385bf013e17e401bc29910cd00960268037004a1d442aa8557078d009601b806707da05544588255078e142c27880a30a92030c46f8015049a00942a64067809a1d742f2864f016e231c2308887017e118c25284d50146086c047840f05aa041c16b886708420a941d887490456232c39d404583920ddc3a04037806e1d4c2f0804d0ea20fb402281c70c96231c23082bb0d421d3c03381a30292100c0758169021e205201bc037019e1574285809309e100de06880cd01a20fb415d8045014e100c1d883d107a6068c0ce8097006e0c3c07e8083021100de21e8409083200dc447831503ea030e1538870814f06f40e380d1008a013406180a70339030e1e8835a814f025c187830706e20c5c0c481010342052405380e1039e0ce40508147081e02e4061846108c611a447284d5094a06ec06588b908420b5443383a705de0a2414583c10912130c0e982d901da0c120a3c64d01d625e2080c147008603ac3fa81010f45051e0bd814701720692070c0e103360ebc17541bd846a03420bdc1e502f50696047809d07fe013c2ef419d8bce1d640db88c7016a118c02784a50e960b5c26e825d0e7905ee2078147017206ec23a88c111121a020a3c64d0b42190c033825f094e0a42068c04d0eba1d5c32780b90bca0ffc463804f020e023c23087490762135415a88cb0da21cea066c1d509e614344cd80b5009e154a022c17b07da0aec0228041038e03640ba811b022a03441f88323019a0ac411e8419034a067421e83af045e051a0bdc04d03721d74327808501b21794049c1e3118d020612c8377010101360d9804d0372) (q (ReplayFast.packedGroup 6 0x28c21380a1024a00da00dc07706960034014800901460bfc050801a80ef02a40028283001a00a40518009010604fc03b4083814a002203bc7c3031a1ec2038c7bb026a1f22035c2f307b9010620e8024807700941e68003076200c40d68008806300240268031000222a434f4019810601f4042400b801a0eaa001c0250102000c02082bb008e003400b83cd085210941e583ab0076011403b849b01ea023408c83fb065e01ac1a082c9043a087c005801880d700340048431108e06343f4405f8322002202ec04d00020ffc30b404d801e16da023c025013a0024006842700b1007e00e801f04ee1214225805d0002011c3a24033801e1782018c00f0d41005604c8018801f06ac004c00d001e02dc004800d0b9e00c437b801511da082200ac009001a173c01280310dee00cc37c82ad00d61bbc4aa80b5002a0d2437640338012003401940318012003405b80310df200ce48585ce806302dc004800d07da00cc0128413124e173c1ff82bb0062023c02681cf047a07e2019c009001a00941f68017124e12bc157807106e21bbc37681a90dd5002600680b7017200244a28014801302dc0068001017200940d985db001200cc36985dc8067000400b8183055e174c02f85d0801300cc000801702ce16d400489930ba2099c02f85d2816f003431980010b3d01ee3e187b103261f2a015c02b0bc601ec326890b01b500ae03d80db00020a142d54003800600aa004c009005500a60978028816b0da401540a9825e0c2a053c12f05f5029609787fa814704bc0d340a1825e061204ec14d0055025e09780e8812b05240154091829600aa046c145005502260a1802a810f05dc0154085829e00aa040c1750055018e031802a80f71d6c000860a805f02e420d4009801200ba03bc009024501c600482b680d300240fe403d801200f2033c00910f90196004841480c3002417540198012006202cc18b02fe04a2027c8650315006e0278059031a006c3ee4059881a1ee2027c3fd026a04e40c687bc806f013c0c68036809f20cc3e08133104900de1fe87de802f005c29b84f1019e035428580a30436023c0c8403386c600aa00bc1ab00b1005637a80010bb1003e37980010bad002600b80010012005400783d9121d00260198001009e075c00481d9119e00da019c04f010e0194134837103ae00240ec88cf0066157c2b0850d07c6138c444820909e5013e0308033001e0b9c17182df06d6013c19880670a96157c2a788b70ab1019e00082df009e0184173836b0a06141c27b834f00cd013e00a800f009e0022033c033001e0b8c16f83311006216a030c00f06ce0052019c00f0a0a00042ad4015804a003c03080010ab601840008015006614342b088cd016a129423182f5018a1564032808680c3005401bc00f0a1214144578500802b005400bc4f3001e06cc28240158002104c00a854f059e02ea00ac0010aa609542ac800f0ab60aa4019825d002d003e004800f04c6091c00a82e705c6035c1c28065006600dc2ac84f30a1a0ac447180a10a96097c26440378012003c131801501ae0004281816b00ee00cc41e825f0aa1003e00a800903aa00cc030841d006e019c000850309ee003c12e816b107620f40ee826509e9019e0308033002a019a01bc0610066005401b80678ab2153c279825d0a1a07541018553054e237a01bc1d903ae00240388161083a00540ea80010a0613dc007825d0f3e12ac25f803707da12841b88399072e0d2c015822702ea0994276831f09e900de00a8037002a01ec077406180ce0184019856109e6157c41a850c80cf005403082df05ce0dac01980090002140c27b85090a0e097448b840b04ca13d4155861280c30b7c00a82e706d60ac405080670002018428184f70a0e05ac1a7884080cf00cc2ac854f09e60254286406182c20054000850309ee141c0ac84e8802b018412a856100c2155c03380610a1a13cc41a80a30abe00542b7854e80cf0184254854a80c312a400084f500020954284800100660aac23b84e880b314dc00084ee80a304e4411404f84ca0812026c3ef043101161918968808721d40f5403785c60b9c1c28246805f0d8c0bb826d00c6037c190401b827e006a015c00d0385009600681c480430034071401b85f200ba006c01b038200940068021008617842d480b90b8e0fe40b1811f06e20dfc14785f480430034012801b005617bc2d480b9006e181420881c10b8e0414019811f033e11d4472849709be084c26985f50c02099c1e78020806f006c012800d0bc218140e085c7006e036a015c01b004a0414021837d0036009400685e10382171c0b18605008600ac4b986008087006c00680250bc207042e380db02e2025a01bc17110d1003600d81c10002021401280370e6e0984229847108c6003405b811f033e1d544aa87410416192a01bc00d0036000401281c1010a041408f803706fa1d5201bc0b70822067c23a845b0152125a006c01b004a00040e080850c9600340638736801b009400d8001001a192c06d80b70382021408f8165006e255c1b88044806f019403588750e81003600d802501b6000401b88910ea21cbc1ec874505520704042811f02ca010c39b864b01821d0410b8263118e078423281ed08de12dc12483710019010e130805108da116201bc01b004a036c00081c1010a) (ReplayFast.packedGroup 5 0x2c40178029050e0e441168845003e1f92017c00910be06643f64015805600b419e80490046003400e80e705da0c0402b8021000a0052016c023015a003400e893d008e002443181990fdd00ae00d800d0046007449e882f001202b40cc87e0803b008400d810b003a208c409815700e61f3a00ec0210216007440c815b00e61f42002c00d014e001200ec1510216054c03987cc802b008c006893d002a02b4014801d045a11241ab4029801221540cc87ea804b00240cc87b0800b006c002884100a21efa00dc02d0052009400d8003011a022400580fd100e00aa016c029004a023404484508053000c046800b0051009600d8003023a00bc000804c8037006c04680308037009400d8873082602340238089085200b2014c08d0112016a00dc025082610d41f98003011a011c044800b00360e84014803501b900ae0238089074200a40154033849a097412c873b05961d0a014c02910ba216c1c6883e80630024006805880530e3c420838b0722210a013c003002b000403b8691036a1bda001c03b00060aec006800911a20bc414d83eb002a0c64027401580120034059870f0302077a001c2bb0012005400182f1053602cc0898128802b0204001800d05e20cbc00b801507d60114012832700d20194100813700ce0fb448d8865053a0024013807904e2092c1a284b301f604ea013c02b001a2134007872b00da00ca00ac2bb00761002005c00d002e002c01f8015004e02ac057802904fe026404d830900d604ac137803c8053002c01f80ad002a0bcc1d8800d07be00c401b8450804f00fc005800d07b609f400a808f0052017200ac025007e10942148047010200b4012800b007e02b40408115061a02bc055842508520bcc00680170116009c1e4801500c200e41a082a308720fd2013c00b004a022c01f8081015e02ac212842905e6011c00683df0dae0ea416482a3004e01540424027810202b4013806300de01fc110824500860e8c08b403f80160094004818b001a011c43283ad08560b3401f83db05ca04b4042803785c20b7404380810665005604d801480170024094800b00bd001e2f280070e9100b602580530109004602081d0800f000400480830c9d0016088807102c204fc099882d001200144318011005a001c01b4011827e00340b0800510c60024099882d012e0b74008818f109101c6088816100e2003400480050f9601ec04b82dd0022063c3e1407b801200b4003807a80a7014c107408389321d42022c2bb008901de0d581ad035e1a92017c6a50d4e00bc30b40379092064c3f7402981ee027a00dc0f7012500160dc801b0152001400680290012))) (q (ReplayFast.packedGroup 2 0x1f4002801b001a1eec00a802100461efc0a887b7021624f43e580ad0049005600280090f6a065405687b0800b006400a800500ae006c023808500ea1f540ae8861021a056c40e4019802a006c023882c802b001400d834b003100160158049001a00741808023127a015c01080050e1e02b40168003002a) (q (ReplayFast.packedGroup 1 0x22000c005012a02440008047001a005c003864f0ea20044485875f0fe20324126803300261d5a002c005001a002c01380810235003e00785e4800b) (ReplayFast.packedGroup 0 0xc0008005001d00060008005835e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13659 : (runProg 6 (evenMask 217) (s13659,get4 s13659 0) p13659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h46 h64 h72 h76 h78 h80 h87 h92 h93 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u91 := (R u27 Z1360 27)
  have u31 := (R u29 (R u27 (R u23 Z1583 23) 27) 29)
  have u95 := (R (R (R (R (R Z1619 u79 79) u87 87) u91 91) u93 93) u96 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6625 u31 31) u64 64) u95 95) u128 128)
  have u105 := (R (R (R (R Z6626 u31 31) u64 64) u95 95) u128 128)
  have u47 := (R (R (R (R Z6627 u31 31) u64 64) u95 95) u128 128)
  have u111 := (R (R (R (R Z6628 u31 31) u64 64) u95 95) u128 128)
  have u28 := (R (R (R (R (R Z7747 u31 31) u64 64) u92 92) u95 95) u128 128)
  have u94 := (R (R (R (R (R Z7775 u30 30) u31 31) u64 64) u95 95) u128 128)
  have good : Claims4 f s13659 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7433 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1875,(R (R Z3101 u92 92) u128 128),(R (R Z5184 u78 78) u112 112)⟩,⟨(R u72 Z395 72),(R Z2202 u105 105),Z3619,Z5318⟩,⟨(R u28 Z1003 28),(R u113 Z2558 113),(R (R Z4172 u78 78) u112 112),Z5623⟩,⟨(R (R Z1302 u91 91) u93 93),Z2827,Z4664,(R Z5854 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7570 u31 31) u95 95),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1939,(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z5204 u79 79)⟩,⟨Z512,(R u107 Z2240 107),Z3741,(R (R Z5377 u96 96) u112 112)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z2659,(R Z4248 u79 79),(R Z5646 u112 112)⟩,⟨(R u94 Z1350 94),(R Z2888 u128 128),(R (R (R Z5063 u78 78) u79 79) u96 96),(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R (R Z7684 u64 64) u128 128),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,(R Z2020 u47 47),Z3322,(R Z5246 u79 79)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),Z3830,(R Z5410 u112 112)⟩,⟨(R Z1119 u30 30),(R u113 Z2718 113),Z4458,(R (R Z5769 u96 96) u112 112)⟩,⟨(R u94 Z1563 94),Z2970,(R Z5086 u78 78),Z6988⟩⟩,⟨⟨⟨(R u72 Z286 72),(R (R Z7850 u64 64) u128 128),(R u72 Z286 72),(R u72 Z286 72)⟩,Z2076,Z3462,(R (R Z5298 u79 79) u112 112)⟩,⟨Z927,(R u113 Z2512 113),Z3884,Z5495⟩,⟨Z1201,Z2774,(R Z4588 u96 96),(R Z5788 u96 96)⟩,⟨Z1768,Z2999,(R (R (R Z5152 u78 78) u96 96) u112 112),(R (R Z7226 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7464 u31 31) u95 95),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1886,Z3105,(R Z5188 u78 78)⟩,⟨(R u1 Z414 1),(R u43 Z2212 43),Z3665,Z5323⟩,⟨(R u28 Z1009 28),(R u113 Z2603 113),(R Z4188 u78 78),Z5631⟩,⟨Z1307,(R Z2839 u87 87),Z4684,Z5858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z7611 u31 31) u64 64) u95 95) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1956,(R u94 Z3203 94),(R (R Z5212 u79 79) u96 96)⟩,⟨(R u107 (R u76 Z547 76) 107),(R u43 Z2245 43),Z3760,Z5391⟩,⟨(R Z1091 u87 87),Z2671,(R Z4294 u112 112),Z5652⟩,⟨(R Z1357 u92 92),(R u113 Z2921 113),(R (R (R Z5068 u78 78) u79 79) u112 112),(R (R Z6880 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7729 u64 64) u128 128),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z2044 u111 111),Z3378,(R (R Z5271 u79 79) u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3860,Z5415⟩,⟨(R u94 Z1132 94),Z2731,(R Z4554 u96 96),(R Z5776 u96 96)⟩,⟨(R u94 (R (R Z1570 u78 78) u93 93) 94),Z2978,(R Z5098 u78 78),(R (R Z7033 u64 64) u128 128)⟩⟩,⟨⟨(R u23 Z317 23),Z2087,Z3467,(R Z5302 u79 79)⟩,⟨Z934,(R u113 Z2518 113),(R (R Z4124 u78 78) u79 79),Z5503⟩,⟨(R u23 Z1208 23),Z2780,Z4608,Z5804⟩,⟨Z1781,(R u43 (R u27 Z3019 27) 43),(R (R Z5156 u78 78) u96 96),(R (R (R (R Z7271 u31 31) u64 64) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7488 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1890,(R u45 (R u29 Z3121 29) 45),(R Z5192 u78 78)⟩,⟨Z466,(R u43 Z2223 43),Z3684,(R Z5342 u96 96)⟩,⟨Z1027,(R u113 Z2616 113),(R Z4228 u79 79),(R Z5638 u112 112)⟩,⟨Z1315,Z2853,(R Z4704 u112 112),Z5862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7635 u31 31) u95 95),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1990,(R (R (R Z3236 u31 31) u47 47) u64 64),(R Z5221 u79 79)⟩,⟨(R u80 (R u76 Z609 76) 80),(R u107 Z2270 107),Z3764,Z5401⟩,⟨Z1096,Z2675,Z4308,(R Z5760 u96 96)⟩,⟨(R u28 (R u27 Z1418 27) 28),Z2946,(R (R Z5072 u78 78) u79 79),(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7826 u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,Z2051,Z3420,(R (R Z5275 u79 79) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3874,(R Z5465 u96 96)⟩,⟨(R u23 Z1149 23),Z2749,(R Z4564 u96 96),(R (R Z5780 u96 96) u112 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z2987,(R Z5119 u78 78),(R (R Z7117 u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z382 72),(R Z2096 u112 112),Z3589,(R (R Z5306 u79 79) u112 112)⟩,⟨(R (R Z984 u87 87) u91 91),(R u49 Z2530 49),(R (R Z4150 u78 78) u96 96),(R Z5611 u96 96)⟩,⟨Z1216,Z2787,Z4626,(R Z5823 u112 112)⟩,⟨(R u43 Z1804 43),(R u107 Z3037 107),(R Z5170 u78 78),(R (R Z7292 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7511 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u109 Z1924 109),(R u109 Z3143 109),(R Z5199 u79 79)⟩,⟨(R u76 Z489 76),(R u107 Z2229 107),Z3722,Z5351⟩,⟨(R Z1040 u92 92),Z2634,(R (R Z4235 u79 79) u112 112),Z5642⟩,⟨(R u28 Z1323 28),(R Z2865 u64 64),Z4724,(R Z5866 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7665 u31 31) u95 95),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1994,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z5242 u79 79) u112 112)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u107 (R u76 Z2277 76) 107),Z3813,Z5406⟩,⟨Z1105,Z2681,(R Z4432 u96 96),(R Z5764 u96 96)⟩,⟨(R u28 Z1426 28),Z2958,(R Z5082 u78 78),Z6960⟩⟩,⟨⟨⟨Z267,(R (R Z7839 u64 64) u128 128),Z267,Z267⟩,Z2057,Z3455,(R Z5286 u79 79)⟩,⟨Z920,(R u49 Z2505 49),Z3879,(R Z5469 u96 96)⟩,⟨(R u23 Z1158 23),Z2762,(R Z4576 u96 96),(R Z5784 u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z2991,(R Z5123 u78 78),Z7200⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z2176 u41 41) u46 46),Z3613,(R Z5310 u79 79)⟩,⟨(R u28 Z991 28),(R u113 Z2554 113),(R Z4164 u78 78),(R Z5616 u96 96)⟩,⟨(R u72 Z1246 72),Z2815,Z4640,Z5839⟩,⟨Z1833,(R Z3073 u64 64),(R Z5180 u78 78),(R (R Z7410 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7442,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1879,(R Z3102 u92 92),(R (R Z5185 u78 78) u112 112)⟩,⟨(R u80 (R u72 Z396 72) 80),(R Z2203 u105 105),Z3620,Z5319⟩,⟨(R u28 Z1004 28),Z2575,(R Z4176 u78 78),Z5624⟩,⟨(R Z1304 u91 91),Z2830,(R Z4674 u112 112),(R Z5855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7577 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1943,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z5205 u79 79)⟩,⟨(R u43 (R u27 Z531 27) 43),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3756,(R Z5378 u96 96)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z2663,(R Z4252 u79 79),Z5647⟩,⟨(R u94 Z1351 94),(R Z2890 u128 128),(R (R Z5064 u78 78) u79 79),(R (R Z6798 u31 31) u95 95)⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z7686 u64 64) u128 128),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,(R Z2021 u47 47),Z3327,(R (R Z5268 u79 79) u96 96)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u109 Z2315 109),Z3842,(R Z5411 u112 112)⟩,⟨(R u94 Z1123 94),(R u113 Z2719 113),Z4460,(R Z5771 u96 96)⟩,⟨(R (R u94 (R (R Z1566 u78 78) u93 93) 94) u96 96),Z2973,(R Z5087 u78 78),(R (R Z6991 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z7851 u64 64) u128 128),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u72 Z2079 72),Z3463,(R Z5299 u79 79)⟩,⟨Z930,(R u113 Z2513 113),Z3885,Z5496⟩,⟨(R u23 Z1203 23),Z2775,Z4592,Z5796⟩,⟨Z1771,(R u43 Z3005 43),(R (R Z5153 u78 78) u96 96),Z7234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z7467 u31 31) u64 64) u95 95) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1887,(R u45 Z3108 45),(R Z5189 u78 78)⟩,⟨(R u65 Z437 65),(R u43 Z2213 43),Z3670,Z5324⟩,⟨Z1018,(R u113 Z2604 113),(R (R Z4214 u79 79) u96 96),Z5632⟩,⟨(R u28 Z1309 28),Z2841,Z4692,Z5859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7618,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1959,(R Z3205 u128 128),(R Z5216 u79 79)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u43 Z2247 43),Z3761,(R Z5392 u112 112)⟩,⟨(R Z1093 u93 93),Z2672,(R Z4296 u112 112),(R Z5753 u96 96)⟩,⟨(R u28 (R u27 Z1414 27) 28),(R u113 Z2928 113),(R (R Z5069 u78 78) u79 79),Z6904⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7732 u64 64) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z2048 u111 111),Z3380,(R (R (R Z5272 u79 79) u96 96) u112 112)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2360 109),Z3861,Z5417⟩,⟨(R u94 Z1138 94),Z2734,(R Z4556 u96 96),(R Z5777 u96 96)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),Z2983,(R Z5099 u78 78),(R (R Z7036 u64 64) u128 128)⟩⟩,⟨⟨(R u23 Z320 23),(R u72 Z2088 72),Z3488,(R (R Z5303 u79 79) u112 112)⟩,⟨(R u27 (R u23 Z941 23) 27),(R u113 Z2521 113),(R Z4126 u78 78),(R Z5608 u96 96)⟩,⟨(R u23 Z1210 23),Z2781,Z4612,Z5805⟩,⟨Z1782,(R u107 Z3028 107),(R Z5164 u78 78),(R (R Z7277 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7500 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u45 Z1892 45),(R u109 Z3134 109),(R Z5193 u79 79)⟩,⟨Z477,(R u43 Z2224 43),Z3708,(R Z5347 u112 112)⟩,⟨Z1031,(R u113 Z2617 113),(R Z4230 u79 79),Z5639⟩,⟨Z1317,Z2856,(R Z4708 u112 112),(R Z5863 u112 112)⟩⟩,⟨⟨⟨Z87,Z7639,Z87,Z87⟩,Z1991,(R (R Z3237 u31 31) u47 47),(R (R Z5237 u79 79) u96 96)⟩,⟨(R (R u76 Z615 76) u92 92),(R u107 Z2271 107),Z3765,(R Z5403 u112 112)⟩,⟨Z1098,Z2676,(R Z4352 u112 112),(R Z5761 u96 96)⟩,⟨(R u28 (R u27 Z1420 27) 28),Z2947,(R Z5073 u78 78),Z6933⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7829 u64 64) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,Z2052,Z3451,(R (R Z5276 u79 79) u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z2457 u16 16) u46 46) u47 47),Z3875,(R Z5466 u96 96)⟩,⟨(R u23 Z1151 23),Z2750,(R Z4568 u96 96),(R (R Z5781 u96 96) u112 112)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z2988,(R Z5120 u78 78),(R (R Z7120 u31 31) u95 95)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z2155,Z3591,(R Z5307 u79 79)⟩,⟨(R Z985 u87 87),(R u113 Z2550 113),(R (R Z4152 u78 78) u96 96),(R (R Z5612 u96 96) u112 112)⟩,⟨Z1219,Z2795,Z4628,Z5824⟩,⟨(R u107 Z1815 107),(R u107 Z3042 107),(R Z5171 u78 78),Z7399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z7545 u31 31) u64 64) u95 95) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u109 Z1925 109),(R u109 Z3145 109),(R Z5200 u79 79)⟩,⟨(R u76 Z500 76),(R u107 Z2230 107),Z3733,(R Z5373 u96 96)⟩,⟨(R Z1041 u92 92),Z2645,(R (R Z4236 u79 79) u112 112),(R Z5643 u112 112)⟩,⟨(R u94 Z1338 94),(R Z2866 u64 64),Z4732,(R Z5867 u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z7672 u64 64) u128 128),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1995,(R (R (R Z3262 u95 95) u111 111) u128 128),(R Z5243 u79 79)⟩,⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R u107 (R u76 Z2278 76) 107),Z3816,Z5407⟩,⟨Z1107,(R u49 Z2687 49),Z4444,(R Z5765 u96 96)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),Z2959,(R (R Z5083 u78 78) u112 112),(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z7845 u64 64) u128 128),(R Z270 u8 8),(R Z270 u8 8)⟩,Z2060,Z3456,(R (R Z5287 u79 79) u112 112)⟩,⟨Z921,(R u113 Z2507 113),Z3880,(R Z5470 u96 96)⟩,⟨(R u23 Z1160 23),Z2768,(R Z4580 u96 96),(R Z5785 u96 96)⟩,⟨Z1731,Z2993,(R Z5124 u78 78),(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z2178 u41 41) u46 46),Z3614,(R Z5311 u79 79)⟩,⟨(R u28 Z994 28),(R u113 Z2555 113),(R Z4166 u78 78),Z5619⟩,⟨Z1254,Z2816,Z4652,Z5840⟩,⟨Z1841,Z3080,(R Z5181 u78 78),(R (R Z7415 u31 31) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7443 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1884,(R (R Z3103 u92 92) u128 128),(R (R Z5186 u78 78) u112 112)⟩,⟨(R u80 (R u72 Z399 72) 80),(R Z2204 u105 105),Z3641,Z5321⟩,⟨(R u28 Z1006 28),Z2600,(R Z4180 u78 78),Z5626⟩,⟨(R Z1305 u93 93),(R Z2835 u87 87),(R Z4676 u112 112),(R Z5856 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7584,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1947,(R u94 Z3191 94),(R Z5206 u79 79)⟩,⟨(R u43 (R u27 Z532 27) 43),Z2242,Z3758,(R Z5379 u96 96)⟩,⟨(R (R Z1089 u87 87) u93 93),Z2665,(R Z4274 u96 96),Z5648⟩,⟨(R u94 Z1352 94),(R Z2892 u128 128),(R (R Z5065 u78 78) u79 79),(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z7687 u64 64) u128 128),(R u72 Z186 72),(R u72 Z186 72)⟩,Z2034,Z3328,(R (R Z5269 u79 79) u96 96)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u109 Z2316 109),Z3845,Z5412⟩,⟨(R u94 Z1126 94),(R u113 Z2720 113),Z4466,(R (R Z5774 u96 96) u112 112)⟩,⟨(R (R u94 (R (R Z1568 u78 78) u93 93) 94) u96 96),Z2975,(R (R Z5092 u78 78) u96 96),(R (R Z7021 u64 64) u128 128)⟩⟩,⟨⟨Z300,(R u72 Z2082 72),Z3464,(R Z5300 u79 79)⟩,⟨Z932,(R u113 Z2515 113),Z3886,Z5498⟩,⟨(R u23 Z1205 23),Z2776,Z4596,(R Z5802 u112 112)⟩,⟨Z1772,(R u43 (R u27 Z3009 27) 43),(R (R Z5154 u78 78) u96 96),(R (R Z7237 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7485 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1888,(R u45 Z3113 45),(R Z5190 u78 78)⟩,⟨(R u65 Z440 65),(R u43 Z2214 43),Z3672,Z5325⟩,⟨Z1021,(R u113 Z2605 113),(R (R Z4216 u79 79) u96 96),Z5635⟩,⟨(R u28 Z1310 28),Z2844,(R Z4696 u112 112),Z5860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7629 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1962,(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z5218 u79 79)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u43 Z2248 43),Z3762,Z5394⟩,⟨(R (R Z1094 u87 87) u93 93),Z2673,Z4304,(R Z5755 u96 96)⟩,⟨(R u28 (R u27 Z1415 27) 28),(R u113 Z2937 113),(R (R Z5070 u78 78) u79 79),Z6905⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z7807 u31 31) u64 64) u95 95) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,Z2049,Z3412,(R (R Z5273 u79 79) u96 96)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2361 109),Z3866,(R Z5433 u96 96)⟩,⟨(R u94 Z1139 94),Z2736,(R Z4558 u96 96),(R Z5778 u96 96)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z2984,(R Z5101 u78 78),(R (R Z7094 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u72 Z2091 72),Z3531,(R (R Z5304 u79 79) u112 112)⟩,⟨(R u23 Z943 23),Z2522,(R Z4128 u78 78),(R Z5609 u96 96)⟩,⟨Z1212,Z2784,Z4616,Z5806⟩,⟨Z1784,(R u107 Z3031 107),(R Z5166 u78 78),(R (R Z7286 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7504 u31 31) u95 95),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1913,(R u109 Z3137 109),(R Z5195 u79 79)⟩,⟨Z478,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3710,Z5348⟩,⟨(R Z1036 u92 92),Z2626,(R Z4232 u79 79),Z5640⟩,⟨(R u28 Z1321 28),(R Z2861 u64 64),Z4712,(R Z5864 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7642 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1992,(R (R Z3258 u111 111) u128 128),(R Z5238 u79 79)⟩,⟨(R u45 Z622 45),(R u107 (R u76 Z2272 76) 107),Z3769,Z5404⟩,⟨Z1099,Z2677,Z4360,(R Z5762 u96 96)⟩,⟨(R u28 (R u27 Z1422 27) 28),Z2952,(R Z5075 u78 78),(R (R Z6945 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7832 u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2054,Z3452,(R Z5279 u79 79)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3876,(R Z5467 u96 96)⟩,⟨(R u23 Z1152 23),Z2754,(R (R Z4570 u96 96) u112 112),(R (R Z5782 u96 96) u112 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z2989,(R Z5121 u78 78),(R (R Z7169 u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z385 72),Z2171,Z3595,(R Z5308 u79 79)⟩,⟨(R (R Z988 u87 87) u91 91),(R u113 Z2551 113),(R Z4156 u78 78),(R Z5613 u96 96)⟩,⟨(R u72 Z1239 72),(R u23 Z2796 23),(R Z4632 u112 112),Z5825⟩,⟨(R u107 Z1818 107),(R Z3047 u91 91),(R (R Z5173 u78 78) u112 112),(R (R Z7403 u31 31) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7563 u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u109 Z1930 109),Z3158,(R Z5202 u79 79)⟩,⟨(R u76 Z501 76),(R u107 Z2238 107),Z3735,(R Z5374 u96 96)⟩,⟨Z1042,Z2646,(R Z4242 u79 79),(R Z5644 u112 112)⟩,⟨(R u94 Z1339 94),Z2867,(R (R Z5057 u78 78) u79 79),(R Z5868 u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z7677 u64 64) u128 128),(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z2017 u47 47),(R (R Z3263 u95 95) u111 111),(R Z5244 u79 79)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R u45 Z2309 45),Z3817,(R Z5408 u112 112)⟩,⟨Z1108,(R u49 Z2688 49),(R Z4452 u112 112),(R Z5766 u96 96)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),Z2963,(R Z5084 u78 78),Z6971⟩⟩,⟨⟨⟨Z272,(R (R Z7847 u64 64) u128 128),Z272,Z272⟩,Z2063,Z3458,(R Z5289 u79 79)⟩,⟨Z923,(R u113 Z2508 113),Z3881,(R Z5471 u96 96)⟩,⟨(R u23 Z1164 23),Z2771,(R Z4582 u96 96),(R Z5786 u96 96)⟩,⟨Z1742,Z2994,(R Z5126 u78 78),Z7215⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z2197,Z3615,(R Z5312 u79 79)⟩,⟨(R u28 Z998 28),(R u113 Z2556 113),(R Z4168 u78 78),Z5621⟩,⟨(R u29 (R u27 Z1255 27) 29),Z2818,(R Z4656 u112 112),Z5841⟩,⟨Z1858,(R Z3099 u128 128),(R Z5182 u78 78),(R (R Z7426 u31 31) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7463 u31 31) u95 95),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1885,(R (R Z3104 u92 92) u128 128),(R Z5187 u78 78)⟩,⟨(R u72 Z402 72),(R Z2205 u105 105),Z3654,(R Z5322 u112 112)⟩,⟨(R u28 Z1007 28),(R u113 Z2602 113),(R Z4184 u78 78),Z5629⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z2836 u87 87),Z4680,Z5857⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7608 u31 31) u95 95),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1955,(R u94 Z3202 94),(R Z5207 u79 79)⟩,⟨(R u107 (R u76 Z542 76) 107),(R u43 Z2243 43),Z3759,(R Z5381 u96 96)⟩,⟨(R (R Z1090 u87 87) u93 93),Z2669,(R Z4276 u96 96),Z5651⟩,⟨Z1353,(R u49 Z2902 49),(R (R Z5067 u78 78) u79 79),(R (R Z6858 u31 31) u95 95)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R (R Z7711 u31 31) u64 64) u95 95) u128 128),(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z2043 u111 111),Z3375,(R (R Z5270 u79 79) u96 96)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u109 Z2325 109),Z3854,Z5413⟩,⟨(R u94 Z1129 94),(R u113 Z2726 113),Z4468,(R Z5775 u96 96)⟩,⟨(R (R u94 (R (R Z1569 u78 78) u93 93) 94) u96 96),Z2976,(R (R Z5097 u78 78) u112 112),(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨(R u23 Z314 23),(R u72 Z2085 72),Z3465,(R Z5301 u79 79)⟩,⟨Z933,(R u113 Z2516 113),Z3962,(R Z5500 u112 112)⟩,⟨(R u23 Z1206 23),Z2777,(R Z4604 u112 112),Z5803⟩,⟨Z1780,(R u43 (R u27 Z3018 27) 43),(R (R Z5155 u78 78) u96 96),Z7246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7487 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1889,(R u45 (R u29 Z3115 29) 45),(R Z5191 u78 78)⟩,⟨Z459,(R u43 Z2222 43),Z3680,Z5326⟩,⟨Z1025,(R u113 Z2614 113),(R Z4220 u79 79),Z5637⟩,⟨(R u28 Z1311 28),Z2847,(R Z4700 u112 112),Z5861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7632 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1964 u46 46),(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z5219 u79 79)⟩,⟨(R u80 (R u76 Z604 76) 80),(R u43 Z2250 43),Z3763,Z5396⟩,⟨Z1095,Z2674,Z4306,(R (R Z5756 u96 96) u112 112)⟩,⟨(R u28 (R u27 Z1417 27) 28),(R Z2942 u105 105),(R (R Z5071 u78 78) u79 79),Z6913⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7822 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,Z2050,Z3415,(R (R Z5274 u79 79) u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2363 109),Z3873,(R Z5464 u96 96)⟩,⟨Z1144,Z2748,(R Z4560 u96 96),(R (R Z5779 u96 96) u112 112)⟩,⟨Z1678,Z2985,(R (R Z5117 u78 78) u96 96),(R (R Z7106 u64 64) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R u72 Z2094 72),Z3540,(R (R Z5305 u79 79) u112 112)⟩,⟨(R (R Z983 u87 87) u91 91),(R u49 Z2527 49),(R Z4138 u78 78),(R Z5610 u96 96)⟩,⟨Z1214,Z2786,Z4624,Z5814⟩,⟨(R u43 Z1789 43),(R u107 Z3033 107),(R (R Z5167 u78 78) u112 112),(R (R Z7289 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7507,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u109 Z1918 109),(R u109 Z3139 109),(R (R Z5198 u79 79) u96 96)⟩,⟨(R Z483 u12 12),(R u107 Z2228 107),Z3719,Z5350⟩,⟨(R Z1037 u92 92),Z2628,(R (R Z4233 u79 79) u112 112),Z5641⟩,⟨(R u28 Z1322 28),(R Z2864 u64 64),Z4716,(R Z5865 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7663 u31 31) u95 95),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1993,(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z5241 u79 79)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u107 Z2276 107),Z3792,Z5405⟩,⟨Z1102,Z2678,(R Z4430 u96 96),(R (R Z5763 u96 96) u112 112)⟩,⟨(R u28 Z1424 28),Z2957,(R (R Z5078 u78 78) u96 96),(R (R Z6958 u64 64) u128 128)⟩⟩,⟨⟨⟨Z247,(R (R Z7836 u64 64) u128 128),Z247,Z247⟩,Z2055,Z3454,(R Z5282 u79 79)⟩,⟨Z905,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3878,(R (R Z5468 u96 96) u112 112)⟩,⟨(R u23 Z1154 23),Z2757,(R (R Z4572 u96 96) u112 112),(R Z5783 u96 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z2990,(R (R Z5122 u78 78) u112 112),Z7191⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z2175,Z3596,(R Z5309 u79 79)⟩,⟨Z989,(R u113 Z2552 113),(R Z4160 u78 78),(R Z5614 u96 96)⟩,⟨(R u72 Z1243 72),(R u23 Z2797 23),Z4636,Z5827⟩,⟨(R u107 Z1819 107),Z3052,(R Z5179 u78 78),Z7406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7567,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u109 Z1936 109),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z5203 u79 79) u112 112)⟩,⟨(R Z510 u78 78),(R u107 Z2239 107),Z3739,(R Z5376 u96 96)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z2647,(R Z4244 u79 79),(R Z5645 u112 112)⟩,⟨Z1342,Z2873,(R (R Z5060 u78 78) u79 79),(R (R Z6785 u31 31) u95 95)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z7681 u64 64) u128 128),(R u72 Z179 72),(R u72 Z179 72)⟩,(R Z2018 u47 47),Z3321,(R Z5245 u79 79)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R u45 Z2311 45),Z3829,(R Z5409 u112 112)⟩,⟨Z1111,(R u113 Z2714 113),Z4456,(R Z5767 u96 96)⟩,⟨(R (R u29 Z1492 29) u31 31),Z2965,(R Z5085 u78 78),(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R (R Z7848 u64 64) u128 128),(R u72 Z277 72),(R u72 Z277 72)⟩,Z2066,Z3460,(R Z5292 u79 79)⟩,⟨Z924,(R u113 Z2509 113),Z3882,(R Z5472 u96 96)⟩,⟨(R (R u23 Z1172 23) u31 31),Z2773,(R Z4584 u96 96),(R Z5787 u96 96)⟩,⟨Z1756,Z2996,(R (R Z5151 u78 78) u96 96),Z7223⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z2201,Z3618,(R Z5317 u96 96)⟩,⟨(R u28 Z1000 28),(R u113 Z2557 113),(R (R Z4170 u78 78) u112 112),Z5622⟩,⟨(R (R Z1301 u91 91) u93 93),Z2821,Z4662,(R Z5853 u112 112)⟩,⟨Z1864,(R (R Z3100 u92 92) u128 128),(R (R Z5183 u78 78) u112 112),Z7429⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13659 ok13659)
