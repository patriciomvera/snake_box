import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s16278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969471202164800) (lf 57349) (lf 57349)) (lf 31339638579237) (lf 66527500509225) (lf 3359103)) (node (node (lf 1207006482449645572) (lf 15570567272) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 8523358271) (lf 13577312605488510992432) (lf 131954482544752)) (node (node (lf 319523) (lf 16376103028) (lf 319523) (lf 319523)) (lf 114912724082829) (lf 139104664395965) (lf 13690830920)) (node (lf 11879669925) (lf 6510321749) (lf 3375425) (lf 1144046255204073500))) (node (node (node (lf 1409392645) (lf 96766150443016) (lf 1409392645) (lf 1409392645)) (lf 103915996881045) (lf 8255283307) (lf 13826023502)) (node (node (lf 12013707411) (lf 107763145932836) (lf 12013707411) (lf 12013707411)) (lf 139650796011678) (lf 1085497268139327664) (lf 17046683676)) (node (lf 1368103) (lf 100948774286038799349235726) (lf 3293443) (lf 139651802185806)) (node (lf 846773498378748044) (lf 1585320401457348688) (lf 3424597) (lf 819742001653530654))) (node (node (node (lf 1006706695) (lf 96766553096206) (lf 1006706695) (lf 1006706695)) (lf 12752183474) (lf 15906726093) (lf 107212987596830)) (node (node (lf 10805747849) (lf 96768432144426) (lf 10805747849) (lf 10805747849)) (lf 581699) (lf 68727329169461) (lf 11275075624)) (node (lf 31339370061863) (lf 62127843418185) (lf 3440925) (lf 756691601501437980)) (node (lf 4228210727) (lf 1990819) (lf 3309923) (lf 1134999473396383784))) (node (node (node (lf 1006739467) (lf 134150351650836) (lf 1006739467) (lf 1006739467)) (lf 1414197357364789290) (lf 140203773485263) (lf 13086916680)) (node (node (lf 1279072873654419468) (lf 104466221613112) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 12101532530700077023300) (lf 2056315) (lf 12214403126)) (node (lf 128104447402149) (lf 679959) (lf 3211569) (lf 864791188308672540)) (node (lf 16174817457) (lf 15906676933) (lf 3482023) (lf 9298239976024551850036)))) (node (node (node (node (lf 1204357) (lf 131949449314388) (lf 1204357) (lf 1204357)) (lf 64324987412517) (lf 108807751488355205487591464) (lf 3473791)) (node (node (lf 1171471) (lf 6494001601647080685604) (lf 1171471) (lf 1171471)) (lf 516127) (lf 132507192107217) (lf 11274616860)) (node (node (lf 1400995) (lf 114362363281476) (lf 1400995) (lf 1400995)) (lf 114912724033677) (lf 9335178535360133824700) (lf 16107044936)) (node (lf 12684976293) (lf 6241820749) (lf 3522881) (lf 7084306415907579953182))) (node (node (node (lf 4630683653) (lf 12617580552) (lf 4630683653) (lf 4630683653)) (lf 1098981675319574676) (lf 16040960235) (lf 1597536)) (node (node (lf 29139004465157) (lf 130852890460196) (lf 29139004465157) (lf 29139004465157)) (lf 175926223028272) (lf 16846315699) (lf 105563719991326)) (node (lf 88859811120682653817520134) (lf 114363102478478) (lf 3227913) (lf 16912449620)) (node (lf 1062952877562298508) (lf 876647) (lf 3359067) (lf 1134993975838146590))) (node (node (node (lf 9597689991) (lf 87970862792724) (lf 9597689991) (lf 9597689991)) (lf 35737953558581) (lf 15906676941) (lf 1134999473395925027)) (node (node (lf 10738630792) (lf 8781587021274110623786) (lf 10738630792) (lf 10738630792)) (lf 46734412161093) (lf 138554908754148) (lf 139649252048936)) (node (lf 31339370061861) (lf 131955422773452) (lf 3408159) (lf 86869471903772)) (node (lf 7449600043) (lf 7047258181) (lf 3309929) (lf 819754096281436212))) (node (node (node (lf 9597722763) (lf 11141382182) (lf 9597722763) (lf 9597722763)) (lf 12953559221) (lf 1080995317913796814) (lf 138551552344136)) (node (node (lf 10551960982613777399822) (lf 936856480001851448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12101532530700077006856) (lf 1007731) (lf 12214796342)) (node (lf 97318121808009) (lf 12618104422855913029654) (lf 3391797) (lf 100063611633692)) (node (lf 3691421747) (lf 1892455) (lf 3408249) (lf 9298023804341949300790)))) (node (node (node (node (lf 1204363) (lf 139646433427552) (lf 1204363) (lf 1204363)) (lf 64325255864341) (lf 131957033582820) (lf 1335324)) (node (node (lf 113810124955783) (lf 792723698129174564) (lf 113810124955783) (lf 113810124955783)) (lf 8523341879) (lf 132507191877809) (lf 589852)) (node (node (lf 10773348921001831055364) (lf 130855843250256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8707854109071898132676) (lf 14093884496544365527102) (lf 13690896460)) (node (lf 12685025445) (lf 6241755165) (lf 3293509) (lf 9297915704756752678942))) (node (node (node (lf 11074084997) (lf 91268860657676) (lf 11074084997) (lf 11074084997)) (lf 31339772796967) (lf 1941613) (lf 16913031292)) (node (node (lf 10182981059645083369476) (lf 8560081975002093977638) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106115691323553) (lf 66528306159701) (lf 10604183582)) (node (lf 1035927981128999074) (lf 1712209) (lf 3293453) (lf 16912449632)) (node (lf 3288686607) (lf 1990885) (lf 3375457) (lf 1134993975838441502))) (node (node (node (lf 1188972292462395396) (lf 96766955749396) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 66524279136297) (lf 8523751535) (lf 1080962874132160564)) (node (node (lf 10671579283) (lf 11811618864) (lf 10671579283) (lf 10671579283)) (lf 1026932878448541828) (lf 8523817079) (lf 113261777895476)) (node (lf 57728185999397) (lf 16107839692) (lf 3522847) (lf 918826688060915740)) (node (lf 7449403407) (lf 7315693605) (lf 3244397) (lf 864790092555223092))) (node (node (node (lf 10403045515) (lf 11946688562) (lf 10403045515) (lf 10403045515)) (lf 1564735) (lf 62129856946281) (lf 113262784675918)) (node (node (lf 105014032031887) (lf 15838576696) (lf 105014032031887) (lf 105014032031887)) (lf 1679437) (lf 16980599019) (lf 112163071557696)) (node (lf 792726454291169416) (lf 1007643) (lf 3424567) (lf 112155286896668)) (node (lf 133602945179827) (lf 16040927463) (lf 3187075) (lf 1135007169977974838)))) (node (node (node (node (lf 7158066364012550996100) (lf 1540191) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103915996995733) (lf 131957033582760) (lf 12886237248)) (node (node (lf 113260302033030) (lf 1044925280483213348) (lf 113260302033030) (lf 113260302033030)) (lf 140200686117047) (lf 132506789224625) (lf 786460)) (node (lf 15369314469) (lf 8707854109071898083468) (lf 17114808510) (lf 139651667968076)) (node (lf 15906250893) (lf 778319) (lf 3359055) (lf 810734800788160542))) (node (node (node (lf 13221601413) (lf 12617613324) (lf 13221601413) (lf 13221601413)) (lf 93696104730989123407855638) (lf 13429734148749317144652) (lf 13087211548)) (node (node (lf 3691175955) (lf 855787294433984550) (lf 3691175955) (lf 3691175955)) (lf 106115624206496) (lf 68727597867061) (lf 100066832859176)) (node (lf 26940786663461) (lf 53331750412361) (lf 3293461) (lf 139654083887216)) (node (lf 7449485351) (lf 1892547) (lf 3490145) (lf 8855301938875533361192))) (node (node (node (lf 11342520455) (lf 104463537258516) (lf 11342520455) (lf 11342520455)) (lf 66524816023593) (lf 140203907735787) (lf 107214598307894)) (node (node (lf 10478164980977407000588) (lf 11945836594) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 57729796874309) (lf 1693419988264583272) (lf 12080578612)) (node (lf 57727649128457) (lf 12544200348022960848916) (lf 3260709) (lf 1134999473395925020)) (node (lf 7583834161) (lf 16443580645) (lf 3285391) (lf 98964100350004))) (node (node (node (lf 1155085) (lf 1540256) (lf 1155085) (lf 1155085)) (lf 8523358271) (lf 62129722695761) (lf 139651063988308)) (node (node (lf 104464276209806) (lf 13960183888) (lf 104464276209806) (lf 104464276209806)) (lf 59928820162573) (lf 1711436586065756252) (lf 131954281152576)) (node (lf 1044931881915941000) (lf 1810587) (lf 3391803) (lf 6443139100)) (node (lf 8929043885775664726162) (lf 62129454243913) (lf 3416479) (lf 918839883542921280))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105561170116672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 31339638579221) (lf 108807751488355205487820872) (lf 3383707)) (node (node (lf 9887797112474035109892) (lf 15839002732) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 516151) (lf 13577312605488510795824) (lf 1135039060579942512)) (node (node (lf 417827) (lf 8781587032269226901566) (lf 417827) (lf 417827)) (lf 112713566560397) (lf 1139548161054703836) (lf 13825065032)) (node (lf 12685025451) (lf 6510321741) (lf 3408193) (lf 138546787581980))) (node (node (node (lf 2483134469) (lf 103363220275208) (lf 2483134469) (lf 2483134469)) (lf 134702322458773) (lf 7315742795) (lf 786467)) (node (node (lf 12013756563) (lf 114360215797796) (lf 12013756563) (lf 12013756563)) (lf 1581121) (lf 1990771) (lf 92369580261406)) (node (lf 3691323431) (lf 100949364644900102929465358) (lf 3318163) (lf 786516)) (node (lf 1062952877965000868) (lf 193520556818524) (lf 3490133) (lf 864777997927317534))) (node (node (node (lf 2617319431) (lf 12617629710) (lf 2617319431) (lf 2617319431)) (lf 12282380454) (lf 16175177957) (lf 92365419511843)) (node (node (lf 1319061) (lf 11408965674) (lf 1319061) (lf 1319061)) (lf 1614019) (lf 112434676557187077582389300) (lf 131952670539816)) (node (lf 26940786663433) (lf 62128917192781) (lf 3490077) (lf 810734797835190300)) (node (lf 2886000655) (lf 8929278100447367282850) (lf 3342691) (lf 1144006672785342504))) (node (node (node (lf 2885787659) (lf 801730904363253796) (lf 2885787659) (lf 2885787659)) (lf 1414197357364789274) (lf 140203773452495) (lf 13087014984)) (node (node (lf 1302559) (lf 127555966140472) (lf 1302559) (lf 1302559)) (lf 12101424440460528091144) (lf 8523849851) (lf 12214501430)) (node (lf 97318121824393) (lf 778311) (lf 3244337) (lf 100060390408220)) (node (lf 132504104607913) (lf 16443547845) (lf 3277173) (lf 1144013269855305780)))) (node (node (node (node (lf 1138823) (lf 1135039055815114836) (lf 1138823) (lf 1138823)) (lf 64324987412501) (lf 108807751488355205353373736) (lf 3506559)) (node (node (lf 2080497675) (lf 747687701855387684) (lf 2080497675) (lf 2080497675)) (lf 1040447) (lf 132507192107185) (lf 12080021532)) (node (node (lf 1466531) (lf 127556503011396) (lf 1466531) (lf 1466531)) (lf 121510062301325) (lf 1139544861982818492) (lf 983112)) (node (lf 11476967565) (lf 8389369941) (lf 3547567) (lf 756691604454309918))) (node (node (node (lf 4630814725) (lf 81373255860236) (lf 4630814725) (lf 4630814725)) (lf 1098977826827436180) (lf 15906726059) (lf 1597560)) (node (node (lf 46731190509573) (lf 134151425392676) (lf 46731190509573) (lf 46731190509573)) (lf 1441187619047669808) (lf 137455330025650) (lf 10603888670)) (node (lf 100616656707719) (lf 1071971074416656526) (lf 3293449) (lf 17046683732)) (node (lf 1062952877964951692) (lf 106994141370981130044981282) (lf 3391835) (lf 86869472444446))) (node (node (node (lf 11208302727) (lf 10738630676) (lf 11208302727) (lf 11208302727)) (lf 31339772813353) (lf 16980484301) (lf 1134999473396146216)) (node (node (lf 2080612379) (lf 134151828045866) (lf 2080612379) (lf 2080612379)) (lf 97926681079912863791333380) (lf 138554908754100) (lf 100067638165556)) (node (lf 26940786647049) (lf 14027440332) (lf 3440927) (lf 1134993975837704220)) (node (lf 7449436175) (lf 7047258149) (lf 3342697) (lf 9297978767246163886132))) (node (node (node (lf 10403029131) (lf 11409817642) (lf 10403029131) (lf 10403029131)) (lf 16980123837) (lf 1144046262788374734) (lf 139651063988296)) (node (node (lf 10551960982613777367054) (lf 13153894456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1663051) (lf 1007723) (lf 138550679928886)) (node (lf 128104984289445) (lf 1007709) (lf 3522869) (lf 918839882200645660)) (node (lf 3691405331) (lf 7449944167) (lf 3424633) (lf 100063611977782)))) (node (node (node (node (lf 1597579) (lf 1144052852273938528) (lf 1597579) (lf 1597579)) (lf 64324987297813) (lf 1080992019110461608) (lf 1597468)) (node (node (lf 86871016292486) (lf 8560081973902582349860) (lf 86871016292486) (lf 86871016292486)) (lf 69823216672799) (lf 132507057856721) (lf 13690830876)) (node (node (lf 88255274414891845003001860) (lf 134155988795496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8707800064226900869260) (lf 14093884494345342271550) (lf 13690994764)) (node (lf 11879620749) (lf 8389369885) (lf 3342661) (lf 9371702681051725103134))) (node (node (node (lf 13221568645) (lf 93467883945996) (lf 13221568645) (lf 13221568645)) (lf 34638441930791) (lf 68727060930667) (lf 17047249022)) (node (node (lf 12147925125) (lf 96768163708966) (lf 12147925125) (lf 12147925125)) (lf 869299194305052832) (lf 68727329415253) (lf 138549069316126)) (node (lf 1035920284480454790) (lf 44535523156041) (lf 3326221) (lf 17046683744)) (node (lf 7449485355) (lf 1876163) (lf 3408225) (lf 864783492264230952))) (node (node (node (lf 9740205152082650513412) (lf 97866467393556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 35737953542185) (lf 7584211023) (lf 107214464286772)) (node (node (lf 10671579275) (lf 1044938479454978096) (lf 10671579275) (lf 10671579275)) (lf 125357547602052) (lf 8121147447) (lf 12080283700)) (node (lf 57727112224777) (lf 696403) (lf 3178789) (lf 92365419511836)) (node (lf 1450033) (lf 7852564517) (lf 3309933) (lf 9298023803242437673012))) (node (node (node (lf 11476787339) (lf 12617777208) (lf 11476787339) (lf 11476787339)) (lf 4362592311) (lf 62129856946257) (lf 13087014996)) (node (node (lf 87971601793166) (lf 16375513144) (lf 87971601793166) (lf 87971601793166)) (lf 59928820162635) (lf 17114816755) (lf 113262583201856)) (node (lf 1044931881915957412) (lf 104576584825608356753915930) (lf 3506487) (lf 131948912115740)) (node (lf 133602945163411) (lf 15638257831) (lf 3219847) (lf 105559559307328)))) (node (node (node (node (lf 872488965) (lf 10738532360) (lf 872488965) (lf 872488965)) (lf 134702859460787) (lf 131957033566376) (lf 13087801408)) (node (node (lf 1812111379) (lf 11006312484) (lf 1812111379) (lf 1812111379)) (lf 140200686117023) (lf 1085498367919587536) (lf 16107044892)) (node (lf 12148056197) (lf 1695823) (lf 17114710206) (lf 13825114190)) (node (lf 12684927117) (lf 1040479) (lf 3457359) (lf 810734802398773278))) (node (node (node (lf 11074183301) (lf 134149814779916) (lf 11074183301) (lf 11074183301)) (lf 93696104730989123407757334) (lf 13429788191944845590604) (lf 810737553727979550)) (node (node (lf 2080563207) (lf 12617826342) (lf 2080563207) (lf 2080563207)) (lf 106115489988768) (lf 66528306044981) (lf 105564391079976)) (node (lf 31338833174565) (lf 62127843434569) (lf 3326229) (lf 16912449656)) (node (lf 4228259855) (lf 1990891) (lf 3514795) (lf 864783495485456424))) (node (node (node (lf 11342520453) (lf 107762072190996) (lf 11342520453) (lf 11342520453)) (lf 11511056563710617616424) (lf 140203907735783) (lf 105561169879104)) (node (node (lf 1279072873654468628) (lf 12617924658) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 44535120437257) (lf 1693419988264583224) (lf 138550545711156)) (node (lf 57728185999369) (lf 12544308438262509879316) (lf 3309861) (lf 1144006672784883740)) (node (lf 1369155863667154984) (lf 15638241477) (lf 3375473) (lf 1135006070466150452))) (node (node (node (lf 42333143932939) (lf 12751994942) (lf 42333143932939) (lf 42333143932939)) (lf 4362592311) (lf 62129722695729) (lf 131954482479200)) (node (node (lf 12953329823) (lf 15570796648) (lf 12953329823) (lf 12953329823)) (lf 59928551661581) (lf 1711436586065690716) (lf 12885884992)) (node (lf 1400875) (lf 2056395) (lf 3506491) (lf 8053751836)) (node (lf 1089970077883973778) (lf 66528037642313) (lf 3441021) (lf 105559559405632))))) (node (node (node (node (node (lf 1106053) (lf 1135012667536113728) (lf 1106053) (lf 1106053)) (lf 64325255864371) (lf 108807751488355205487820840) (lf 3408255)) (node (node (lf 1207006483456303108) (lf 15973220462) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 4228309023) (lf 13577312605488242360368) (lf 138551552344184)) (node (node (lf 1351843) (lf 134153170223166) (lf 1351843) (lf 1351843)) (lf 121510062301381) (lf 1139548161054703804) (lf 688200)) (node (lf 11879669901) (lf 8389402717) (lf 3440961) (lf 139646433427484))) (node (node (node (lf 4630618117) (lf 9127264264) (lf 4630618117) (lf 4630618117)) (lf 846776247694688404) (lf 7315742763) (lf 1335392)) (node (node (lf 1220629) (lf 127554355527716) (lf 1220629) (lf 1220629)) (lf 35738356228145) (lf 7852679219) (lf 98966650126366)) (node (lf 3691307015) (lf 131405666967695) (lf 3350935) (lf 16107044948)) (node (lf 1062946280492531852) (lf 193520556818512) (lf 3539285) (lf 86867861733406))) (node (node (node (lf 2617368583) (lf 738678309751390228) (lf 2617368583) (lf 2617368583)) (lf 12752183462) (lf 139104396091597) (lf 92365419733032)) (node (node (lf 1220745) (lf 12617859114) (lf 1220745) (lf 1220745)) (lf 1663171) (lf 139104664576181) (lf 11275272232)) (node (lf 57727649128487) (lf 62128917192777) (lf 3522845) (lf 819741997224149020)) (node (lf 7449436199) (lf 1876069) (lf 3211625) (lf 819754093865517108))) (node (node (node (lf 2885804043) (lf 90170691354660) (lf 2885804043) (lf 2885804043)) (lf 1414197357364723738) (lf 9372026984762366017742) (lf 131954482479176)) (node (node (lf 10551960965571011592206) (lf 1540152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12101532526851584983048) (lf 1024123) (lf 12214599734)) (node (lf 128104984289447) (lf 581655) (lf 3309873) (lf 918834384642424860)) (node (lf 131954281685160) (lf 16443547813) (lf 3252619) (lf 9372080995515052818484)))) (node (node (node (node (lf 1204359) (lf 138546787582036) (lf 1204359) (lf 1204359)) (lf 31339638464533) (lf 132506789404841) (lf 3539327)) (node (node (lf 5301854223) (lf 8560036937906308562980) (lf 5301854223) (lf 5301854223)) (lf 8523341855) (lf 132507192074449) (lf 12214255644)) (node (node (lf 10773132748219717271556) (lf 8781695128555888640080) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 130306155323533) (lf 2089087) (lf 16912449608)) (node (lf 15906201765) (lf 6241820701) (lf 3178821) (lf 756691605259616286))) (node (node (node (lf 9463472261) (lf 10738565132) (lf 9463472261) (lf 9463472261)) (lf 1098981675319459988) (lf 16846282987) (lf 16912449571)) (node (node (lf 46732801187861) (lf 93469628776486) (lf 46732801187861) (lf 46732801187861)) (lf 175926222979120) (lf 2007157) (lf 10603986974)) (node (lf 127005875314855) (lf 130855844044942) (lf 3195149) (lf 16107044960)) (node (lf 3288686631) (lf 1892581) (lf 3490139) (lf 1134993975838244894))) (node (node (node (lf 11208351879) (lf 90169885884436) (lf 11208351879) (lf 11208351879)) (lf 66524279136309) (lf 1957999) (lf 819754099167117364)) (node (node (lf 237595) (lf 103365904629808) (lf 237595) (lf 237595)) (lf 97926681115943859833552900) (lf 134706416615604) (lf 105565196386356)) (node (lf 57727649128485) (lf 131955422773452) (lf 3473695) (lf 864783491727163420)) (node (lf 4228177935) (lf 7852630117) (lf 3178861) (lf 864790090139303988))) (node (node (node (lf 11476770955) (lf 103365905481776) (lf 11476770955) (lf 11476770955)) (lf 16980091061) (lf 1144046262788341966) (lf 1080976073842098252)) (node (node (lf 88521357615247) (lf 13959299128) (lf 88521357615247) (lf 88521357615247)) (lf 5302231115) (lf 17114833147) (lf 139650191573046)) (node (lf 128104447385737) (lf 761883) (lf 3359031) (lf 1080969471201902620)) (node (lf 7717969971) (lf 7047274567) (lf 3449251) (lf 1135007169977778230)))) (node (node (node (node (lf 1335443) (lf 1135039055815180400) (lf 1335443) (lf 1335443)) (lf 11363446580124630417428) (lf 1080992019110461608) (lf 13087522846)) (node (node (lf 113259295359110) (lf 96768029491236) (lf 113259295359110) (lf 113259295359110)) (lf 8523341855) (lf 132507057856689) (lf 13825064988)) (node (lf 12148088997) (lf 8707854109071898132620) (lf 140204578824383) (lf 131955086458956)) (node (lf 15906250917) (lf 16980353229) (lf 3424585) (lf 6715425577628246376478))) (node (node (node (lf 10000375941) (lf 96766418878476) (lf 10000375941) (lf 10000375941)) (lf 93694038668630720082395158) (lf 110016824881924623630630988) (lf 100066497314844)) (node (node (lf 98966046916740) (lf 1044926379994841126) (lf 98966046916740) (lf 98966046916740)) (lf 106115624304816) (lf 68727597867109) (lf 139648580960286)) (node (lf 1035927981061849222) (lf 53331750412365) (lf 3178773) (lf 16107110512)) (node (lf 4228259879) (lf 1925351) (lf 3440993) (lf 864783493069537320))) (node (node (node (lf 1188989886728839174) (lf 9932570644) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 66524816023605) (lf 8523735119) (lf 107214598111286)) (node (node (lf 86871821664394) (lf 12617908272) (lf 86871821664394) (lf 86871821664394)) (lf 1026932878448541828) (lf 8523800631) (lf 12080382004)) (node (lf 31339370061833) (lf 64327135043605) (lf 3195173) (lf 1080956277062172700)) (node (lf 4362477609) (lf 6778560549) (lf 3342701) (lf 98962489638964))) (node (node (node (lf 11476885643) (lf 1310776) (lf 11476885643) (lf 11476885643)) (lf 532543) (lf 62129856946225) (lf 131954482479188)) (node (node (lf 104464343359642) (lf 12752224318) (lf 104464343359642) (lf 104464343359642)) (lf 59928820162629) (lf 17114816747) (lf 12885590080)) (node (lf 8560081976655523119240) (lf 1810635) (lf 3277113) (lf 112156629106716)) (node (lf 819754100241744018) (lf 16040911015) (lf 3375485) (lf 1080969471201968192)))) (node (node (node (node (lf 2483101701) (lf 90169080578056) (lf 2483101701) (lf 2483101701)) (lf 134702322573477) (lf 1925227) (lf 1597512)) (node (node (lf 3422724115) (lf 12617809956) (lf 3422724115) (lf 3422724115)) (lf 140200551833759) (lf 1085498367919587504) (lf 983068)) (node (lf 15369412773) (lf 61028197556295) (lf 140204511707326) (lf 13825212494)) (node (lf 15906349221) (lf 778271) (lf 3375445) (lf 9297969747952281223198))) (node (node (node (lf 13221666949) (lf 10738581518) (lf 13221666949) (lf 13221666949)) (lf 93696104730988573316399126) (lf 13429788193594314358860) (lf 878300893987373086)) (node (node (lf 3691241495) (lf 104464745218086) (lf 3691241495) (lf 3691241495)) (lf 1597507) (lf 66528305913909) (lf 11274879016)) (node (lf 22542605918217) (lf 62128917192783) (lf 3375389) (lf 17046683768)) (node (lf 7449600049) (lf 1925315) (lf 3539297) (lf 92365419872296))) (node (node (node (lf 92368171745412) (lf 114359142055956) (lf 92368171745412) (lf 92368171745412)) (lf 4228276267) (lf 132507192058063) (lf 112155286896675)) (node (node (lf 1279072873654468620) (lf 104465550524466) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 57729259970569) (lf 1693419988264484920) (lf 139650057355316)) (node (lf 97318121824421) (lf 680007) (lf 3326245) (lf 98962489376796)) (node (lf 12953460905) (lf 15638241445) (lf 3408241) (lf 1144013269855109172))) (node (node (node (lf 1206980094170578948) (lf 13154648132) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 35738356211743) (lf 62129722499121) (lf 13087211616)) (node (node (lf 12886220958) (lf 15839232108) (lf 12886220958) (lf 12886220958)) (lf 100344827939109294114947140) (lf 139105067245757) (lf 138551351017536)) (node (lf 352267) (lf 2056347) (lf 3522875) (lf 8053850140)) (node (lf 1089971177395601554) (lf 66528037642281) (lf 3506557) (lf 105561170018368))))) (node (node (node (node (node (lf 1138821) (lf 9372081002112122585152) (lf 1138821) (lf 1138821)) (lf 29140480991253) (lf 108807456308923179341512744) (lf 3441023)) (node (node (lf 112159649513604) (lf 16375873652) (lf 112159649513604) (lf 112159649513604)) (lf 8523341879) (lf 132507192107241) (lf 10603446300)) (node (node (lf 1368227) (lf 8560226106682844512324) (lf 1368227) (lf 1368227)) (lf 130306155323589) (lf 1139548160517701820) (lf 786504)) (node (lf 15906250923) (lf 6510321693) (lf 3506497) (lf 6641584558137745408030))) (node (node (node (lf 2483200005) (lf 1044938476770623496) (lf 2483200005) (lf 2483200005)) (lf 1098981675319574692) (lf 7181262891) (lf 786499)) (node (node (lf 46731190509587) (lf 129753378816036) (lf 46731190509587) (lf 46731190509587)) (lf 175926223028280) (lf 16443662515) (lf 100066161770526)) (node (lf 6912663591) (lf 130855844045002) (lf 3211529) (lf 983124)) (node (lf 1062952877965000844) (lf 843877) (lf 3359063) (lf 86869472346142))) (node (node (node (lf 4764852231) (lf 801728704534691860) (lf 4764852231) (lf 4764852231)) (lf 104465887019174) (lf 16980517101) (lf 107213658980392)) (node (node (lf 1319049) (lf 104465013653546) (lf 1319049) (lf 1319049)) (lf 1613893) (lf 139104664461493) (lf 138549740404776)) (node (lf 57728185999399) (lf 132505178595533) (lf 3359007) (lf 86867861291036)) (node (lf 4228210703) (lf 7315726437) (lf 3228009) (lf 819754094670823476))) (node (node (node (lf 5033287691) (lf 11007164452) (lf 5033287691) (lf 5033287691)) (lf 11585104751532353863706) (lf 1144046262788374758) (lf 13087211592)) (node (node (lf 10551960982613777399830) (lf 12751192120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12101532530700077023240) (lf 1040507) (lf 131953610063926)) (node (lf 128104447402121) (lf 974871) (lf 3309875) (lf 100062001020956)) (node (lf 1466419) (lf 15369543845) (lf 3375481) (lf 864791190456238134)))) (node (node (node (node (lf 1597575) (lf 138546787582048) (lf 1597575) (lf 1597575)) (lf 64325255864357) (lf 132506789388457) (lf 13087211555)) (node (node (lf 113810124955787) (lf 93469494558756) (lf 113810124955787) (lf 113810124955787)) (lf 4228309023) (lf 132507192074417) (lf 12885426204)) (node (node (lf 10773348927599102173218) (lf 127557308317776) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 130305886822541) (lf 14093884496544902398014) (lf 17046683720)) (node (lf 15906201741) (lf 8389369933) (lf 3227973) (lf 756691606870229022))) (node (node (node (lf 10000343173) (lf 90169349013516) (lf 10000343173) (lf 10000343173)) (lf 1499191) (lf 16040943787) (lf 16912449603)) (node (node (lf 10182836931262867980292) (lf 792724797640802342) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115691421873) (lf 68727597867123) (lf 131951999451166)) (node (lf 819747502366670982) (lf 130855776895118) (lf 3244301) (lf 983136)) (node (lf 4228259883) (lf 1925349) (lf 3318163) (lf 1144001175227203614))) (node (node (node (lf 1122313) (lf 93468420816916) (lf 1122313) (lf 1122313)) (lf 66524816023607) (lf 69826572574799) (lf 1080962874132037667)) (node (node (lf 253979) (lf 1044931877552980016) (lf 253979) (lf 253979)) (lf 125358017388738) (lf 138554908639412) (lf 12080185396)) (node (lf 31338833158153) (lf 16107839694) (lf 3490079) (lf 92363808899100)) (node (lf 7449600039) (lf 7315693637) (lf 3195245) (lf 864790090944610356))) (node (node (node (lf 13624254603) (lf 11812470832) (lf 13624254603) (lf 13624254603)) (lf 138551351550132) (lf 1974385) (lf 1144026468625399884)) (node (node (lf 105014166282383) (lf 15570108472) (lf 105014166282383) (lf 105014166282383)) (lf 13893214411) (lf 16980599027) (lf 12885491776)) (node (lf 128104984289417) (lf 1007691) (lf 3408183) (lf 105561169854492)) (node (lf 92487031301390908245950482) (lf 7047274535) (lf 3506553) (lf 1144014369366736950)))) (node (node (node (node (lf 1597587) (lf 1540179) (lf 1597587) (lf 1597587)) (lf 11363716797751741530132) (lf 128108541542568) (lf 13087719478)) (node (node (lf 113260302033034) (lf 97867541135396) (lf 113260302033034) (lf 113260302033034)) (lf 106115691372703) (lf 132507057660081) (lf 688156)) (node (lf 11342749829) (lf 8707854107422429315212) (lf 17114808558) (lf 138552156323916)) (node (lf 12685025421) (lf 794719) (lf 3391821) (lf 810734799982854174))) (node (node (node (lf 11074117765) (lf 9395699724) (lf 11074117765) (lf 11074117765)) (lf 93696104730989123407855654) (lf 13429788193594314408036) (lf 13086818332)) (node (node (lf 2080563219) (lf 11140530214) (lf 2080563219) (lf 2080563219)) (lf 106115624304800) (lf 68727597867093) (lf 98967321215016)) (node (lf 1384489) (lf 62127843434573) (lf 3277077) (lf 138554572243056)) (node (lf 3288653839) (lf 1990887) (lf 3473761) (lf 864783493874843688))) (node (node (node (lf 1188989886728839172) (lf 12617678868) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 66524279119913) (lf 110621361578709332567834702) (lf 100066497658934)) (node (node (lf 1279038238836817932) (lf 104465416306736) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 5302198343) (lf 66528306077753) (lf 131953475846196)) (node (lf 57728186064937) (lf 12544308438262509879364) (lf 3227941) (lf 92367030124572)) (node (lf 7583703081) (lf 15906709733) (lf 3162479) (lf 1080962874132299828))) (node (node (node (lf 13624500363) (lf 104466222415934) (lf 13624500363) (lf 13624500363)) (lf 4362592287) (lf 62129856913457) (lf 13087211604)) (node (node (lf 104464343359630) (lf 13154877508) (lf 104464343359630) (lf 104464343359630)) (lf 44535388872717) (lf 2072701) (lf 12885688384)) (node (lf 1044928033423917192) (lf 2056413) (lf 3359035) (lf 1080976068271767580)) (node (lf 1089971177462849698) (lf 1908841) (lf 3391869) (lf 1135012667535720512)))) (node (node (node (node (lf 4630585349) (lf 846773496096096264) (lf 4630585349) (lf 4630585349)) (lf 134702322573461) (lf 7449976939) (lf 13691805772)) (node (node (lf 10403094675) (lf 104464611000356) (lf 10403094675) (lf 10403094675)) (lf 139650863194294) (lf 1085498367919390896) (lf 16912449564)) (node (lf 8412526037914533249156) (lf 100949364644900102929465414) (lf 3162371) (lf 138552290541646)) (node (lf 15906152589) (lf 1585320401457348688) (lf 3391829) (lf 819742000042917918))) (node (node (node (lf 13221798021) (lf 91268994875406) (lf 13221798021) (lf 13221798021)) (lf 105015642841255) (lf 16175177963) (lf 107212987498526)) (node (node (lf 3691175943) (lf 8781587019075087368230) (lf 3691175943) (lf 3691175943)) (lf 565315) (lf 68727329300565) (lf 11274977320)) (node (lf 57727112241189) (lf 53331750395977) (lf 3391773) (lf 139654889193596)) (node (lf 7449485327) (lf 1990851) (lf 3162467) (lf 92367030583336))) (node (node (node (lf 1138699) (lf 129752305074196) (lf 1138699) (lf 1138699)) (lf 1414164371210584090) (lf 140203907735759) (lf 112163272884296)) (node (node (lf 10478164980977407000588) (lf 134152364916786) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 57729796874249) (lf 1693419988130267192) (lf 105565330604086)) (node (lf 92919941079177) (lf 974931) (lf 3162407) (lf 98964099989532)) (node (lf 16174686377) (lf 16443613413) (lf 3457393) (lf 1080962874669400116))) (node (node (node (lf 9887797112474035109892) (lf 13959954512) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 4362592287) (lf 62129454063665) (lf 138551552344160)) (node (node (lf 303139) (lf 15973449838) (lf 303139) (lf 303139)) (lf 114912724082885) (lf 139104664527037) (lf 139650862661696)) (node (lf 128654337392778) (lf 137453719077018) (lf 3350935) (lf 139646433230876)) (node (lf 1482805) (lf 62129453998121) (lf 3539325) (lf 1135012667535818816))))))
set_option maxRecDepth 524288 in
private def p16278 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x134427380cf13cd28861f78129820204a21cfc397073d287e05e80e7873a039a1d0c3970741144e1cd85129347042c4d14949820e25222eac1070ba910ae084842a843b0f9410e493b821624ea254c10b095111b6084846c823f041408f42cf85860b3a169c2c305a504d608381348267041c0994131820e04c2097c107025d05fe084817e83f7042c0fd41fd821607f20fac10b03e907de08581f683f3042c0fc4a1d853227124afc10712bd286e0f883c29433169c26d4a1789da27ba2d0c4c10b4117de2d9858f8bf217dc29fc39313350e8e1c983970a7e0e8a282c4390a0a163a29fc5b30bf214fc50ac3931341283e2608a0e8b430d4c1c985a09427168c2fe4a1187ba10522d0c4f9015a1682507c3930a8128361cb83a2941712dc497c4e5125d28262fc85f709f1281e2f484d8940b09d41544a0389e213bc1e145958bda1652500c5bd134215162c58544930f0e6c27389868c03180c1cd86010a1d26c60668387072e139c4d883a289bb25ac26e49738c0618044b8c4e712e115e626a8a0113be25cc2bc49fd870e139c06689fc9403139c14389b693ff139c4fec28d132d27ee12884d309b927be14e851893bf139c1cd89de86b30d4c1ac49e589a2139c1cd89e48ae3152c2f6857113dd0b9e16b82e68a8302b42a045218416036a001c0030b5e1482037c39d052601ba4fcc353014a0d6a4fbc07901b1270e1ce89c28b4716ec2d145998c061662242c39b09a211442428513131a176a4fac353015a12f41c6835a93e716f42c482ac8bc30e5c4e089911241177e2f085de8a070e5428149f1872a141a4f6c25913d927be091823a93db07541554969873a25a24f5c4db13b327642fb49e99242275c4bf858293cf0a34494c39b125127961d185b10c0618044ef49e389c6278625c892e93bf0a2c28749dd85de0dfa2dcc2750b7216ec2c38980937b0e5c1c284e31379276e056838d097a15024ecc5f90bd1275e27284b909f124a649480e693ab0d4c25b835a93a70bbc1a8498789a209e44c349d1864a025a4b3c9670551273e13a82a6939b12dc4cd49cb84fe0a9a4bac4d112e924be1cb8385125d15be131856f139317e42bc49c786a60b241ab456d8c0615b22d3c98d0bcd0da630185a706d126261b889888b13162c2c4459b8bc2166a4e2c4ed0a31270e147806e8473134c126823893830e1c1d149bf872e134c2738287137b143c4c783a29377093c1cb8387074616e42dd8587137309cc15349b783d2249a4c2c39b052a26121cfc345073d26be1f9841492e30e6c26a89ae92c7032c271828d01b6258c4b849b583ce09024d9c5870b7616e41d149b184f20e6c4d845518b1615424d8c5b10b72180c2dd85770c02161c132851103660aa24d7c2910a1d26b62f6857092d325a407345478b02161c30185bb0a8e16e4073836d0745259e4b3860093570a6c07a837d0a3126664cc854693530c9423449a789ea13cc1e149a58b7616e24d1c0a103e9268606680da933f151c3018581055125361f883d71299267610088e48a830d4c2a0499b89ca13e24cbc39b132d266630185b092e30e6c4b84997874616c430189718a8e18044b849959232264e15389918b7216ec2c3459f92e6167a4c7c5b1131b180c300498b872a1114283498987361354149850e930f143c30086030b020a9a4c2c4510a21260e06784e5073a02f40f4828504c615e42fc854901cd26060ec82a892ff17e42fb497d873a09dc06780e68b4317ec2d0835a92f716cc48c49798b4616ec2fe84f88b4317b42d0497786a60d6c499891892eb0e6c27189650a1e17dc4b9c5f90c0925c607383670a1d15061ad85a10bda150406d496f87e2145a497c4f9074624bc2fb454f8b76153a4b6c5f90a7d25ae2dc85bb0bdd25a6153854712cf180c2c0496589c613e24b1c6030a79258606980f4822300ac08845c38b8615524a4c3f31291256e085895a92bf0fcc0b285d492bb0fc4233495b8142087c49d45918b5e16424acc55f0aa5255e212843a929f11c44a7495580c6020a4a9c10b076a0eec09a800d03f92546085800b002204d41db81fc929f107c21b407d80c201f24a6c4870829252e01e89348b8f17942e34949809a04d2296c5f30a59147e14c84668a17147c00145058bca17421bbc50506ee142a16ac2c305a9251e1f884128bc717642f145d5809a04ca2e1c5f30ac1149629285d48abf17c42af403f820a00fc1f3811e8a730eac29285c285a30b0c01f83e705a1148e161803f07ce0b4a1bac0b10633148c29c431386320dd418949458876020c4a1c5d30a6316bc29849418a5e24fe2f2858e927b17442abc5e50aad24ee25381fa8133180c2a34097812e002c04c421d894e087426649398db21c9c260873a80ef01dc1bf442b80e610ac0bf441b855617ac2f685848833106c1d68418926f10bc2344923924603e40698018926b0b0c1f182d4926716cc205c5f90b3d102620583a7081124c629f892f8bf216ca496c2ef062112a625481fa88db10bc0bf446b88da0ed4235492b873a033c27380e91253143c2a785bb0c15249e0668262924b109421b492381a203e2490c255054d246e1ce80cb1235247e1248273047307a411c491d83d2085a48dc27d00dd24661cb8381074501be05e80e680d701ac037837e83f302840fc491781fe044248ac035010d) (q (ReplayFast.packedGroup 6 0x1540008056949f033c5274aeb845a089425381fc94ef0e2453b44dd89a61372338c2690ce117ce26a85f2822303fc0884ae989ce09e45134a65815a2992572c2630af627242a7860515c9168650783710b4123b617688ec92f313044bc4913896e244a573c26905752ad655a867a95cb033c571c28d0a1e2b861b380e68b4b0d1c16182c50b49265e16182c5072a111418b4679888e09b41bb466f85320902130c66f0cd60b2433c425f84c20dc412f40e5817a03922a8c0cb132d11562a8860d08a92b7e14286ec95bb1a1c346869d0d4224a434c413187ea04c2097c04d025d2b6e20f843895b3012c0994ad7809604ba56ac04b15a70fcc099479385161e4a4e0c4d513812b461c285e4959f02340744acd80820142565c1631593012c563c3f502652b16021812895870b7c2034ac187d6101a220c44107850366065838701b12afe1fa85d4821b008c086423787fa075c12888ce846b08dc1b3823492830094165894100fd2af600e8916957701341944ab987a20ea4550c93d08712a661f583cb15320ea24d4c42907ea12244d443a98046245a1d3c3a7075210e2476c2d706720c82451c02d154121764258867041a21d222ec85d11460834476432788ba0c9a55bc365074226640734993870e264c5064773868a180229ac0330a690f861f083e306ed1d3e3b983fd0e9d1d563aa83fb0e9d03b6194846880e303b40388092956b19f41fd86628ce3077415a4573834606ac217857286770cec33886650686197a338c345067e19b219dc67b0cc60cec33840f581f603d226ec25109b92ace07d82b6956307a446c4aaf819a150212ec25d10d52ab6100886680b3016c02c801889bb0ff426e8a0c9557004405a4aa9806a02d2522c3f514890386541891681af035c1b680e0954f25cc5064aa587060e82551c039154301a40434a9f87720ef42344929817a134c1498973125228324b9c9730b6117162e28a0c953b0e141d04a9b80d2025254cc4070afe157254bc07308d9297652e8a1e952b0eec26640d181a203d2549c46305952a2606784e51511085e4fa80ad03d2085a548c40700a614ac2e4434d864a0d32547c2ed06452a360d18a8b835615ce036817e847308e42b98a3a951307a4142856f047302f411c45738a9e15ca543c4b9125d08e6142823893d70e144f54a85871612dc4bcc97906b52a0e2ab852e93d712e44f547d5897212dc3ea4a81888e06aa53fc447034529f61b58a0c94c70f645314a7b83d21b92300c601074129e626884d30dd929de164835894eb284c4b24a73897a1b6a538c4b91433138c50c850e94df136c4b583a094db134426987ee92530db41b5892894d71f2425b87ca93d727ac4eb4397819a0e4c06e427d84fa02f41cb82a694970e1c52585ba94d3033406e492d888a24b2300c6010b61150e2a1857a926724cc4fa497b92da25ea2d2c395088a0c422b5c38d1402246210bc5a50ad6085a533c4b709b529961c68919149716cc4b68a4a80df01bc2a7860b052613544954a6387ae0dda2e2c5c50b610cae1a3832a94c30b141bf4a5994b2283252fc381074129764cc891894b713044cd4a59850a033c2d88099143d295e067828901d1295626889de8b5b16b42c882ca94a70a644d385188b27052c46844638b261572230c46308c20f0a16ac3e105a9023e069808f01e501be065806e94a3032c07349c1817a2702527c4e50b5129361b384d8947b28f4072457d84c615f42ff493192622832525c0cb01b5292617685a8948f00e4169c3e305a50c7e16b831e948b013409a492d868e24b2521c999074129060528a3f809e03222dbc59b0b6d28f61b2832094770a140678a1e94730a7407a4a3787e211a251ac03905a928ce14e82409383033c4e04a318b3615324fcc4ad13f128be1b384da945b00cc0168312931307c425545c5813226344c4806e8b1f163c30245c1883e0f1c20384390b821712515c35509b128a62738a2789a2143a22ac4550a25288e1648a22937b13444de4a2585ae0c82511c381096e24644ffc93306ad263e4c78a0c930b0e0425e8984899f1344271850e8997133c1d884ca9383139c14289288b87245c2e181da93670bb41904985874224cc1ad497787ea04d24b1c557122d253e00185ac92571144289453587b60b52095c12b04890ba61fd82e88a17142c29a491d88be180e2768516863f0bb418f42fd85fa17e61b784fa8be7114414885128be3138c4c245ed8ab614c40424541871a15022a3c39312c50e5e1cb85468bd70e5c4d945e5819e27fa2ecc38112ed175e124891c8b9f0a34495411187aa04422e5c39312c916ee1cb89c08b170f1c4a740e9873a03a21d2c397074907be08181ee85970afc16542cd857e0b32087c0ff021d0c861cc832086b70d4c1ad435786a60d5a287c39b0a1d03961ce80e481d70e7407545118736144218fc399063d0c8e1cc8322822703fc089410d81fe04322bec58b0af915ae2c5856a86e716ec1b945438b76150a294c5e50a5115562f985548b8317cc2e745af8bda17aa2d5c5f90b55165e2fc85968ad317e42b445a98c0616a22bbc6030aed15fe2bf85ca8b2715fc2c9452b8b5e14aa2bac5d90ae914de2ec8536875717c41d5450b8be2142a2dfc5f10bad0eae2df83aa8b5b17041d543738b5a0dca2d4c5a906e516ae2d5837293cf) (ReplayFast.packedGroup 6 0xe4c06686010d561c9c4eb84b9151217d42be86e3131a079c54a866f0e55180606683930e4e0e3c37a84b916da15f437181e7052e0902194c38f0dea1c9c5bd869704d60e3c37a88530e56139c39184d1070e18045be8711072a1c14194871a8e0b0ce43824329871e1bd4429872b09ce1c8c26883870c022df4388844b06620bbc18a8079071e1bd4429872b09ce289c302896d0e4613441c3860116fa1c4419880cd01be029417780fb01920ca45868aee96fb1c8c19f870496f71c8c3558697071e1bd41c389fd141a1cac2d88a1d013228ec3714b798d5627f434b4b7784a21c9a5bac4e5124d2dce47382af11a125ce4b98b7696730924153438f871e1b8c5ba87230e4e28342de858913710e3e5b98b770b6202645bc872516f61cac50b86ab123a2ce41c74b7b96ea1c8c439872696f316e45bbcb75141a1c8a5bac723070e1a5a5b9cb730e560a043948723137a1c9a5b9c7230d2e16ec3948b750d562dcc27280cd053a09d44da4b758546038c39380fd04f908ae29f80a503ce12b41154987849e261a4dcc24f137108860d3822103492dce3718723132226e4127872693d7134c4f54b7183b228125b7c26f11c915f6272857c96db13940f4857c90e7263c574437188a20dc21ccc335154a0e642d845ad857e16b2436c87710da21ca5b5c3f30ba92da617a82db05952d9e24c841896cb09f434e4b6388ea2b6a239c47315b5216e013802b10b502c604e80b0894b12940f741138796044a5b0c87910f60abc437451d8a3a0df407c4ab787b6105a429c29b1389103e046827f01d22adc207425d84ba21ea103c853041a081c46c485390aa08044294b5f813a02ba5aec20710e129ee53d86d4843f20a416e88f683f3087c0fc4b5b801a004404a4b5985f62ae25abc4d3051d14260d1850909e205fa5aac0b1015e0e341ab49ab81f626aa4b5c3fb073e25ac26c4b538bfa269452f4b5180622d3e1ee811e969b077415c4b4b89a2139c14587729617129c0fb40e5819e0392111c22316152d260208b478036014a5a2c07302fd2d0e0038094936b16c42bb89b504c52d0614b82b68bef17dc48c4b3f801604ca524c14d0751226603080809123224444c814511150e661cc83831491259e4b38ae88b572184479820d11550d7613a8992863b0d7418e85aa967b006c1e382fb16670b741654b2183ea07dc00683b70269266651d8999163d0e3e067838e92a72ccc0744951847e25444a9817e95c7033c4c6809909ce2b8a288c29508a21442570c073164114462d8837181322634288851306e22b824bcc38512f116de27184fa864316dc190480d870a0e044064a598706296225dc4bb129d0ba616482e896770e144eb4b39811a1c6a195c45f06552cd659a86ee862f0c5c18982ef069d2cde19c86f2966b0d1437c4a3d88961422195c2ef06550dbe2cc809906e20dbc51e471f811a1c7a599c36d07412cc614c851a890b075c24249339266246226fc96b09bd27ee1fe89fa965f13b44c545ef84da2c2201ec03d05a517ae2f582a88bcf0d141d242478bce091c2f74b2d867e0b82317c81b10ce04f44344247931a2694317410b8216041c1234b2b933216ea436c2a510d92826272838b141115c614a80e8851f02f414785711385097612e8870964f0cd40468a8e96330fec20087b894fb181c2d784d893670074089462f94fa289a316c1d90e6d02ce02d80b3019109f658c87310c5a2c6413e86ea8c5b08bc58c89b303fe2c9c06583870b7616c42d985bd013215dc4b6858904ee25f44d080e90552037405b80bb00420184316862f03622ca6001826504be159c27481ee964f2c6434f4b1b84ee264a572c0cf15c92c6658d8b2716321c8a593cb1b0d312c964a1843886eb02741ba4b1b96362c7a4c0c2771301272e12c89ca86eb0dd42b34b2387162732590c04d01252c6625b80cb04ee139429f85f50bfe02642bb85891631267e4cf80e6863f0ccc18f49d5871627522fdc5fb0b5e137a4c0c5eb130126464c88b1f870a283258dc5b10b7a02642bb858916350e3e13f80e885fb0e3c17e4b1d90de206c0a588669637033c13b84e5163303a415481b104c926ce151826f10f1150625e80cb0a81248613b892092d30cd44d9427d849e09f226fc25709bd1ece1fe83fb0f650b861c482c906ae135c17047e184ee033c12a892112d21f842c2496f92de1042405c255130d137e1fe84de8fc316bc51747d790161f5c3f04b178a5a149a26dc4d3049e136a58ac11515011f4e25b84f8866f0cdc04687d28afb15f44cd480b8fae12f44054b1387660ee42084b1180d22c3e0248092961b077415d42cf87c20b3a585c03b023d2c2608a822c960f01a40494109814207ea082c10502120682582c2850fdd2c0e0f082ba95bf0a3456f4b018532146257fc3af07761322527c39d149d2bf619a8aa495f70f9408f4a7189a229c257cc4ed0a0d2bde0f082b48f8b12dc25c87c495eb0a6415a4af38516180221fc43f07852a561468a2894630b2448449ff809601724d3c33f059227fc1d047d7896e12e43eb43df87be2a323ffc3af15291c2619f87088fa7114c547440f94620c82206c40d081e269a3e6c7d3097212dc3e647d38fa612f43ff4755822a05c23a7c74f08021d52578c8eb11e20bec41b4aef80922bb6016805c80af18144e4826280ab))) (q (q (ReplayFast.packedGroup 6 0x2dba30ac17f00e6210a307cb25010917fe1fa81330b73002c23645a5878e10e22b8c3cb027e0fbc2034545891a0d3228ec48b085211a2287c04100a5135e0b18ad480270eb41d78466801f003c0098092897f1c041a1870689671e0c260877a88cb0ac4229c0ef01f9113e11f8b20881f076439643ff85b20cda1fcc069064a1f421b1c49106990c761b1831c85d30d04174433780560cda1dec01b15990ee603989d687670f3c5b44399849a27aa1afc3d112ad0b361ea82cc86ab053c37a427d89ee09f21a4c5a501a90b3601582cc867703ec15c4339870e24f208bc11702f10cde1ea8a9302210b5e1e889168437086c541828e8437008c17c80808147086c051893a82770b5c09d88910282051c44942d785ae22d40a4815111610b5e445888902ae223209dc139027e04ea162c3d115790af61df81fa81d3032c07440dd811a15c206ac62b0c520374162861f01aa185407d82d70c66184c1c389bf057a185a16bc013001e0b5a06ac613070e038c2f2863301aa18c218fc29b01e90b1631082f106960b1402b42d78536278a162c2c30c52187419a8a30857b0a5c4f94261872628542a285ff1335037606e82bd06760d2430d82d716260b0c13086650cf619d433683810592269c48384d711d1098606e82bd0c360b5c310826108a60cec1a48b13058a0fec54f890c858b0cec1a486630cc2197c52f85b10b32188454783bd00260ee4007817f08d209d419b8729120618fc14e813484c30cec1a4862105860ef41dc8465122224242278260857b037415e839505860b141a78a0085af188433e86810cee0cf42dc8a5e857b03745898621057a0b5c18f867d0c1e199c40686850cee0cf454e84e5136a16cc329896d12fe266c27d84bf096610cc19c83ff07f211c432383ab022a154c0878a9f11510ce6161890b06aa285431c431f877e0ecc06e84c916260c7c55a867f122619ca18fc62101ba0b5c589833d063e19a41fd834f121d0c7e310861b01ba0b5c19e83850b720e8216bc6650d0219ec34186750672297c25b8a090b65037630d862101ba18dc33180cd0b7616c404c82d70c7e0b8613b8ace85af198c333838710e619ac2dd85bd0b1226e432a8a17053a19a427282750fad037630d86210c52037430980cd06be18cc57e85bd0b1216c42cc88ed01120c7c226862b13720b5c28e861685af0b5c1c180cd05da0ce420742d795fa0ce42d9862b0b6a165420582d706ba0b84320435f95fa16c44c684e704f2143c1af839881bb187c31086290672184c0668387074a16cc4b680dd00f2265c31586318c622866505805693b3094425b8a6713b214fa509c4d109ce2bca28ec29d0a39281e27c897f140d2806225831081ab13b41ca80d493e7004c00780fb13c7025407b493d948629422f4ca67096e28242f4444382da2d4221bc41f07a210dc49e8abc887f110c21f46f5841e1bd24eec2b50576275e0778b0e93a711f40ed49b5870a2d4c52d498f816a00145a1458f899e12dc2c748cf89ce263c51344ef872a277209dc13b119d131626284ee9367139c572487b851221ea4b3c27912cd262614e851a92e7059c56a492d872a24b20fcc4a703f125661db894183f6090210bc4bd049a085a395c01f0e5524e614c851b08b6294a470c299048922d645a814d115d15be2b782349193033c5ab48bf8262180a2a7c54f147504be09780f681ab004c00b80d514c1214e1db8416881311e426b82df02b6102240ac165135d0b5601982d49013221c44084d710e91f7e34584b90d3d1f5e06689b488c7118c08847d1809a02523e6c99105511ec625b84d1143113be27789888f5312dc2ec47a78016021a3ceca0107411e5e4e9832e8f2716ec12c89f288d70c9423543e585121e4a111c3e504451cae1e48b328e5323240e188be8e4f23fc4628723838a22ea388c7230e211c9639a827d0d5d1c46388879c8493095412486e88e471c8c3d884c10f4d1c8e25c84bd0f511c6e16e89408e2312dc3cb46d392721b4c02b47058f9a20143fe84c10fa11bd61e989b28dc71f5c40a87df09822022369c4b714e51afe25b853f14262752355c8e5113a04ec45d469789a229f454a466f9202135c47d4601853209042548518871f00745628959122d0a3e1e883a88443094414740578e46015c138822080af1a5c1c786f500ae1cac4e28729070a139406689ab0d56266450686e30b6209042bb81e70512098a02bc05712e61b8a110c2210d2d015e5bc838f0dea015c194c269052e2aca11cc26b15ed015e39382390d56015c369872306521cac1468a950c0a25fc59d860086530e3c37a86d30e4e1c8c0678a1d0532090439481e7070a12e4144857c84731c8c33787290da608e4395828b065119be369823913c61caa11cc38f0dea214c543872880af1b4c37182390d561a5c06687270e4609341c786f513d61ca4429872b09ce0a1c02b460186521ca211cc6e30da608e4393405783d2015c4b842218e4e0334194872907261804272838f0dea19bc39584cf0c0a25b44e4897f16ea09944eb853f09f6079c0bd86d3095a10c41148227014a045408e80df0d7e01e411081e10e4a11441fe88ff128e23ea337c729071e1bd433786e3053223d2337c66f0d562664391466f871e1bd407d829b056623840ee8b770d7d18061948729071e1bd413486970da6) (ReplayFast.packedGroup 6 0x27bc270872f0e7609d43eb8b1e826b11242204005888e09b408a81df14fe2a04546806d04960ed4002813509f1037e397838d01be13b40be8679095a1764052844704ea09b42f581d30952045453f8a8115d601b4004824a82fb09d41c685eb03b21cd206fc73b071a05f406f44bb83ca234205cc115017105f62548115071a1cbc3748a0d0b6205f42d942a591ea0a9447240df8e5e037c37444a983aa1b1205cc27501710c2e14e824486030c04185837e81bf28342de858901bd02e650285810b0615dc4b6897f017105f62bb896d12fe05f21e4c0470f8108d602387908457079446a42158896140a0bec2730171049e16f83c881bf09ec1544091822a02e200cc08f0122006205ccb7504562852054c26d1629019e13d824f09a607a4033891f01be08d412f84e909d602e405f8a2f0152049c0be84ba81bf033413d81e9123e26dc10a85d7046a097c05c80bf06d613a427583d3024e05f406f8023129d0c8e24185db0bba16644bf85f9064512161fe848484330a6447082410a3612a415c8219056d187600287a687c30784053826915e90c9e1a3892d07c20c9a30bc229034e02944fb4615852e0aca29dc8d5056223d2231c46314711296256896a8163099413184250a7602c210cc219094914e61358878886710cc29c46018b6216cc2bb896d12fe0272285c50b016116ae1ca826b08962be22c9c26d165d13e602d81708957048c12888b688c70df44f74371852a0dc2213c275013b03345ba83930a7e28541cb852101390b3623182cc87db20a444e815311f5081610288d9112e083c46f43e58762214a109c61711b5082643388711616268c443821310950816102889b041223ca1e4c04307de2a420dac1b5117a06bc45641b5835a06d446343c18782230442081c311650f06421839d836223121c4c389113622540aa881c87130e24412814910410e260a7859286d30e244e3435785120a2c3d7432786f60c9c50141f3878200640f984aa86a7084441b42af8852121c4ae4207840e13e44264285800e2aaa12ec0fb0d0d07b62d581ed041e084442641ed90aa084c44d411981460dfa069c4d312d5025e08c826910f102560248097012a034c07a411982320abc43c41e3872a28f208cc1dd03a60adc0c8826b030607b4055825d02320f940f14119823214620f1cb73113e078c107820d120a256c42c425d90f61e1a0f6c60101a207d412e40e5819a15f2055c0d101ee09144ac85d4814f003c5804047808e1e343c78a0b0f15019e13989b70af62ce2023c6b90c2a1d4c3df86430c8a1ef42698393050a033c27280bd073a0d4c25b86bf0a7e281c2be80ab014e17d42fe81ed013215dc52783690b460394132842700ce011c1f683570792253a30ac9990d7114ee21c85250a75180636386b90d6e1b1454486a28bf72d6c4c7405980b203222e0ca4105d108161008205115515be25e85d88983012419284c08a0f11c456d44f388e21702260c073012910361e58153122d0c561ca831486eb0fc41ed8410854f0f740b584148497141c1ca808683ef058455f41e396e6227c10088dc823313cc1228b3107ea04cc0068940820f092c0f48374802f23544218015836e22ea007c1f706fa0dec18f84c1002a0a64085800f0231005600a861d06fa07dc18f8107054e005c30a81e286eb0a0c091856e83c7005c1be831f0bf5005e270837513c21ba200ac61d03ee0df418f82a7002a005c31e860103c5005615381f706fa0c7c30e801509da04640f1879b0e2224ba0f1c9990c4104660fb84c105322cc430089390952091422d800d081a04cc0f18119018e05e2310c7c90f8a24ba00ac0150c7618044cc864c8c3b1b54083861d015a015a30ec1f7020e18741be831f019a1eac4ed87a48c3b0a9c4c181f7020e0a9c37282990482079c14485428c2b0e6435845fb950e1e8227cc89b0406225a260c2a70982041a27ac1b31109130606684c1141e015a260c4f50daa13b426083450d9d13d627a86d50b42015a27ac39309da0e842d9897f0da6266a260c6e3125d0cbe096824483ef138427681f7054e041c382832f125e1f3a197caaf0ff627843fe400f81aa003c22f832e896712e42fd8b3a8953130459841078d16185427c82a7130612a414c810689531da45438766820f09042548017001a13b41538615130613cc31084cb048a041c27a851b07ea0f0c2598119026510362068132896712cc3be84b90b5512ce54384b30b55041e08382450c6918561be84f9063e0a9c3a187470a9f2a1c3a444f983ee1a3a153c4ed054e1a7a1bac2850a9e26da153c375054d1306122860104820ae405084a5959603221bac4ed019a1cec4ed8056854f13b436d41f789da130436d84ed054609bc1ba8275054e13cc0fb8a7b11b50a9e4c882a686eb130434584c10db20e4c13a822f0982138430a896d139225fc5ba89cd09f226841cb809d813a00841ba84a48c2b09d427682a304de160c153c2a70c2a0aa230bc20310ad130630e84ed054609bc30b84c10c61185e30b82750c3a13b4151826f0ef62394276862b0c63132c480462b842208142a1ca150a862dd2310c1090481187e52288ba807700ec5a7461d89da0a8c13788e504aa13b439d461589ea0a9430e88ff036606fc30a88c48c3b145447a457b8aee16022a7c54f0af5185e12a84ed0546)) (q (ReplayFast.packedGroup 6 0x22e04580910d5a03ec04e829704d60acc0ee80aa813b015c05c809d14da015c05486d4817320442ec87d8816f09ac07d8b028153277c2cf89f4813b1f743f782171021022e0458091013a1e643d687af06ae01ec3d5409d81f60a5c5a680aa8123000c37b408b811602443f687c7051601ec3f54091811611242bc87d9072613544ef860512fe1f544b2408b90261f743f781e90506039425c881080f712e4010c39312e9001647f861f1085000e05c83870b7616c42d9840b00f6027404c827f01d2000c0028057022a09b425481e70b7616f42c485b10aee037c50240058042027405c8387000a0a8c07e89810e49008604e8003011602e406585bb0b62026413f80e706ce0082045c0b90b7616c404c809d04fe03a404480cb01ce0d942da85950b66102c0488005054603f413e80570e1a1c7c4fe8b1b0e7e2cb41958716804301ec05c85bb0b6a16bc2d9896d01220014151811503be02a41368a7f00f2036405285ef044a12b426c83f702e625442754003813a02e42dd85b1013209fc074808b0196039c05d80b70b7a162448d807b03fe16cc205896d0aee0e1c05f826d14d226845028021014a06c4132825f09d2079c08181ef0452159c256831900060afc5aa40bf817216ec2d8809904fe03a404580cb01ce02ec05b80910b7a16244e5891b00f607fc2d9897f12da15dc1c38a691342281406a8021036219243258b28813b027405c85bb0b7a16240028b710d5d027613a80b90b7616f42c480910552074c4c982590c0216cc4b6897f0b6215dc04e807b070e29a403c80050d4602a4359407b80f604bc065812d017e08bc05c85bb0b7a16242d9896d0b6215dc04c838704fe039c07480b70176022c53489a1140a2dc401081b10c9e1944594407b825e032c05c85bb0b620264170827f03aa04b436889fd123a01ea0eac005025e04b404882a301fa09f436d412f825a001435240bf817216ec2de85890b6202640488005017e246c2f5412d817209d422c40bf817216ec2de8589012200142fc89ce817302e405f40f989a224ac2d389fa817f03e405f87330196001404882a301fa1c1c13f812d0e5a103c4cf82a906ca0d9c2c1858512da16bc2ca8057071a036c0528a3f05c904b6065891d00ae1c742a083330daa164c3894125949a039a04ec0911646027207cc005012202fc15180fd04fa1cc205fc6ad000b00144d88005017302e405f8281045e024406684e715d2181430689c90b1209944f6817b0d8204540488ae90c0a25fc4e4896d0c4203540e9840f096a1cc205fc091130e1b9205cc09110161b52033c12f1171001603380bf000a16ec2d9896d012218042de858912fe16c42bb8a0506ba109c06a825501f2285c31680b90d8d03e650b86da800b16ec2d9896d012218042de858912fe16c42bb835d16e2109c12a86e70d96035437580050d71035611d8090800b13b400240b9853a0914096812b048207c4085811503be26244f7845f06fa02e407c40bf80ce16ec2de8589017e035420d8a0481ab049406a83870b7616cc4b68a6900f209b42de8589140a109c0e98b150d91049604886dd04aa0d7206ac22f0b7616cc4bf896d0b6215dc048823b0e7d02fe30086ec80f7116436e406780ce01ec50b873280f7019c03d8733053a09040f380b113de1384207857b140902c614e824103e2042c185898913de116c22f83c306fa047407c8a97157e01340ef80b081732a5c058c0d5153610fa03dc06702fa024413a87dd10260e4c4f4406783aa1b9403d8067016202441278057081e09ec155858312da0e3c256838d054609b44d080a50bde08aa058c091049e103c05880b90e6102c620782a30975019e2078091049e0ab42c285af0b0615a44b685810aee15b403386d480f70244372824f053e01ec2768679000a12b4048827b024a0e3a03dc09109a60a7c0ff846f04f626e42c085830ada15dc4b6897f017e188c31387310bd22dd450a8397016207ac010807b0a1502c60668091072613942f480b0853f1b9436a8091137216042c185850ada15dc4b685690b5e019e311862700cd0756151829f04ea02443f7824f11cd04960ea86c0817f049405f44b584da29fa033c0670121109e0ea862a84772c8c21340bf817e08ea058ca15072e14fc27d8021096a02c220dc1d90e710b961fd8a2b05c90e3e127841b09b50cce170808d0666153209ec13d071d141e1e385068437018410d462b8f260242310c967012118064dd8090881b007420643b3803e0eca2f0c3cb149115062a0809088b3178404843c388b6116422f80d50785166e03989dc89e70fac27943338b360cca2fcc24f04aa1e522f5c6cb12421a9a172c3fb05c917762bc873c8bb315e43f5433385da0cca2ebc6e70dae15e439c40e587260392199c33314490ce605e8345067115ee13a857b124d024604880568ad7180458f451b83862312281c1c3117513e616782c911ed12a62548226812302444d8872e8123024439e44eb81fa21b221fc43f034912a64fc8224889315e43ed435b94ea0d6a220c3d710290246048872f049702b42b5409181221b620bec00f13dd02461c680910e5e28342d985bd12da1624534807904da2dc4502873503a62c5425440df8362097a048c0df071a1cbc39d86b1141a24c413b85b10b661f342bb897f012212a206fc0df053a) (ReplayFast.packedGroup 6 0x23ec23d85a4820b0bc408288ff029623ec0ac8a97077a210a0a5c48d07e208ec421801507e20f7409ac161082904165b181b90a0e0f3c45d88fb11ee0fcc0b08ab681b3235408288f911fa11f4070818b0d36231424f84a10156038406c88d4820b041447e410d835a2312082c033061223dc1e780e110522354178818b118a109408288fb08f61414395410581c2062c46288d5105200e407088d50d12058422c40e19052235401982f1113a00740a582bf05aa20e407088f7010a14bc2ab85e1157a043447d83d312020b0c46a82d5113a04140d082db11fe0fc409a84a7133a236a16dc1bf0856210a16ac8d5113a052c178830d061e23e447b82db066d0afe41488d5113a052c00e803305e223f416b855b0a620afc0428838857f00cc17888d511fa22741e88829003a052c16b855d0a4a0afc47c847d087210742128a8b11890afe15f88288583116446242bf80660bc446a88fd113a0f4400e814b05ae15742928b6311fe156c2c8830911ee1cac47d83f1057e14ac0d1823b159a210a15fc46f091a10e420f88fe80670b0401988f8806b23ec1e58457075100ce019803505ba066441c869905aa0b9447b8771068a0b6415f877685830b0416ec2dd006a00cc46a818d081e231216ec8d5006a00cc16e88f905c620e4170889d00460bdc04282f58a5e155c08842e391aa00d445188430066063c1ce42dd913a00d4019834d1072008c46a82d511ee04441c7855b091214c447f807d108606cc154c8c5055221e2160c033092e0d420f7c52900a900e60aa88e4806b20a434c8693070600cc2188691067e23e41d083510b66124c223859712fe23ec34f82dd05f900ce47e8035107207bc01c8035107223f417a844911f600cc44e816900620b4447b82fb0ea201740258147917603fe0a388e480671a6401c82f5006a20e447e844911f60cc41a8846f092223fc22b83eb083e03fc1e3804f051e2a6455c8b590aa6157447b85250afe2a9401989350b1610142da89010b2a12bc17182c107550c6e0ad88e485eb00e401a883911fa0c6c1a842a5836e210a13ec48d069507be13e88f8807300d441c82590d2500d601a88fd030a064c462889d006e228c13a84550d1200e447d813f01be116a01cc8f90a6a23dc17a8692806f064c0c288c510520f8c47c8427006e210c0e588ff09220d4201bc193113a0b142ae857f07a22a8c47b840906a100d601a88a3108600b40f788d4806b235401a818b006e00e4462425b81562afc03440d983ee1162034c0d911a900e60348086806b20a447e88d5113a052c162855d0afe156c2958591003a068c0368087006a00e442b88f7076623e412d88ff054a23ec23d821f0ae2143c45d83f910850a96246835084b720a40a582c50aba15fc2ac85750a6e0f440dc81bf1176210c12d88fb043e106a12dc14b003a252411788e5041a096c5af82a512a2236a22dc2ad108511660d688ba869b0d3446a406980d202aa1a6c18f118a06cc47f8489069a02aa22bc15111c911560168185118a0d440ef8aef00ba210c0258502889312641a8443591aa062c4628435015510fe17a8336886b23540c588c5035a22ec1fc80d8884f22741dc8828883711c4560440988de126424888fb11fe0b7456043e3913a20a420d88f7077220a4162855d0afe28d41ed83e311f6240420488e48837227441482db05ea0ee419b440f836623fc203c1b1035a210c45d815f157d100e47d818d07ab23141e1c1ad117606c41f981610baa210a1dcc14f11c9044644e8111029223921c7c839004a235444e838f0ab614c41dc835111f10ee61728084871f04442f08137027223ec45d83d7135d0d760af8ac886970fc40b68a1081c320e400d88d5113a052c1ea80e101090c6618c83430e110c6e237882906ba23e424c849111fe0e3c18d834a872f0f1c17d871a871f107c47d83eb078e20a434c838f11ee0b4444e83ed058a2ae42a9855d070616fc2bf8457142610121c7c41f07d60f1c00d82fb05ba2cf432e858d0b2216b42df85d30b92115c21a8407080613441c2815b095e29ba1aec2f90e020be4237801b05be0b6c47d88f7091e0b4447f889d083e0f44307433380c6061c462432b86a223e417c83198e2a0d14380430b837e23fa172c2f905ee23f4170c2d511ed0afe24a88fa855b072c47f42ab81b22312154c3b9054706f447a425980f223f40d582fb04b10a7e0e488c48503079415886ab012d09f617c869284f723dc1d988f884eb23140b48163035222ec451825f8386210a12cc2d111ed08ee19289368457119443c420b8ff21fec16487f283df021c036839c83d716e44bb41d5837222ea097c27505061d82096c1b31189040e354808d0de503a6232884281cf072c42140df959622ea002c1ad036206cc00240dd91ca2274355814f159620a206cc1b311fd035e29d887881ab093447240bf852a115406e40bb80061be205cc0a1155102461ab853a8117170453b407b8122022c36a872f00f61ccc13580cb09ce0a3454a8ae313662394302853d0172080c12b89c90722035c132807902f61b040ee81a708961c4a03dc73300f6203c14680ba80f71ccc146807b0e6102ee2a38ae3136617d410585ca81732a5430385af0c0a25b406589e70a4226841018a2e815706c442140a9917606dc0d681b91086231404eca9711fd)))) (q (q (q (ReplayFast.packedGroup 6 0x73c11988ff027a28840e683e911f6210c209823b07b609ea03fc05500fd026e00a808380061aea03fc0150006078435d40559176015435581d30302231443c81e500bf070429d40558d5622ec02a80ff11f50156247809a8047061401188bb118a064c14080d8804706140c98727091e124447e88bb118a227447d88f9027e000401181c311ee2a8c421404787ba251a009c01307ea2afc09882990a320dec21680ec8027004c4a3403587e20f7420b4033808e1d62015c02b104e0554471402b82b2055c411402385b210fa00fc3d115420b1200ac0150056065400f801501ba2274015801f002a00cc17880351052015446281991072008c03f852f0aae245c1e588fb02de253201ac015006a22ec02a88c50386038442140558056061c00a4035913a013c00f802b002a00cc1fa851d05de015455d813302ca23ec0c380351189015600a802b003e122c019830d135220e4421844100a900ae00f8015005623ec02f8083021d02be21c894312a9020e02f802b063623ea032c8c5038e23d202fc05f002a007c0328829159605a401888bb030223140e180af108501960198015003e23f401588fb000220e41e3801b00ca22ec04188f908f2049a041c0651176005402f80831086070c06fc1811189020e00a801f092200cc47e802b11f6000441c801b00be0bc44e8846b030223144aa852f127e1cac0e088f711ea0bfc18280f10a2a0dfa032c033002a007c47e802b11f6000441c805f02ba2afc0c08843118a01941cb852311ed017e01588fb003e005444e805f07da04fc06f405f8066005400f88fd005623ec000883900460bc4147855b0a6201fc04188c500be11b2087c8291596051a000c00103262272000c185118a1094178810510522b2c45d813f159622ec1f78185118a10941e381c31086012454d832511f211e421c85cd0ba2157c2ab85c705ae043c202800101aa2882082c3c705e210342ad855d0b221494395843911ee11e418488f88057007c00a848f07e20a9c015801501ba007a015c015003e0fc4247802b054e2272015c033002a00ac45d80e7107223f417880230bda0a3a073c185118a097c0c288c501c321e423280d9838223d2015c01f07e20054247803302ca04cc20a83af08d20bbc5b38aba803f005400f81950055015647d803305e220a41f6805505be087c18388f8809701fc54183a8806b00cc178840d0ab614c42c8807f0e5623dc18788388057227400f88ff002a00cc1788199030e20e4462807f0a5e155c0e587271086257c01a401f91fa005400f88fb0056012c414809b006205a44ff404b805623fc01982f10a0e174c298804a81370604393404b802a00cc1788181118a064c41c80630036020a015c8ff00660bc428385d30a6217442ab8015113a1034414802b118a072c421807f1072012c391407f80462552025c16315dd00ae238841f113a005401982f1030a20e422b8ab8803f007c00a88ff030200aa00fc033002a23fc47e801f1052135c45d80e102de012402e8b671459007e47f801f107201fc02588ba80ff00540e881cf108601f611588f48097227400e801512be210c03e852f0aae0ee4147401f91fe005400f802b918a1c9c013c95f01cd007e0c2801591aa00ac00a8027003e063420388c48057227446a809b11f6053406c88f9004e00cc178802a802b235447f812d020a036447c802711aa00cc178889d002a23ec0a6802b805620e418783ff11ed005646a804b108601fc00a404b91aa23fc0ea804b003d03860e8884281b3009c06c801f11aa038447f848906ba22ec0db8843064a0d3a082c18d004d038601380d9020a235206cc02700660c1c47b88d505ea036447f802700660c3441c830711ee009400f82f100fa020c42180630982231206cc02700660c3441c830711ee009400f88d505e204442ad853100fa020c42180630551012e0b38b6a804f235447e80e111f611ec01384a10d35009e46a8027003e012c47f835d01b222ea025c01f004e012c46a4135835a062c462404b83aa00c4025815f00b9038646a801f004e05b401889ff11760a94057c04900b900ae01185ed0bc1009e44e809b005623f42b98026815303bc588402791aa23ec0a688f908fa0f4401982f111fe11cc27983eb0ba20b642ab85c711ee0b5c20288e5004e19bc01e88568137235403f80a8805700ac0d5407f92e6007a015c8fd11aa22741e8801f00660bc440b8819061223dc015807f11f611ec0a682d7059a15642ae85370a4a15fc1d3843d0872101427b838b0842108c25b87d3120217d42fe84cb0b52168c0ff89d5013602ba03fc89d005623f446a83d100fe22ec09c82d70aba14945b188ff01b30434042c4c1054901fe025816715d9015600d806116922c5c03f401f81b2038441488d500660bc400f88f9033e20e400d80850a5e14a409a88fb02b20b7c02a413581c223541ea80d9031a0382082c18d0259007e01982f1060e0c3447b8839003e0214297893f0e56100a06cc0e11052235401982f111fa036441c801b010a14bc29985c70a5214940a588c5020a23e4189847d07ce0e9c09a82bf11f60f1c0ac8ac2857f20e400d803305e2021429985250a5e14a40a588c5057e22ec021814300a10afe21783f102c22cfc0bf413591fa235447f849f0372141c45d88fb07e604d20a5c4250786) (ReplayFast.packedGroup 6 0x23d2013c02300da23fc013807391aa0004215812c804f23fc013884280e3009c47f406d91aa000415a82af053207ac00288c480d3231414c81ea809b00045a38053107200740cf889c80470134000818700462312026c04d1176235400081ad0856231202fc07f08520c9451b404d9176005c42180458002061c28d403788520fd423382991489004e1fa851f026100461e5805e8003004400a88fd00060004009818111aa00dc09b816102be23ec414847b008a062c41c81db0ac214b454b8843003601c444c404580260044000818111aa23fc02282bb056a06fc02a8842808b004c008803702c223ec47e80010302127446a847b0176005201bc011000217fc0088013000223fc01b88430baa0ed45a240378302009e0df88d48027004c00081ab00da11b400988d50356004447f81bd037e23d4421801f809a21e2009c89d002623f4000801f030a20e40088163105204dc0ef8a97010a210a00fc1dd0022059447d88fd11fe11c420f81370002005400181df1002061441c8ab905e20caa009c011000217fc44e88fd11fe004c034801f11f611c40f086c2803f004400088fd12be135c421882903c206140428838802701a404d400191fa004400f846f0002004c46a847b11f6058404940138002007c23788c511fa00440e9815d002623fc5658abf1052024c42188fb004e0c6c04b81c70a75009e0ae81e4802705742378471012623ea000c1a3113a004400081631052231447e816511f6109401b81a88003074c47e8011008a009c04b81a90a760a7c47f83f5002604cc47d80010c3901a644e80730021011600f846f03c9009e01380dd11fd009e46288fd003e0044238802711f5007e4628015000623f40088069003e04dc022815d02be235441482bb056a014442180ef009a20e4031801b0366076c47f85610a5a020417c89d111f1011600f806903ba068a00fc01f118a004412d88d4803f007c034801103c21b0c472809311f6056c022882881270f744d7401f8346231444e8069015223fc06e8069118a23f444e80a911fe00445658829084a007c04981a88153004403981d30107025c0e4853a80e723940a78151010501a646280150006004403980a902ba058402881a7108601a41fc84a10df102a603988fd118a1094008889d0352068c0b2816311f620a401bc105006d01ce462801100e623540548abf015502a603982ab11a9020e47d8ad5105101ce039801101060fd456588e51052005400180d70f72284405440d790520054001848f11f6056c35d408381062312054c15b11f5020e47f88790392072c07488f480e723f44628425002222740d481a300e60fd45658133105203740544073918a23f444e81a303520f44212801100e610e4178808303c902a600f82f10c39024e1788036810723f4008861d15a6126c22a803680e723fc2e885570396210c4af88fb15de1034414404d809a03bc583402b8056234c466815b103d01560778ae0808f1a4c00186f0808b00c44ff401382ca123c5b38012802322ec00888d500aa004416088d4804722ec0e981c101ad004600881dd0045004645d801111aa011402a81a6808b004445d8073008e00440b98022802323f402388fb078e22ec1f78101002a000c0118137010620e40498169113a239414785530ab215740ef81a90abe178c01a847108f223fc47c84c110860114094822f0462236c236801103ea07f40ff84a3094e2404337865b0866130a049c8bb1052024c06f81c31086070404e4093810620e402388fb11fa008c09b889d03be06a40428843152e23fc23880348107011c47d88fd0046020c0c2827500021c9a041c19302ed01c6178825880a30e7446a4047802a000c45d88fd004604dc02388d500e2069c0dc88ff07e201442b189d303b623e4237808280a3011c45d80711072008c09b81ab02da20a400d804300a101c602388bb00e622ec46a81b71086068c54b807e808f22ec00a800311fa008c09b816b02de2274414804300e220e4147855b03be06a42958035010a210c04988f9008e23fc0e7809d91ea114c43c4093968e0d1437b4085851e156c298801d0436018447c407181ce22ea030c06101020bc41a8404787e208ea01ac0bb0d35008e01188bb006a011c47d88d5028a23f423d86c280ab06dc0dc809d1085011e01188bb006a235447e801500060154023882900e202143dc8093034e166c152409380061ee415a82bb031602a41e0408588fa11d447c827d11fd01c6023882911aa01c40d54047806a235404281b9008e23fa042c8fd11aa015444e81a3058a156c2c881b911fe0fc44a383db11ee0ecc47c808384760a9203fc1b911fd01c657782a4806b235401a84a1093a01c403f8435010a069a03fc8d5010a068a038c46f006a23ec46a814500e220a40218015000601cc41c801b03b6158c028c52900a101ce09a88d480e320a447e83c711aa0054001889d00bf00742e1403591aa23f400a800300be00d441481b71086005404182bb056a166c05481a6806b11bc0dc88ff03b6158c2ab82c5006a227202fc8d500ab0504472402380aa01fc01188bb03a6060446281e500be025a011c8bb00aa008c41c88fd113a06a414785530abe156c2c8807f01b220a40f28281012e23d40e68843009201cc03880f50125036644e83d11176010c14088f511ca)) (q (ReplayFast.packedGroup 6 0xb1c2918a4701560d6202ec0030012017459b86ee80a70e1c024800300122cd41d085b30816014c36689f500ad0176004838700060372029c053014a0e1c0018009166a1e72029c00900061be4024800900ba014c25683870006007406986de80a7024c029405d811e285c02e408f80a60e1c024800300122cd41d085b312fe017401c808f0df200241c38003012612b429f87f701a61fa2047c463018e0002029c0490006002401c805280bb00240248003166a0e1c06e4053883223ec3d98b190fe9012600480030df500de066803700ae02b43664037870e00dc06d400993560022006c0310019006655688708013002405b80cd00920e1c00c873d0b7616cc4b680db00ae02b4027ca0b0fc900661c389e501be0e1c1458aa70031012601c80fb10f100663e487f1049615aa006c0f700320252004c0df070e00242eb8049070e015c056804f068a0034370404f8742261407085b080931b7436c8b4b0d9d00860ee833a801b085c2ee4009870e037c00680570042002439c8aa70dcd002602780fb0072002405981dd022a0acc13880490b6216d44c685950152039c53c870f068a0fec174896b05ce1c642568721072a112c047850880930e841cf8331067a0c6438183950896023c17780530a11002607d8ad700ba025c00486ed09561cf2004c0fb001209c407386070c1616bc4d2839f0dc227ec385400981ee0124062800880bb2b5c01c80fb056609c402e86c90dda1cf40eb812304a222ba073c0a914f224aa02ec41901ce0d1437086bd01f21c2a004c05d001200c404e40e7874216c44c680a914f203a449580e70d9103a6514873881cf08dc24286ec81c32634054405385a60c42010c0390021003607080df001a031402b86d30996218405686db0d961b7436c82870041003607d8039057603840ee8053001a002402e405381be038402b805301f600e415d81dd01be027408d81930a46065402e804901e60de418b831906a221fa070c0df01f6015c0648053814a24642d8898d0746014c39b405980b20af412040df81f6014614b80f701a2014415c8959048a07742ea40dd94261bfa013c003004e295440340d983e2090206bc66f11c902ee14d82b4815302a439e405f89ca017c51340ab814a01fa054c9710dd1005e13c801680cb01944c5409d80722baa04dc03900f5024e01c8b08810b00e430a4083807208a203fc039045901f601c822680e700e41124071807209ba036c1ff041101a601c84a880cb0d241934061877e07ca02fc60512da27244bf805589c600e40668b7512ca16dc13281e7095a10c40bd861680a71bac2f9873e80a32d0401cc26d007101363f380030ecd011656f86b4808714442dd40398086000c01c869c808709a437d80398072010c0018698808709a437b803980722864001869e8083093c4ca4039943209a437e403792f6015a013c78300062012011c3fb0ec5007e35480030d0d007637780030d21005e14686a8802b000c34e4013896e0e2c1ad40018026000400881e48003004c0088829002a000c0008017030e231400f816502ba23ec44e801d0df21bdc0cc840d1072156c199853101020d0c47c89a911fe072403e401f802600040c388bb0e4e007c47c8829008604dc0098011002a000c000802311f60b7c37c86f70686066441c83330036020458b8b46804704dc00a800302d6227437c86f7068a0d0c19b837511ed007e0098001002e061c4628011002a000c37b8387003e071447f401f8df20cc404481d30862113419283630de6112c19186fc802f004c00b88bb02ca23ec0ae889d079620a400e88e51086010409b8001030e231400f88f905be014c293855502260d540e3820d0402240447a885711b608fc0fc401f802604dc0138828802f210c0228013802623540088829002a000c00b801f11762afc47f802311f6056423b87b88047005c009801f16d622ea00fc01311aa004441480150006050c35d4017802623540088829002a000c4218017003e23ec0ac87b908ee23fc2ff839c803f004c00083d7135e005a009c013004623e446a88fb08fe004400a800310520b7c3fa40138026000401b81610856235446281a1035e007c47a40378002235445d81ad118a06340b840238026000401189a911fe235400881bd0139008e46a80011176008c0ba818d0219008e45d80010026017c46a40138026210c0008051031a05e2009c84311aa0c2c1f8800107ae1042008c01103c200440e98023000200dc0c388c500262afc4af819511fe0fb40414013800200440c388c510860ab401b8023000210a42ff801300c900de0ee8010804f0074000819910720ea42ad853100c1004641488d50072009c011801110860aec55f88ff11aa00dc02a82a2806f04b446a401180222354414830b008211bc00a80030002122424388f911f60b7c034804c804f00dc47f8073004d00de09b801108de2354414801500060004244848711f223ec16f81db03de158a013c01111aa20a4421830b1086235401388fb026e11bc00a80030002122447c82df006e23140c78839169201a6295856503b500de42181b111a9009e000848700e1004601180691052009c47d88d5000200dc47f847702b2005400181b3118a0634008889c806f00dc15a406991aa210c18588d51086008c000842907ea06ec0d8846700d2) (ReplayFast.packedGroup 6 0x1a7434c800d04d601140f0844704720ddc13884ad0d42134412384d907ee1274250844d0662009c28940458d421a1c34d83710b62246402b40338d1a0024372402b8d3a0024397402781d2182a009c013004e014407d86ac804f004c3728051004e011407d8013006600aa024c3690e0d011600986e5017a009c065801300a203ec0768a1f0a92102c2a589ad00a200344e282b1002603ec07685ab004e09ac397871309a6012406a83910d821b5408a805700d2079c11e8121018e1d52013c69900270044028825d00a203ec006802700260a8411c4027801a16ac008868d14b21a4a009cadd070e01140098026808b023c022405580f61a62028c5390019010e3ff817e80430bac31286270c460a5426884510a2618242ef86050816003413584f7012a0ff424284810d2e0cc41798431084612b41e684b10e2610ec1ca81e30622173427882c707560d641f480a5004100ae06589c1143e2cac399401380a2010c009873300de1a62009c0e31252004c01540518e7a1a7403786e880871a3437280430dd900de1a084be804301fc041811d14350036006869f00221cc2009c0090dda1ce435a83390e1d00360098021001a0454338827100a2029401b40518a8609840f384ad00f900de039807f095a079c0724021802603c4053801301e226ac00980110151004e34c8013004200dc35083850652279402a403780420034009805901ba0084006801300b20e14028803680b3077407d8ae680a3015405b88ce806f0084350401380a2008400680370efe1df43ae805b0ece0a5c07d896101a2016402b80a50025016e3be824d016500de02880e300ce00dc0288297004200344b080d100ae1a842718059014a25e4542875e80b3042c02c40518042017a015c6870d1a1a84494869c8043008400681dd07c2014401c80bb0055014600681dd00a2038c14d8067057100de01b869880a300841f080da806f1a34073868a8043008401b80df0d0e1a64350869b070a17c430589a5073e1a4201bc00d004200dc14c832f146604ac0ee80fb063e021415980d112c20df405181fb07620184208805b022d00de3438699070a003401082990d3a077412081e7019e0a24028803901b2015c01b87a9014a024a028c7df0af9008601086990d421a3434d838509c6135414887730d210086015829b00420032015c6870d322664346400d8056003402e402b8d12003601580510019019e07d87470e96153c3a1405181f600e403380ab00a2017c1f0868c80cf00e4008809b014e02a2015c02b01f60032015c09d001a00ac0e98091012e00ac0f088e116622b2c000402b813a019c015872f06ae01ec39881050e6500ae04b800d07c2031c20c802a813b0044033409780ce004437286ad01f21cba033c067001a03ec02f406780ce003407d83e10d0e1a7c34c869b0d3a033c1448b1f07fa16c42da8057013216bc25b812480cf003407d86870d1a1a7412888c880bf1a1c34f869915a21a82028c69f0d321a6c34e868b163e1f7c26f403385222c143d7400d80661b140198097001a0ae4138829900a2017600886c080a31d4c3ac89bd0eb500ce006803300a20a5c14c80ff00ab1df43c1874915a21e12028c033001a0144008821901360ada028c00d0efa1e0c1c282190f0a1794028874880670034028800d006601540088299013621e202ac69f053209c4350805701ea10043484033806601540088357013621da019c0550d3e00cc34c838500ba078415c405d93ca1e02019c2b7007200ca02ac219001900ce34c84b30d150036019800d046a017434480110f820e4c04b82b904e20a6c02f87c2801b00cc069801100aa1fb43cf87eb001a09c414d87ef0b1e015a006c6570cb2034402b86bf0b4202943e380c9001a027202ac0d3002200cc07b87ab101e033427283930506048c08387d90072019c14d881112e218144b689c912fe01540f0800115ae22ea07bc0d30022040402b40d38d1a1a7434f803304a2034c0f084190e9e23ba069c2510d0e0a0c15c829b01a6015a019c0e301ee0f24008803280bf017c03d41058726017a07bc0f70d3a03fe008872e81ef03fc0f080f70022074c07180ed16c103de07b869881ff038c07f801115ce02a2080c6e50e62134c4ec40ff81c62b9c06d40f78d3e0e1407b40f98196134c110408f8526023a07bc69b0d1a137434c40f589a212dc53e84ce815302a439740f1802201ea076c28305121e7a074c9a50749039e1cc869c81c3002403d40dd8e8e1d9c4e0877e81b702ac34640d38f621a8205bc28d050e1d12059c28714e102ae34f86870d3a2a2434540a98e621b543568a890dc902560eb872c811f0a54353405d8f7e00243ab405390c6080c432404f93fa1ac2024c13704a2048c45f88b6806f2bfc264821d07bd009e37385c50e71004602b8011004e012401b8a1d138a09c4066824b14ba1b2a024c0270022015c027800f16020122027c9fd0496013c3f14027804e004601c8011018e21e2024c9190b62026451d824b14d617dc3e5403793fa092c36e402780ae002412586a48013002400180370012009c02480390006007402b86f109f2000c00e80570de2288c37e40278012000c01c805300ae009c597804914161bf2013c009070e28342d9840b0b62263402b80530092282c02e82ef068e009c222892d062a))) (q (q (ReplayFast.packedGroup 6 0x16a005c4f7000e21ac009882d0032064443784f50016206c0c8886f00fe220c27b801b000e21ac01082f105f60b4443e4021884a018c04085330a4a06b421d8869078e07dc440401980fe220c005881b000e21ac009882d0032219c0108885004a0bc41af85d10aae0a3c09b8abf0c5d0096009882d06c621fc17c804680430714434895f1102054c23884368027002c003819b002601740cb807f09ee21ac40d886710de2c7444182c507a2157429281b1124a0d7c41e847b08ea11f41788881110a151443f4013832e003407e800b004e0e240bc806480170314037801303da01fc0058197000e0094461889b11a223c4212805d09fa00840a6808511dd009603f801300de0094453820d10bd0096006802500e2004c426800b032e001c447806f03da081c051807f005a13dc28084fd023201d404382f106020c0c22e88a100520f3c03485d1127e0b2c16c808511490096009806f03da002c0cb8007041a21444278149084a017427e802187a201bc009820703da01fc0058197005a13dc280811900ea021c17883030876216c01e40138336002e0098007007220cc0128191006220d40d6883102be2bec41d802100150096009883700de20bc106882b004303044164019800e0092009c01300de008410380c10031008606380210026012a010c01300de07b40608020804b01fc0d24013818e00dc0c88039088600c403f802f007e047c1e2801310de220c440887d084a11ec01282fb015d004e01780790322003401c803b002500de0038039006200bc57d88cb032201e4037886b0182213c1088012805f001c01780c710d500be0c8815f006e22cc0e188410382235c017886e806f06b40af8007036206d441f8869005f00342294013800e00e446888c300fe06940188013023e0eb40d68ad9116d004e0af8012801701bc1a9882a800f001c0068010800f01ac02f8a9700720164022846d0016001c1428037158e00bc0298976806f01cc0c4807d008600e402f846d050a0114035817d00a600da03ec06b0312060c09d407380ba017c23684ed031201fc0c1850100e900de006806f006e020c03e80cb0f76276c3da40538312060c0068173047e014a035c189004d018639680090ed9017e301805c808b00e40078518808701bc01c805e807700ec03780030152011412b8042808b01bc00180a904ae01142b787b48077000c472807300c201ac480821110ae00ec47d80d70f76056c41480c110f101ae111821d042501864728073113a083442b889d11ca000c030806b1202083c3e7406b91ca256c46d8201008a1f62030c003001221e40608829029e292c3c4402380461b9a025c06f12b62172021c0ad0f6900f64b185d0805f25dc14e8060804f009c05b802f001a03f4037895b0031009e05b802700ba00bc28084fd007201ac554809f018603cc554809f122a13bc2fd4027804e02dc0178039050a010a013c02f07b201fc0d2802707e6059420b4027807201bc006805d016e00bc4ad809709ee01fc025803d014a009c12b809c807b23c4461883700c61094055803d11d5025e00180e100120274519804d012e2ac2025c07f026e02dc017800d0136226c47888c3106e0f4402582f112962bc204dc95b00de090c059402f816e01fc0378039040a028408483b1076e0eec14280b9016a00bc0bf81a50186026a052c06f004e029204dc09b03be104205bc06f03da021604283d90072129c266409b81920f9408440118022000c04d40a98ede02a43fe407580d601d40d240b384921dbc1268760815700941e782fb128902a6001806f013a02a43d1407780062d9203ac07500ed02a653288028023004435040178dee1bfc3478093002d029e37e8a190ded029605287b68137004437f401793fa1aa2008c00d0022026c004806f0126202c34e4011801a01bc00b80110d52202c358401189ce026c03e80110d1d026e286809b0d3101ce039807a81230bb419a827f011a0244075895306ca0c82052c0090e9902763b780091005025e12a824d012b1f9c004876081271bdc004868e812302642d88afc8033006443a408f801a03f2042c20700dd014e03780fd00a5020e3a0807d0e9901fe02e819d00de13fc0f680c3004101f603e827700fe265402b407f80de095400a40278006009a03ec06f00fa000c3f084bd0ef101f6001877c80df00e4037807b801a1b32039c0030d1501be00180390d1501a61e7895680cf07a434640658d820024344405180a21182030c0511245017e10289a303d9014e02f8b5d00a5017e42388490402211202ec00d00e1016e07e887501fa0062010c8750042219a02cc0550006184202ac00d0c310146006861b0006184a027c273137207a42c085870aee2694506836d06d6098a024c7f900061dd2022c7cf04ae1eda01bc78900061d0201ac00d0069009e12982550ead00861078886802706b445b4011870e1542006c05101f6009c008872f001a004c50e804f0e790046013801300220114268800d143a0d5c13586ad0c4a01540658ae3017e015c2ce871d071a008433c8065095a012438940218736139c54a860b13ce0d841b98605139213442e78ae30bb61674314800d04d61cb401084510d82077408a806903ce099c0bd81b1034610c42258483006e1c4a022c00d0026287401380110e65009e0068013143a) (ReplayFast.packedGroup 4 0x343794007801a1a3a002c015001a1bea000c001000e004c0028009002a00340e9827100160094026400b80061f3434f4005800a004c01380ef001500160008011000a06fc0db8019003607ac0074013801a0004009802080030004058817c8003000401180c708c5008e00480150002009400186e7004600a40ec841902de0042015c797065900260068092800f00ac27689ef001200740038003005a0fec01180570e5a09cc020402d805a00a2003c009005a13b400e803907f600c4225800680630074018803712160b2402b402d89da00bc4b74009805600cc018801d007600b402b800d0012285c0098033059200dc02087648077003400e8033006200ec105802c807700340198049000600ec3bc401d801a007201dc2c9005900961278024807300340304037801a1dac0048048800f001c4f84005800e0012019c007165d00c600382ce805f001c531402d800e23da014c00711f5009e0038842804b001c4724021800e23d200dc00711fd006600388c48003001c0004013825e000c14180948023001c46a400f800e22ea005c879000f0034008800701fa00e40be806f012600ac0198003009e1a62003c00d00ba001c435806f001620f400881b110de06440e18869001e024c231800300ce01b2007c0390022003c0378519089e)) (q (ReplayFast.packedGroup 3 0x600d8007001e01540008015011e001400485bb0b620264005800d00ae24cc03d84c514ae0224009802b00a2131c01788088017006c0078007000216ec2d88099002a032c4e180108013006c0078001002a001c0658387001a00cc48e800b0032002200dc001011e00540018699003601dc01984ed0a2e1a4c22f80910d29006e00186990002023c00a8035003a179c2da85950b66102c2d880990006001403b84ed00ae0e04045897d0d260d9c252821480332bf42d885b30b320cd40468b2712d20dbc18e400d801a029a00bc00d002d0056006801e802700340814011801a1b7a007c00d0ded002e00686f08013) (ReplayFast.packedGroup 0 0x1002e000c34c805707021a8413c88cf0009)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16278 : (runProg 6 (evenMask 217) (s16278,get4 s16278 0) p16278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5779 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1309,Z2648,Z3880⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,(R u23 Z1581 23),(R Z2862 u64 64),(R Z4712 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1973,Z3203,(R (R (R Z4868 u8 8) u72 72) u100 100)⟩,⟨(R u86 Z1122 86),(R u45 Z2330 45),Z3614,(R Z5189 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6828 u64 64) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1350,(R u49 Z2686 49),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u65 Z440 65),(R (R Z7473 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1624 u87 87) u93 93),(R Z2892 u128 128),(R (R (R Z4767 u8 8) u72 72) u78 78)⟩,⟨Z936,Z2018,Z3325,(R (R Z4888 u8 8) u72 72)⟩,⟨(R u86 Z1142 86),(R (R Z2457 u16 16) u44 44),Z3710,(R Z5255 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7117 u64 64) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1409 u75 75) u92 92) u123 123),(R u86 Z2770 86),(R Z4232 u106 106)⟩,⟨⟨(R u76 Z602 76),(R (R Z7577 u64 64) u128 128),(R u76 Z602 76),(R u76 Z602 76)⟩,(R u49 (R u1 Z1694 1) 49),Z2965,(R (R (R Z4794 u8 8) u72 72) u112 112)⟩,⟨Z994,Z2061,Z3454,(R Z5057 u78 78)⟩,⟨(R u23 Z1159 23),(R u113 Z2519 113),Z3773,(R Z5410 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7292 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R u29 Z1488 29) u30 30),Z2827,(R (R Z4600 u100 100) u106 106)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z7733 u30 30) u92 92),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R Z1858 u44 44),Z3105,(R (R (R Z4840 u8 8) u72 72) u100 100)⟩,⟨Z1019,(R u43 Z2218 43),Z3546,(R Z5128 u78 78)⟩,⟨(R u86 Z1242 86),(R u113 Z2554 113),Z3830,Z5648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5857 u106 106) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1316,Z2653,Z3884⟩,⟨⟨Z300,Z7399,Z300,Z300⟩,(R u29 (R u23 Z1586 23) 29),Z2869,(R (R (R Z4752 u8 8) u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7822 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1982,Z3209,(R (R (R Z4872 u8 8) u72 72) u100 100)⟩,⟨(R u86 Z1126 86),(R u45 Z2334 45),Z3619,Z5198⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1356 u92 92),(R u113 Z2708 113),(R (R (R Z4032 u8 8) u72 72) u112 112)⟩,⟨⟨Z476,(R (R Z7487 u64 64) u128 128),Z476,Z476⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2937 113),(R (R Z4774 u8 8) u72 72)⟩,⟨Z960,(R (R Z2044 u99 99) u111 111),Z3353,(R (R (R Z4892 u8 8) u72 72) u106 106)⟩,⟨(R u86 Z1146 86),(R u49 Z2495 49),Z3733,(R Z5301 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7178 u16 16) u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1414,(R u86 Z2779 86),Z4305⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z7620,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,Z1742,(R (R Z2993 u106 106) u124 124),(R (R Z4798 u8 8) u72 72)⟩,⟨Z1000,(R (R Z2096 u100 100) u112 112),Z3462,(R (R Z5070 u78 78) u124 124)⟩,⟨(R u23 Z1163 23),(R u49 Z2525 49),Z3799,(R Z5595 u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u86 Z1556 86),(R Z2836 u87 87),(R Z4616 u100 100)⟩,⟨⟨(R Z748 u16 16),(R Z7748 u92 92),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1863 u44 44),(R u45 (R u29 Z3124 29) 45),(R (R (R Z4846 u8 8) u72 72) u124 124)⟩,⟨Z1027,(R (R u43 Z2225 43) u44 44),Z3564,(R (R Z5135 u78 78) u124 124)⟩,⟨(R u29 Z1255 29),Z2575,Z3859,Z5670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5867 u112 112) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1323,(R (R Z2675 u100 100) u124 124),(R (R (R Z3978 u8 8) u72 72) u78 78)⟩,⟨⟨Z344,(R Z7424 u92 92),Z344,Z344⟩,(R u23 Z1590 23),Z2876,(R (R (R (R Z4759 u8 8) u72 72) u78 78) u100 100)⟩,⟨⟨(R Z906 u22 22),(R (R Z7841 u64 64) u128 128),(R Z906 u22 22),(R Z906 u22 22)⟩,Z1990,(R Z3235 u64 64),(R (R (R Z4877 u8 8) u72 72) u106 106)⟩,⟨(R u86 Z1132 86),(R u45 Z2338 45),Z3639,Z5206⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6958 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1362,Z2734,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R Z483 u12 12),Z7507,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1659,Z2949,(R (R (R Z4781 u8 8) u72 72) u124 124)⟩,⟨(R Z984 u87 87),Z2049,Z3378,(R (R (R Z4896 u8 8) u72 72) u112 112)⟩,⟨(R u23 Z1151 23),(R u113 Z2508 113),Z3758,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z7237 u64 64) u128 128),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1422,(R u23 Z2796 23),Z4455⟩,⟨⟨(R u109 Z657 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1780 u100 100),(R u43 Z3005 43),(R (R Z4831 u8 8) u72 72)⟩,⟨Z1004,(R (R (R Z2101 u72 72) u100 100) u112 112),Z3467,(R Z5080 u78 78)⟩,⟨(R u23 Z1167 23),(R u49 Z2529 49),Z3813,(R Z5614 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1572,Z2841,(R Z4656 u112 112)⟩,⟨⟨Z764,(R (R (R Z7765 u64 64) u92 92) u128 128),Z764,Z764⟩,Z1943,(R u109 Z3139 109),(R (R Z4860 u8 8) u72 72)⟩,⟨(R Z1036 u92 92),(R u45 Z2311 45),Z3575,(R (R Z5157 u78 78) u100 100)⟩,⟨Z1284,(R u113 Z2602 113),Z3866,(R Z5705 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1339,(R (R Z2679 u100 100) u124 124),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z7448 u92 92),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z1605,Z2885,(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112)⟩,⟨(R u86 Z922 86),Z1995,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z4882 u8 8) u72 72)⟩,⟨(R u86 Z1137 86),(R u45 (R u43 Z2393 43) 45),Z3680,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1383,(R Z2757 u22 22),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R u43 Z528 43),(R Z7531 u30 30),(R u43 Z528 43),(R u43 Z528 43)⟩,(R (R Z1676 u92 92) u128 128),Z2959,(R (R Z4787 u8 8) u72 72)⟩,⟨Z990,Z2054,Z3418,(R (R Z4900 u8 8) u72 72)⟩,⟨(R u23 Z1155 23),(R u113 Z2513 113),Z3762,Z5378⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z7271 u64 64) u128 128),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1431,Z2815,(R Z4496 u112 112)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1849,(R (R Z3073 u44 44) u64 64),(R (R (R Z4835 u8 8) u72 72) u124 124)⟩,⟨Z1008,(R Z2177 u44 44),Z3493,(R Z5086 u78 78)⟩,⟨(R u23 Z1210 23),(R u113 Z2550 113),Z3823,(R (R Z5644 u112 112) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z247,Z247⟩,(R u29 Z1576 29),Z2852,(R Z4692 u106 106)⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,Z1959,(R (R Z3181 u30 30) u64 64),(R (R Z4864 u8 8) u72 72)⟩,⟨(R Z1041 u92 92),(R u109 Z2317 109),Z3591,(R (R (R Z5178 u78 78) u106 106) u112 112)⟩,⟨Z1304,Z2634,Z3875,(R Z5763 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5780 u112 112) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1310,Z2649,Z3881⟩,⟨⟨(R Z272 u22 22),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z272 u22 22),(R Z272 u22 22)⟩,(R u29 (R u23 Z1583 23) 29),(R Z2864 u64 64),Z4716⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7805,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1976,(R Z3205 u128 128),(R (R (R Z4869 u8 8) u72 72) u100 100)⟩,⟨(R u86 Z1123 86),(R u45 Z2331 45),Z3615,(R (R Z5190 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6839 u30 30) u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1353,(R u49 Z2687 49),(R (R (R Z4029 u8 8) u72 72) u112 112)⟩,⟨⟨(R u65 Z449 65),(R (R Z7478 u64 64) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1625,Z2893,(R (R Z4768 u8 8) u72 72)⟩,⟨(R u23 Z941 23),Z2020,Z3326,(R (R (R (R Z4889 u8 8) u72 72) u106 106) u112 112)⟩,⟨(R u86 Z1143 86),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3713,(R Z5274 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1410 u75 75) u92 92) u123 123),(R u86 Z2773 86),(R Z4293 u112 112)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R u113 (R u65 Z1714 65) 113),Z2968,(R (R Z4795 u8 8) u72 72)⟩,⟨Z995,Z2063,Z3456,(R Z5060 u78 78)⟩,⟨(R u23 Z1160 23),(R u113 Z2521 113),Z3774,(R Z5411 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7296 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R u29 Z1489 29) u30 30),Z2830,(R (R Z4604 u100 100) u112 112)⟩,⟨⟨Z724,(R (R Z7736 u30 30) u92 92),Z724,Z724⟩,(R Z1859 u44 44),(R u45 Z3108 45),(R (R (R Z4843 u8 8) u72 72) u106 106)⟩,⟨Z1021,(R u43 Z2219 43),Z3547,(R (R Z5129 u78 78) u100 100)⟩,⟨Z1245,(R u113 Z2556 113),Z3847,(R Z5651 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5858 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1317,Z2654,Z3885⟩,⟨⟨(R u23 Z314 23),(R Z7401 u92 92),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u29 (R u23 Z1587 23) 29),Z2870,(R (R (R Z4755 u8 8) u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7826 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1984,(R Z3210 u128 128),(R (R (R (R Z4873 u8 8) u72 72) u100 100) u124 124)⟩,⟨(R u86 Z1127 86),(R u45 Z2335 45),Z3620,(R Z5202 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6916 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1357 u92 92),(R u113 Z2714 113),(R (R (R Z4040 u8 8) u72 72) u124 124)⟩,⟨⟨Z477,(R (R Z7488 u64 64) u128 128),Z477,Z477⟩,(R (R Z1650 u16 16) u64 64),(R (R Z2942 u105 105) u123 123),(R (R (R Z4778 u8 8) u72 72) u106 106)⟩,⟨Z970,(R Z2046 u111 111),Z3357,(R (R (R Z4893 u8 8) u72 72) u106 106)⟩,⟨(R u86 Z1147 86),(R u49 Z2505 49),Z3735,(R (R Z5304 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1415,(R u86 Z2780 86),Z4307⟩,⟨⟨(R u45 Z622 45),(R (R Z7632 u64 64) u128 128),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1754,(R (R Z2995 u106 106) u124 124),(R (R Z4826 u8 8) u72 72)⟩,⟨Z1001,(R (R (R Z2097 u72 72) u100 100) u112 112),Z3463,(R Z5071 u78 78)⟩,⟨(R u23 Z1164 23),(R u49 Z2526 49),Z3800,Z5596⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u86 Z1560 86),(R Z2837 u87 87),(R Z4620 u100 100)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1890,(R u45 (R u29 Z3125 29) 45),(R (R Z4847 u8 8) u72 72)⟩,⟨Z1028,(R u45 Z2300 45),Z3570,(R Z5149 u78 78)⟩,⟨(R u29 Z1266 29),(R u49 Z2576 49),Z3860,(R (R Z5699 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5868 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1327,(R Z2676 u124 124),(R (R (R Z3980 u8 8) u72 72) u78 78)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z7429,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1591,Z2878,(R (R (R Z4760 u8 8) u72 72) u78 78)⟩,⟨⟨Z907,(R (R Z7848 u64 64) u128 128),Z907,Z907⟩,Z1992,(R Z3236 u64 64),(R (R (R Z4878 u8 8) u72 72) u112 112)⟩,⟨(R u86 Z1133 86),(R u45 Z2339 45),Z3641,Z5207⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6970 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1365,Z2736,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u76 Z499 76),(R (R Z7511 u64 64) u128 128),(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1672 u92 92),Z2952,(R (R Z4782 u8 8) u72 72)⟩,⟨(R Z985 u87 87),Z2050,Z3380,(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨(R u23 Z1152 23),(R u113 Z2509 113),Z3759,(R Z5373 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7247 u64 64) u128 128),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1424,(R u23 Z2797 23),(R Z4460 u124 124)⟩,⟨⟨(R u109 Z659 109),(R Z7655 u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R Z1781 u100 100) u106 106),(R u43 Z3009 43),(R (R (R Z4832 u8 8) u72 72) u106 106)⟩,⟨Z1005,(R u45 (R u43 Z2103 43) 45),Z3488,(R (R Z5083 u78 78) u112 112)⟩,⟨Z1201,(R u49 Z2531 49),Z3816,Z5615⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1573 29),Z2843,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z1946,(R u109 Z3143 109),(R (R Z4861 u8 8) u72 72)⟩,⟨(R Z1037 u92 92),(R u45 Z2312 45),Z3578,(R (R Z5161 u78 78) u100 100)⟩,⟨Z1296,(R u113 Z2605 113),Z3868,(R (R Z5756 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1340,(R (R Z2680 u100 100) u124 124),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1608,(R Z2887 u128 128),(R (R (R Z4764 u8 8) u72 72) u78 78)⟩,⟨(R u86 Z926 86),Z1996,(R (R (R Z3262 u111 111) u123 123) u128 128),(R (R (R Z4883 u8 8) u72 72) u106 106)⟩,⟨(R u86 Z1138 86),(R u45 (R u43 Z2394 43) 45),Z3684,(R Z5244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7036 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1385,(R Z2759 u22 22),Z4202⟩,⟨⟨(R u43 Z530 43),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z1677 u92 92) u128 128),Z2961,(R (R Z4789 u8 8) u72 72)⟩,⟨Z991,Z2055,Z3420,(R (R (R Z4901 u8 8) u72 72) u124 124)⟩,⟨(R u23 Z1156 23),(R u113 Z2515 113),Z3763,(R Z5379 u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z7277 u64 64) u128 128),(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1434 u12 12),Z2818,(R Z4579 u124 124)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1850,(R (R Z3075 u44 44) u64 64),(R (R Z4836 u8 8) u72 72)⟩,⟨Z1009,(R Z2178 u44 44),Z3495,(R Z5087 u78 78)⟩,⟨(R (R Z1227 u8 8) u22 22),(R u113 Z2551 113),Z3826,(R Z5645 u112 112)⟩⟩,⟨⟨⟨Z256,(R (R (R Z7376 u16 16) u64 64) u128 128),Z256,Z256⟩,(R u23 Z1577 23),Z2853,(R Z4696 u112 112)⟩,⟨⟨(R u76 Z809 76),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u76 Z809 76),(R u76 Z809 76)⟩,Z1962,(R (R Z3182 u30 30) u64 64),(R (R (R Z4865 u8 8) u72 72) u124 124)⟩,⟨Z1042,(R u109 Z2325 109),Z3595,(R (R (R Z5180 u78 78) u106 106) u124 124)⟩,⟨(R Z1305 u93 93),Z2645,Z3876,(R (R Z5774 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5786 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1311,Z2650,Z3882⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,(R u29 Z1584 29),(R Z2865 u64 64),(R Z4724 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7817 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1980,(R Z3206 u128 128),(R (R (R (R Z4870 u8 8) u72 72) u100 100) u106 106)⟩,⟨(R u86 Z1124 86),(R u45 Z2332 45),Z3616,(R (R Z5191 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1354 u92 92),(R u49 Z2688 49),(R (R (R Z4030 u8 8) u72 72) u112 112)⟩,⟨⟨Z459,(R (R Z7482 u64 64) u128 128),Z459,Z459⟩,Z1630,(R u49 Z2902 49),(R (R Z4771 u8 8) u72 72)⟩,⟨(R u23 Z953 23),Z2032,Z3328,(R (R (R Z4890 u8 8) u72 72) u106 106)⟩,⟨(R u86 Z1144 86),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3715,(R (R Z5298 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7173 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1411 u75 75) u92 92) u123 123),Z2774,(R Z4295 u112 112)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u113 (R u65 Z1723 65) 113),Z2979,(R (R (R Z4796 u8 8) u72 72) u124 124)⟩,⟨Z996,Z2066,Z3458,(R Z5061 u78 78)⟩,⟨(R u23 Z1161 23),Z2522,Z3794,(R Z5592 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7297 u16 16) u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R u29 Z1490 29) u30 30),Z2834,(R Z4608 u100 100)⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1861 u44 44),(R u45 (R u29 Z3115 29) 45),(R (R (R Z4844 u8 8) u72 72) u112 112)⟩,⟨Z1022,(R u43 Z2223 43),Z3550,(R Z5130 u78 78)⟩,⟨(R (R Z1252 u72 72) u87 87),(R u113 Z2557 113),Z3854,Z5652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5860 u106 106) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1321,Z2661,Z3886⟩,⟨⟨(R u23 Z320 23),Z7406,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u29 Z1588 29),Z2872,(R (R (R Z4756 u8 8) u72 72) u78 78)⟩,⟨⟨(R Z904 u22 22),Z7834,(R Z904 u22 22),(R Z904 u22 22)⟩,Z1985,Z3211,(R (R (R Z4874 u8 8) u72 72) u100 100)⟩,⟨(R u86 Z1128 86),(R u45 Z2336 45),Z3632,(R Z5203 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1359 u92 92),(R u113 Z2718 113),(R (R Z4041 u8 8) u72 72)⟩,⟨⟨Z478,(R (R Z7500 u64 64) u128 128),Z478,Z478⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2946,(R (R (R Z4779 u8 8) u72 72) u112 112)⟩,⟨Z971,(R (R Z2047 u99 99) u111 111),Z3373,(R (R (R Z4894 u8 8) u72 72) u112 112)⟩,⟨(R u23 Z1149 23),(R u113 Z2506 113),Z3739,(R Z5305 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7201 u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1417,Z2787,Z4422⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7643 u30 30) u92 92),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1756,(R (R Z2996 u106 106) u124 124),(R (R Z4828 u8 8) u72 72)⟩,⟨Z1002,(R (R Z2099 u72 72) u112 112),Z3464,(R Z5078 u78 78)⟩,⟨(R u23 Z1165 23),(R u49 Z2527 49),Z3810,(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7334 u16 16) u30 30),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u86 Z1563 86),(R Z2838 u87 87),Z4636⟩,⟨⟨Z752,(R (R (R Z7758 u64 64) u92 92) u128 128),Z752,Z752⟩,(R u45 Z1892 45),(R u109 Z3134 109),(R (R Z4848 u8 8) u72 72)⟩,⟨Z1031,(R u45 Z2301 45),Z3572,(R Z5153 u78 78)⟩,⟨(R u29 Z1267 29),(R u49 Z2578 49),Z3861,(R Z5700 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5869 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1328 u30 30),(R Z2677 u100 100),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z7433 u64 64) u128 128),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u23 Z1592 23),Z2879,(R (R (R Z4761 u8 8) u72 72) u78 78)⟩,⟨(R u86 Z920 86),Z1993,Z3252,(R (R Z4879 u8 8) u72 72)⟩,⟨(R u86 Z1134 86),(R u109 Z2363 109),Z3654,Z5235⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6981 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1381,Z2755,(R Z4142 u78 78)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z7526 u92 92),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,(R (R Z1673 u92 92) u128 128),Z2957,(R (R Z4783 u8 8) u72 72)⟩,⟨(R Z988 u87 87),Z2051,Z3412,(R (R (R Z4898 u8 8) u72 72) u124 124)⟩,⟨(R u23 Z1153 23),(R u113 Z2511 113),Z3760,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,Z1426,(R u23 Z2807 23),(R Z4480 u100 100)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R Z1782 u106 106),(R u43 Z3018 43),(R (R (R Z4833 u8 8) u72 72) u112 112)⟩,⟨Z1006,Z2175,Z3489,(R Z5084 u78 78)⟩,⟨(R u23 Z1206 23),(R u49 Z2532 49),Z3817,(R (R Z5638 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u29 (R u23 Z1574 23) 29),Z2844,(R Z4680 u106 106)⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,Z1955,(R u109 Z3145 109),(R (R (R Z4862 u8 8) u72 72) u106 106)⟩,⟨Z1038,(R u109 Z2315 109),Z3585,(R (R Z5167 u78 78) u112 112)⟩,⟨(R Z1301 u93 93),(R u113 Z2614 113),Z3873,(R Z5757 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6792 u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1342,Z2681,(R (R (R Z4016 u8 8) u72 72) u100 100)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1617,(R Z2888 u128 128),(R (R (R (R Z4765 u8 8) u72 72) u78 78) u124 124)⟩,⟨(R u86 Z927 86),Z2008,(R (R Z3263 u111 111) u123 123),(R (R (R Z4884 u8 8) u72 72) u112 112)⟩,⟨(R u86 Z1139 86),(R u45 (R u43 Z2395 43) 45),Z3707,Z5245⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1386,(R Z2760 u22 22),Z4204⟩,⟨⟨(R u43 Z531 43),(R (R Z7545 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1678,Z2962,(R (R (R Z4790 u8 8) u72 72) u100 100)⟩,⟨Z992,Z2057,Z3451,(R (R (R Z4902 u8 8) u72 72) u124 124)⟩,⟨(R u23 Z1157 23),(R u113 Z2516 113),Z3764,(R (R Z5403 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z7282 u64 64) u128 128),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R u29 Z1477 29),Z2819,(R Z4589 u100 100)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z7711 u64 64) u128 128),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1853,(R (R Z3077 u44 44) u64 64),(R (R Z4837 u8 8) u72 72)⟩,⟨Z1016,(R u43 Z2216 43),Z3496,(R (R Z5122 u78 78) u112 112)⟩,⟨(R u86 Z1238 86),(R u113 Z2552 113),Z3827,(R Z5646 u112 112)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,Z1578,Z2856,(R (R Z4700 u112 112) u124 124)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,Z1964,Z3191,(R (R Z4866 u8 8) u72 72)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R u109 Z2327 109),Z3596,(R (R (R Z5184 u78 78) u112 112) u124 124)⟩,⟨(R Z1306 u93 93),Z2646,Z3878,(R (R Z5776 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5788,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1315,Z2651,Z3883⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u29 Z1585 29),Z2867,(R (R (R Z4751 u8 8) u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7818,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1981,(R Z3208 u128 128),(R (R (R (R Z4871 u8 8) u72 72) u100 100) u112 112)⟩,⟨(R u86 Z1125 86),(R u45 Z2333 45),Z3618,Z5195⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6851 u30 30),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1355 u92 92),(R u49 Z2700 49),(R (R (R Z4031 u8 8) u72 72) u112 112)⟩,⟨⟨Z466,(R (R Z7485 u64 64) u128 128),Z466,Z466⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2928 113),(R (R Z4772 u8 8) u72 72)⟩,⟨(R u23 Z954 23),(R (R Z2043 u99 99) u111 111),Z3352,(R (R (R (R Z4891 u8 8) u72 72) u106 106) u124 124)⟩,⟨(R u86 Z1145 86),(R u49 Z2490 49),Z3716,(R (R Z5300 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7177 u16 16),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1412 u75 75) u123 123),(R u86 Z2775 86),(R Z4304 u124 124)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z7611 u64 64) u128 128),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,Z1731,Z2990,(R (R Z4797 u8 8) u72 72)⟩,⟨Z998,Z2078,Z3460,(R (R Z5068 u78 78) u112 112)⟩,⟨(R u23 Z1162 23),(R u49 Z2523 49),Z3795,(R Z5593 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u29 Z1492 29),(R Z2835 u87 87),(R (R Z4612 u100 100) u124 124)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1862 u44 44),(R u45 (R u29 Z3121 29) 45),(R (R Z4845 u8 8) u72 72)⟩,⟨Z1025,(R u43 Z2224 43),Z3560,(R (R Z5133 u78 78) u112 112)⟩,⟨Z1254,(R u113 Z2558 113),Z3858,(R Z5667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5866 u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1322,Z2667,(R Z3962 u124 124)⟩,⟨⟨Z341,(R (R Z7422 u64 64) u128 128),Z341,Z341⟩,(R u23 Z1589 23),Z2873,(R (R (R Z4758 u8 8) u72 72) u78 78)⟩,⟨⟨(R Z905 u22 22),(R (R Z7836 u64 64) u128 128),(R Z905 u22 22),(R Z905 u22 22)⟩,Z1988,(R Z3234 u64 64),(R (R (R Z4875 u8 8) u72 72) u100 100)⟩,⟨(R u86 Z1131 86),(R u45 Z2337 45),Z3635,(R Z5205 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6945 u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1360,(R u113 Z2720 113),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R Z480 u12 12),(R Z7502 u92 92),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1653,Z2947,(R (R Z4780 u8 8) u72 72)⟩,⟨(R Z983 u87 87),(R (R Z2048 u99 99) u111 111),Z3375,(R (R (R (R Z4895 u8 8) u72 72) u112 112) u124 124)⟩,⟨(R u23 Z1150 23),(R u113 Z2507 113),Z3756,(R Z5306 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z7226 u64 64) u128 128),Z141,Z141⟩,Z1420,Z2795,Z4453⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7647 u92 92),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1778 u100 100) u106 106),(R (R Z2998 u106 106) u124 124),(R (R (R Z4829 u8 8) u72 72) u100 100)⟩,⟨Z1003,(R (R (R Z2100 u72 72) u100 100) u112 112),Z3465,(R (R Z5079 u78 78) u100 100)⟩,⟨(R u23 Z1166 23),(R u49 Z2528 49),Z3811,(R Z5612 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1568 u78 78) u93 93),Z2840,Z4648⟩,⟨⟨Z758,(R (R (R Z7762 u64 64) u92 92) u128 128),Z758,Z758⟩,(R u109 Z1918 109),(R u109 Z3137 109),(R (R (R Z4859 u8 8) u72 72) u100 100)⟩,⟨Z1034,(R u45 Z2309 45),Z3574,(R (R Z5154 u78 78) u124 124)⟩,⟨Z1278,(R u49 Z2579 49),Z3863,(R Z5701 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1330 u30 30),(R (R Z2678 u100 100) u124 124),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z7443 u64 64) u128 128),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z1604,Z2882,(R (R (R (R Z4762 u8 8) u72 72) u78 78) u106 106)⟩,⟨(R u86 Z921 86),Z1994,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R Z4881 u8 8) u72 72)⟩,⟨(R u86 Z1135 86),(R u45 (R u43 Z2383 43) 45),Z3672,(R Z5241 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1382,(R Z2756 u22 22),(R (R Z4156 u78 78) u100 100)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z525 43),(R u43 Z525 43)⟩,(R (R Z1674 u92 92) u128 128),Z2958,(R (R Z4786 u8 8) u72 72)⟩,⟨Z989,Z2052,Z3417,(R (R Z4899 u8 8) u72 72)⟩,⟨(R u23 Z1154 23),(R u113 Z2512 113),Z3761,(R Z5377 u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,Z1428,Z2808,(R Z4494 u112 112)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z7666 u64 64) u128 128),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u43 Z1789 43),Z3067,(R (R Z4834 u8 8) u72 72)⟩,⟨Z1007,(R Z2176 u44 44),Z3491,(R (R Z5085 u78 78) u124 124)⟩,⟨(R u23 Z1208 23),(R u113 Z2549 113),Z3818,(R Z5639 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7362 u16 16) u30 30),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1575 29),Z2847,(R (R Z4684 u106 106) u124 124)⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,Z1956,Z3158,(R (R (R Z4863 u8 8) u72 72) u112 112)⟩,⟨(R Z1039 u92 92),(R u109 Z2316 109),Z3589,(R Z5168 u78 78)⟩,⟨(R Z1302 u93 93),Z2628,Z3874,(R Z5759 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6820 u30 30),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1343,(R u49 Z2682 49),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u65 Z437 65),(R (R Z7467 u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1620 u87 87) u93 93),(R Z2890 u128 128),(R (R (R Z4766 u8 8) u72 72) u78 78)⟩,⟨Z933,Z2017,Z3317,(R (R Z4887 u8 8) u72 72)⟩,⟨(R u86 Z1140 86),(R (R Z2456 u44 44) u64 64),Z3708,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7094 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1397,(R u86 Z2764 86),(R Z4220 u100 100)⟩,⟨⟨(R u43 Z532 43),Z7554,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u49 (R u1 Z1688 1) 49),Z2963,(R (R (R Z4793 u8 8) u72 72) u106 106)⟩,⟨Z993,Z2060,Z3452,(R (R Z4903 u8 8) u72 72)⟩,⟨(R u23 Z1158 23),(R u113 Z2518 113),Z3765,(R (R Z5409 u112 112) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z7289 u64 64) u128 128),Z194,Z194⟩,(R (R u29 Z1487 29) u30 30),Z2821,(R Z4592 u100 100)⟩,⟨⟨(R Z696 u30 30),(R (R Z7732 u64 64) u128 128),(R Z696 u30 30),(R Z696 u30 30)⟩,Z1856,(R (R Z3078 u44 44) u64 64),(R (R Z4839 u8 8) u72 72)⟩,⟨Z1018,(R u43 Z2217 43),Z3498,(R (R Z5124 u78 78) u124 124)⟩,⟨(R u86 Z1240 86),(R u113 Z2553 113),Z3829,(R Z5647 u124 124)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z269 u8 8),(R Z269 u8 8)⟩,(R u23 Z1580 23),Z2859,(R Z4704 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1970,Z3202,(R (R Z4867 u8 8) u72 72)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3613,(R (R Z5186 u78 78) u112 112)⟩,⟨Z1307,Z2647,Z3879,(R Z5777 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16278 ok16278)
