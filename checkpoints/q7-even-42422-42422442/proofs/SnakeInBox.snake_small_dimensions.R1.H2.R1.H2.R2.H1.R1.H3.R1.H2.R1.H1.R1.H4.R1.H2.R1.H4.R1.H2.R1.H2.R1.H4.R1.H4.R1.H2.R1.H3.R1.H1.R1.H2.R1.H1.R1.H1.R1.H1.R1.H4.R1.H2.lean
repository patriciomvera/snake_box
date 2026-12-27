import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 8781713129760258621496) (lf 57349)) (node (lf 127005875298439) (lf 9664053264) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325087) (lf 1015854) (lf 12819325087) (lf 12819325087)) (node (lf 140752589652184) (lf 8781496933888400261134) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 92918464454791) (lf 3441009) (lf 92918464454791) (lf 92918464454791)) (node (lf 837764100167843978) (lf 864774695634190360) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535120437257) (lf 14227767372) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 101166881374256) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940559) (lf 107212987891742) (lf 14026940559) (lf 14026940559)) (node (lf 4362477585) (lf 819741997224280094) (lf 4362477585) (lf 4362477585)) (node (lf 5436465229) (lf 927847084676726848) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867123) (lf 7674593222366639472676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 972878684850667668) (lf 107214866972730) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107875993) (lf 11275272232) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023623) (lf 78074452492296) (lf 2023623) (lf 2023623)) (node (lf 3252619) (lf 9002803834970951778346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3293511) (lf 8781713131959281877052) (lf 1335443)) (node (lf 57727112241161) (lf 9664659472) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744829) (lf 1008911876090232878) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925315) (lf 6493992585651732906004) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399558) (lf 3539321) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532865974057410596) (lf 10201563160) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 128106595131529) (lf 837769591349788726) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 134152364916786) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 376867) (lf 12013756563) (lf 12013756563)) (node (lf 102816619585683) (lf 10604183582) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436416017) (lf 123153356161100) (lf 5436416017) (lf 5436416017)) (node (lf 8121147507) (lf 7674638258362913259556) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627475) (lf 116561319460940) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 8265042157312772997160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (node (lf 3440913) (lf 9003074050948594499626) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 1153051260133146692) (lf 11074183301)) (node (lf 97318121824393) (lf 8265042144118633463824) (lf 97318121824393) (lf 97318121824393)) (node (lf 614467) (lf 8322482222) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 107763145932836) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187973) (lf 10939924496) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 7822284261949826400280) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181262859) (lf 927841587118587958) (lf 7181262859) (lf 7181262859)) (node (lf 15906717868) (lf 130854501072956) (lf 15906717868) (lf 15906717868))) (node (node (lf 1677910035) (lf 13423108168) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957927) (lf 7600923336363444011038) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 14161313828) (lf 1990867) (lf 1990867)) (node (lf 8389615675) (lf 8560226089090658467876) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421510402190) (lf 6715299469142098378768) (lf 87421510402190) (lf 87421510402190)) (node (lf 35738222026797) (lf 11543347244) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 8560145030894435418160) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 1153052362329145452) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 8264852997332330070040) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 954873085387358340) (lf 12483231802) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 129753513033766) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955783) (lf 900827138058944536) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450033) (lf 1008889887468552216) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 102262635069498) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726385) (lf 129756331606096) (lf 7315726385) (lf 7315726385))) (node (node (lf 1253401) (lf 1335420) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 86869741076510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 2097363) (lf 729159) (lf 729159)) (node (lf 17249001711) (lf 9002866883166711824422) (lf 17249001711) (lf 17249001711))) (node (node (lf 88255274378863047984037892) (lf 8264852992934283558928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244511) (lf 900814491527741484) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369933) (lf 91268994875406) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 1153051258790969392) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1153052358839484472) (lf 1106053)) (node (lf 8486322021408760414342) (lf 954842291477266448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356260921) (lf 954863182198259758) (lf 35738356260921) (lf 35738356260921)) (node (lf 942183) (lf 90169885884436) (lf 942183) (lf 942183))) (node (node (lf 110512261111943) (lf 3539313) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053944578863022218) (lf 1008889885857529880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135164195684672269221896) (lf 116562057658446) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 114361021104176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456905) (lf 13087604776) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 86866519244830) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523123217) (lf 1008911877969543232) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306045013) (lf 6789167521225479897124) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 105565532897432) (lf 819747499211669544) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777753) (lf 93467615510536) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 8707691958588081111082) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 9003056047545201262654) (lf 2483101701)) (node (lf 31338833158153) (lf 7600878292670588829712) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 927851479636181038) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 8781442893991406600212) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 11611234469) (lf 7822239225953552613400) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 7379562420672666271798) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 107764488110136) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074117) (lf 102265520603182) (lf 46730922074117) (lf 46730922074117)) (node (lf 1089973376418857106) (lf 7379517371482252951582) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 954876379022393422) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023655) (lf 1153018272636338212) (lf 2023655) (lf 2023655))) (node (node (lf 1548443) (lf 113260637421646) (lf 1548443) (lf 1548443)) (node (lf 138001528627387) (lf 8265096200508301541416) (lf 138001528627387) (lf 138001528627387)) (node (lf 14564270233) (lf 1153011673687425032) (lf 14564270233) (lf 14564270233)) (node (lf 3178773) (lf 7010591507102250238000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 9003056057440805912656) (lf 2617319431)) (node (lf 128104447402121) (lf 1008885487811264528) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 12214435894) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 130852890460196) (lf 15906676933) (lf 15906676933))) (node (node (lf 94567664795780) (lf 878307490117713936) (lf 94567664795780) (lf 94567664795780)) (node (lf 26941189316623) (lf 7600959361861928157208) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 1008906380411404342) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960495) (lf 114361960628286) (lf 7449960495) (lf 7449960495))) (node (node (lf 2080563207) (lf 13825761358) (lf 2080563207) (lf 2080563207)) (node (lf 105015777091735) (lf 864777998195752990) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 14161412144) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 1153051257985663012) (lf 16846315707) (lf 16846315707))) (node (node (lf 855771350710796430) (lf 684626313297985552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1423172670715281452) (lf 11543740460) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056403) (lf 8560136001704948105224) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 7674728336952530599984) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560118009301034107016) (lf 756688308603781144) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 96768432144426) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764490) (lf 89620399226904) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 26941189333009) (lf 92369580261406) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858267791) (lf 954865383906115642) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657385143260282928) (lf 129757942218856) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10330573011789929414664) (lf 878304194132918326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023607) (lf 954855485616799784) (lf 66524816023607) (lf 66524816023607)) (node (lf 679959) (lf 1071972721200316458) (lf 679959) (lf 679959)) (node (lf 16846282943) (lf 9003074048749571244070) (lf 16846282943) (lf 16846282943))) (node (node (lf 1026915284316102818) (lf 6715371526736136437776) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 34638576148527) (lf 927836089560449068) (lf 34638576148527) (lf 34638576148527)) (node (lf 794719) (lf 103363622961166) (lf 794719) (lf 794719)) (node (lf 3227955) (lf 8707718984583891894322) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 8560226102284798001212) (lf 1597573)) (node (lf 31338833174565) (lf 100065222246416) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 864793387331960878) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 97866467393556) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 3342709) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416811) (lf 102264782405656) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 134152230699056) (lf 7315742763) (lf 7315742763))) (node (node (lf 936845489248256136) (lf 11543085091) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105564995911824) (lf 100066161770526) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750395977) (lf 109959484899400) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936103172250566740) (lf 8560054952304818077732) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959644179) (lf 109964249628744) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 8264979106917989695528) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 103363220307976) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 8781496949281563050026) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 57728186064937) (lf 8264979093723850162192) (lf 57728186064937) (lf 57728186064937)) (node (lf 869299194305118384) (lf 123151745384494) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 1153052356423565332) (lf 7047258149) (lf 7047258149))) (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 11879686309) (lf 7379535382582227583000) (lf 11879686309) (lf 11879686309)) (node (lf 8560262138234951729288) (lf 864791192066850870) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501005) (lf 130854232637496) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243039678253408260) (lf 12214255651) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772796967) (lf 819742001921966110) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912791167120) (lf 116556555026516) (lf 114912791167120) (lf 114912791167120)) (node (lf 66528306077753) (lf 8707691955289546227748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120958896783508) (lf 123158389522528) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001528610987) (lf 92367299215400) (lf 138001528610987) (lf 138001528610987)) (node (lf 778315) (lf 8560054936911655288840) (lf 778315) (lf 778315)) (node (lf 3326229) (lf 1153022671488221232) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 1153051260938453072) (lf 4765048839)) (node (lf 101716168319113) (lf 79173159682064) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412128261) (lf 12214796342) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 96768163708966) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 107212048367632) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770743847) (lf 900803496679899160) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458500) (lf 7822284280641524072506) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131407344877774) (lf 134153170223166) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893319) (lf 14227767363) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 927828389892030494) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 12751364158) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088513050675347548) (lf 8560081975002093977638) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 684626316519211024) (lf 417827) (lf 417827)) (node (lf 106115557187757) (lf 8264961094718503436332) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056347) (lf 9002947931467330224136) (lf 2056347) (lf 2056347)) (node (lf 3309861) (lf 8781587024572645507120) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747488267) (lf 774702703892070424) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893181639) (lf 12885917760) (lf 13893181639) (lf 13893181639)) (node (lf 8121032807) (lf 104465013653546) (lf 8121032807) (lf 8121032807))) (node (node (lf 44531361898505) (lf 10940039198) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719377) (lf 8264898036627138740254) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416656582) (lf 900825486644019264) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852679219) (lf 130857722298476) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560971784) (lf 1008913531129298998) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 100066832859176) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 1044951123838697520) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140754267521214) (lf 6567833617236861780010) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 30239724216359) (lf 7600815242275805528080) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405495) (lf 12482723886) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 129751902421006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 9002866893062316474424) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 8707908141265799938108) (lf 1597575)) (node (lf 26940786663433) (lf 9664299024) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047669808) (lf 102262903357486) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 127553281785876) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350181) (lf 113259898847256) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311039013061) (lf 15033401440) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846266603) (lf 107764085456946) (lf 16846266603) (lf 16846266603))) (node (node (lf 82814444134824463330082835) (lf 837764099630121004) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 63225610002451) (lf 10603823134) (lf 63225610002451) (lf 63225610002451)) (node (lf 53331750395921) (lf 954873080487510088) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615636) (lf 6567833613938326896676) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1532059) (lf 1008916280780783688) (lf 1532059) (lf 1532059)) (node (lf 33539064487963) (lf 7822284270745919422504) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 127552476479496) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 8560172049193664806954) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 8707908145663846449220) (lf 13221568645)) (node (lf 101716168335525) (lf 7822284257551779889168) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620096901296) (lf 116556286296110) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 97867541135396) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 878288798419763216) (lf 13624500363) (lf 13624500363)) (node (lf 15906250925) (lf 837753101896597528) (lf 15906250925) (lf 15906250925)) (node (lf 5302231115) (lf 900819989085880374) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 107764756545596) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295441557) (lf 12483584058) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 837756400163045406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 1044951121154342920) (lf 696403) (lf 696403)) (node (lf 13872496543862660726840) (lf 8707709969688055742500) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777399822) (lf 5829855753602429288464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150619963546) (lf 100067101294636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 614427) (lf 8560081958509419560968) (lf 614427) (lf 614427)) (node (lf 3473689) (lf 8781496952580097933360) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 9003074085033454960744) (lf 13355786375)) (node (lf 128105521225897) (lf 7084261376612771282968) (lf 128105521225897) (lf 128105521225897)) (node (lf 125908377215173) (lf 12482871354) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 104464745218086) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 10939990040) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585067) (lf 7822347312344609701912) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 8265042167208377647162) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 129755526299716) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 8265096195010743402526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 15839420524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020088509751603462204) (lf 7674674288259443916838) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1466531) (lf 6715326490739862650896) (lf 1466531) (lf 1466531)) (node (lf 105565801365676) (lf 837764096744439852) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321741) (lf 1153049057083326472) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 9003056039848619868208) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869319544422404) (lf 3359083) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532266470469812234) (lf 774702707113295896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 129753781469226) (lf 8121032745) (lf 8121032745))) (node (node (lf 10035389090457605750792) (lf 900827138461597726) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 7379472335485979164702) (lf 3288702993) (lf 3288702993)) (node (lf 1071970524325265550) (lf 105561169952832) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880243) (lf 17181818990) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007061) (lf 107214866579514) (lf 119309428007061) (lf 119309428007061)) (node (lf 11511056563710617518104) (lf 11274911784) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777815) (lf 1071972721737187378) (lf 1777815) (lf 1777815)) (node (lf 17248813248) (lf 7231916403891613597738) (lf 17248813248) (lf 17248813248))) (node (node (lf 88859811120682653817520134) (lf 7379472327789397770256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 13825065006) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 6936741461720796839950) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277113) (lf 1153035866164822072) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 9003074058645175894072) (lf 90119)) (node (lf 819747502366670982) (lf 819734300642885648) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12819292319) (lf 837769590141796398) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 9003056021156922195982) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110510650499207) (lf 3457393) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578930204834) (lf 900803493190025240) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 15033172044) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 103365904662576) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015049) (lf 89620801880094) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766697) (lf 837756396002197534) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523155985) (lf 954868682172563520) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306159701) (lf 8560036937906308562980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969822186296669536392) (lf 900827140743299136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288604825) (lf 11275305000) (lf 106115288604825) (lf 106115288604825)) (node (lf 1630359) (lf 81372987424776) (lf 1630359) (lf 1630359)) (node (lf 3285391) (lf 1153018273038991402) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3342663) (lf 9003074060844199149628) (lf 1597587)) (node (lf 31339370061861) (lf 9664692240) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691389105) (lf 105561169854510) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 6936768486617095995412) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292645) (lf 6863008534118911098904) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668971721) (lf 8264979114614571089974) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 17181327410) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 1335342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 10604216350) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223377) (lf 123153624596556) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 8560081973902582349860) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 123158389325900) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 900812292772921384) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 6493992579054663139336) (lf 14564368537) (lf 14564368537)) (node (lf 3457297) (lf 1153051258388316202) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 1153055658179723332) (lf 13221666949)) (node (lf 128104984289447) (lf 900799098364952592) (lf 128104984289447) (lf 128104984289447)) (node (lf 1614019) (lf 102266795671606) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 114360215797796) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611021445) (lf 9664225296) (lf 11611021445) (lf 11611021445)) (node (lf 26941189349415) (lf 864774699392434200) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772278987) (lf 8265096208204882935862) (lf 15772278987) (lf 15772278987)) (node (lf 130307833233580) (lf 134153036005436) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 2080579607) (lf 13423370312) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957911) (lf 7822284265248361283614) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 14161330214) (lf 1728659) (lf 1728659)) (node (lf 2056435) (lf 8707908128071660404772) (lf 2056435) (lf 2056435))) (node (node (lf 104464276209814) (lf 6862873421732043227152) (lf 104464276209814) (lf 104464276209814)) (node (lf 68723839311931) (lf 116559775957036) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 8707691939896383438856) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 8707718983484380266544) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 1153055660864077932) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 711652312061558808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026930679425286276) (lf 12483264570) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 130853024677926) (lf 15638257863) (lf 15638257863))) (node (node (lf 711647915559436422) (lf 107212584878104) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622125) (lf 1008889887736987672) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858300615) (lf 102262903504954) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315529777) (lf 130855843250256) (lf 7315529777) (lf 7315529777))) (node (node (lf 31337759301641) (lf 1015875) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 94569274638376) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 2097247) (lf 974937) (lf 974937)) (node (lf 17249001663) (lf 1153025969352065062) (lf 17249001663) (lf 17249001663))) (node (node (lf 10773348921001831055364) (lf 711647914015047696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356211759) (lf 900814491796176940) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 93468018163726) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 1153052358302613552) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1153055657374416952) (lf 1138821)) (node (lf 1035927981061849222) (lf 1008885487811018768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356260913) (lf 1008906378532012078) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 91269397528596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3228021) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 83570937151512) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 123159127523406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108541313192) (lf 127555160834096) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14026940553) (lf 900827139132686376) (lf 14026940553) (lf 14026940553)) (node (lf 864788446778294416) (lf 1008893184392413214) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510223439) (lf 105561438748736) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681444) (lf 6936741473815424745508) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2080595987) (lf 107215269593152) (lf 2080595987) (lf 2080595987)) (node (lf 101717040758936) (lf 819747499480105000) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510288981) (lf 96766150443016) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 7674692304856976687146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 9003074061943710777406) (lf 4630585349)) (node (lf 57728185999397) (lf 819734305072136208) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728441) (lf 109959216431150) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 8707800032884510294036) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3416479) (lf 1171595) (lf 1171595)) (node (lf 130303739125925) (lf 8264961083723387158552) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 864791189114060854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501035) (lf 114361557975096) (lf 8389501035) (lf 8389501035))) (node (node (lf 1243006692703223812) (lf 107215269134382) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8929061901273685835922) (lf 7822239229252087496734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085524113) (lf 1008919574550937678) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023607) (lf 8707664933691781955620) (lf 2023607) (lf 2023607))) (node (node (lf 1548437) (lf 1008922877850550356) (lf 1548437) (lf 1548437)) (node (lf 138001394393267) (lf 954855488301465640) (lf 138001394393267) (lf 138001394393267)) (node (lf 761931) (lf 6494001586253917896712) (lf 761931) (lf 761931)) (node (lf 3195157) (lf 8560118009296671146032) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 1153049061915164752) (lf 4764803079)) (node (lf 101716705222821) (lf 79173159321616) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734412161093) (lf 113261912113206) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 134151425392676) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 7822320290746845429784) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 100063880609846) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 127556100358206) (lf 7449731119) (lf 7449731119))) (node (node (lf 3691241495) (lf 13826023502) (lf 3691241495) (lf 3691241495)) (node (lf 135802505339063) (lf 900806791993557022) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 14161428530) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846250171) (lf 6789194543922755797030) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 7822104113566684741648) (lf 303139) (lf 303139)) (node (lf 11658900736126696767532) (lf 6863008545114027376684) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1728667) (lf 1153024867827154952) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 8560172052492199690288) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 94568200896536) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302198343) (lf 116561118134336) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 97867943788586) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764486) (lf 107212585271320) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288719401) (lf 756691603917439006) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 1008908579166224442) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385142991847472) (lf 130857453863016) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10330573028832560988180) (lf 900819991971561526) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 1008898681950552104) (lf 31339772715033) (lf 31339772715033)) (node (lf 974919) (lf 950362887279837232) (lf 974919) (lf 974919)) (node (lf 16577847487) (lf 1153051258119880742) (lf 16577847487) (lf 16577847487))) (node (node (lf 8412490009117514285188) (lf 6862945479326081286160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 954857687324721196) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 104463134605326) (lf 778319) (lf 778319)) (node (lf 3277107) (lf 8560226096787239862322) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 8707800054874742849596) (lf 1138823)) (node (lf 22542605918217) (lf 102264245534736) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 900822184887795758) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 103364025614356) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124898341) (lf 105563317338136) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 14228062292) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 17181311024) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 864788446778294416) (lf 102265185058846) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436448841) (lf 8265069196502723313736) (lf 5436448841) (lf 5436448841)) (node (lf 134706416615636) (lf 8707628904894762926116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302683) (lf 927851487487967304) (lf 1302683) (lf 1302683)) (node (lf 34638710399027) (lf 837761897989619752) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 104462731952136) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 9002857878166480322602) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122437) (lf 3457357) (lf 8707800059272789360708) (lf 1122437)) (node (lf 57727649128457) (lf 837748703850086416) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231151800) (lf 8322121774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 91270471270436) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3539325) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 837753098675372056) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 864791192335286326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389500973) (lf 134152767569976) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268876947) (lf 12215148598) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 7084387480700872769566) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329751184) (lf 123153624793184) (lf 123159329751184) (lf 123159329751184)) (node (lf 13872496543863466164312) (lf 1153022670682914852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 123158389555296) (lf 1302559) (lf 1302559)) (node (lf 7010609527555859234970) (lf 11543101484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 680011) (lf 6789194527430081380360) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 7674692308155511570480) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 1153052360450097232) (lf 9597689991)) (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 12214829110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 97867675353126) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789811215) (lf 89619862355984) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841409253391) (lf 1008889885857775640) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531386436) (lf 8265006138411358617658) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449976937) (lf 17181425726) (lf 7449976937) (lf 7449976937))) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418983) (lf 1008893184392658974) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 14161526846) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347516) (lf 9002803832771928522790) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 6198817656675055681552) (lf 1351843) (lf 1351843)) (node (lf 12953559227) (lf 819749698234925100) (lf 12953559227) (lf 12953559227)) (node (lf 1126020867216195738) (lf 1153035862943596552) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3326245) (lf 1153035865627951152) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 7600833261072361553944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503794375) (lf 13422395464) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 107763548586026) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 44533509398543) (lf 13087522846) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288703017) (lf 756691606870229022) (lf 3288703017) (lf 3288703017)) (node (lf 936862535504150670) (lf 900825486912454720) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577896691) (lf 134156257230956) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 107214598537270) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023593) (lf 102265856147496) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777875) (lf 1062965522348212272) (lf 1777875) (lf 1777875)) (node (lf 140753999085758) (lf 6789194546121779052586) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 56628540203047) (lf 756683910557270032) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405471) (lf 12885426222) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 130851414065166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 8707746009480191049784) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 8781695117560772362300) (lf 1204363)) (node (lf 57727649128487) (lf 113259361976336) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187618913452080) (lf 105558217064494) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 116558433779736) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 1015928) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 114361155321906) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 900827139401121836) (lf 10134659219) (lf 10134659219)) (node (lf 11289668611578869858322) (lf 113260301500446) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436448785) (lf 109959485259848) (lf 5436448785) (lf 5436448785)) (node (lf 134706416615636) (lf 6789194542823244169252) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671579283) (lf 109964249989192) (lf 10671579283) (lf 10671579283)) (node (lf 67624059232307) (lf 864783495753891880) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 129751499767816) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 1153035865225297962) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3457359) (lf 9003056050843736145988) (lf 1220741)) (node (lf 92919941079177) (lf 864770301345923088) (lf 92919941079177) (lf 92919941079177)) (node (lf 1597507) (lf 116556554731566) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 101166076067876) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187979) (lf 774708755769425936) (lf 1187979) (lf 1187979)) (node (lf 12684992677) (lf 7379562404179991855128) (lf 12684992677) (lf 12684992677)) (node (lf 7181279307) (lf 1008906378532192310) (lf 7181279307) (lf 7181279307)) (node (lf 15906717924) (lf 114361826410556) (lf 15906717924) (lf 15906717924))) (node (node (lf 14295408773) (lf 13087752250) (lf 14295408773) (lf 14295408773)) (node (lf 93696104703966975552176150) (lf 837756400431480862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679955) (lf 14161133582) (lf 679955) (lf 679955)) (node (lf 13872496542763149099064) (lf 1153024869706203172) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777367054) (lf 6346364587667236257808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224218816401005428890) (lf 102266124582956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007643) (lf 1153018270757289992) (lf 1007643) (lf 1007643)) (node (lf 3490073) (lf 9002857881465015205936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1153051262549065832) (lf 10134610055)) (node (lf 128104984289417) (lf 7379409281792660979736) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111478853765) (lf 113262180548666) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 107763280150566) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 13087473688) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810447) (lf 927825094444171288) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 900822188109135930) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944113) (lf 134153572876356) (lf 7449944113) (lf 7449944113))) (node (node (lf 12282224791) (lf 1335416) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 954849990743326750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 15973638254) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249034487) (lf 8560118003799113007142) (lf 17249034487) (lf 17249034487))) (node (node (lf 1351717) (lf 7084261372214724771856) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 837764097012875308) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1153051256106614792) (lf 8389402717) (lf 8389402717)) (node (lf 3260711) (lf 1153049059767681072) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267569981440010) (lf 10200924184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874311) (lf 13422755912) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 134151828045866) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225023082331250696) (lf 107212987531294) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 35737416572945) (lf 774706002426953758) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 105561438388288) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 17181868148) (lf 16846315699) (lf 16846315699))) (node (node (lf 119309428007049) (lf 954870335869190202) (lf 119309428007049) (lf 119309428007049)) (node (lf 11511308769138242404392) (lf 113260972589096) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728711) (lf 140751649783858) (lf 1728711) (lf 1728711)) (node (lf 3162371) (lf 7674638261661448142890) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 774698305845559312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 14227767342) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 6936768483318561112078) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 8707908139066776682552) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 1153051259327840312) (lf 155655)) (node (lf 1035927981128999074) (lf 900799095143514128) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 864796144299327646) (lf 864791188308672558) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589619408) (lf 1153049057485979662) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 83567984361496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874249) (lf 983116) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 104465416306736) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059465) (lf 107212987924510) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390276241) (lf 864777994169073694) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412361) (lf 954868682440998976) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867109) (lf 6494019616045590200356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 972878684850667656) (lf 107215269232704) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495894168) (lf 819747496258879528) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023575) (lf 90169080578056) (lf 2023575) (lf 2023575)) (node (lf 3293443) (lf 8707664936990316838954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 1153051259596275772) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 6863008529720864587792) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744825) (lf 105561438289966) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 8560081965106489327636) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 11879686315) (lf 7379517368183718068248) (lf 11879686315) (lf 11879686315)) (node (lf 119311039013001) (lf 837769594302578742) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846250155) (lf 103366441533496) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 548910) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322978) (lf 6863008537417445982238) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573321) (lf 8322482252) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023667) (lf 8707655926492527198244) (lf 2023667) (lf 2023667))) (node (node (lf 1269909) (lf 13087211596) (lf 1269909) (lf 1269909)) (node (lf 105016045559987) (lf 1008898681950797864) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 6789140484234552836104) (lf 15101272265) (lf 15101272265)) (node (lf 3522833) (lf 8707664940288851722288) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 8707908152260916215888) (lf 13221798021)) (node (lf 101716168335497) (lf 900799098633388048) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630403) (lf 105565330604086) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 127554355527716) (lf 15638241445) (lf 15638241445))) (node (node (lf 1417361) (lf 13087408144) (lf 1417361) (lf 1417361)) (node (lf 26941189349391) (lf 864774699660869656) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 954863184882860086) (lf 13893197963) (lf 13893197963)) (node (lf 15906668716) (lf 17181409340) (lf 15906668716) (lf 15906668716))) (node (node (lf 3691192343) (lf 1335372) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 8265006123018195828766) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 14161362986) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 1153049058962374692) (lf 2056427) (lf 2056427))) (node (node (lf 104464276209806) (lf 7084234350616960499728) (lf 104464276209806) (lf 104464276209806)) (node (lf 68723570860077) (lf 123156845821996) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810587) (lf 9002839845076273135624) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 8781505959779352690736) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 1153055660998295662) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 711652312329994264) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 134151559610406) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 954870333587488792) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189365777) (lf 83571206193176) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405666967755) (lf 8265096210403906191418) (lf 131405666967755) (lf 131405666967755)) (node (lf 7047094321) (lf 134154378182736) (lf 7047094321) (lf 7047094321))) (node (node (lf 31337759285257) (lf 1597564) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 11274666024) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 950356289404665892) (lf 729111) (lf 729111)) (node (lf 17248936127) (lf 8560226090190170095654) (lf 17248936127) (lf 17248936127))) (node (node (lf 10773348923200854310916) (lf 711647914283483152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356211743) (lf 1008900880974053420) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843421) (lf 96766553096206) (lf 1843421) (lf 1843421)) (node (lf 3162419) (lf 1153055656837546032) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 8707718990081450033212) (lf 1204357)) (node (lf 1384489) (lf 79172890640400) (lf 1384489) (lf 1384489)) (node (lf 35738356228145) (lf 100063611633710) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 93468420816916) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3277173) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131685) (lf 83571205586968) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 13825409102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108407095464) (lf 129754184122416) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14027202705) (lf 1008913530189774888) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944616) (lf 86869472034846) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750412305) (lf 927851479636213832) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 7010528450110397169700) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080595979) (lf 105564056027200) (lf 2080595979) (lf 2080595979)) (node (lf 864792845495894168) (lf 7084387486198430908456) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385289) (lf 97865662087176) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 8560136020396645777450) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 1153051259730493502) (lf 2483200005)) (node (lf 57727112224777) (lf 819734305340571664) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728433) (lf 109959484866606) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 1153049057888632852) (lf 7852597349) (lf 7852597349))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 15906218155) (lf 819738703118647320) (lf 15906218155) (lf 15906218155)) (node (lf 7969930299079227113608) (lf 7600923349557583544374) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8389501029) (lf 127555697705016) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182981044251920580612) (lf 116561319460910) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 123159329751240) (lf 113258020143182) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781943) (lf 6936804524210208047140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1810581) (lf 116561319755860) (lf 1810581) (lf 1810581)) (node (lf 105015911276715) (lf 1008898683561574440) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 8560036922513145774088) (lf 1007709) (lf 1007709)) (node (lf 3277077) (lf 8707691961886615994416) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 8781713142954398154832) (lf 2617368583)) (node (lf 97318121808009) (lf 8265069165716397735952) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336097181701) (lf 116560447045686) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 17181212708) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 107212048007184) (lf 17043571204107) (lf 17043571204107)) (node (lf 34637904994319) (lf 8265042148516679974936) (lf 34637904994319) (lf 34637904994319)) (node (lf 59929625468997) (lf 7379562422871689527354) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 129755123646526) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893331) (lf 14227767331) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 900806794946347038) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 14161477688) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329366109) (lf 7010555472807673069606) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 319523) (lf 8264825971336519286800) (lf 319523) (lf 319523)) (node (lf 11658900736126696767532) (lf 7379517379178834346028) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056395) (lf 8560172030501967134728) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 8560226095687728234544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3260771) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841543503883) (lf 6715389545532692463640) (lf 25841543503883) (lf 25841543503883)) (node (lf 5302181895) (lf 123158187999296) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 101166478721066) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 774708756708950046) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 7600815249972386922526) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405532717255) (lf 1008908579434659898) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657384043480219696) (lf 134155988795496) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 84628054252196339615170568) (lf 107214598144054) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 92367030173736) (lf 66524279136297) (lf 66524279136297)) (node (lf 581655) (lf 950367285326413872) (lf 581655) (lf 581655)) (node (lf 140754267586798) (lf 1153052357631524902) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1026913085091496068) (lf 7379454313390888255504) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638576082975) (lf 94566322470956) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 114358739402766) (lf 778271) (lf 778271)) (node (lf 3309875) (lf 1153035865762168882) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 8781587031169715273788) (lf 1204359)) (node (lf 57727112241189) (lf 105562780467216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 1008908577555300398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 109961363914776) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 14228095060) (lf 114912455614601) (lf 114912455614601)) (node (lf 109412288176133265261412394) (lf 103366038880306) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812111379) (lf 11543273516) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 105563719991326) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 8265096218100487585864) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443654372) (lf 9002776810074652622884) (lf 16443654372) (lf 16443654372))) (node (node (lf 1269907) (lf 954873083104755784) (lf 1269907) (lf 1269907)) (node (lf 34638710399019) (lf 7379562412976084877352) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 107761266884616) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 1153024870108856362) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 9002947964452679057476) (lf 10000343173)) (node (lf 57728185999369) (lf 7379562399781945344016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231151792) (lf 113258019799086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 93469494558756) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 12685025453) (lf 7822257240352062128152) (lf 12685025453) (lf 12685025453)) (node (lf 8560262142083443753096) (lf 7600959378354602573878) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315497005) (lf 17181376568) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295408787) (lf 12214362166) (lf 14295408787) (lf 14295408787)) (node (lf 93694038668630720082395158) (lf 837756397210255390) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322158224) (lf 950349690455752712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13872496543863466164280) (lf 7674692301558441803812) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960965571011592206) (lf 10939760760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150620029098) (lf 94566053429292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 679963) (lf 7231916385199915925512) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 8560136023695180660784) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1153055658985029712) (lf 10134560903)) (node (lf 128104447385737) (lf 86871619387416) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 105565599039546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 101166210285606) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863553039) (lf 107212048400400) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049810471) (lf 83570937397272) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504266) (lf 864793391090106426) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449976913) (lf 114362363281476) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671546515) (lf 15033720928) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 86869740716062) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206549) (lf 12751462462) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020088513050675216444) (lf 1153018272770555942) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 6346391609265000529936) (lf 1368227) (lf 1368227)) (node (lf 12685107373) (lf 819749698503360556) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 8707908134668730171440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622626) (lf 8264916047727113371672) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490512007) (lf 113263120072776) (lf 13490512007) (lf 13490512007)) (node (lf 66527500738633) (lf 114360618450986) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 44533509398537) (lf 819744752982736926) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 756691607138664478) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074416656526) (lf 954868679756578880) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846332147) (lf 17181802604) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094462601) (lf 900822190994817082) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023577) (lf 105564391079976) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777863) (lf 1071972721602969648) (lf 1777863) (lf 1777863)) (node (lf 137455464202430) (lf 6936768498711723900970) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 88858040197222780681601030) (lf 774698303832293392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575611) (lf 13422362670) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348696) (lf 134149948997646) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506487) (lf 9002893914660080746552) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 9003056046445689634876) (lf 1335435)) (node (lf 31338833174537) (lf 116557896908816) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691421881) (lf 927847081589604398) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892515) (lf 130851816718356) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 123155503644696) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 7084387493895012302902) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 129754318340146) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 107213927055404) (lf 12013707411) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 116558836432926) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223433) (lf 1008919572671742028) (lf 6510223433) (lf 6510223433)) (node (lf 16443539668) (lf 6936768495413189017636) (lf 16443539668) (lf 16443539668))) (node (node (lf 10671579275) (lf 109964250021960) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 900812289551695912) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 134149546344456) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 8707908131370195288106) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1351813) (lf 3490127) (lf 1153049061109858372) (lf 1351813)) (node (lf 128104447402149) (lf 900799095412162576) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 123153356161070) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 103365099356196) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611021451) (lf 107212047761424) (lf 11611021451) (lf 11611021451)) (node (lf 15906218149) (lf 864774696439644184) (lf 15906218149) (lf 15906218149)) (node (lf 5167996939) (lf 100063880249398) (lf 5167996939) (lf 5167996939)) (node (lf 130307833233580) (lf 127555966140476) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 954846693886673028) (lf 12886237248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 7379562407478526738462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 14161182740) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 8707718976887310499876) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572064459407374) (lf 684626311284719632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 105564659515436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 6936804508817045258248) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 1153024870511509552) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1153052362060709992) (lf 11208351879)) (node (lf 128105521160329) (lf 711652309108768792) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907571875973) (lf 116560715481146) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124972175) (lf 878301993096364056) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 8265096191712208519192) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 954865381221695546) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449747505) (lf 17181474884) (lf 7449747505) (lf 7449747505))) (node (node (lf 12282159239) (lf 1597560) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 1008893186003435550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 16376291444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249034479) (lf 8707691956389057855526) (lf 17249034479) (lf 17249034479))) (node (node (lf 10773096719422698307588) (lf 7379409277394614468624) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356244535) (lf 900814488574951468) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1153055654153191432) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 8781713125362212110384) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869320014209028) (lf 3375473) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102815948431499) (lf 819738698689396760) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 13422788680) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 17181261866) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956873) (lf 954870333990141982) (lf 9731956873) (lf 9731956873)) (node (lf 4362477609) (lf 774706005648179230) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 7822347334334842257472) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 6494001601647080685604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828746454143238280) (lf 102265521111098) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719529) (lf 116559507521576) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023635) (lf 1071972722408276028) (lf 2023635) (lf 2023635)) (node (lf 3195139) (lf 8560081977201117233194) (lf 3195139) (lf 3195139))) (node (node (lf 100616656707719) (lf 774698308798349328) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911309471) (lf 15033172014) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214430691536) (lf 7674638246268285353998) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391803) (lf 9003056044246666379320) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 9003083065844430651448) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 79169937850384) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1581121) (lf 900819985864507438) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1153051256509267982) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3506545) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 954846689523777560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877828) (lf 1015884) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542568) (lf 107763951239216) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114910844559503) (lf 11275624488) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766673) (lf 900806791724908574) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465225) (lf 1008911877701107776) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 6567806592340562624548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878684850651272) (lf 954870336271843392) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565532897448) (lf 8264961092519480180776) (lf 105565532897448) (lf 105565532897448)) (node (lf 1108004269683425430) (lf 91268592222216) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3318163) (lf 8560118005998136262698) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 8560226103384309628990) (lf 1409359877)) (node (lf 57727649128485) (lf 819734302119346192) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744817) (lf 109956263641134) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 8707655917696434176020) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 819738700165857304) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 837769594571014198) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 104465953177656) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074131) (lf 1597486) (lf 46730922074131) (lf 46730922074131)) (node (lf 1089971177395601554) (lf 7084369466302363254814) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 954876378753957966) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 9002803831672416895012) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684845205) (lf 13087244364) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559979) (lf 92367298854952) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272217) (lf 8560027915313891016712) (lf 15101272217) (lf 15101272217)) (node (lf 3522835) (lf 9002812845468741419056) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 8781695128555888640080) (lf 1006706695)) (node (lf 128105521160359) (lf 927820693310636048) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 129753378816036) (lf 16443613413) (lf 16443613413))) (node (node (lf 1417349) (lf 878301992559493136) (lf 1417349) (lf 1417349)) (node (lf 61026184060971) (lf 900803493458673688) (lf 61026184060971) (lf 61026184060971)) (node (lf 1053955576127045770) (lf 1008906380142968886) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 107764890763326) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 1597516) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091751) (lf 864777997927317534) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327672045589) (lf 11811840048) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056379) (lf 9003074047650059616292) (lf 2056379) (lf 2056379))) (node (node (lf 104464276177038) (lf 7379382255796850196496) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723839311917) (lf 11543707692) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728715) (lf 1153022668803866632) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 9002866888664269963312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1026937276495052932) (lf 12885524544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 17181229094) (lf 16040911047) (lf 16040911047))) (node (node (lf 927820697673220230) (lf 107212585238552) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719405) (lf 756691601904173086) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 954865383637680186) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657385143260479568) (lf 17181573200) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10330428896601853558792) (lf 837769597188259894) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 819747494782418984) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 1044951123033391140) (lf 680007) (lf 680007)) (node (lf 16846348479) (lf 1153049059096592422) (lf 16846348479) (lf 16846348479))) (node (node (lf 774711505958748292) (lf 92368640737296) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356146207) (lf 94566053675052) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810645) (lf 97866064740366) (lf 1810645) (lf 1810645)) (node (lf 3195187) (lf 8707709977384637136946) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 8707746011679214305340) (lf 1335429)) (node (lf 26940786663461) (lf 79173159075856) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222010417) (lf 100063880069166) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 96766955749396) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3309941) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350187) (lf 100065759117336) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 13825441870) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742795) (lf 130853695766576) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559497) (lf 107213658980392) (lf 114910844559497) (lf 114910844559497)) (node (lf 105564995944592) (lf 86869740470302) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465169) (lf 1008916274136842312) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781798484) (lf 7674611236765148987428) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959676955) (lf 107215269625920) (lf 3959676955) (lf 3959676955)) (node (lf 105565532782744) (lf 7379535391378320605224) (lf 105565532782744) (lf 105565532782744)) (node (lf 8120901717) (lf 101164197019656) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 8707709972986590625834) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 1153055657777070142) (lf 4630683653)) (node (lf 31339370061833) (lf 7084387473004291375120) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695665) (lf 113254932774958) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 1153051256911921172) (lf 7047258181) (lf 7047258181))) (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 103915728511141) (lf 819738703387082776) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 7822284278442500816950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693645) (lf 129754720993336) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243039678052057092) (lf 10939760686) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930803) (lf 819742001653530654) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322158224) (lf 1008922872817385556) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528306077785) (lf 8560118002699601379364) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1810621) (lf 116561319788628) (lf 1810621) (lf 1810621)) (node (lf 105015911211163) (lf 1008898683830009896) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 6494019600652427411464) (lf 761883) (lf 761883)) (node (lf 3293461) (lf 9002839867066505691184) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 9003074071839315427408) (lf 4764852231)) (node (lf 128104984289445) (lf 1008885489690476560) (lf 128104984289445) (lf 128104984289445)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 93469628776486) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204103) (lf 1008913528579162128) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026184060943) (lf 900803496411463704) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 7600923351756606799930) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 130854635290686) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 14228414548) (lf 10671562903) (lf 10671562903)) (node (lf 135802102669479) (lf 900806795214782494) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 14161510460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329366077) (lf 7674638259462424887334) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 684626316250775568) (lf 352291) (lf 352291)) (node (lf 1423205656064114732) (lf 819749695282135084) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1663131) (lf 8560226073697495678984) (lf 1663131) (lf 1663131)) (node (lf 3260709) (lf 8707800048277673082928) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 40134926016521) (lf 40134926016521)) (node (lf 58827831877675) (lf 7379472332187444281368) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 12885884992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 103365502009386) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 107212987285534) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477615) (lf 7822176178857304195102) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 900825483691229248) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 17181769832) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988168) (lf 954870335600754742) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 92367298609192) (lf 66524279136281) (lf 66524279136281)) (node (lf 974871) (lf 950373882396278832) (lf 974871) (lf 974871)) (node (lf 140754267586750) (lf 1153055656166457382) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 1026915284114751620) (lf 756683907336044560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638307647519) (lf 12214255662) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 127552879132686) (lf 1843297) (lf 1843297)) (node (lf 3326259) (lf 1153024871048380472) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1153035866433257532) (lf 1335431)) (node (lf 31339370061863) (lf 109960827043856) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047702576) (lf 102262634922030) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 114359142055956) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723179) (lf 10201169944) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 15033368672) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 104465550524466) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 13087637548) (lf 3422724115) (lf 3422724115)) (node (lf 63225878470707) (lf 109961766567966) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223437) (lf 954873080219074632) (lf 6510223437) (lf 6510223437)) (node (lf 16443654356) (lf 1153014974101405732) (lf 16443654356) (lf 16443654356))) (node (node (lf 1269899) (lf 954873085252239432) (lf 1269899) (lf 1269899)) (node (lf 33539064487979) (lf 7600923341861002149928) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 114358336749576) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 8707718980185845383210) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 1153035866970128452) (lf 11074084997)) (node (lf 97318121824421) (lf 864770298393133072) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231119024) (lf 1008922871206674478) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 96768029491236) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 878285499884830736) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 8264979098121896673304) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 7822320307239519846454) (lf 1663051) (lf 1663051)) (node (lf 59930162339885) (lf 104466221613116) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10268876933) (lf 13087719478) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 8264979101420431556638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329702032) (lf 950356287525617672) (lf 123159329702032) (lf 123159329702032)) (node (lf 13872496543863466033208) (lf 8560136017098110894116) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777399830) (lf 13087244408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029082) (lf 94566321864748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007691) (lf 7674638242969750470664) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 8707709976285125509168) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 8781713156148537688168) (lf 11208302727)) (node (lf 101716705222793) (lf 6715326495137909162008) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681115943859833552900) (lf 109963645616186) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 103365233573926) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863667727) (lf 878288798956634136) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743823) (lf 83571205832728) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124504285802504260) (lf 7822320309438543102010) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449976881) (lf 127556503011396) (lf 7449976881) (lf 7449976881))) (node (node (lf 12282159251) (lf 15033172035) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 927828392979054622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 14161674320) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050138345532) (lf 6936804525309719674918) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 7379535393577343860780) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 9003056017858387312648) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 8781695110963702595632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 774702706844860440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893165191) (lf 116561655005256) (lf 13893165191) (lf 13893165191)) (node (lf 8121032777) (lf 127554758180906) (lf 8121032777) (lf 8121032777))) (node (node (lf 1225023082331250702) (lf 878301993499017246) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 4362477613) (lf 94568603549726) (lf 4362477613) (lf 4362477613)) (node (lf 1071971074416623758) (lf 1008911876090331200) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443662515) (lf 134156391448686) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 900827140340645946) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279021593) (lf 109962437656616) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023641) (lf 1098994319367241776) (lf 2023641) (lf 2023641)) (node (lf 17248821441) (lf 7010555475006696325162) (lf 17248821441) (lf 17248821441))) (node (node (lf 88859811084653856798556166) (lf 94567664025616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691372703) (lf 622638) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 17181032462) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178809) (lf 8560226100085774745656) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1153049060572987452) (lf 1597579)) (node (lf 57728185999399) (lf 123154966773776) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691421873) (lf 954868679756480558) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 17181081620) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723173) (lf 10201530392) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 7379535399074901999670) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 130853829984306) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 107213927448620) (lf 12013723795) (lf 12013723795)) (node (lf 11289920815357025861650) (lf 123155906297886) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750363153) (lf 113258019799116) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 7010555471708161441828) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 113262784528460) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 7822320299542938452008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 17180983304) (lf 15101272277) (lf 15101272277)) (node (lf 3408145) (lf 1153049059365027882) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1613957) (lf 3539279) (lf 9003074065242245660740) (lf 1613957)) (node (lf 101716705222823) (lf 7600959357463881646096) (lf 101716705222823) (lf 101716705222823)) (node (lf 581699) (lf 123153624596526) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 104464611000356) (lf 15906709733) (lf 15906709733))) (node (node (lf 1417355) (lf 9663963152) (lf 1417355) (lf 1417355)) (node (lf 15906349229) (lf 7600923333064909127704) (lf 15906349229) (lf 15906349229)) (node (lf 5302214667) (lf 7822347328837284118582) (lf 5302214667) (lf 5302214667)) (node (lf 130307833233580) (lf 129754989428796) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 864777994974527518) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 950356288330924052) (lf 1728707) (lf 1728707)) (node (lf 8389615723) (lf 8560172045895129923620) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014032031887) (lf 83572547584016) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 7231952413996934955016) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 7674701315354766327856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 1153055660595642472) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 7822131139562495524888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276696404162) (lf 123157785346106) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 127554489745446) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955787) (lf 878304192119652376) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049777679) (lf 954846691940007960) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 1008908577555447866) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 127557308317776) (lf 7315726417) (lf 7315726417))) (node (node (lf 6715326495144419672198) (lf 1015843) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 1008893186271871006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 2097235) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249034431) (lf 9002839861568947552294) (lf 17249034431) (lf 17249034431))) (node (node (lf 10773348923201055662114) (lf 711647911062257680) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356244527) (lf 7600959372857044434988) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369941) (lf 90169483231246) (lf 8389369941) (lf 8389369941)) (node (lf 3195179) (lf 9003074054247129382960) (lf 3195179) (lf 3195179)))) (node (node (node (lf 84122371432583) (lf 3408241) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167038635) (lf 837753097467314200) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 13825065036) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 97868346441776) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456911) (lf 1008913529518686238) (lf 11879456911) (lf 11879456911)) (node (lf 3288670225) (lf 10603577374) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412365) (lf 927847084408291392) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 6789149506826970382372) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 107214866939962) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 123156577386536) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 1099008065611399276) (lf 1728663) (lf 1728663)) (node (lf 3227907) (lf 8707655929791062081578) (lf 3227907) (lf 3227907))) (node (node (lf 127004935774343) (lf 774698309066784784) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819325111) (lf 983086) (lf 12819325111) (lf 12819325111)) (node (lf 123709823844560) (lf 8560136005003482988558) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244349) (lf 1153049060304551992) (lf 3244349) (lf 3244349)))))))
set_option maxRecDepth 524288 in
private def p33192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c21fbc19307ed17c62c9851d0be1471e0568024a38b15ac24551c380da05a28e0c585231b0fcc844516f900a203445a88670f7e21948c681b68f9345bc0a18869036e20443e447f391361fca8dfc861237b226c3db51bb8d62418a8dcc5e50ab9452e8a581b6a2f745ec20a51b7915622a43ab51b5900a203445a88670f7e21940db85af0be9222e38587ff1126222a8d9c3fb038617443b751af828a0fac8d751b187f641ea8c3d1870f7d46be2cb85e9031e465c0db51ad8e8a1d0c31446fd8a821d0c37e51ab8bd214442f947c78f8e45ec20b4fb985b63ee28d4c74708021dd22aec53d0ab9469e3a78e8ca34b052c8b051a3901a453c0dc51a19d4e103c742519f82b641ea8cec12502d5156629e8558a337219c4325199823a0c8a8cbc3b502d546560a19160814711d42c340a18142002405151938e8e0f628c8c3670831463e36386eaa31b15942fa518b85de10628c4c74107861d528c3c8b510b90fde1fb918582b6070a346c1590d19460e0ce80d9038146062f281b0a2b3164429c9158a2ff41f420a917d90ca45ee433880ca2f304940d85177833e42241db815502b60c9a8bac0d9018200928b9c139036145c61fe815b211145be2cb85f4a2db22d44028414a2d704dc0998024a2d31794300516788e212ca8b2d0a10ea9458e45588a8a2c317b41f0818f036d457e424886711621d528aec48d1087210c412c8ab1049211644d8844a2b714e42c5854f214a41f28acc54f02d6210c45587b4a2af210c45587c0a2ab053c0c051538eaa17d4850d0a11151454606980f8a29f219c3e3514d90ca219c44f514b882a45263df88b51009451e0a9872b06b545160a79088a28706740e141e1806207828a0c5a10bce156a89fc3750b3a05ba336c0af21b919ae336866b0b0d44f63a3913b8e561dba448c1d50cda2242090c61f0c4604841945139913e44de43387baa26b18fc34351338c821a1a898c64309221a22897c69d015e0ab4143512d8c7e19941218686a20f0764883512b8d260b6c0538276a2531994121910aa24f038c892c05b0b0d0f2e3e783cb100321ec4005123814e0b4c13b4273866609ca890c7dd0f95447e0ec86fb064d206642d8818a23b1f543e541e58396079213ac2a5015e0a02139c2d1072a09d41398607000607ea88dc4750049446621e854908a91f360ec8015064d0b6634982d887931f3444987ff0791445e2d085869123018c10445578086155a3c5c78b112106860d181a10049445632290f4a22722d444a477b8ef6001a3bec77d000d41ae21e86390a92115a3f2c1d320d51ef645187e48f2305bc3c887bca2231c3c097888f8f0e223a3f4c7e911261f820f6c1d30c8a07b2887c64b221b074c0f644678886119a446c817057721ec44641e783a600f415d81e6a217017410351098c9e07a60e981e8a1b7074c86d5107823a43aa3eac8a30fa944160e980450ca207b23ecc65f0d0d1e063c087d8a2071aec880c6990d36174a100c629004a080431480250e5a43fe0ae835ea1fb1bdc38a47df8fae22943ef50f1846e074c87e81eb0c1a183c87850fd8012002c1038617050943ee3d4812ea1f31a7414247eb822e0c6a0f7c1d3001607ba3c1c7830fd543de0cc83b6a1eb074c0f747af8886011432884628f0f1e1c3d750f383a619140f447dd91461f723f3c7d7114a1f9a878c20700260a12877c5a121db179c2ae50eb8dee0ca2874c24b21cf074c0f350e583a6011432881eaa1c718dc01681e4a1c31a9c05c8286a1bf02d486ec6a30509436e1918325001a18440f750d98bc6167c2ff46c5857e1b06360860f0d89435e0e7804d05a607da867c79d01d722d43df40e981d2004c0754a3f947e148428990ce947f435c8678501147d435e28d850f1a1943560ec819503320ca2832d06520bd434e2898677208943465108a9f00da31ea867ca470a0e28f2866c0490cb207da832d0630da64192865c573032e432605c85d2a18f02dc2e950c58e72430e20c878f9132226c404478d913a227c3c6878f10521eec245856d02d9430644e90bf910a20a285ec5a50a5617fa85dcb17217319dc590468d81b642ca345c68d0c1a1a2a85bc53d0b3e161a85ac21b041e369a859c1930381124624f84910b0d35b66b68586a1631a9414250af87761d263a587490c5112d60ce8024895f12d42ba84ae8aaf110c2ab864d08cd42b60e9865103dd1a7e350869f0ba542ae2d48182a15306540cb8024a14f16a40c250a590be428e4558842a14322ac42f509f8972134284ec4c509f1426e720824b1d0d42660e981d504c91d6e2c3875b0ba51d9e2c387670ba520f63c7883ca12f16942929097213217043b285fca133149423884f6a12f11c429284f28ee31d1c3b850958e8e1bec19450938d460a22848c6190c3e1bec3688774a11f05bc1dac7bf116a1eca0c3c281050a066435286a70ba505f60c3857902f90ece1da85d10765423636680e6a11719043425089833e070a843c5810aee0264258508592ba256c31450838b3a0dbc39b508187ca41da83fc6d90daa406283ec5e90b16175c2fa507b8326070a83cca9f18de0d9c6285077829606da83ac5d90a321342839c5e90a46165c2fc50718bb217a428c906f8b2e17c2056c0ad20db02c42e9506b808207ba16cc1cf05b20e5413a5069823a0c9a833c1cb03c1) (ReplayFast.packedGroup 6 0x1372931c5d70e0e493e2f990a50a9d46d60aa8122a2df19a4105439b8736200a8adc81f10a1448e3218462a1ff07f487f48ab91561cca871c6770919433642788a31152112437f855ea16b1de489e50ad8ef61ea2848c707210522d68a685f8915715ac24348a98cee1cea452c8610bf1228e413884f0cee121c2b58738913712e426d48998086118a3cac64308bd1df6013812700ee1df43ca4893806a00e42ad488582ba016602c858682af055c012482d8a021ac426784db106e20b243dc5eb249d21e62ed88a890ef17a48da486f8bd245ba139c1cf04e51e362cd878c90db1be4848418783ae061a435c5d722b5219e01e90ac83c318f40f0485b839a448a42cc21921691fae0e887ea90af088486648118396438a0dcc5ed037107d60e681f48bf317a42fc431d83a20c7218fc1d1063d0c6e0e8831a83ef07340fb41fb839a07ea13bc1cf04ed09e60e7827884f7073c13d4453887a114a22ac43d08a9115e21e845683bf072c0ef44dd8bd613722a7c5390a9d152e29c854a8bef17a42fb41bd8bda06f20dac5ed036906ee2f681ba89c317ac27044db8bd6136a26fc5eb09bd078e0e581e283bb072c0ee4119902204622dec8670b79208643388209057219c415477f91261dfa3cbc8930f2d1df6452877c902b229440a47ab914a1eaa419c88510651e8e44287a28ae3226c2b8484f91362262411c8ab104520be455882e8fc722ac3f14695916a1a52401c8b5109d1fee45a87fa8f13200c3c44855900621da40dc8031035207e42d881e8f33216c3cc47f990f61fe23d6c87b0f59214e451885288df228c237477b91461dea34ac8790d29182e436860a90a721ac305485190de182a2dec8590b79213e42a85bc9047215c2de457190a215c2410c8530ae12076427857088df2074237481f904211ba3d3c81f08dd1e26411846e82331e9c08c40078f12001a3bfc77f000d498632c81f9839a07e22f8c5e90be1497e3208714a4bb052c0dbc5ed036d17ce2f485f2a4b70eb4141861f0502006c19452598dee047c1a18326a3f3064c0a781c2a1071c8c84150818bda42028ccc1d92331450629e9140a0d700bc835512b839e44aa885c1d5221519b60eb866ca1d7076487550b183ae42c284ac1d92129424e0eb909288bf110c22f446588861192091c543024507ae0e981ea84130754104420b83aa082a140c1d70501081e0ea8206840b0754102420383aa080a2afc53d0abd156e29e855a898f111c263446188861182231c44308c50a260eb82888507075c141428783ae0a1a142c1d705090ca60ec832886570764195432783b20c9a191c1d906450c960ec8324a0d3076483443fd87fa47e237ec7250df944be0eb912ea253075489450e183ae4382878c2a321e1495e06080bb24ab00948b5814d02fd11ce2398586a4a700940aa90b2a4a3145c3589050a49f06d42dc84dca49b11c429384b2a4971b043588ef4a493005409e506f8b2e17a40b791bf20dd491e2cb907d0f231e4443452458806467a8c2c4032309490e320871324831864343523f8bce06c409d8135247b02ec012523b88e2161a91bc6b1246d48e617f86ea906b219c41a4849909222c2412c825105d48de36386e69053210c24340db910a15ac414848a81b3036406d8024a43716741bb80710cfa486a91ac14f23a117d62f485f491531654454523386da1c8c39b52318e82454a917c16f22721ce2454c8a90ea948b62f68143036d48ae092855c8f7f15943df48279136209a914d1bf02cd1ede3db889b1012105290dd21b02dd489e8a68738a44b150c2c3522386da48863918738a43f0ba40f88e50a43b100c89d454d8a7215328f4c5ed23d11efe2f68419100a202445a889b0f7e22640db921b8ade1ce281ec44b2079486637692179132226c44052158f7e22d444a87388f0b1fb4003885b0f092ed61f38bb48f9317b43e450dd83ae4372909c14302d54846035816e9b5308d46d4520f82fa48360bf8153070d41de2f683ef20ed482e85f87b89093219c42447a590221e9287cc05f01cd20de45a883682e3075c87c416782e215940b352098fe22012903d1bd101148164349203901e106a441c8851105437e39590df235148064078418a3ff07c419e514b8bda452a454c73706b30d64454514987c2050c20a914922c1468e2f682ed01a2468c20b51fda2c6201a86fc74707fe067c86f91f8a3eb16748fa51fba3c21cda8fcc15b033e07228fbc4b70ba547d60b591390e6d0d66455889686af0d5c2c28358a3e7050c8ac51c5a38a1cca8f8c13902a6168c0c051ef8b8617141db51ed8a721c1c2a751eb8786105289ec3ff227947a60db91e7a29210628f2c6770d623ba28c2c5c52309478e04a90a6a3c3428c44b51df811601fc01251dd8326070434680d9020a45ac0bf51538bd216542ed9152a1df14f487747fd91561ff23f8c8b50fe1476e44b8736a2e7179c8b947bb8bd2225444c889f116a226c43387bf10c21eec0dd85f901e205ba8ecc15923af02ac0125113a2261fc2426c8b5109a15c28d2c7250e5218a28b6c3e522da46928bdd17d083143b629e90eca2db1efc1e1916c901f20444075179877e45e2432c865078645ea41dc88510754756036816ea1bf437c1dc51d38cee1ac480c51d1880242228e7c599239b19dc39c51cb8d823a328e4c3f107a6)) (q (ReplayFast.packedGroup 6 0x4d7a531cc930bca298c3bb860294c71ddc1c191af26fe2a7c2c885e5261a31849b9836326ea298c29493871919298e5908a9f14c6434484792d4a70f0e0c8d7937f0bca4dd463d930d18c213ec9b98b2107d6063c531846b270e4d4c9d4c0d717fd4d4e9a981bca70f1b2c5ff537f86fa4dfc62653738bca064c0d8842b26e54dfe1be877726e24f02986c19907a606c28f9c5dd08964c328d7d1f326fe0df48d78b1106fa0e0c8d78c4d024a0d8c6278a8f26e24eaa8d7c38327724dfc1be9387024a0d8c9e191af275232428d7c72307060d8c9bd8c9918c646bc55053c3963a4ef459145bd8b7a22c29e0c7171df547ce3bb83830bca18042c4937f270e04941be836323e62c8c6318c531542465e0c783eb0296465c92e51f38eee0e0c2f286010b12180c27d937526fe4ee4092837d06c64f0429491f3272331dc644939119022fec23586cb0d6212e493b53c18c0216249ba93c123e7177c383854f2146225c39d90bb23e619dc54a53c1989a2a6c63b933f14394efe2ef870722bf457c2a7537f87064dfa9dec72326f54ee61be8c51270e318464d8383024a0d8c9dc937fa6fe46c29ddc6b90ead4ee65318a9f19262c842ef818f07d646bc64b85e50eee4dd49dc87c3036d4ee663d8a9f0b2221142a6844b19094e4685e9390a76f1c1c64853b5851a0a6c14c8f8ea7670a4c14a8fb682bf046c0af5249801249229d8c041275f193c87a53ad8016006c09e53ab8bae47ca9d4ca9b189a2c748d78c5ca74b16549d253a78286465c9164a638296051453153a58b1e167456e53a38bba153a249c4a30926161a331c6630cc2161a9d0c5d70a9d34be56f85971a5d4e7e41784d4a73b177426a927d0a9d4e6e14982991f054e6632582bd21e94e5e8978423084a0f6c9c98e7d1d263a8c733839705862fc29cac14502d54e4e75b84251d894e4633b8c76a71f112c2a6538da33617ca9c5c737271345342f9538787060f4c1fa9369023a4df29c2c59d109e46f439c856f02d542c61db90b107654e0e0058284a703050c5974171855a05c29bfc15526fb00ec09e537b8b1e4de638385df258947d60a291f4a6ef112c76d53758b4a18029b9c601083a15e40e1537198a21c1c629536f8a4617da9b6c3e5029621dc20a536b81320e040a990a6a6d30664993532da65a17d29b3c45b027645029a7d34f09554d968c39344a6c71c1c39b53618cca082a9afd28d076a4b529aed1630f814d6e005809ca6b319dc9ac52818b1a4a02003c81b000d4d6617086eca6af0bc407c53558d6213528acc36f22b14d4e95484e0a4230ddc9085351815e0a129a7c03908cd4d3622385d2a12342449a5d14d20f94d260688bb2a68f21a43d280f8a68b175c2f95343a30e41f29a0c2f101a203e299fc06d0cee4a7a99ec3ef267703440dd533987d64cde0c7885d01d6497299ac6a701720a12999c3ed03714cc6325932f807a43d2996d14d21054cae035837720dd4ca6428881908a54c9e3a383b6a63f20bc8b1931ea64b01ac9908377113e44dc0b75323a0fa218442787370ade491a990c3770cf21cea968c0d325a2137a98fc6b1255d4c762dc84d4a637034c0da53198d622f0298bc45303ca4c5640d87d28d9b1b3c3668628a6271924231419d833a037c0e053118d961ba2987c8a70ea14c362a5927d09ad4c2e3a08802a613208444f508b8c82422c983c6190e294c168cd85f4a6071bd438a530182a2027a97fc7470ee94bf60a98184a5f702140a8817ea5f316dc26a52f7909e209c45552f58bb6145c2f9885f105e458c94bc6b1252e133a979c8b1233617da978c09502f94bbe01f8460a5db16140c052eb88d6226a93dc5d70b161444225927aa5d31cc475752e7a15206c2972d1870be54b8e049817ca307053c8c1868d22d54b860498184a31f032c077918f09f14b7e3288466a5bb3b7c72e82151c854b6e2c28184a5b320ec43152d7829e061296ac3eb031e4972969c15124a94b462dc81b4a59f11c429951dd829e4772966c4490dfe1562965c40303854b2629e855b258f00fc951515d889617748ae854ca58b47ec2a752c3807e118a960c6fb20d14afe4248750a57b20bc26b52bb81c242ca95cc0ab01914ade430882709194ad62c281c2907311ac06992b110714ace0ad90b2a563209c24552af89aa4a5e2db87508913166c37f855f0892123494b848890f7034c43d52ad88024aae3a3876ea55320ec3e240a380b6028a953c56f0e6d4a9633784b0a54702b406452a18122116c256529fa51a44e4910529d806a0272421c8430a954a6e05a90dc90731f0c41c887aa5334a3489c9082a52f15b4398816ea52b15b4244529380660324009809ca4571bfc91544ef8d3e13bc263522186de4882948c47109e54a3e2259284a51b05141b7816ea51711ac26e5289807211820abc15d02ad4a1e075885d0be94a162eb870720fa4296852854aa5071534851885f0be94a06225854d24ff133c93ec833108d494e346810101760304929527b8a9a428c93cc85f0be520a62ee844b1052153293bc4db0dce20f641e8886904b121c41284cea4eb055401252738d621ba2938c5970bf149be2bc90b2a4db112c76c526b915a1d528edc64d08c51c768f0854a8e2f1c743088716a2b3164438385df0a9e4564851856f23b549a62f285fea4cf12e426e52658b72) (ReplayFast.packedGroup 6 0x4d9c8ec4091896a37ac0e3845b01224f646c9825901de3a120f9c4791aaa354450f814512ae151458f80d1267a37ac3e180e9237a1fcc2b884d902d605bc19e833900a2045c03481f308de43ea32bc66b041511f61be8c4f07d2317c3a383ef163e067c0618a1f07062a7464b859d12b22554025915b279a46348e081c5085615e42c1815923520edc1dc9177016a21b499f802509d64a8463c40c386fa313c4ac895501861ff423e83ef01b22c7a23ec7fd263e030c1848383153a0df46278145192e1c8c2ce895712b225541b1820d01b23a146a88d55163e46d419e8e590fea08e41238245229e208471f8ecb1b2606ec02780290c62078c32b847d01ae1e243e951b585960b247678deb037613ac3e291b519151ff61848383153a0df46278145192e1c8c1b183db083a0fec58f83f518be4b540c787c10f861ff43f9833d26964fa49f38c98a7d33a0c16183a0a7cf0f149ebc0c517894d2e62f874119314c7e9a5931f07f62c7a98fd34b083a4c7c0618309192e0df41c18a9d12b2255402593d7022202048ba53d787b6313c0a2872306c6032c0dd87c30fe60cf416582c327ad4f9634d84c6a7af02ac21283f51cfa424c77c534b81860df4627895912aa036458f83ef263e0e0c54e837d189e051464b87230b3a0d8c9a5816b0f6603ac3f881bb05920cf29a5c36307062a741be8c4f192e16743918309263e4d2c02593c9824a4e662f3930ca697051462f92d50f8646f43f9816f067a019c16582c302223b3c73893238156424a98fc0c306fa313c4ac8955263e0f6c1f783e9163e317c9e8918d23b212d298fc3091d0a472e2128e9281870c240618bc519061ad417391caa5830b247315285807600fc2ad51b5907646d425c8c82a36b13ec36584de81b34f3406c51af87724b041d95175a15248fa06cc0d9096b4f340e381c502b212d28adc3e92792317a18bc5e720f64f340c9857902b207142ad80ab007e0092094c03d2731012e18b804b19220df46278c9719321c1c0948b1f0e2e3bec2128ed107de2ff24b1c3eb18bd04a618b804b2696325c648837d189e32642ef87070252320a4a8c7410ea9130605580e682530fec4ac89552106225c4179163025216dc3c98a1f0a364d52094c6b10ea1012e9a5837d00963144649871706c604a4212873f028a175c4ad895d0b2e17cc42e885f10c221a4075882f237a1e942608a2112a22c840c991b1279a07140ac80cb015603dc01282f9018e2f1a4a8d33d17fd13062eb81450b2e13040b5479383261a349e691750389130664d8c85018a1ac436084d70a923bca094c79300961304510895b12ba324c1be8c512696165c0948b21268a217407592d518c20fd4428c3d327a51e4e025873f8a2e3212260c04b09821c2628c8c8489834d2c0258c9306fa31440a28597235e4d1442e80eb17fe4cf42608b210852064c8ad81b089830bc4749412983261a348da404b90a20d8c9a5873f06fa314c0a2872312be258c2eb85390b2e17a410693d720fa491c381870910ba217c430884d105e213c8de804b244247340b58671025215244a880770efa1e4c429846f0982142c2688c8692a34d2c39f837d10a2314c9eb814506c6165c83e8861237a05ac2a48723109e4734910867110ba217c41792470e121c0c4af89630bd2321c2d9907490a31cfc2eb934b0b2e0df41b1870727ae41f4942932310be21842248067109e22a439d8c470cde12bc27d931f18911cfe9a58597192a176c2fa934b06fa31340a28723192a25444a6859706c6217442f8861109e46f48e6908324421c04382867102de05ac6408115804e20bc2ed85e90d62145c2d984cf08aa204c40b88530f5a1cfc097853b022a208a2d9c5b3097212ec42688510096207a9f1c5970be94f863088324a6970c5c1c1837d06c62a7c54e8a9b151e2a849d287230e0e4d2c39b53df8a2e2a5a83bd07714f549e622585d7213e20bc93c53dd9cfe3a0c1cb8e68a7b7067c0e253d98af2160c2585343a6864972786c29b1e194f5e9a59082a7ab2c6427f8b1aa23b18c4833911d03ed4f4e1848434a47b030491e51b587f646c40e2815522e9066e0cd91b4a7a305548c653cf8e6e0d643ac53cd82aa41ea9e5c19303614f263a391c10edd4f1e2758532a78712e426f5381828a050c588537f828a4e0293ac15924e94dce3609062a6bf14a430153098b1e166456551b38eee46ca95ac3030d8146ce8ad86010aee15e48d951fba6121ce28adc5c50b860fec95a83fb0edd410e38391fa8c0b1694295860494c7213c39c444f8d621d043ab43178eee0d8c8d7937326fe298c9af93c3278e1c5c18b841d0bca4dd4977844f162e31f41f587071da1113e22590430e0e2c8c1f58ec6862f17949ba81b103124bbc18b8b23089e2c5a18bc5e526ea0c5a821c44b2085113e225870720850c5e1f5814b0bda163c29c872325aa1f043e187f30ae20ce419e80510cba074418b844f08963b72227c43f0bba14e463e87070e823b6c411844f097212ec8ad53c78e2e1ddc77d8707190d4f1622591fba3f6152a9e1c5e5261a1c5c63193c18e0e4e463bb8efaa6bf298c9af85e5217a32543bb860309f614a49c853b9832a4eae26385d2a6bf46bc9b98b1d0eee17949ba935f18ed4e1e8a787f4a6bf1794300858914c64dfc8d7930d0706287462e8a9b00da))) (q (q (ReplayFast.packedGroup 6 0xd8c04084430bce057c4998b11083a064c50890770bf221848de91b1027e0c5a0afc11502be2c846aa80910b2e02041b1837d009613644eb855110c2213c910866f10be20bc2248b190bb2229458b9237012e493458d93d5213d22966aa809102be045459085970aa2218442790b924411c261f48afe8aa304546aa932d0121057e0a2804b0bce02042218d550122165c1b1819302be256c20e8a210e1217e443091bd062f0c5c0b5441d81821a342a84317824a06c420e83168aa3036420e917482bf012c040815f028a179c6aa80910b2e0d8c37c88611261057e0c985e70af2154483d841d036102066aa8091022a012c1be83630102057c26ccb21126a2c420afc04b0bce3554048808101da0e0c1be8363114a057c26c85790b42005483d918d21660f6c20e8425064601740299393272e367c77a806d21a24a8463e48a58096179c6aa80910102165c1be836320ee17e443091bd236215e409f919d0ab513660c9804b0bce3554048808101da165c1c18363028a057c2bc85a120f61074212842303623a4c092929d02d6367c8de80f51149057e0a285970ab6156409286ff02d613648de87091149020608a804b0bce46ac2ad813b026a02044eb88c1118a064c8d88159004a02ac1fd81c48103012c2f391ab0ab21bfc2ad813b1aaa02442cb811507060df418492f5035647649e48b1102be420c040805b113e04448cd84fb16324f4e2ec85f2a7930fec9bf80d9270318543138714a6ff184c3128714a5eb012c2f391ab0ab21bfc08a8d5501220df41b192f5077e10741e9907b16462c4c59088a926971d0443c52f586fa012c08a92f50bce46ac2ac86ff0ab604ec6aa80910b2e4764841889f233646c4996cb19263f176428b85f2a3b325744ad8b210d1a45d28d5c115009615e48d5895d12b62c848ec8a20a3570df402581150af24bd48d591b113ad46ae02585a10af235540488597022a48dc8d891ab10c2213c85d9220a3572c642ec91aaa5eb24dc4998b1123b2284291bc5a10af22c5c4a0894323b341ec0c9868d083a48fa8e6c0e101be0092856c0ef1bed41de28c8c48926b351c58b85e71269351e2cb851f00da17e48df928c926b05142d086f9163221848384007800e115245ac1d503a6098a454cb210e462c4239fc61b0c421b422f4c60f0da104561c185e91aaa024445485db0e7e0454391859500960d8c2fa88b510ba217c4308a9501d620bc42785a10e6e1bfc54b86b10a2e41dc2dc84cf0892228e2f385588bd3228c02585451aaa02442f4873f0b2a0454391814b06c622a42ed85f510c246f40b7885d01d61fc419d90fb10a20f6c96a8d47126a1be26a3c5770b421dbc3a388b518ad24d62f3804a91533554048873f022a0e0c55085950bd2012c1b188a91263475c2fa48a992be052c391854510ba218407591bd21f605bc42883ef18012146013922d037616d40c6818b008e15c4097843f21590456451873f1aaa0244025838306fa2a3c4288c4903664e042ca83630bb2314c2fa885d10c203ac8de90fb02de049445485d90b2a17d4430884f10be21740758935126215146a38c430e8e1dbc38f87370e721c1438086710229351e0c781b707da2fba428c37d18923554048838306fa2a3c0d9938111461cfc2ca804b06c6176428885f520de217442f886100da03ac8b191bd142243ec09288a91aaa02442ec837d27a621441df83d718a6310c5dc8741277522a61ed841d245a06242f381b091473554048873f0b2a012c1c1837d06c610946a38a8f239a311c28e8677116a17e438f886110c6213c4519385110622a4224812518a61bfc2af85c30eea48dc62451cd86fa0e0c6a38a8f1aaa024439f804b06c631242d081b3270216542ec85f510c246f487d81250bce15742ad86ff08924bd46294d47885e10946aa80910e7e16540258363029647646a391cd0b42475c2fa88610bce1be28ebc5db0bb2321a8e6c72323ae4b5445a814b0b2a31f462b85db0bea21848de93c921f5351e0a58e8507de351a37cc84f237a1be245ac5950a3a22d48e64d479a8e1c8c2ca85e90a8a30042ed85f510ba217c43087f1109a213c8de843f210648848e790fb02de1c143808671067604545fb433b839a074419d531991061ba2950c5950bb61d3c996522b9d1a482e90586b32631482e64391f58d6a2f228ecc73f085e10ac2128d5501220e0c1b191d907de29ea8ecc14b0e46165474291d725aa06dc54881890b5e17d442e87f106720c5499351d78b2a1f0c075884f10ba1ce437285f8a3974e7c42f473f9aaa02441c18a9f0b2e0df40d9937f18a2012c1b1873f0bf2217443080eb237a4b540b593c918c146d62ed85f2a2b7167433b806d02de482c24650fb8b3a05aa6aac04b1aa3167c2f187770c01255e9e6907b032604ec0ac91d703891ff62ce933e8df3167437c90828f13112424646f9a45605aa26cc72323e911f63238714812302445fe447b864a1bec37c876e88df0be45e241f38e2a19342ad40c38b8617141dc40918186287c17880910846472a048c0c3143e0e0c54e837d189e051464b87230b3a11f46a88d55012231e4036928d1b261ecc12b824504ba21347428e591d9611ac16582c908f6322c7678deb09d63b22048c47d0186287c1c18a9d06fa313c64b87230b3a25644aa804b06c607cc9e6809120f6) (ReplayFast.packedGroup 6 0x467247ac8f511ee0092514c5ed144a28a451694490e82063c25c85bca913240c4828024a90f0544043817ea90b493ca40864d250a118aa41c5a70bca042c2ff5481827243b2a3fc5e10b2a17cc42f947da2c620bc383945ca523149c948547b8a0212e4358867728dd51e63958725064d51de5658ad928eb1ac433b8513097211ac93b51798b1e4f3c8bc937aa8e7169429285fea8e31784821c44b20854eae0418475095e12c42938573275551be2cc85e10e0e112c97b8831099d21262f0870708964624424854aa1831574a1a86ff08921cec8608486a8db14a42ff85750af213cc2e781c0a79317749c753b382b2046c0124f2b8e463caa227c5e1089d48462ce9210a533167494c528f8b264a3a990c59d26414a7e2ce929e816f170405b515d8b1a4572414c58d1051468e1f391a2a6bf142c9e4533d8c821f626d9c22b1b6541de2eb9076a51b0a349d94d2fa74a34ba910c14b26791e9e2ce92208a77167494641198a76046221fc43f0f4d207e21f881ea61317949af465f8cbe44d226fc03709bd4b2e2ce930883c3056c96541cb8396078213ac1d704e951ae0a7918ca8d3179485e54358b3e50d29eac37f02a64f52a33c7c7037151962f8851d10c6220c37651178a7a445a26dc46b09b5199e3b090b70cce13b4368480381d617b43a09161031e15a440154638a7a179c277c5d3016f02dc277482d89721784416535780da4d5aa27c4430c4a184c2f3944ea7bf12e49ef54498786113a8d0d1a10812102c74040978886111430d86130b42025a8afc3d728911c6e06286130022186c00c90f50e36024c971830904be457c8e4820a8e37184c3108443249e189430d945f210a184c312871b28c2518a48fd45b123e1ad44d354638c42184c36189651212516c33c9058a8c3254c3838964a8bf186c3098686a2bf517c0928443249e1884312861b0c2624ec4a98965078a1d042ef90850e0e163c8af538da71a22c29dfc58b277d517e0628916a8bb1784957545b8d621acc48e545987a606641fa9326a49f179c92754578b3e178c2ac54558886111430d86130b4a14ac04bc4ab095a025c34354538e0e417aa28c4430c4a184c2d1944f8e2a1562a20c58d0b3226b28cec707257d411e8228fcd0dae411a6d6c6130c4a188430d908491c3239c33b88e0914b17648ce4859914a510442c8f03044a36b2a26c443088a16a4258544ba7b2429aa24c307087141be035906e875f0ebc2e95447a88a3e2414d8f72a88b0a3414a8faca87714fc222899f8e5650ea4c9c99f09fe14444c9499f933e14144c8524f8b46493aa21c443088a02542d484aca88322946dc8f2304263d42a1fc24f21e53dc62918f70a87b179c2ad543b82a6161aa1cc2e71efd50de1ba90faa57f177c95f854ea4e7146c93954358bc6156a3acc2f928691d4e3a985ad0eb150d635986e8866f179419b52638b2a498aa19c00900260322a18c03f0c92119aa17c2810506002c0f5542d81aa2d5aa15c1d903ae0eea0b8c0af02e1215e0e68856a8530424185542790ee10620f5c60f03d550960578280a847199410254218cca0d1c102541f831e48b26d5c5991b5550763228255006e07aaa08c2492821506e03b94198f321f42a0bc6170d7d50563f487eaa8272d0c2258b3ca8231994a07c057041148be34882768637050c917411382261ef418d540d8cd20812a05c05d0405502601a809ea80f015c103540580ae080aa01c0570cca081a1cdc04700ed0e661cc839aa7eb01249fa54018482015c9ffc669040d4ff616b80a704ed07e602481f8a7f704049e353f981da03a29fbc04d05be4fd23c0c78103ed4fd632d81f6a7e7013432c81f6a7e317dc2fc85ab0ac213729a2c58b26894fbe2658b9c866f169c3004335866e15bc19a4db3844e08b46d953ed8052419a9f5c49d0f5d4fa603b93e790361e6a9efc46b0a0a13729eac5a70301343628b8d0ca79314042838d0e9a1b142c28e8d0ca72f1a5c35d53938d8e13e2232c4a10c8600e423251f38b1a47ca9b2c5930a0a17ca996c59323694c662c985f8a5eb04e42f385a30ab6157432680c10176118c04a92d302fd4a860578288a53b00e432184a108c549e633c867717413bae7788e8f0dc23baa927c1390ab549369268211045236b2926cdc104263d6a7dac5951f6a17e291bc88310c53ed698c88629f1b11e43424dab8a2249e26d0c67716ed22964528227043608cc6d048a5914a08b410a8daa914b22946d14f37a46e3e3479b828d1f6948de91b828f05323c4291bcf2305263df28ecc2931d8946ae07f810d09e546762ca8517271542e67cf82931e89427e4d886771331243e33780190022110c487809b096219dc48550778b16493a7d2c7a510d13dc696a858b26c93cae1b685509e4f00f48734f1980960e2a78ac08107151c261f587089e0f3c547a382911e4d35569c48738926b0a5470d48a584423bf22a8c5950cf2489c2fa44df849a439a26cc4d909be3e941468f2a89bf0a4414a8f1889b33e147b8829b1e0d107632587e4862f192c0f4415f8bc6167c30040918a46145c4e440818096179c1c180811aaa02445508a9f06fa2a3c391804b06c6176c2ca815f10be2184417884f0e6e473c37f8a950b42156454b84490a2e1ac426b415fa7be17ca08ac4df0b5617ca040cd550122165c08a804b06fa)) (q (ReplayFast.packedGroup 6 0x2adc1b78ca2a0131d04985930e9f633ec480486db1ffd553e77a954785721b025e8c5e72522552c9cb86bb0e2a1a6487685770ed929d62f38bd1273210943588a750bc2551caa790ef0abe14dc961864321a631e2aa7c3630dfe317c3a08751115a213c2b1867901022dfaaa6c5d30e8a0a1aa7bc6f729ed551e2f3954b0d761d14aa3554b8c8e19242af5547a5221c549cb90ed0aee1dd2948c6110c3e1aea93cc2f117f92f4654e927914ea4a4406385e703621ac4aa38bd121de450422c84430e2a189c37990a908ea445c0ae95451d5d551e15c843107f2313c1b79539943e2ff41788e80a523179c0d881970d621b04064936717a111be2378a1ea4f30f5c53a86c10d62179c5e890ef2282168422c8fb7a6064b225e8c537143e146c7704b8799462f445c38acd878a0bcc7db4a898d1649e47744a759aa2031436086b11dea179c29e8a7521de45042d0936708b2110c38a93030c32189c30f86f3151210ac21281b122ea1dd42e780a325221b42544ca7521de450422c87150de6189c22193670d6203143608a8922ea11d488b815d189e2a741b78eae951329d4877914108b21c5437986f70c4e4d9c22186ff0d620efc2108753115a213c54e9083189e0d6c05d815694eb1ac406286c10bce4c3453a842b085e0304040868b24f2439c7ea90192a863d0a53ac6b1018a1b042f09547159a54e453a86770a2622bc44186ed05ce2a22aa3c6b12a8e3abc1b7837716fe313c184954987f210c2aa3c6b1018a0efc62f8bc518f2113c33b8513115e220c37682e717f955161b78c4ea61717b49854d158b1e166468a554385322f12aa0c4ff27a554fe0a594d906de46fc87d553d8c9643d28cbd19718bd54ee05780c8aa732a44a858a6aaa6f09f41dc55358c1a4432a99c64f221954c60099174aa5f0ddc5bf551baa36317aa96c3e9161553962f390ef29c91976323871280f70ce419e831f0cba01eaa95cf951f060a6478b5529a37a4842a93c5e70ba5549666c867d1721548e42c8b7eaa4311c488b551f9cca392c748820f16fd54762f381f383e643b2a8dc3ed17f929fe33e85dd08961c723d5c70723e510fe1fa877080a314e49d1854b109a045c22880510cba04ac3d5843e938729fc96a89c294ff488496a8a7eaa332a44a8580c514d5545e64492eb18ed54561f6941eaa271c1c62e55118e0e3132a87c511271a542e3a0950aaa1b0fd42194f899f123e72a85c3c52775539e38394e6aa134c749165507851e39f2a82c6b928fd4cee0a1933aaa07053c8d853b383264ecc83d550181ba42ca9d9c1c501564eca906d36b24194b3e25892cf095d53fe06584f8a55715dc95554f98e560fe40a9837f02fa06042d494f8a9f704e4a7d54fda49e179c2d1948128a2193438a862725e953ee92785e70b465204a289173007e19349698715290e189c85454f9806610c41af8109048253ae02b809e8f07458c85185e10b1e1c1c2a594eb0f054296288844b214a17caa7bc64f0e2953d627a84f908e214daa79c74721920ee2a78c6b920c553be35c8752a9db1ae477954eb89921d42a74c0570415539e8b1882f0bc21ae495754e58f5e157aa71c0950b52521c92b54998b520254a43949902fd538637f94df8b465202a6ec475292d536e13583a0a9b317649f154d786fa0c248e454d5a426534e8df93e2a9a30d8c0c28181192a019c0929490a99f04e4969889302fd53361ac8562a9970bbc1ef86cb08261baca64c8831015531e5688ac915061ac406b94b8a98b1c1ca4654c386ea2a52a60c2f7083127b633b867913d9468e0c783c3234552fe1e19148a97b034428d82ef07ce106440587a301ed52ee20991fd0ea552e636594b5107a1ba2a5bc51b0d9652d441e9272a96b1b2c9e154b3a3fa105aa58c5a50a4a459a8f3c0d107ce479c0dd47bf831e0f843df9032a95f12e406981b525521372a56d2190e7152ae17e82f716c548269048338a5f30f0c22791fd08354a661f2814306ea4a648418895114203ac40792f8a953050c1ba87f50fe244dc8a78805227e4be60dd80ef083140ce0c783e123d138ae8278e2b0a9240ca2d6c5ad25f1529e09a813b004952963588752a9470f0c1e08bc8a6fb16741ba87388637167418d500d8a361ad426b86ed106a221a7f4c1d7015e00927f3c5130a3628d27d0d37d03613dfe792928d1efd3e3e638870718d53e167c28f971fd20e5c8064f859f423e3c1c98f849f430e741ca8fe69f133e243988fa0a943111429f8586a773006c2a193b8916b185430e868511691c762c7871ca93f44d431f9416a5a7493c2d191db29013e062bc92d29e0f3c1c7c0829b051a3e827c0cfdf052a3e02a4ec14d0245526e2b9857f03014bb62bb92eca41b16a404a920d25e15266a2685a9012a030492b86150c3a119c34393d886bb07640ea835ca89b0254a2f944ca92f12cc256864308cd52562f385a32909524e0298033013d3fb62d4817f030202641c34f9b9f363fb41cb9016949b16a49278139093a05fa421c51b0a2e140452647838a7217744114735a78620f4375460b8b321784225870700fb210c243407b8f06182a000c07b000201f22b1c7350ac61ceaa48c5130cee4572a46c5dd0b1e5232a47c72306d245e63839178a91b19dc225871d8e3a1cea985c18f2615522e0a98093233b0e040c248f78b1e) (q (ReplayFast.packedGroup 6 0x55762f6818f0e821e0aa7fd03d1f6e1c5c9db86b129fe066456e83f50e8e0ee477982a7854e1b02a7fc6b11f6e4edc2f0903d055617b4aae83db0eca0fe46488c5f189e14e42c7818f0e824024391814b0f0612dc25c87c1103a322c0de846929fd55769db87170862324462f874111ee0494a7c9547189e0fac815554b80a6038aa7dd3b71df54aae1af83570e4e0ca281ecc991f6e1c5c9db84d72ab53ede15594fb207a0aac92785a32902193409c8fb6a07b53f41554fb78bce0f5c7db500d8272493c1c1817d013200e49694a7580960c0c21c42ab85564aac53a8aa1207a1794aa5877726ea55741708303192a177463e8a23201a2f22abbc6b517c5552e81e85e50eee4dd4aa5955d81421a2caae554b8096552a8afc04525bd40f681e85e50eee0434301503da8d2457c34592ef0eee55e481e8ba30cf255dc7ed503d8cee40f2abcc68b175619e47ed82eb187555de1758c2caae719dc2258ed6a2bf51a402595730eee10e48af84d7192a31f4225920b208155ce230845f0f5e00e43218268aae301bc6ec555daae25574522806b1b3d55c64f98ba32abf01b46cf555d8cfa01c46ec55598142367aaa5c43707f23ad4a97c36f18a5548e30786170d0d543635a86eca01b19dc225900ca9b7129c3455439832a0caa1d1c1cf03a20e8a9c8c26b0d6a50e299ec0ab01c54c6e08e8328a61f179c95ac55f21de552c96152ab9aa229d28f6c203040a018433551e19512422ca2b51978b3e46e48ed9434a24712744498462a22f400c7d786e11ff940b60d285d2959b0fd41e981990e8e0ee429e85e729e62b327fdc4231da5370e23a91168b570a647a444d787ae1b02269c4d30b56135a53ac2ab193110d633b904a85570aac53a84351b853d763bb83f5255618025cfc7772a1910d635884352ab92ade33c8b9e886b1b041eb8ab71e321ddc1fc8434956f1c1c54d8ab716fa0ddc3bb8eb4956f557c02586c107ae2ada6e1ca75276e0aaa56ec3f5086129d66a88a748e974cf432485d30e961aea544c49b224529d62f3853d0d622a7453a83d303320fd43a394f307722a246e18acd818a061a544c19907a60fd43a383b90a7a179ca7980810862179c29e8303030d29d61558a9d0dfe1ac453a8b7f2a5e19e46e18b7f15ba0e2c1fc9107159a10bc5444acd96fe317c7ae8acd27ad3d761eb842b178a0bcc7f04add8bce441c56e4dc396fe19e40a19545143e146c90886ed11061ee256ecffb0d1616842ac910508b2128479886871b86084c3328f5c9513546c8164a7594ea317c3a085e115122f141e2950b114e1fec62f818f17fa546ca6d4a8981022a742ce812507ae0c0c21883f929d2465c62742ab95122b741554cc38b3a050c9924add8e2e4e4255bc3032ab11cf62c791ec85571ac49878ef30bc229d40928a8919861ac456e8741156e066439e86c107ae0fd41dc9369054e0aac34e811d0d7604f4924860d0c7e00d41039522956f4e946728ab7172247b48f0932095bb23dc3a88add175222b44279320a00f06643a383b899872a2453a86b1024a178498792b52aea012c9d283d7060610c41fc83f50eca330c7d790070db6158c44b90a322c647b43a8874119c94ad6025931b08724ad4831530f95121c5a661d30f2ae21d0447b8cc2aae34c3c1b7874111ee2b72544cd51151154c606882f101ed4eae27385d2a67b192434d86ba95131ac4544933c886b551c21a533d9df62aac77a4a89aae210bc544933d01025514748533d95121ac47799107818a1b02544d571085e1ac45558a89010255147464a8994ea154ca27913b1556155cab88425085604d409d85e70a7a1ac4abb838b0e562a24062910703321d1c97f94f32ae64cf49d551078276441c62f8f8503ae54c2544c6b1151155de0409570aa6354c41435573a6d253cc0ec8024aae31ac4ab894e907f254bcab9957708620c0caba557787ae55d2ab9d57314ea55c4a9794e90e560fe409d85e70a7a1ac42ab8553289e55dc0d584312af20d5c1af81d9220e1bdc86a94f302ad55e61208243259d55de555853718f2422c869557394ea55ccab855758d823bcaab9d4e907f254bc18481ab086147162cc86770a264712ab8ceb30d622aac757556f8c2e1aeaab6c69d051155ae020813caad3367c856d0ad1d25559e3a7905aaac317940d280ad0ba603249b9c529098d44ee307861f0e292aae948847c94eb29d4555937300961794ab081b10ba244eaab2c0530135558e33c8da0a6e75584358877726e555861eb86c12abf1ac4aaec7771de9556e3588ef2a2770e2c3bb83f9227555663bb8438aaa7553c75755519ff63cc41168dc2aa9f386c0b28d9aaa8b287c17f8b7eaa870acc360552faa5e2a72a74d545153940067d68ffb0db64002750c26129d209a2555c6b114ea2aac38b93b71df64edc38b8ef30856109421793b70e2e012c36082ad057a3a84a8fc0c326193a861c58ec31da2547caa883411d413d1e9db90e720463f7caa18f46aa730bcc7ea5373aa9e10e298dc3d7276e4dca555c5e114ea1ac4aa9955926361b041eb954708624edc1fa8aab2a71556653a8716aaaf0a94a9d5555a5221972aa9ca750d621c5c06286c126374edc7794a759aa229d25e8c143263529d63588a7517a23bd2aa8c39318bd2aae1ed83f9261e1d043a888a701d6507c96a8aaaa61f) (ReplayFast.packedGroup 6 0x4b361df83d50836202c441957f259a1ba2333c5d30276055c333538f891a0dd40a1938f0712528c0628a0107ce0bbc20c8809237a50dc092934f0e2e3acca77ca2329531c1c50e4fa987720a947d454a386ea1b049058eaea71f1e0c3a3848d06ea1cac1ff87750d8e4e3c9b48321294628041f382ef0832202c441957f142d528e0cc85e5018a3e8406094a2a71f1d1c1ff872b0eea1b1c1ba83bf07aa4e3ca548a00a9630d0c2c349ff8d621ad44ff54a98e8e0ffc3958775033252c4a544a6397d634a468c86b50cee144c53154b18dfe52c4a62cc01297f1c1c5fd54b18bca14f406090d928ae1a7c29484630c1a1b42a54c3750d8252a438b8ef3176f1ac435a8bb6a9531d1c1ff872b0eea44f40cc85e50a7a43642e9869f219214a433383bd0da20d0c9838eb2a71f1b041f382ef082a202c441957f1d9a4b363589576a55f1c5c759529f8b3e46e294cc419240e50da93bc5a508e21494256481fa5320dd40a195830b3a17b439183e52b124a5ca5487c3067a0ce484081bb009a1bc42da818b01a603bc18f913f253e1fb43d98659103e213288dc445223548fe28a80faa38b0f1ca7750ff980a32b4068882aa00720bc8b192ae891b12343c192770e2e3e3c80183891fce3aca801c1990bca0ffc51ad36906423e82246c78324ee12342628a351fcf0dbc6224a35a8d228542f285a50286311437c87c324422fca262c5e503321d1c29e85d3088e4d9ca1585a50e560ffc262877529e60ee435184c6910f1e7407c482b8a360bc4a5c46e78bba19dc9c78829214615ac44b91ce891b49dc3c18199028616743a3942b146a0d8c1bb836f16ea24fc6328c450cee144c39583ff18e24da43ba90ff0d620c8436386e7110e220489b882b109e3f9c50a806d02d2471424681251f1e1124a1a4fe78bca48fc7d04a358f0649dc0a190031fce3e3c51a95a118c93f9e7f392cca0071d1c0cc85e5018a06c45de86c101821ad4a5187171f1e3e84801811d07120ffc9b454a3aac243629a7c5e5232f167c9429196a4ef49dca34878307aa1b045de86b5142a0be4989c30f1d1949de3c183d5177a1ad41df874724ee0dbc6388c65188a178433b85130e560ffc3ba86c70dce21fc41791630ea61d5c37f8f8f0b6e568ca2b52778f060f545de86b5028631c463294c50a2631ac93b95a9142949de86c852924ed456e29284710b4a4d3ca584a398a36456a51aca39291a28d2966c143142a56a46324a638972298a8adc44b22b520c612c838e890f213c413873b259a121a3c1c78310624c4c631529786ea050c94b531386ea050c8a49033294603141808a22a52f1c8c1f295892183202420c4c13817e055a418c78306ea52fc0a18831182651a4509958317e1304e1ba94bf06ea315ca628c5c90631e0c41883750286304cac194bf17e1304ea3490c090631e0c1ba94bf028620c450995830a3656a460950c186ea52fc50948318b3e1e0c1ba94bf0b3a179486c84fb0a524c4c3588eaf071e20c41828e8d05de4a5c33791e10276315c62d846b21814a5e7748677182520c61ec9599078e2eea3cad0cf01ed0c6e76a87951dbd036e18d80db0f71159e41888ad252d140e2f684b901a6140ca5781b50ace208c3e05597a152055c3958dc28f071e0c63844c58e56179491d84710a4a05740ab85fd215213142e9875d09e11e0e2f6959f2b563154635818f0e821e0c3e09596ab5717942cf8a150d62146c62a87410bc256743e0882f22c61d4437f85590892134aaced59d18a9565eacb922cab53456cad095a78892569637f9456ab47112426755a18b3a01b433b816f2272158aacfc0c52b3d334629490d8999b3344a628ccca4ef31946348677097211ac93b86cb17e54c4e555855921da010c989559f98e22ef462a958d114e03acaced597283d566e1468f3aab331b0475f5561a32e167c29e85e52ac2183c89d92c30ab1565e62a83ed17e543268648186ab2b0da49bd55938e460da439b55918cee52b2ac7c63f0d091efe33c87beab1b1784a85558986ea213c8de87f30f4e420ca1b913f06720cf43788117063e1f9c42b55878e0e1d528dbc8070b7646daa74c7290ee93fbe7f78a9ca7af1ae417194ba9fdf561ca7482ab0712334c62782ab18da0f940a18c992b122ff464c82ab18da050cac18a1f1fde4f5aac5c1bb067a0b2420c4fef878e1de47f755898bc20efc1ea841522962f1440385bb0d7246daac3ccd32b0b0aac85a558385da479aac0c5d30162131aabfc6770a261baaabec81908a955be28080d72969298e3739277110215ac53152178ac6485c3734cd3855655ba610cc2107ce0f8460a4c2199a60fb461053078c1a4c1aabdd0a92af3055c6e1556f98da326454e8c5f08df0dd4a5f42ab855611bc3bb8336aa9719ac10455458c1a55baa8dc6130c361a12a7fc447098a45aaa7dc1970b96054c1ae94a1110a45aa81ec6150c3a1a1a815c6150c3a07540e9868504c13ede1b68c4e9e8f163c962446f99323edc38b846f29f52e1e1b682e91f5d258e055954a88df326481e8fb7055653fc1c1842f084a258c0cc86b10e8e0ee49db871708de0314156902a88df4edc38b86c11e8e3f7c060846e92c73edc15594ff084a10bc81e86b107060dfc38b93b712c603145c3502baa8a3f7a5c3c717276e546caa28fc692c71b045c389632055))))) (q (q (q (ReplayFast.packedGroup 6 0x3bca39dc3630a8a169c2f285ff09f6054c0c081850e2e049409b80670e761c1c3988b8322ba4dac63e473b8e56054c07685451aba161c24a853108c213a476d8df5089603445fa40518f1205240b080510e7652f45f7473b8e761e2638394bd18011cee2a2818302921c5c39581530bba169c2f285ff1d6635741c085870cce1cec3458eed0f1219f46d047898f1229bc63e47898cf22e3a39dc4690bba163c2d385ff09f651cc24a817f024a153c96288410ade03ac41b916110f6316a333cd5d0e5606643a383ff0ba64bfc35084e3015a131a0c1c14926ee2ea43338ac9029205840c18051292a3242028c3e506d21c8c2c785dd278a01420c1cc4f175205240a9873b06c6060c6488ba92b0a199c1558c2118be2ff463c818f01a2112c0dc91570a951ceeac281491752199c564873b16d656145d4866715920aac91d8fa919b2112c2a58c212402212a39dcba90cce2b240a4820d05f63ea466c95250a2a166453f806f0e761e246724b6b97420bb49858b6a97432e848f08d1523ce30da5d0cba116d616648f34ba995922ea493592cc8a97163c2ee854a80a3052c39185ed0b1e177439b8895112e03ac3f890a303760cf419c80d300a14b365d486671592313c0a5958317f9486690c873a9753199c5648ba917fa317c8d18c98a4770bb45fe4fa99f52159481951e787ce4b348f34fa987c24bda5d4c72b0292054c2d48ac903321d1c1ff92ff1f522ea429e924f0bce04e4877923b0ba61a7c22c84c701721c5437b83bc9f530dcc9b58b7e975343140a48ac90cce3ea49cf936b17514e7e9cf83e7186d4eee33c80d30e693ea60a486671592163c2ee93bb16fe3ea40928bfd258a0bb42b791e6a7772b24333939f07ce2ff29cfc2fb0832202442786790ac522be45785d2830704e40c153778dfe537c862530ba3c230da97bd033259b15bc18d44738e5a11ca393c5410e4e161a935c369189d47f6154953aa3ef1c8c17f867906da52b20c1c5e70b464b4c44981828f13227492790bf0f11479639583ff25fd47862f385a302724b4c4498a728ccf199c50f44c58b321312539c1530702060a38ed24f08864bd2333c1491592199c38e836306d2478c0a98c4e8e3b052404a85a9055653f438e8125026e32646488fef0bc21cf49bd85391916210439184b9189e4c2c85a8c5e8e3b05242d48095290e25544ac92568ccf2b240a48a730cce0d8c1b98b7f25c604dc64c8c790e2e324423093b726ed199e0a48667024a326438b8c91276e4dec38e8723212e313a333c667218b32443838c98a18707c461f50aba3fa104a333cd1502923244333871c95b31c8c9e7471d8bba31e45bf844b0e39199e56c8c9918f2199c6274a738bce51444aa8a72a12f0e047594fef88e2149ca4b4fa982a602641c090aa95b30e049714ac9855631b255ac5e1078e4eea543c5e1231129ce97a8a1e8e3b19f438e4149855605247f749cb87ca4312455c2f7295917f62d285250bf9052613e8149154113162a58847214642fc44b88aa8637430c39b4149898a0c6c13e81491532034c4e54a6f87860f848c491fd0829272e18094b714f522be3a394f307721a9e35384c690930c0420d478385da03da0a4c1490bca51ca226c5010d6212e42f0878323110c6e0a4827d28d226fa0a4c4c504fa0c6c0a4844d152920d6067877a90470bb41b4814b23cd11362268707153515a606984b90bc217b40c783e10e8206e428187c10ad2208a3bfc84f254d052613e8a950a7a131418d85e104fa179428a83010d6219dc0a486ed10fe20bc22686ff1522515c0cc8449099e159e3a391f6889b0c0428a86b10cee1bb443f83a3a2c620bca2e4149a3461d041e183e1031e14542f08757114e22c445980eb0ff6200c41a880f036e0e8c1d08441097612f420b814702920bd413b84d30fc211343bf431b898a09f47d48567063621245648501018a29bc17b94c690934b2c35885e10cee144c062884928f6112c383946f14e64bdc2db83c724d5212656c94770d962a1a2b3d2cb0bc2272c4e3844b0e0e19dc28992f70acd0c6e7d484c504fa14a4424831b15962a0c38380c507ce29bc1e394c327ad0c6e2f285ff0ae61ac42f086770a260c6c5438ab505de06643a386ed0ba621fc25b939e8637144c33b844b0635212696586b107c20f0c4248acb15061c1c17794c3297521262f09449115e220c35886770a26212437682ef150d3ea613e89bf21b2031406086c123c2479454a4bb78cee3ba251ac46b1049207e25c85130f0722c441a84d4898b09f4549448d85de280213ec27d0f0612347d484c5072211e440f83750286560c5f744c5891a3ea418083750286560c13e878307fe1794a348199176e0f542628a34976f1b041878bb71d193ea63c1848d04fa4b341c494690e8e0dd40cc814314020f9c1778419100a03ac41b81bb2ade032ca3883d51f52425c50d547186ea482c360938f861e3eb2966d2cd28d22802966c3ff0bca51a41ba819902860f9c1778419101246f4a1b8125259a4cfe1ea81b0a59b1b044ff830f1f8528e633b87a68ccf1c8ca38427d891a0dd43c181430b3a4e3cac1827d0a362fd451c933f2b52302213ec74706ea066439583ff227a1dd4363851b06024b34a1583b90d4619b413e866717ea28e4ad08c3ba97e30ea333c5e50a7a167ca278667269d) (ReplayFast.packedGroup 6 0x17642ca85f510ba03ac20385ef0a961b9e550919518c5013e38b85d90b2a17d443091bd10ba03ac20385ed009e32542b883890cce3acca88894d15361c8c1f281450a762144a9f466786d231322b8c4070bde42d22a7c36906ea2a3a2a6c5ef0a971c1c3bc8efa809f0e4438b85d90b2a17d4434880f10be428c417885d0fe203ac43084070bde1de477d8517227a013a234c71700a217642ca85f510be458c42e80eb080e17bc23487791df6152c64a944918b9152e3838c630a9645849b5856f06e72e0c1b985508a97318c96a937088d31c5c02885d90b2a17d4434880f10c2217c851882f10ba1fc407584070bde0e443bc8efb0a2e3b9c89e804f0a963254a8884518e460f940a5833d037610641648bfa809f213c027854926e21c8c1b483e521021ce420c85b90dc2133a0c1c4ff24cd013e2f685390a9e1cf42a68703087a1144629895f0e460da41f2814b21020ce42b881bb0316063418f804f0f0905262ca836926d901460a4818300a20aae09c85e5232e169c09c924f0bca17fc8dc864d2246110c29e93670b4e05fc0a885e50dcd01462268051055631aa226c0510292060c2d385e50bfe1134234854b86c60da4626924f0272152c01c4469830617940a485a708d25214333473387c20f94621466788d2113402881490306169c2f285ff09f6199c0628c4d18ee2f0c90587230b3219dc455466788d205240c1844d00a2169c2f285ff09f615a433386b1189a31dc39185992b21199e68c8cc50b3219dc39189ca88d311a40a481830b4e17942ff80990cce14f49b3924f027246e4526945108b24bec373d3030e2a189c854906d1f01199e02881830bca42f450e94bd17f515a618082ef141111a6226805102920aac1c384690d1600e43338eac8073493c9698139007205f2234c2ab089a0e1c0a481830b4e17942ff90bd08d2493c09c854b893a05f2234c2ab089a0e1c0288b7d05fa0c44740444d830617940a485a702a611a4a6780510bfe13ec22683630ad2061464a8c772916019c358867717f6287406882ed01f21bb43d28888889b060c2f281490b4e054c23494cf00a211342a5948b1439152e22681830bca05242d3815308d2533c02885ff0a9614a450e454b88d205240c185a70bca17fc0a994cf00a213ec298854b192a17843588c8918ee317440f94488ccf19dc55b454b8e560ffc06292ff0d8e52ac2a586b10dd221f441b95168a9734642cc8a62889b05240c183370e5611a40a985a70bca17fc0768531089a0e046a68181030a161c09994fb09c6174c3af9095228d11360c185e50292169c0a98469299e01442a5844d06024be462e454b8292060c2d385e50bfe11a40a994cf0e2e01442a594bd187511a60a4815300a2060c2d385e50bfe4dac52684690ad30dcc5be44698292060c2d385e50bfe054c52690bd00a228740a481830b4e17942ff8153149a4daca39805108d21134644856918b911365d5844d19d111a60a481830e56169c2f285ff02a629349b5947300a213ec1ff92ff0d8e11a464480d3278620dc43e830124e5152e3958d5d0cce161a234cbab1a520bec9dd444d86021efa028c2ab0a8a060c0a4844d1f1e01442d385e50bfe13ec50a852b098a3192226c051030605242d385e50bfe11a422687070b1e14e42f6937114461c8c1b4814b0a5614a463e8c8f0cee11ac8fd444d8292060c2d385e50bfe13ec262846900a211341b48a110a56311a226c1830292169c2f285ff09f6131423480510dce1ccc50b85290a96315c2268c748a971ac426285dd0bca0664062948f179a32d41e3854b0d96301a399c6e70d6211a402881830bba163c29c85e5217a51cc3998a290e464f3c1e18a128e671ac42ee8199291e2842373c1490306169c2f285ff09f613140288a230a5631f2234c051030605242c785450b4e17942ff84fb02a611a43838a230a5631f4a6886e7024a520c0bf4469830605240a980510b1e169c2f285ff09f611a4358873306c6060409288f70b6e4e72399c7330292060c2f2805108d2151438b85a70bfe425c27d86b10b1e1d4c2628b768e6705240c185a70bca17fc27d858f00a211a43588753217a4daca3987330e751d4e17e867924311cee4f5844d13e11cce358872b07fe4bfc36392170cf2279a2a5c5dd22f21d4c2b588a7106e226a234c5450e2e169c2ff84fb098a11a4522948b0d161e245d14469a17a288a028c545055601447c78051030605242ee85390b4e17942ff84fb055631c435884c508d23154632900928e612e463444698292060c2d385e50bfe13ec15580510e76131463886b10bba163c29c85ed10f6225c4198723029647dc3998c65103a2dd4337947308d202642588c69089212e493f854a906720cc65444c58bba112c33b84c4906751cc87f473b80a2060c0a485dd0b1e15142d385e50bfe13ec15581531f1e1cec1b18181024a153c423883318e21ac42d688f690f706642c790a329ce4e8c5de8125267d1cee1558545030605240288f8f0e2e1cac0a9858f0b4e17942ff84fb1aba3acc2c3838108d2199c39d887b031e557444b85630e6e15bca57948d0cf22e54a398b9690f735746668b8d09261e2633c8eec8e7735745cd948d0cf233cc2498eec80a3060c0a4805106e60da439d93710292060c02883730e760da42a2871718a60c043588e912a8e)) (q (ReplayFast.packedGroup 6 0x2e5261dc5172a0930de5e090a5177d2f36a7e80c50b2a2f32610c0c50b2a1bfc38394df179b176c62e8bc31902543c63b4ba98d66418a566c567009e2b3463387171f1e03145de87790d8253c2566c5e728a224f497a4ac98e461b9a2b3c04f0ace272e5648c828acf272c56685669747176c2ca86b10a2e2e862f9900310bd159e0cc85db0b2a2a5c35885170be651fc42f8a9b105e14f42f3856709a92e763a385d2972f22c48cd881e959b272c5ce83d30bb64f8c42f90a30b2a2e5c0928ab70e7a0d8c1bb8add06122b345be4b979742042406286c1172e482c217955297430f4c9869399018a2b7478c83f12a3e47bc1a2866d25fd2e763bc8b97818a1b049058ef493972e5c4e58a9697370fb43659352972f2e5c4e58c82836b050c84781b4972f272c2ed93e310ba03ac62c941f07da2fda5cac74124162f045c7c3c50ead272e5c78cd30b2a178428b85f310be458ca8c85950bc2145c2f9885f22c61ac4a3f89cb018a3174ac68bc2939716542f085170be6217c8b1882f10ba03ac35889cb06c60ddc5ca8b9b06de2e5c621941f089e0f6c1df843097371784183830916c6542c5b94b97835655225cac3630bce0314a2e86c10dfe1cc4aa9855f253a3ba24e5c5e70b2a178428b85f310be458c41788610d622adc09280c51396517437f90ef18ae56345df4b8f809e2a4c669804f29b22174075959c971b017c8924b6b9162466c2f847c98bb61f2255bc5db29a92ad62c7936288d31c1c2344a7f8b1e177c383959306b24622537c14302962aba531c2db04f5293601481e294530f940a591e88fcf096476541eb807a02bc15481eb05091e5686780f88f131e540dc477f8bbe1cee383918886e70dcc20a468f8d1e16543a98869101e2184427885d0fe203ac391836907ca052c3bf878921020cf439c841903761c040c5804d0cb2086c164831f0fce07da347c73b0d1d282617680f893e3184c012468f8b2a1d4c434880f10be458c42e87fb01d6176c0c783e107861a3a4f5c3c32461272e28e90cc8f0b04949c2468f8e8246244019161074206e420b839f0eae1c043478147014e0b1418e82910f09257e4078416929b1ea409548b3878e0bd420b48ab8c7a079243ed207083521ee092937a8f8f017407141b78f8e06da428c4fd25d520ce0cc9172903f16543a9473d8bbe1cf240ec5df231116de33c86771739013e02785b7190d1cbe1ba91488b6f1cbc2db804f190631642ca91d70ea6063c1f083c30e82217443780eb0ff6105c0dc83a1058a2fda39dc36922d91cbe02785b70e5e1cec62c8c8107861d042ef87070eaa22cc5fb880f05de105a39dd0d9009e16dc397873a8feb0c0406994668e7731640c783c317ee468c1778a1928ce14a406b8c7e8e5f0f8439d45b7809e1fd42db8407190616543a9885d10d203ac3f8880f17ee42d4624872306d2052cac545b78e5e1c1c37f85b70fea013c2038c4919020da40a5853d0b3e178ca2b819929021d2c54b83890df23abc404874f08291cbe2db87f5009e2fdc624872306d2052cac18a190e5e0bbc18d472f8b1e16646408c730a5643622dbc7f5009e0ffc2db87070dfe2fdc64082ef21b2167c8dc9457024a010c5448ecb0e621cbc33c8ea708322de44048381237a484c54b45b787fe1cac97f87f5009e3b4438b930722764364368852909d62fdc2db8a188feb0f9c0278bf68f7f4d9cabc94a68eff1c8c0a583390fea466c8a7877e8f13564c44a889f01d6466c3bfd0810b5e17d23a9c5db0be91c0e2ed86e78b2a4e2a2a6c3e707ca303a25eca4b2b0630ca25dd2031141121e36892fe889b159495343738a9a452a027c48706e6013c6318a23031e0f843818c990b2a17642fa885d01d606e40688c00809f178422685950bea217442f886901d61fec8b1880f0976178422685950bea21a44078373090e013c509873b097a0d8c1b483750efe310a25ec41905da2fc21b9c487009e1c0c25e8c63193216542ec85f510ba03ac373916125aa168c2b78c5329160dca25ec5e1089a16542fa885d10be21a407587fb22c6203c3a984bb831e0f841e187411006458496a91892b1a06e420b839f074212ec25e81470e020c7416287858fd209da3a9c4870ea60f1c0628bba8ea7121c2f0844d0b2a17d4434880f009e0524621875306c60dd43bfd1f115211d4e20a873b87ce2fc22a5c6b90b5a2ad2243c703089a121c2f085950bea1cec2a58861109e217c4178747009e101c3bc875306d2564c75a86ff29be0e223a9c5e10a7a28440cc85e70a321ac42e984b709a91cee3818487080e1de4062924a8e0717bc22645b781a237aa267c5e10eae16dc26745718602280a2a6c8090aca1dfa243c391009e11342ca85d90bea2174430886901d61fc440784870ae2314a243c72306d20f940a5814924ba0cf420c81bb077e062416491732b122a82228c6770b32213c243856b239d013e228804f0a9a178422685950bea217443480eb0ff6203c62e818f07c20f0c3a081b9082e0e841628bfa88a311342ca85d90bea217443480eb0fe2203c02785710cce1144626454d992a013e2268717080e1534027454b880e42d2027c44d0bde101c0278c7d08961de476e867708be190c77744698a261312027c0510bb216542fa885d01d611a4027854b18ba0f84a0f8a9a8a970144234804f0e2e) (q (ReplayFast.packedGroup 6 0x4b0aa47c6db0dc24182a46d5452269522e25c85390b792bae57a86b115d535562ca8d54a39717848e55487a20a443432284b0a90b458c227548387a22b728e5c4b909fe1ac48e585f6a7af14649d48fa59f4a03da9e4d3c927ad4f9e3ea87bd03f2182418e40018c5e120c00093e708a552062c78595192151fe1758f4c93e3074c4f8910ca8f7313c5fe81f116fd51dea3b8fdb0db23f4aa3bc6dd0db6412aa38c6f7064951be74787651d25215e317885708a620543eb546d816a0a22457c747115d122e2b2856d0915058e2cd856d02c6122aa33d4730d154b460c991fe9af74b446bd54658b2a17e2a2ec59d06ea1cdaa24c37f23e107b601b81eca8573c6c797821b1dfd4f5e71b8e3b046239120e2c19303894f269e4822704463ab29e4ce8b04563a029e2c54919014f0e7258e090a9239029ddc4070a9e41e2352c6a505054ea62ec85190bed4d5e2909356a74f101c17953a387c6462a972c51925ca48829d0c72306da2daa9cfcf150711255e0c983f327a20f4c98689571f414e763958774a7170374a3685c10b8a13cc2c181c0a3c70dfc8f15385829e071a849c48308a50eb61d69092a3d70f748f55205860248149b7537ba5aa461c40f53778eee10ca9b8c18f07c206e28abc1bb037215948ab44e1906e03ac270536d8bb617da5c7c5db171d3c6678c8388a6c71404a5a40b78b9e02da9acc58b274134562ca8d14a69b16349e4533381fa524a2d9c5a9290d16c62d885b2a57b177495e46f986de1be28c7c0f1231d4b262f392c8921f111448753258b3a4c923ddc1430f7545d60609174a2ef30848bb48358bc25122066c0cd10694c2e2ed8c7ca60b0d8c20c49f585de0bdc4fa495f92be21a2932c50d24c94bde28f9318a5d748848c385f6a5b70474ab552d98c8a1f92968c5430a820c9a6d0c3c71b414b369d48c8ca58b466c3a952878f6646f40758861250d4a9e96c84dc822b142c06b86cb022a06ea698c5db0bae34c2935c06b24d5453e8cd914f250f4f8c2d7922ca4ff01b463b4ab78b2e2ada935c36b02dd499e00c801f088a038c2795265906e03ac06981bb037215b4932524b828606ea91dc5970ea548ce09290ee8f0317642fa885d01d61e027f3cfe7152548c61ba8a968f0703443c152198a2e16b2871c44b21c547f601e91fca19303ac4179508993b0fb464e457d8e8e06641dc90c90cda15f497f52178bb24a1c8a552158dfe537c7c7520386d20f9420c520186ea1e128ffc53f269940ce0a1837520652dee4f380d316f547ee64780d301ae283a7ddc5230bf13e4e8118f9305223eea3ffc6130c4a1c623c0d14b17e51ce68418a9285fb0da42ca814b07ca21dc20c81490d1e1c8c5e682fd05ee1ce42fa85f90b5e1b9490a90808e731c8c0a5885d10c203ac3f8884f25aa06ec19e8739079e013432c87810ffd47de3a085db0ea642843ab51efaa22314a8f4c7ad102d2e3e3a086b3171d479e28f8ca8a3c30bd41e3841aa3b7513c2d08942a19b2dbca9488609a330fb41f58bee8f0b165433b8d190a3a21843c290cca02f405c3a79050a38f205443944e181a613828dcc2f92a19465e36684f8a2f30ddc2a8515d8d622862270d2d10ada13828a5c18f2295300e0688c02a2af16bc2f941158f8a03ac41d885d0229452e0689332970b0ddc1b78b849b9f373c7a082131ec9449633b9464a24715fc0a891c6a1ff15dc96d50bd8cf2488a84bc199285541b614a8e6ea01339341078e66881f103c75a4fa98c6e077a715c1fd00c9368617b84169a5320348cd931890df21bc20b4d198a3a17e2207ce93081e3b12679d3a7242616bca694ce98ab6476c2ae4ba580a22e92672d3051019336602090e699a7367c72682131ccd33360a583e5037532d60288c8299530da46234c5ba46e1baa563c051158d103636e8eaa881310242068e82989703ac8b04c3b9dce1d947644c37a3423ada610c1d903ae0eca5e6c3e723150bce02782f318e12e860288cfa9737019c092817c85e7013c63382f3172b17bc0284a358cee12e451a4b6b82960fbc8ff4acd8c92191c2ac49cb8a0e11ac06b8b9a8acf0fac3e442f3809e272c56685950ace2e540928139026e0bcc2d480951fde2f346108567159a2e5409c813716d60bcc04a85a91fde2f341e985db0b2a320464484ff0be62e8443091e3109e054c6268add24660c245be4bcd8bb616543838c81191213fc2f9885d106e55bca5f42f3972a049417992630a2e147463942f385e62b345b583d30ace2e5409c85db0b2a31dc64085110be62e84431888317990bce5668b6b07a6159c5ca813905e52f3656e86b126b12dae2b38b95026e04e40928acd0b2a2dac2d480951fde2f343838c21a4c61cf427d90a3292e225c2c191e306c60dfc39b8723189213fc6254bcd8bb631746408c8909fe17cc42f91632b1a03145e14ba186c60dfc373872318992e565668567172a4e645d092f1070652625d0cacd172a4e641e98717018a176c2ca92ef179a2e8461b86c1187631cc359851d0cee38ac82c810d0d16020456e4ba18bb631dc5e18c810d7214445d04bcd8ace2b345ca83d327320bce06285db0b2a1c1c63b8bc319021ae428885f310c6220c33b86ed05c20bcc56e838316f92e56566856716d64bc41c194fd29312dae06285db0b2a159c6108bcd186e30ec6398c5916d6) (ReplayFast.packedGroup 6 0x38948c086c51c4e1b4c714875d0d3e560280dc717026605cc0bb901b1d21448e20487630b0d406e6a485870e521d8c395876128f208247408e85059639fc197901aa11f223c082908f0a4a52ba87ccd490eb5423e02994091c1d02ce059819301c941fe3069416a0d753bc5104f8f9f1e31ba812c5e51f29293631d8a4ca0431c1c58e4c0598222c141f58c04a03747bc6065015a02642cc202501382a6053c2024f95829a448a79cc69f09ca131a78ec1770132021481594ff0a6106fe0df93aa9e17148433b8fcc9d3f1064077816e9d333a6483f90110da6404a74cd01520361b7c8104e5b9cb64ed49468f749cb73c7479c82911e15394e0358591211e507a725d56720bd387601893169c2f109c8054e11804a0684a9b4d5388d61424069935299cb009c31684830a9211548e3867e855f0abc26f48b180764eca410c37f23911c1628b85f68d934b1445846ab8b261444ac68695a1424f4a2f6cce5082d16ee8be93a28b6b0da41f18414867b0f0c1ef841480f7050c2ce83750bda0f94391920314520c6c4028809101a16d42dc85bb03165624382870101d61fc4410807b03760cf436486ab05a61a526a1c585038a13bc3ba4d3d8b4e056c395840303c246149c291430b9617fc2c384e921f133a60318206986f176c2cb8ce5299d224617783df082d223e2d392689023054404390a68e9b05141b7816a8e23409479d82951f291bde4498ce88d1310f49944409986e46842048ea4895b04349e384eb0bf61304298876101451246332910a863b18e438842758d224ff2052c4cb0902114a00ad2c1095a005438780a504ea0c742488665040a1a243328341069a38e43c39131005a18dc74d8e990996081c00980571b1a120422988190fa22044a8286d5051639ac86e8e9e89230c7413a8e530e1e38cc6a1868b08f21bdc732888f111a396c32184910d0e0d0c08f874c911f0a2c14f8e5708520e1c1c7920d06251bde345864124b21bdc34386630b421c62446c637005a542c408431d863a398415c949e8fdb18fc14586bc8e23152488c888d0e211a2633282d71a950c76332912d1d3a0b5e1a0820484eb384470583412845029696084ad002a1c3c0528e091c1609d48968e1a84eb44a469e86650d1218dca118347040e015c0318d8300521e1c8988e171c2a1204265845310321f4436a8e1d0d0e183c36884f30b9a07943b7828b085e0c32052d2c1095a00543878275014a1994899412d9bbe38fc16b8e34814b04b48948665022e074418e8d5d1c9637d43449131005a18dc76d843d0f0e3b9426594031b3a011c2408453102620643de877b0fa2029405388111cf60a2c140820507220cb43f5478789261a2a18ec12d2252199408b8205040e5084196834d0026015ca6a87ed0f7a1e1c3e5831d111e204414582850c1e1a1a447cd411b0a44c401393c3025d0c763788117111e54146ef8e3f05ae0c72447ce3511222044737828b08520c32344c579069a1a2218ecddf1c7e38d4348831c8ddf354c2c3412d825a18ae3328686874f1fbc75b8393073a39ba096c6650c56190c320863f1db23bcc0968e46863b029c1ce827b0fd20c7a096c549005e045c1028207065a015ca6a8d9b0fda1ef440c87870f961154096807129a509d69608015111e395c13a8e61056e527a13ac015258212b44478e5708521c3c719831520d639943208387071e0cb40b0815306c20c74a828e4f074e09d218ec02d022e1f2c3e787bd0f5a0c7409686ef0a8a1c62835d2c1002a1c3c719802d111e395c214811720d61f2c3e787bd0f5a5354196838d02c2528a835c70f1c66223c72b842910220a2c186488f8e1e38cc016868b08f2223c31586430c8218fc72d8e651cc21524448931508a9224614f8810911f350c4478e67085e0e3c345868702a616a4239488faa120e1a3f7c393072e39c213cc69104f11d3630c8326802b4b0400a870f8c8a00f48864689912208240308586802b383c71b802d1ca219946a484ad25820054196834d068244c473f8e87022e18f43878e910c821a2423c84931d1244d474684cb08a6204c3de831d0dde1c52387c63d022e00b42a486f129aa1fb43f787bd10321e2c3e5906b08aa1c3c0f284790d721a2431f8e8c802b383c01686651a920d8c3378891282208241c58d8b002a01840b085b30b0e44c434485a70b463a1c308862b0c8218fc1938e911d1a39fc2a4888f1922324c6268c770e9a1c8c2408d54895b4b0433084ad069e0812a85c7d10a9255f2256d2c11c163944a858d87004e198489a8e610b0215dc345868708f218ac32286430c8238cc72d84ad1cca152422a88190fa22044145829f1cae0434a86c4290625542e9608e5102120c44a84c42f1ccd4b0612c82471ca10b2e1658e8f258237ca165c2cb059e0b7c72842cb9bca0b2c6f05505852a2042a7ec0130016027aa7dce83041e395aa78c0130016026a096c1170259539e251868aa9ab1bc418e54d38c7600b40f153e78c62078a0fbc33127cd000e0fb800304ed53467628ed3083e3a4aa67c36723d54e561b39394a98f035c0a581baa3ab166c8ea54bd81da01b4aac54b582fe52be02984c0a71714a49c5530183024c040be48858e562212a55c1392731223e08b85490de204b4447870ea947045c0955499803e00440645495803a003c06454938c9a)))) (q (q (ReplayFast.packedGroup 6 0x131408380870eee169c4478531104a22d419683690e4627c47f68c95026e04944ed88a9191e48d48fc90b32332318c3b28763298a1b2c0d595570982028c6b48d7d072e35e24f8c88f020e22d4391836909f61a6c19b888f0eee021c08384c50bde014441288b50a62287419682e11fda04944f888a9191242cc41694c493e31ac41b482e1163a48d48fc83db29760f0c62e49db8bba3d1a45ac087020e131441285ef00a20b8445a8a1d13b62c740c990b303c2302406594b7197d276e5ad9245198922d62f78051116a2c8c0c981e118a522d62c783370eee041c2628825111e14c43588707116a48d40c981e11fda049495f8741188522d619b8777010e131444785310bde01444ed8b10904b17bc028814f02a62c440a7888f0bde014427d8b1d0e460da40a78b230d3717743588ab50e0e400c44b44c5810e0434447440996562ca459887070989041e043888f066e1ddc34d81070812053c8594409881231ba34dc3370eee31bc2f78337111e1ddc043869b0a4a209445a805113b63fb40a78b1493b74dac18848b5866e1ddc6334825824a04e46378c6718e2014445a8825168233f4358923511ee1d0466748b593b62874358923511ee1d04517482585c220940a790b317e620b606594b6904b014458a469b8b4e0cdc3bb888f0bca14c449e848d066e1ddc44784fb18de17bc34d80b3055633d42628c668eb71a2c12c825b02f91a6e6778051167902ce37f94df1f1d02360a781c0810f02cc0468087066e1ddc271ca1505e22fca246c19323f2053c0e080df0ec61d7c0df80e12942150c8b58025006605fa059c08d010e0cdc3bb85a70bca223c49e80b328d2223c29484fb081233e46858cf119fe1ac42f084b908d60aac681858d0896209436d882c88130bcc58a408d810e02340cbc301091902360468087018a05ce1778bb281d30bcc5ff40b3832647e48ee875f23fd023617b808785562c04581808d02e602cc04380b1098e188c8b54087811a06941558b01066e1ddc04385e51a7e06ac7c7875f0e8e47e4204838113e23e3a059c173011a06ac0d28133026e04942d382ab16022c0c19b87771f1e021c2f2888f002605440428185070202cc0748de5216622a46a4875b0ba6138c03187450e8e1d7414487331cd23d347e282d5298a4b32074c05f21f102ce0428151030a0e0400985c70b9a3ce426386a709c61a6c1dc91f90eea1604059810101d102ce03282470e6602ca0b9c08d0356069409981370b4e0aac5808b03066e1ddc7c780870bca223c0b98151010a11dc0c283811a92161c271947923f24da44f8417385562c0444785290a4a023458183370eee3e3c04385e502e622d48b580bf1ad905ce0d581771e3a40ac204916b0eca1d7c05584f90af602b2046c5a705562c0458183370eee1c5c04385e5111e05cc0bf8181011a0264049825104ba2c9495c853125121b0406494950ca6065c05881b1232602b42bd8541232d2c962d381730302021c0bf825d0126026497d83370bca223c05f85311c4a2c9427384eb09d235d40c980e29aeb06c43ad86c51ae235d43698d729c4b066499f4b2582e642cc04385a7066e0aac580818107021ddc7c7840513e105ce1558b01066e1ddc7c7814f02a62c9404382ab16022c0c0b980c71adb1b049154173829a169c97d85e51fd23e5430a81d30c4605cc8158175116905ce2bf85e5015a223ca34852501921aec0b981a9058133d667a80511685138e3b1875f0b0e02b42e984e3098e1a9c30786170c46187c012832700be42bc80a4d3f9a92174a5bdd021164528de4ed8051146d2c963af874713e12c0ea30895c96031c5c74848a9962222a45918b212b2a2c724f8ce850e671ccc4468b2507be2c02446c3dd07c62c0a442c75d015a3ce42e940b39f823f143698fc2810f021c19b87770b4e1794447920f026e04cc09c871701660e1c0c281a5035622143af909508123e3c7d78fc71f4e0cbc62248858afe47fc7ca80ad0ba618540e981d70c464dcc35d82c1254505ce2bf91ff1f2a02b42e98623098d01d640d879b00e902ce19b87770b4e021c90781370166439c09981d302e6521c05f911a82e70cdc3bb85a7010e483c09b80b321ce04cc44780bf13e2031429884771a92267a059c0b30d163a2c3459563170231ec33d8e8a8167169c19b8777010e483c09c8717026e17944479469016606946a4943b0e56054c4cf84730926123c23a8173003a02fc05686c10ca646b20b9d255019218540eb9103058102ce2d38087066e1ddc0d5920e810f0cdc3bb85a7111e536c0b98125110a11e4a348495093a14948a08717010e4604a5781e71bca1b1405981530e56267c6b68d771aca35cc9e286b5111902ce0f38717024a3fb41c3814f16f62c445918b21163a2ba458a83650e0e445a043c5a702e6049444788850a4a023c043849528d20cdca6d87770b9617440cb8193032a02cc4f88de5133e3fb41c38b7b11e223cc8124b7ba7922dea449c0510b6d2216019888f0216027c0b981250b4e4c0419b8777070e3524442417382e634fc2f285a711264b4a69fce0f0e2e3a440b9888f29b605dc7458e810e621a7e5c0867b18f505ce44783370eee169c24a849d249e1c5c34f8e910b963e3c707817302ee069c891469f8b4e223c24e924f0a4a021c24a908f066e536c2f2901b1a7e) (ReplayFast.packedGroup 6 0x23c4a5814f21660d944a48bf92306286c8fc83fb18d20bb409c8c89026e31d406583db268a21a440787a51412019c98290a6826f023c09b836502723224092927b18fd04de0a791b106ca04e426e936510d2203c0a790b30196217441b93df026e326c4a2895d246a0d948fc83db23062ffc6378c6114420f0c19ec2ed082d04de1b2813909ba4d94434880f0a0a11e48fc83db07f648d4922833d18e225844b29183026d0cf61b28139024a498c6358bfb0cce0cf462e4365829e46c41b2452f89fe31ca26ec5d70b750d960a790b301960d940478c69010e31b49228fed18ca137441b885d0a0a4cb463844dda7be319a1b2c14f23f213741b285d5011e053c8598c771282250c2d192f529690d9629784dd0b26053c1b28c7a8b2747e42eb85930f0e31cc63e924509fe1c1c6548ac9188d1e1e0a785d588063fb22c9c08f029e0d9463a44dd8a5e164c047814f2166032c3c385d50bce207459585f310ba20dc59a923509b92cd664693df19092cae282851118fd13762c984790be6217c8b18b2b1b56429426e8c8e965731643bf8c86903b179c23c8c931912320464a850510391e1e297808f029e42cc8fc83db032606c43c380ed0a3e1304029817d02fe0d8c2d192451656324c5fd8ca118992cae1df83db22fd1e1e8fc84030a5e023c0a790b30f0e286c2608a2114221414029872306d205fc2d18a1d0bae41ac3734787832606c4062923507b114be0478087029e064c4ac8955192e48d49228fed189e31e43918369165606c42978a1f0d1a031491e9193293a4ee430f83248a5f064c0438c97029e49147f68c79189e1c8c1b48b2b036242cc0558bfd011e322c07682ed0a121e1c260800925f6168c2978c9118f2320c06492ef08960ad47e44b2b8b3217542f38c831932410c64847879fda31e464b838728162dfca3d949b25da3d6433e87871eb527ae64b9481276e564a43cc96112ca45aa09bc137144516ee2ed8c94811f540c922808f10f2053c85989eb01be1f0449e916b1fd9023e43c814f216627ac06f87c1010e101c047895522d60d969228fec811f101c43c85a9029e42cc4f580df0f8247e40c9836522d645540bf808f004a527419f8fec86cb101c43c85a9029e42cc06e88c112464914499836516562cd40bf8139129e175c2dd936e966b05dc7f64b2b83aa16a40c28e55013207c448343658b520d8c1b281850132241a43cc14f216603744f5808723f20f6c43c89551282230449183fb248a147c49e893305da30a44ad49eb810e47e42218959249e0fec4ae923512ca2c0c49f89eb127521e6922923523f20fec0a790b301be1f048b58b35248a48d48fc83fb029e42cc06e8cbf0bb621e450a8c65188a31bc05985930a3e1c8c381836322aa168c63590a518cd21e62ed814f21660374065887917fe288463d851f165532fe1fd8c7119360374511924507b604de63e8c01026e4bdc176917a99430bb4614c3691a52106243cc14f2166037406591f907b630a45098a1107861d04391836910f21bfca6f906a9853176c40f8869101e30a41768b2b23ce1062614cbf117de30261b491ea966b053c85980dd010e47e41ed8c7917fa287c6368c5f189e325c64c859905da0f0c39183690826202442787370dfe537c9db4b2b85da2ca2543d0b30032007c07348519ae635ac3a78d76903b13746448c7708d616640438c9127a6217442f8861106e458c427889b103a564c3638c5d23ca313226ec5e10e0e322463b84b908d6013c810814f2166032c26e883710ba4d9404393b6903b2a1c40e8c809083210441b88508913474420087471a8505a6903816682c71224092816702d21cc40b14b299f4a17da350c6a1098d2c968de90c09603063c3e44a2f9f02061242dc64f21fa0eca24bc587092e06121abc1d903aa0d5a317c62f2125196e0cf874708020ee2001c65b0d260b5400146078faa1f7486b860710b527c628985011851276e102940d29d122a631f86ba905b0f0c44847c182a24aea262d2290be9123633c9238820f0f7c5d940a387860f1c5ec4087814632142468b2119360cdc2628a21020e021c17087770bca223c1878bff234631843e081391c49123605185a71936256c19b84c51442021c17087770bca223c91a91f91a7a123480a8bff105a323243dc6b51de51f0627d8c93190a326c358887b191a149463d844b257a1f0443f92730d8e4794628922117fd21ee06994b717fd20961e18c9a85573b343698ece837f2c8c1e18b128147102405181bf246a2c620dfc825055606fa412c409014613140838369163234f462441bf904a10240518107010e0b840df83c3163232048fc87070bbe0f6c8559188837f209420480a3098a021c19b87770b4e2cd466e8d3d062232840df872310f520960518c868813013c083413786d2314a051c2ab066e17bc02884c5020e021c44787770b4e17940518525104a04dc188435d962e112c58e41378e2e0c3c09b875b1c4a06fc1ae815320261ccc81090bb20510d760bf8257030106fe0a7915504ae05fa09bc71709f6049409b835d23f2053c24690b30ebe06fc30a86230d76253c38386b11afd0d764548408826f04cc09b81530e5650ec1c0835d030a021405f8024916b150419448a9865a22a2412c88f01460cdc2f780510b4e17944b0848d1645028e19b85ef00a2)) (q (ReplayFast.packedGroup 6 0xdc601b90e6805b005471a828b09bd0056354828b14360a6c14a8e69002a3624084802d0852078e12b830a826301540ba809a805b076c662829b052a39a400a8d890c6e1aa46548a1b051634f449a802d021200cc0f1402d852a1aa431b829b1cd200546c481db198a34f43398e75021200b423286df185100b614a86a9143628240d78637053639a400a8d891a7a19cc73a8935005a076c667855f0a92132c22b8817103239f43d687d1085a04c4a69837118d51196232825b0942537c0504673926a04243de8a0900660a2c0648673002631fc24e878701391ef649a8109006632a450d828b03c703240d780ad0dea078c92f8e7683c700b411581e30f961ef46778d2907b239ac1c883a90fd60cbc7384d3d8d5206ac50d4cef885a39f200ac2950d52286c00a8cef10a533d61988379080e0c3a00ac29b052a39a43548a1b08520a2c00a85ad84b20c3200ac6a903b600546678029052a0a6c7348637185208b42418cf50b5a03b407f810d1bc639d402393e9014933d6354829b052a39a450d8429002a39f438b8779035650d200ac295053639a43548ca914360a2c00a8cf502c206bc0d5893502ca39b42148d3d1cf620c4614864d007e1b7c73a810d26064a8a69ec29b052a1aa450d80150d662e0c3548a1b05360a5400a81ab126a534c3e587d519ea05947368e6904b208fc6148e4f00924984196828b0d52286c14d8295002a06ac49a8e6919ea0594736842902c20e3412c8c290dbe39d4086830e802b06ac00a4cf5852a1aa450d88530c6e33d2694c3ab07b133d601f802919ea078a00ac22d0452084c73b80151cd933d63e787d10f5a1e640028479026215142304cef83b633140b2812500ce05f466ec6b3154104ae23c9492800b01e4002812a999f31fc7204cc59c760a547364cbf85163286327932e98ef206c3cd807898eb2054634c6b508a52cd671a8e47052e38f2504ce7b052a3bca2d6c6b70516282459a866f0b5a31dc73e870d18d20a5421481af03563bd495a8e1f286231d476e4c778b5a0a2c5048b350d6e0c7c50d81af035606a4216893518ee31fc01f80c901623284654cd45052a3562650d1930ba531fe76c82951ce531de1458c75806218ec1898c75041a20643e893e6926b24d47064c758cee44622d6c28b0d8216b2634d1d91cf929362a48edc8b5b32145108a09166a1adc1708a1b077e31a464b85d90a3217dc42f8869105e458c3d280fb0d6a16b42698757149931a60d583bf190a0b8494f8c930d6a146c70d8ee11dea15242168ed9257a31bc9778807083612741b1954f02fa2a7a526c63b090608b452687cf0fa60aec42a870b0c1219fa59ac31f143630a40d78b34985339dc14a8ee8966b0a2c50d81ab14121adc614855f166a0a547068e730d6a4f12614c64316552cd670d863b05c2157c76c86730a92366c59a8259002a084c5be4b35aaa605f454d4b2b807e118c87784669437286c14f906c943739e41498ebe94130a2c73d82952ae9252612b8177071d214e0d58e0c8f633bcc9748ee88f173bec386ceef0e623ad235bc31f04dd19ce2a4802f00660324009867329a60834a7e94f108f2058488c91e9026119ce2a4802f0f9e1f443d68819026244640b0863988f2027218fc28b0d8109be14586b71292356473c81cf051e0a3475f8e47035606bc01e8e1b254603249d7801b01563bcca728a091be24b7c74e8ed9022e1bc421e86390a9200bc50e812f01de1ea43d88d9b0f7a206c3c5941d063e44643868ee904de19cc429494985160a7414d82911c6a39bc6a2803d035606bc0648e0d2546006c9d794e51cf618cc5048e6b12921ae49978c810ca215247394a098756253e37d832892933834a728e7b14364b7c73946b7851639a47468d49052a0a5c71b8e83007a06ac0d780c91c1e4a8c00d8949129e1adc5044a1b8a9200bc4f54a09807a4cbc9d786110ca23a447438549005e27ac73f83ab065127ae08b86f1222125260d5828b0d7225224a7c1ab1293383c01e932f275e194474894e5278a3a1a06dc1430b3a0dd433b852100da036c8ea49458e4656224a0c06d06ea148433b84191012209c8de848b89164752491c68d247921e62c7870723d61e3cac94841828a1be240ed20708211e1e96984608ccf18f422a93150395164e02e80e68a5f00cc04e441790824d321b2ce85085a3ada1afd2750b0d04de1bf872b06bd02ce0a78087011e02cc8d88c6c8167023c04383650272049464c9245189e02cc44b89ea81673244851873d192d023e1b2813923f20f6c09b808f2a0648d42c980b318ca2fd44a08c770a5e315c8c19345142e21a4176880f082e0f0c63e40b38b26023c1b28139024a02cc5fd89232306280428685d5a0ee16eea628bfe8167164c91a950306ca04e409280b3002e007449e894f10f224e41e18741277e256a2c9d2452a060d9409c81250032007c4a9893f12ba24dc43c858b0e460da49bc40b3aa06023c1b28139029e42cc06591f907b6460c0598c6b143a0bb42868593107e21a49f840b386ca460c04780b30b7613fc50c45bb86ca04949a2885f21464d648c180b3027241aa059d503029e47e41ed90b30196023c286934510d216ec1b2812510be428c05993588b770bb42c9c7a5101e106407c836300ce429a047c08f06ca252c4a491831436164c28c8c7e8b27) (q (ReplayFast.packedGroup 6 0x4ebc76d81ab1c2a50fc76b8731055e36540be8165153d045e0168005052e0a2c4338eb880ef00b40028291052e0054354828b00ee2cd475c8e830496439203bc077265e079c328909a80ef01dc6a086df1c8606bc0d486d31c9a221472440a58b0e0d3caa5407780ee02947228e411c6e019c08b8259085206ac3ad849f241d045e2148830814b078c4338e86805b001414880150516119401680a5022e078c3198e8a83c7092c0f341179c6e391421485ac814b07e4033802d08ca00141488015051609bc71b8cc51c8a0aec704817d02ca045c71982432252377c03a8e43021a078a03ac047005618d424080a501e201d208bce0902ca0a4471b802b0c6a112421e8049043a045c721848118ee029208bce0902ca043408b8e3903ee4f0c13641f78c8243f208bc21d02ca045c0fb87f7051633d20fbc1cf1bbe44a4719821d03ed0aee0d58464839f073c05380470ef509be0fc802d08ca09bc0d5828b007a4ebc7768ead00ce112470c817d02ca1524136c26d153509be145863283f300b4232800505220a2c0fc826f1b1650fc6cc426f851650741578e8a83f300546c28015005a3914145800508ca0a4471b825b0212078e11f831280ef078c71b8d850852095ca14402d88ca00141488015051600b4241847f035607e403b81e383ce092c1288d8a80ef38dc6c2842900ee078a0fcc02d090611940028291002a07e47048d83055e383a0fcc015000a07e4016846508fe120c14582911c6e01dc3d641f9805a11fc24184650892001414886a9197e07e42a482bb1b163a24085826e857707e41578d8f0e62324c136c1af0abd07e674882af1b3901de084810d1b2d00b6232800505220054016807703ce38da03bc02d08ca079c016866f08ca11240028015051601dc71981f91bbe09b416d812d1c92107ca06830b068e04240868cc51b0a390c257823527dd09b633782bb040e19a413642bb8892002400980570192043472184af0996309a136c6d31c9108fe2168e4c83f302ac07f87c706160fdca054077800a1a4414881cf002a196403b823f1b0a088431784df21ae09b416881f8847f01dc00a8005005a11941458109047e543471d423f80661964145821f0c5e435c95c8dde80ef0054232802f0f5d00b62328005002a00b4015802f0f5e01dc148824d063101de14882bb1b1500b60028291002a0a2c03b86090cb200b471b8e51007a08e411d93af1d020b4c6c5402d80ee1964304801505161a240168015000a0a442328077073619643448047041a18d4719823f198a31a440d879b00f205943d7439b8caa19641cd86890e42377c7198e4901fe017426084eb0dbe390a390c6590c120a2c016c24b046e395401e93af005a39921cdc6590c120a2c71b82bb1ca200f418c8239275e3a04169c02d1d2101de1068465000a0a4400a828b00ee0b4c1cd8e370576394401e831904724ebc7408e910e6233940d58e0e873701dc169828b073608dc6f0803d0e150e6e00a807708ca0a2c6ef80ff0f5901de106862f08ca18d421e80050522073c00a80a721ae01dc438887310ea20543cc845507361a2402380790ef6049c39082370f5f06ac70447218356382a1cdc20d000a0a4400a8e371ca21adc11d80ed0736362a03bc20d0c6a0a2c33f86b508a6206c3cd80771c6e394401e8239275e3a043988e9080ef0834344804700ee03b439087ad9c9a10b41874721849608dc72a8731007a4ebc73246898d12361c11b8d848d1309041268e328c5f18d463a87d685a70b4c26f8465000a0a4400a828b063218bc15dc28b1c6e00dc12893af1d0206ac74882bb1c1d0b4e1068465000a1a4414881cf002a0a2c13682d305aa0b440fc83190d12093471f8109083e0c3a344d46f1d0918be1268ddf0066042495c4319851636146c5824b007a363c9d781ab1b3a360c15dc731057507e60fc8873102a1ad431741f9809218d421e867f0dbe1ad431786891026206c39087d50ef61e6c0fc807900ee051418c836f01ee0ce43f987a088cb00141488297002a1aa41458b351d0600f4232824d049e08dc6c88ebd1cae137c1698de90e1702ac07f80c889bf120c01586b510ad119635480150ce62cd218ec28b21cd0aee01786b3063900b63988635005631a440b82bb0d661c2a002c015051638d40168e6d000a39bc01e829d21d239a2002c02d1cda137c73980151c6a079c128824b1b120014429402d89be00b400a8e3505160d8c23290e703d2010401b86451c1a3624a258e77046a05945334465802a38d465f80151c6a1194737829d1cd2093c73b8e7b0e9e1cc464d4465841a137c73980151c6a0a2c2328cbf287e0abc11b8e7b1cee362472787310cb233944294465802a38d41458e69265e191423244df802a38d422bc28b10cd00b600a8e35051600b44338e72805b005471a802d08ae1eb4125824f1cee137c7378d89090632fc73d874f18f9137e6c484830356137a3d6c0151c6a19ce1458f2689bf38346c48e6d02fa059454a4457802a38d4145803d21ce39a414e8e6f0356005471a802d1b12383400287af1ce50016013820d0516005471a8e6908ae205c40d87ad0f36137c7368165000a120c73b86338c8a4cba26fc25308cb1b8473b4457804e0a2c00a8e35007a4ebc73d86332232120c88a8e76805b005471a828b283a39dc01686e11cd1) (ReplayFast.packedGroup 6 0x63c1f087f506020f0c901897285570cec6d68507127e0044011801f00320aac47a897128aa1e6c46388dd060225b41ba92f912e50aae49f85071b5a0cec21d80ed07ba0da439185eb0602202442791bd08da0aac4d98813156a1624a2789aa85570da42d291690f36179496886210c261d743af86bb1d4e3a1415587e7071911b6221844511fe169404388d70f4e1c8429d443b8876201c8b1846d0e5a2352236d455134620d44d9443b98120da440d88bd28aa26ca19dcdad0a0e24fc4a580110046007c00c8595102a10ec285833b0f3617e442e8869101e11b440b88f511720c0425fc369083111b607583e125aa4994463433b8a1616542fc8869101e0cec2368375097e25cc1ee85eb8602106225fc3c30bb64812236c8dd181223aa21dc8151b5a24fc283894b01da0bcc40e833b0a16519219dc47906761fac41e433b90be458c21d85d70e7623ac4b983750bae14e4434880f10c246f4427885d0fe216542f5872307ba1e9c0a2853b272a21348bf841906760ce4119846d073212fc3be483d92de239461b89ae90734f4c9a289a0903b02cc47948178022008c00f801907b60f748fc88f4902b141c40a881711d636b42ca893f1296142c2fc885d01d60dd48ca8dad0b2a24fc4a5850b0bf221a4407924511de206e1ef918a902f36b449f8507009e0f0c3a0844322a61bfc38387f7248a23f240ac53f088a16a44cf48138e46110c6048809109e564c55a86ff13561fde2d088a28e43019c952460b87ba1d6a301c8ff0a1301444d1450792ba18943098507127e1de428487132a36180c84f89b328a626aa301c6250c26141c49f87790a121c4ca8d8603133a19dc581905e8c07252c49f85070a12142c68a83c30bb617cc42f886922c6203c8c487070e4114264a585091362266c4db850b265a217c8b18835134914262f3850928a2236a284c5e706ea25643c2894286531d042f584b90651141e4a1893f129611ac28486030f8e141c3fb82f30cee241447e860b11f51fde2f589b7120226b44d287410bc220d40c7948a8fe7188430986ba8c07179496887f30fee1d7c08086028fef41ec2bc810124d114262f2801f0032142496880e70fe742cc0e285790ebe45a2284c0870022006404e951b1296189400f861301ca1f1ca2087130fe614244808905117223f403686770e0e375a284c50911a211bc46a4509a32a1f143d18143031e0f84284806d01a6354c41c86db01f11fce31286130e26546c45b88eb11ce235c47280d311c21c1c70147ef8c26004487a86f9122d00b62ce837700591fae2d0944e8fc31c1c4c347d7831e272a3e3c59f289d1ef675b87ef1d2d1ebe0c78bd08f5b545445e43979d8a39f41cb8ea28f37053c5434799a6862872281c1430a051e5e0ad8a868eb7063c9a1472d906a2332390c89112591c2e3a385e5033247fa0f6c25503d91be650d8b348d5313eca2189928d2317242c346899f4a17ca128c2512a6519562f286028c674f848864327a1620a1430f83268c5f032c859460984be4d8413445bd86ce4e8a270c14509c116b61b3836914ed151ea6486e889df251440444e180da166c1b38b2502dd137e1ba84c18286560a245c06d0cee14848e7889d113e42fc89b848a893f0dd45e3446584223eaa22bc5e51eb90ea623584fd05de1b2cabf883d11350e6e4ea89fb00a227f2194c5bd089d05ce043817317ba05cc1948bbd17c61ac41cd845715f24e2c5ef850117661b2c17783a90dd221fc8b1883517ae10049ed4457873605cc19482f317c10e6e0b98be30d621b041948bbd13f20c049894173865205cc1cd43ab8b1e1c1c56c43a98a02032ca5c8bb2873729c45de946913760c043608a790d6229dc1cd924514da0da41c4938e82e70ca40b9439d81960f6c0e24173a8d21b041ce89fb177a05cc4ff9312873b1b042d285e528e651a45de830117820ea41ce8bbd17d20eac5ea924515fa09f45f643ab89720c042f285ff09f60d9c20c8807101220bc5f691bd109e051437c9083286e2fac2a3854909a10ea62f28bc1177a17bc1ed83a917da014457e8193248a07140e18bd50afe16141ee8bdb0e8e13bc97f43a9a8d22f045de83010d820e7635893128737013c5294329977e16943bb91688617166c8e141bd8286034418581bc80fb163422584fd08d601f218cce5f045638ca189c6190e5a0ca41ad430ba19e4d5a169d31b03610aee2ec92e484f720748ea426f9eb6089c7a5426d87de531a11fce33044e397a10ec2251c6507e62a1853d0b963e820fbc3472819078e0218460836b0514935412d96d64e1c9104117840a502c101861b001212d203bc44b1b9901ce06984e1110d00b6035818f036900560af804a800b0a2c3548015000a0a440168077022e350459a8e37198a39040d781ab1c1207e41ec807307524b1c0848d8502fa059466e40738d52005408b8b35051607e41ec8391000a01dc1488e37198a00b472081ab1c1206bc6a0869103c60eac96380ed021203fc6c28ddf025a011c0b28027014e09ec3f081f70f2e01ca0f1c015022e1aa459a828b000a01dc1488e37198a00b472081ab1c1200fc3488e390e16078a0fcc015022e1aa459a8005052208fc71b41e39c7e0e740f141f7841a0c320f1cddf014e38fc096832f282a09ea08bc077005a0014148811708ae3a1c754828b007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b45e941a38506068c142490b8ef21dc2482d45711324a7a43ec87d02dd204e2008812816b02d407340f3920a03cc07a8d80920b362c0788de4920318c4116906686930d242c348ff9a5e4e942c5859115c123ee3848d19162123d61988e5891df29ec5b2836b17dd23961d38e9491c7034401646958a2e1a5422748e187da2ffa46fd1132741159e0c7856691bb42843a845598c8619042ac48cf8a4628b20dec3ed037923360a991e291930dd455048c7a9661d5a45ec3df14f522e61f383df162507ce2cf81f28caf017432b48b787ce0f7c59d48b587c6306244ec02713d5226e2a188b49127185c885489186ea16b453647f98ff2089c1128d388ff334d41198d668fb71fe43ed435186a245ba446c63b03c9221e11d940690eb15fc2b981848e330d1ca0245418a8214f4320871890e72f1c3838bc290e315fc2b98109030921be2b985d290af433c9a048538a7a549a426c019003e038a41ed27b18f520e641c851b0a2e290241cca3d0a46343a415c84f237a486a40ec4c11855206e8628c96902f146c2898a16902b32542258c7c8fbf2a5c52a8051153d01e6a0c807887631cac20242778d260b549fa87df04ed0ebe1d883ae9027067c99347ff8ffe24ac17888c88fff0bbc18088bc8b2702ac08084eb0b251fde3998c04800300ac00047ef8a261fba3f3c2f10fcd1d362ce874c8ccf00c4333413782a604da3fac3e511191c6e07e8962848f091ca1046a78de6497a2e3c4470e3502de2e380b684a300dc12845b1856250fa18bc2bd062d02e605c86a685cb0bb41728bbc888311042d8420186ae080239cd5930e711fbe2c790e28fcf0354a5b47358a021cd23ddc5970f751eb628d91b88f37165c679477d81aa20aa0d1c1a329e51c862ee92808e37499c00a46a986fe10c229fc18f0bb60f0c437446588ca14fc790821b1e8114fe10a820f1f9911967b28f4f044e3c02137c26f08ca50ac10b821f1e4509be29f826f044608ac7a8453f9dfe3bf41188f0288cb083c10a84648a1b15fc0e041c38ba615fc0e140918122273428d8ad2896b075c005801f016a12d2284c63727d914167758487890e1b5c36d8ee8890f3a343698e8a88db056c955443b9df23b9c36a8ef48657184492042d98c620a4c11682d922424fb2155d1d10b0a46a2072d3cd06463a5a03ec3d326d1012e15589b2802b121c1958199088e14fc00a85e7173900564ae807d00960cac00a946112ca03945d1877c81cb0f4c0cc86210046007c1f88fa10186031414240158c4a184c38980150366252c00f801901ca11b203ec505002a14244ae404b8a0a0cac4ae894b295610ec38d804b289a518428689b31356268c48689990bc219f403e450d865652ac4ae850508761c6c025944d1a2a51841b186a91072218442787210ac510ee1958505002a06cc4ae894b003e0064072843b11aa233c46685db0b2a143425c954110be20bc9aa443b8c4a184ca55871328c210ea282c70b0655121e00a895d0a0a121c02889848a0b25742f780150c42184c3bc8487131e0bcc35d89850a664942243c015009e25721c6c5a522d1005600a893b0e162564479879b2a06257400a894b071a121c46f897707ee25a4391836f0a0a26042ed86771aa9121e1f991c10c42186c243438d92ba0e343f594608a1b143427f88cc871b1fac19583f30c4a2574309871327b60fdc4a5877d09fe0e34772479b91e600543cd893a8a6b14d44cb479b8bde47442c287978ef24ab23bec9a712da238c84889a08e7f0e0c970473b800a3a32396c5970b7a45f498f46bf846208ac6d1450787c64642195c93b002b00546d642ab8e0e26aa143c1431ca50056195872d002a252c28582ab0886188430985070a5a1aec14383d7123e4dfc77987f716050a1e1c88621003e031414387ee8a0f188430980c50d7e247c770432b92961cb4285832b002a141c0d9801f003203942998ded01a622dc285946510ba03ac3d787ac8e5b00544ac47218cee19e4485401585560cac2f780510eee00522dbc8e50e0e23aa00ac7c70c4a184c38985e526ea546c3c58eef002a16da29ac7071339141e19582ab0886186c309924f0a0e1c6c1c18687289a1ffc29a85ef1606224c77645358886493c15585070e360dfc1b1894b12b22c0c4a985d7126e142c5644507865606cc4a5801f00320394221924f0ffe11b658188c50877034c6fa44099f163dec14c8f0e871b007c00c810101cd0cae155832b236610ec195c8f30556007c00c83f7103a0e341fd944f038a0cac025840908620c240734409877e2c0c49b895911b62594391836f26950cae15591b10b0a0fec195873f0ee50cae309861b0d0e0aac3f983fb23620e341c880230c4a0fdc195844300220064204809b27b214d451f846d204e41147f58393123e0f5c808446d8cf2243a204c2ab0fe60e34a2783fb0722008c31283f70656188400f82890c26186c34386250e260aac062891f1f0a10ac3d8438d85560cee2bc91b085570cec6d6893f071a0aac4ac80510602102481988e285570e3407682ab0f2e23ca21dc8fb0c42189430987c7120a1c4c35d88fd0e0e556a1c6c2ab067636b4283838d0876491447f443ba8aa1e5c45c438d80a2268ca2a88cc85570cec6d68507127e252c155838d00a2268ca2a88c706d245b4a2a88d4871b034c9b880eb100a) (ReplayFast.packedGroup 6 0x9f208bc1d5022d2506180894097d3101c1c4854f1d492f5e41d8bd697c70da45884be187c62c3a584cb0901aa2d425efcc5708de2c5a244c84110124e8a0cfc19f091113a6274858697af12e45eb49f9888a111c4fc4bdd87c206da5edd5a729492f5e27e928a97ab1ad43588bc8959b14f4566910297a330cc65e81f1174d13ce279801495f31ac457c4ba38b361eda5cfc3e705c617b25cec3e322fd06160a8807f03090d761ae8b188cd7161c3358ce890531ad43598d2488d711ac27e88289737384c75c85491d852dae39584030ee71de43b94b639bf63ee47ba477188021dc21dec401033e0ef2110ce511d1608846c54b358e1e0b02593d1650ea52bf630c8afc8acb1594625457185de15c2592d21d0ba2078257ec61f0da12be628b86e895b34e5490393a28f6f0d9c3db9394918f0bbc35888c695930da49d14a8798763b8a2b5c56b256129e62d480951fdd29c60f88f6094db0ae477a4a5382a20612520c37f228d06f60c781bc947f1b8476f4a1b8c3a188c3684a098ade4caa4e5c595139527fe99c8fba93fb148c975433d87be0cf24afc95f26dd27ee91091871f7524fe0b8893e93f313e400a49ef85e23a424f5c0a11b8d2736908856f22f1272e7dd917d0bd5257e180895e937745f483943af81720eba4d5c187126924162f1859f2116156448249a18d6a54e24ccc615270224124cbc59f15562b34482495792ae0f4c1f98c2093271b2ca3a44f58cda13d24c0c511263125c66e282211ebd13162cb84c492b317141dd495396fe2ddc2888b78881310244ac829312a525664ac8f3492df0e0c9714969818202542d492570e3a53724b1cf91059e37e24acc409051e3c824a9cf8b051a3eca4a5c94b12a60a4c14c8e6892a738dc1478e34929738f4737828d1d0524fea95893f2b363ef249fd39b051e3ca2278c445088e13c400a49359cb624d449f828f053a3c4a49fcf25052e3c1249ace5b276a0a7c7bf443fa0123a4a148c291087d1e260028eae887f10fc78d47298e521e2247ad0e719b224d2269c5130896134a3ecc00510b61f64746485b800a39e23ecc28d1c8d0a0e2ca85f283df0a0c140860f03dd1e263c48f1e8523511c78482911e611e267e182951eed1ca63948f3d051a3e5a394c2911e191c8611e90f2887f51147b9436589721c820efcef5085a3a3203ec3f50fb23b3403e8eb707a2482a03ec3f506ca08343ec8ecd087e0efc39483f503be38fca7b807c83bf0fd40ef83d31d6d1ca6768874f01022f241e5c0b50861077e1fa87d91d9a18dc1b2820d087e077a1b2c3f50fb23b343c48e8506ca1b847654365887e0fd41b28e3f0f123a1442d8b6307a23adc3ec8ecd080e0e4439486430c823b1c76881cb0e9e0f2a42dc20f044e089442d478987ea0d9471f843f0f1210bc75388f5016a2d8a47ac22b042208a442dcecb1cb2500c6c9436590b60ac442d878907ea0b841b287d91d9a10fc5e4874f127d216e21f83f51d0a216c753843107a22d8c87982311d95216e1fa885b08563b4a42dc3f51d0a1f647668eb711ea216c49fd1091da1216e1fa8eb71d0a1f6476688f51da20aa442d48f58e9e2e0c472c2eb18011f661fa86c10fb20af471f47d98d821e241fa83d111ca3b2c31f88f508620204394c3f50d0e1f6439492fe91eb02d4217912d1d4e084472c48e587ea1b041e88eb7087e23942178e85044e18c40efc4070722077a472cea7086208ac05a443f91ca0fd421f81291d9923961fa8e3f11ca39c4146829306ca1e22472c3f5087e05c4766443f85160fd400288e511ea38fc14f83650cda10fa47ac00505161ef2472c00505160a6c71f87bd815e0a14307932e8f130fd4769476f83320ee209bc3f9026d06e61f681b886331dbc18c8e548edf1dbc75682111c891dbe10a821f1c751d16291934720e50f262918fa520e5077e1e481de872f0a9406143078b924e72072c5230dd902d605a83f501ca02d4183830305c20f6c4f38b6516e62ba40c780d1072e1e2209ec15f066e04f21cbc51b16f10c4e06f909c81cb0fec05ac397060e0c0c1708313085a03944f38b650e8a2ba49e69145033e4f6c8b8918d14ce032c23d857902b202d45cf8b7f0a4641cc43487a501f24d5c0338b770e8e0aac8bb84eb0656459a3a2c30316ca0c1c4f380e5062610b41cb82e116f22e0c358851b173e2dfc5c085951f6a0aec36391e516e111ee1d9911f07710e9e291851713dd03961898397060e0c0c07241c78f7a0e9c47283951cd503964f38b65120e2dcc23d81c716e21d1457481171d4e23d407241c788f62dcc5b281c715d21d163bb8b7f1702148c0dc447b96e62d941f483ed16e2071c574446d8a464e320dcc0d1031e06e48c3946486270e5c1eb8432838f4f340ad81c708da0c4c8854397928a108c217842906060e5c1bf8ec508f61d1c4ed893e88f711ec751839316e50e5e181838b060610a4217842312961cac3b785c30ba21d143a180bf03620a2498d839716e5252e89e838a928b10bc7fd493f86062d94211842f1da6399c16882a51cf924d6045817c925b1c8c9be47698b9a1da427c492b925608a41178f2292573eac1128f2e922f176c41a851725e5243e22888ac921b03740e24891829e05fa3f7cb9b0fdd1fde36a86dd1d191cce39987f711220fa41f78b329123327459345ad9122)) (q (ReplayFast.packedGroup 6 0x2c546a286c507aa31da362c6c516652cf659e8b4708d22d0a3a1cd4518dd0ad63bb82bf06c6036c15a8743248a28da63bcbbd06c6312c36081ab2aa5140e2f0818f0a0530a652a8051152d2fb6624805116212f7e50c805113ad2b860288b2294b3169c97e4a379fce41e23a1c5a725ad0afe15f94691aea021c3bb80db0e8649141c48a988e87036c3bb82bf0e2e3e3c1df8c7f14761ac43a183d52ae91d0e5998c6f0e8251a41798b3d17be2d0a362cb4719e233fc0a187d718450d2656182f314b10afe3bb80db18e20ad49228193010e1ddc2f280db07122a642cf8acd18523aba15ac0db0eee0ad45f6874707aa06ac15f859f25910afe5de86b31f1e1c5c3628ef2856b1ddc06d85ef146e036c3bb81a917da06ac2f283d9057e0ad405f80c70692167c9a7929f2a3a51cc89d8743098e214a1a4c5ef010e333c2f28f8f0e2e0d242d285ff1de63a446ae86d7110a3bda1a4c7171f1e0d242308ae118ed2fb62f78ba097cf354c63743499a8a2fb41a48cf097432e846854bdf8cee32746a04bdba4ea41ea57dcd8b1d1608b471b4a3b99f20bcc59f4a37946e28ea54ccf8f255d1e36290867700da1e348e7490fa5364f6a0dbc6b305ee36840db85af236d133e358916317b6133a440c70719010d7635886b315f6013c5f340db81b6220404394690bca0efc1ae8a9f152e232454a8513032607849c580b70cee4eec54c8a7b29962a421aec4070bca360ca3485e506ba2f9445a8bdf274e0dd4234851316262c7441a859f121d0d761ea920b0d8251a46ba92ef0e2e36241ae8957207d3626a34840705e631ec642926d1925360e05b8d81818a0f626bfca1308de275a6b3cb2117ba318245acc5908de2c62440c40701b6021c1df88b51ace064c0f083892776101c1ec83bf097a284c50c8a11110247aa6bcc7171b1e3acc868906b0e0e49fa6b3c8c917ca013c1ba89d716322c4c440884897cb32145908be518c122d64508087116a232652a804f153d22d61ea920b080e021c3608d591b3606642f288b50b4a17fc0d588852aa647941c448b5a1a2013c4eb806d162d1c969b390d90b3e1f1c29e929f2a3a50d405f93810e4a123c1af48a18bca02da267c82f22c6133a440d485100d036e04380da90f70a2c1ec40db81b6326a1a4c06d1b35070e1a58348833f220437640db8bca232455080db248a067ca3480b710f6314a05bc1930e8e100415581c3016e071243dc3bf18fa28e4450880f0912104c1778c0089130f7445a419f880e036c922838911922a842f2887b1aea101c2f2853d033e0f6492285a5097a28b42448a0e90f7101c9228389119235340cf840707b21c5c1c488c91d6641ac25ec301056a3a0206dc4071ace2a8406d83bf1542179425e853d26ce21ec3a383d5254521ee46485ef164601448a48ce2897b23241df8aa10e2e35e41ea8bc90d8212f45aa8b7b10f512f62f78051028612f26becad700a2299206dca231646036c63e4d7998c61cbc5914bdd82862f7263bcc77207d35de6c58e8709063a2a6bac1ab269d35ce0a9919c9adb2c8c0288c869ad717846404d6986ba3b6a6b3c2f3164535560028ef29aa72c546a2c05118cd350e2f2907b0af217fa6a0c5df2b0d2e865d08b48999f333c52c4d3f8bca49bc2ff487d8b3a0dd40a1887c998b00146cd406f998a01ac0378ace998b290c03889ce937333144dc4295a0723cfc14a8f9886f31f6c1bc40a5869a0292686c0fd295d0c8e2ca82ba823f047c1914cd99a1a3362279c445088e13ca69ec01326b5003600683229a7353ec71e4b6380ae05d41bf817b2a950b1e1638b629a6b0a2c1424607852a181a284c5090092506a4b1c9631d0534be23c85368c0f181c3e5850880b3015402c41e983d2439c30793829a53120441c4d2586be449a68cc52110710c3618680c50621344e79682131ead343e8fd8b0e97ab2f546404cf5a4ea42ca0e4d2750391098613086691d41258e4b18de899e70cdc1c680a080071f74001496381de3642163c963058e0b14700409f80ae00cc085809e8a6311e4298446388f2118a071c0ed01c512963518495854a4d42098d237263d02961a78586813f04c404f8495094a029228ec5230a3933be106910e99d30a2ca9e451d8a2e147451e4ac78666498252dcac714b5339654e8367189d337614580c899b34d7c68985131a392b1e5638ace974b2e945d64cbb997601446634cd580a229225eec18f17b9333e55e8051158533164e78051139132a617086ed0cf202d264ec70729992f9641a935d23292b8659f86b116912b4e5f291f51a4529865698a6100a22b825f2c6b30d622f92599ccd505e62cca63fcd0b05e62d2263bd413167d3016036859b104e46f46024c75800a3afa187c28b061d31a6134958f126901061b890e7008205f2625c6b30d6a33ea3f7c7ef269930a63588c669813122c2b795a0980b4a541854bed8d6233e25f0cbe116612f5e145828d266238f22acc5590d0d1146290845093970da44e5449389261a1218dc72306d20c6a39bc80f0b6912ee391836909761cda544cbd70f8912261ba84888f1f10543c7945c8a7f0f8429f495796f62c822dfd46b12ad07e62df81f894830fe452043bd8e8e0ef2480c0291201166601f8a8882c716640b1407b88de01ea24bc5a9092d2fae23c94bc8757177c1d5427d82c2) (q (ReplayFast.packedGroup 6 0x397410d8e889093308470848298b2e050c3c893e2902b32f45169217181d1ed61f683eb181d1ece62d85f48f5f452c60647ab97de42f45b247018cf20db47ff46719d6a3a8c1988e6684ef1b4c7e8427184e209da220c06721061c043d3862d0cde1c8c0a288bf0b2e17bc51c8671142e168450c92cf0d62145c22095a28f4331846a38c568e8b31844e68b7288f701ac17f8744864f0c9c23d474390c60bac4418af88cb710bc7b143d98a320f62155c2ab121e196a39cc38316c5027e122809e8e4b014c75246f7a77628da303c2130c0d1b260768d188d6f057471544f380a6460207ec10b01fa13cc06080bb19e91a6e2f088c689df05142774689a88625a22f6c16117d507ce2f181f281cb0bc4072456b8b4221022b2c42f1d15152e0028ecc8a9343ec29d907d1139151e2a48e868a73176c59344db8bb61b244a844cf880647e20b1c06d02c511b61ee836908290f662ec868886b34ea485093a90a32217c417854a86930bd42f64329903e45f48f042bf8dfe48ca15bc5db08da2e3a0dec231042e397a080c0051de9036e5cb8b8e80a7036c02983d71aa21c5c3608101179221cc90590628203014c1eb86c11aa21c5c06d83d3077e04040de82b7034e53b48d98d51066e17bc83589572612014463082bf15be35441c68d172612349c0a187d718710afe0c785390652323215bc0db00a60f5c6a887170d8206f415b82bf1052418a15fc0530bde46cc57081bc856f326c8d98d51172a255a0dec10100a60f5c06d81bd1aa21b0438b8d5104f62ea20dec05301b646cc1e9838d066e2d5456b8d1119c6292c0a193091a3e1f5c619410180a60f5c36080db0caa13ec6a8916907a60e342f28337056e06f415f86b9020203b41eb86b7085206ac9499552857f06f406d8053071a195427d8d51236617bc64d805112ae2d6c5a786b523e506f62f280db00a645a41e983d7071a0adc3608d510e2e46cc19b81bd04f6355215bc573030e1a94865427b99021c1c64241bd98662d5456b8d11037a338a080ca9f152a1eac54d405384f6040415b810104f6014ca3485ef06922e8417982be8693040406d827b0e2e013c4ab8efa8203036c13d805322d215e432a8101216502de40a8c8680a7014c05b82b781b60cdc64d8c6f153e0adc5f240b780a617bc5ef80b7056f1c5c06d8337227a0d241ea86c101b60cdc89e83892776482c80240b781b617bc6b68717066e0f64267805112ae2c5418086b11d220adc831405381b60cdc592838d00a60e2405b907921a2371a05bc5e5016e036c1c692ef066e014c59284db06b2153a1a4cf8f06910d661c4854706b1153e1c48a371531151e2a7854715422a3c54888791535151e2a3844b2abe28722a3c7171b7e3fd4036906a86b30e2463294c318fa35e41ac44db98e62864aaf8a96899f32146338c87116a2a5a25ec44b09fa3b5225bc5470835122e35a8a34890f387c5268efa86bb30143d0806d247d0d665688acf154a2ac453f8aca86933c6451b900a86171c1c2ef8ab506b22542082c06d0b360dd4082427b81b6057a0b3c1430615043e1b3814507ba09ea082c5211092122c33b856b1011036e06d8777020a043c043946915762af42f78ccf15864e2c55f8ac513262a0206dc10f020a17943bb80db0bde021c5628ccf138a2af40299473157e1f9c540410f820a1ddc0b382af02ce043ca348d74821f1ddc082810f02ce51a42f28d83057d0abe1798c6e82cf04143bb85ef0e8604143bb8349162a17942cf80db0a8a043c0b081050eee019c0c99245016e014c86c8acd146e0e241ec847928e61c9424e84a705160494a2b86ff22764c1c36881670d623fcc80082af06223cc4106866682cf058451b8cf902ce32aa1a4c10f020a1ddc06d8b1502c217949228053146e31bc2d285ff09f631ac6338c450e461a6a0d3c5df1ad505b63d790cf0691043e3bb8c71020b043c04381051191059e0a281610b3a05b489c8738821f12f4a348d75021e159408284bd28d2036c9448be507aa2c84360835d1b11043e3bb8565020a12f4a3485e501b6019c1df82f306ea21f429e859f19a2265c86c86f7120a13ec0878125034e141424381670eba1ecc3da85d3106e133c25b8b4b09b62d4243ec71725122dec6b44105897a1ddc06d8105080236022b2cc9b01b61ddc25e83bf05e62c8c1ba8067020a0f6c20a8809237a44fc09f80fd216512f60438565137e12f42b28a20897b0efc2b2887d097a1cbc50944bd897a15944eb487d877e036c03384bd0aca0f544eb89f510f915960438565153e17bc04384bd1852159618084bd01b6019c1df85651476229c1ea8d66914f0efc06d8067097a159451d8301190a229c5e34a3b86020dd443e8849100e202442791bd227e2c64226851b099e4082453c51b01f61e7c41791630a95159618084bd01b6019c1df8c9b10fa2c8a25ec0db0bca021c02985a50bfe127405b92450eee0efc1c493bb07b212f44df8a2322ba288450c8a11075616742f08723143a56949e744bda48a4eec25e452f8aca229a029c053003214ba029c52f1a7a002400b805319e91b160688de48693143c8a842bf967a2cfa082c1c5020a350a15ad52f1541036e15a94690eee0afc06d85ef010e28dc9228a3b162a351463d85130692334429487171f1e3b921a4c087146e4914a3485ef0692) (ReplayFast.packedGroup 6 0x2dec990889722c62c742ef85b38ea21ac458c456f8bde050c028827b2649158e2f78bde8aa32c4c5b981432a264c94509442587a20bac2f7837f18510f462b18551084a0bac1be83d700160d8c1e884c596be014469143d1898a279457a907307a221842b79528898b050c05f84c50286179c3c285b30a4641cc0dc90cc8b67179c46a88d3148a4d9c39581570f7e370c97344c5946613145c945638aa21094175837d06fe274453488e911d619e417f8565017e1cac2b14551884a0bac2a8836307ae0df42d98b1f06c60f5c1be8cb50b67176c2d989d715d20f442918a088b67176c2f38143156e4f8c05f812510c206c48de80c70f0a16cc90889071212565c5bb45b391822314acb8a168aa30bac1bf8a9d06c60bac1bf837d0bb6109405f8a6711b2236c4df867905fe15442b2871f0ac70cac34585a10f7e5472212c2eb06fa0dfc1b18425154213b452790c516be330c5d744ed9646050c2769247170601ac51144ed943a2eac262d211237e41ca212c00b05d60dfc1be8363084a131427690c5163e050c5bf9325143d13b62768b7b13ae2ba41a1856f264913b62ed93e31052217c276806b16fa55745bc44ed943a557450c44c586fa0dfc1b184c506fe2a72262ca67153619e4383856320f9109663188ff15222c4c0a18425146243149928b90884b176c3a98861237a1d14509438ba0e61ff4430856b169d0bae04082eb0715108e0c783eb13fe1e62175c3d705d6537c927917302724e049bf864d018e4b0c1d3c5b321510bae06282eb074e021c62743a785d60e9c0438c96874f0bac38b800b074e1094211842f066e1c24862902e884b1c5c043838316fe2c7c50f90c505fe0fac44e43a7810e115a175c3830016031426e836305d628444638b7085d7137423d82eb1442324c7b88b2085d7137423d83630b2a1c8c1a183eb128a0bac4ff8a22868713744eb8b7b074d0bae391859509ba0d8c1f582eb0dce27fc83542eb884a148c50e89e705d60d0a212c4250e2e148c4f3906b1f8e0bae1758a0088f731845b98f2b1885115e59b8ceb00a2337a006c00d0c6511362268b2d07da302a226c3eb2a590fa6533837f16e10f462ca8679244e3eea1d3c5230dcd0d0e10687070cf23f949218fda84ff41cc8df89cc844f33b461f83e9199105e657d82271b0a08cc722412d85d60bfc505400b88ae09fc06283f5025a02045bf817906fe002c2f3812d14c20c8658f8143192e01448629325149105e6096808105ba002c2f385c3025a02044ed8363132e05e458589e116be2cb45a98b5905d21c8c2c786790d62146ca56417980a232ec4878c3080170fd41d3816102f20f44610819901021d1ca2c872b23ca002c8ff834306420d047d0930d03f21efc4299463294e22bc05084ed00c9080e10282030c321f321d3c12d02f20dfc5304179825a066404083d1261a46bc15282ad05520e2c16e817906472d7c69180511a650b765d28af082f352ac38b817902ee0b74a1191ed0ff2214216ec17710b251641959068825b04b413fc3f728d63c52096c2dd16460b7413f812d01020d8c8f280c50d8e2e0c2cb81f1064629420f8c14303e227146194323941e0c8c52542dd8cb609fc096808106c6516489e91e5068210bc36380c505ba2bcc4e98ae715d60e9c1788fb485bb113458689e305e201f423d82dd1ca111362ed859713ae01ac3a984c510c2049442791bd273205bc4ab844c8cb709fc2ed812d07e2066404083d106c61d1ca2c913d07720d0421793e310522adc43481250f4a03149cc82ad0552196c1d389e72a622d9232dc71700d6277c83582191cc909fe096837f04fe2a82246c59523ca1b1c191c2eb0cf24c7c28b8c5a84ff04b41bf808123ca03143638a67012209fc9b68863110612344ec427f939e26f44e485950e864f4a0f8c5d913d104b609681611e2904b6096808103e22e2c5578cbd19961764a5583630a2e1c0a0f8c12d018a0fd43a3808113b609fc4f28b0f14ca2bd45b081f129562dec90f8717085e3dba13fc08104fe2ec45b789f306462e9a13fc3f50e8e276c1c594ab18020fbc0f8865b0e2e487c835827e93d3146483749df9a72469c748427f87de29c2096c27f0259264e2ed9389217909fe211827e872f0f441cb930c84ff06641e88747077209fc24a412d818a04b244ecfc7084a3f92096c08106c60e2ca558717025a176c44e8595074e17cc430884f132627a45b391ef13dd264e3918ab516f904b62ed819907a20fd43a389db077204b41da88c78a463144381c59523de19e42f98563a29a158a1dac9050e2e28ac501906b144e264c358948d1fbd04b61da812d243e2ffa096c723025a53142918702825b1c5c0f882e9025a255c7a943b58e2e287483583b5141a231c4f143b58b161c8c55a8895113e1fc48cd82ad076a4c7c50343b583e24e847b486b113bd06d62cb9221076a06d24eccae515aa2a2c1758af8938b034423d400b803e002a424c21b1b0d002e009800b0036212244ecaf316da22745c44997975a2d74663890f1879089e57d8227044a36624c9c67905d63f624b4c06b1051243e1f781f10cb6231a46fc8df217915962b28eee920b0bac17f8a02918f0fbc0f8947e916b27640288a26914f332c620889d87de01f2335c1530e5619ac09b469faac61a7a43ecd911b3a1d3c6cd48799dbe)))) (q (q (ReplayFast.packedGroup 6 0x6e42468ab880d702d429b803907ae002c1fc8431023e0b8418186790d16045c050806b06ee3fdc6e080711071045e345803907f21cac29b83d70016031c3c39449026e451ca7c81a71a2a1c5ca75811d212a1dd43638117218a412481d8d291bad045e28e87b2816b00e41eb800b07ee1cac1fc83570862047c181830700d6045c05a85a1017e513c3df40b5834e02d413f8320822f002c01c83f907ae10c4181830700d6047c1ab872b07ee0e5c06380bf022e179c8a081b1088655ea08bc1a7016a09fc22b837d163d02d60d38a1d0e0e4c8444f919b27c60e9a035c3d700720fe408f8679001610c417083f714c202442ca91b510c6220c65486eb0d621b1c4e48a5d150a47940dc8ab2807300e48d980b5007201ac08b8a2b07ae35443bb838d14ea17b465c4117807201ac2f78bec816b00e4035811707ae021c6a88777155a0e3405a8a7519e62a9433c868b2ae1045e2f788b5145501ae01c91b300d501be4f28051149501ae01c811700de1ddc035407790ae4882035c16107ae002c1c6806b016901be01c800b07ae021c6a88777071a02d453a8cf325de1a2c380806f00ed045e01c85ef02b226e41eb8d510eee0e3405a836b14ea1a2c00581171ffe27b45214159810e00e2016c02d22e5047e00583ca80d708341b5806b13d5045e00580b514ea0dac03889ea816b002c05a84388073047c08b8039018e02fc29e83fb236207142bc85830b0a513c4ad8d248073045c64b8117193600e408b8159153e165c3a9885d01d606d4515836d165d06d601c811702b22a7c6308567164105660ac88a716c105662ed82ba822f047c01c81b507ae031c05f853d00160fec8d881c5086215e42c1858502b20c0c05a82b10572513c692811701360c6481e93810bbe5544143874f12c106d60da8b1f196a06d60da8b11036a0cac01c8343056a28b44678c0f03e206e465343438b2a1d4c43091bd10ba03ac0a183d70016284490880b508622b741a1432b836a165401c83d70016295c4e08aaf0ea629f442e80eb22962a8c1fa9007054a2b720dac11f065606d41da85e7071627921dac5e713ae16546a3875310c215ac58b41b5823e0dbc0058eb5076a0f5c01c8a2303e206d405a8e8108620f6c3b287bb1d621b6c3d343b586de16542f385db0ace1d4c55b882910ba217c4308125105e213c4209399088216843d0432b8072295401c8aa10b2a1d4c8c3832a86db1ebc65241f18ac607c405a434387b6492ca0f8c028657270c2b18091132602d218cc37706da2a3a143c9711ff9047e19580b5060600e41eb800b023e10cc1fa83fb050d047e19582a505720ac405f80c7016a0c0c01c83d703f21c5c0058427200e0a1c0c981c523624f3408b8fa12aca15e42c18585023e016c2e187750dfa423407384ad0d9e525c34592ef0d3e373c329924d0122205c8428b851e5d0a1e18c8a61089a287c22b8619163e0a1c648432b80720f5c00584310ac60fec1958a61143e0f4464b8717218a0dbc93c8fae8657137415d84dd11fe0cac51183b5056a04b4391842306850a8e35888dd263d00e601c900d05450bae64b80b305d50a8e1518c972a060baa151d503054634c415dca21164218cc62842a3aa060a8c2ca832b14460ed46438b23057630021dacb31102a329a195c4dd0b2a0cac29185f310be0ed46268b111892557462143b589ba148c2f9885f22c604b43a089ff12ae16ca195c595143a28644eb8a13263e557442f412d97e227f45894039825a02d415183d7001600e4a81832b192e18642268717218a385c7f8432baa06002c1eb8039025a02d4151831989ba0c6423d8b2118a2324c47d875a8633165426e847b0632148c2f98861109e42f43d581b916210c668358319142104b61eb800b054600e438b843107f60cac16e8619025a206c7d74039a9be00e48b9938126fe00b2195c4dd0656288c1da865b19950ed6629843107f6288c26e83b516450cae26e832b0aa2314432dc43107f62c84319c9fd17fd154619587170c6647bc2a88e908c6710c41fd832b09ba1c5c1da895715d22e1c57f43b58b2a27fc23d432ba0d6279c1da8a2106330db439188a514310a8e15183030ac50a8e2b180b5001606641eb94590e8e0fd410183b9072e0a8c834832b063118667db8c96810b021452945df9a2636f2226c44d166e113460a83ef194515be7a28fff045237622b2c05326ed158e0059482860f04dc40885a927fe0c1c3354497892e1a2a169c21f1ca101de56a8adf159e19ec03b41218c3e04841694551920a0bc45b34425963e32d464b43d199762cb21d3ccd513c106d653781b5031e1ed4550806b245a1f0c8de816f0b2e32620dacab919da329c0da8c1886fb014453088e318610bae65a8b1e805b04e49b383a68017002c05983f7273d002e01682eb06fa2e041e8802d05d6002c062837f153e35441b18c611642288464988e1050d0f4601682eb06fa0dfc1e88b611a662b945d8814306c610940628a50884b165c035879120e50f4601682eb06fa2e0401682eb06fe03141b18a9f192e176c64b8b2112d22882016c0c505d610941be8b8305d60f4421285510bca002c5118c6316460df401680d30cf20bfc2b29467191d15461bf85ef1af910961e88d5107a20bac1be8717084a4f045be442580160bac1be84250aa20f442b187410ade) (ReplayFast.packedGroup 6 0xad43bc804b060e01aa098c13115f10c1e17785950ea621a4431880f110620b45648af912f244f44b642e5809601ac2ca82e5056a13c44fc84fb0be621a44078307064221345b58ac912e50c8600a80110046007c00c80dd05e65222183c9f909e20ad43bc86130c421aec03586250e26005430d830701ba149c34282f320ca1c1c47e4307856a012c172806b0b2a13c427d85f310d2203c42f91630ef2184c31086bb0c4a1c4c1838c81106a2b244bd913d126d0c1e4fc884d0b2a13c427d85f310be458c383877f20c61ac43b8897880d7012c15a80150886188430989ad136e26942c586bb0ef2494498f86b105de217c431904122c6220c225883515f2266c4bf86c70a4e1dc403542e58bae176c4d7404b934626c402589b3056a0ade31286130e26188435d877923750ad6310800b003e0a3430986bd050a01f43128713002a0044223844523562c0c87a8f06854719dc29a428d801652620dcc7311fbd068e31286130e262c0c831419f8c0626c20b9c15900f905ae14f8f2881870fcc061415982b231d20a4c0cb272504be2c582b6820f13742fb41058d6a0002051c0051d7e39bc5eb8e8280fb2f1c03e81051772041c0598af7077e028c0a48bbd07a62f249bd8bba820b2f2403e810701660efc0518105178e2ef42ca83d328922eec43984da820f041c0518a6b17762f1c2cb812f177a2f243a9885d01d605ac5dc83f706422bda0b5cbc90146159c195412f814601f45358597178e041c5dd83bf0e5e127c1518bb907ba11b4391917f0f6e2024406878f1786049442791bd23361bfc87787a70a7617e42428bbe820f041c051807d17920f4c5de83bf14d6165c24f875310d2203c172841a820f041c535807d1792028c2cb875310d2203c1e98bbd00fa0efc1518bc7177216d45d9410780fa0f4c05182f31792176c5de83bf14d64f8c434880f093e2ed420a407d9792041c5e1812f00fa27dc489871c820f041c535816b00fa27da0b5c173122605aa0b9c5450c2618840088443002a247c35e8a79123a3b64225891a82d705ac051886b024a2f1c5e0928f29c62efa0b5c54510e501f603e80b3025d01f60b9807d056a068a03ec07d17a62bdc0b9810714ee06640519173178641f442e80eb02d501f657b8173033e2ef403e8bb907de2eca0cfcbb910462eca0b9caf71776028c2918bc703722eca0b5d221176504be535810782e6041c0cc8391025e0ffc8f2816b200e4a6c35190df051a14f40cf428d97921c5c4398df526922bda0d1c1051779067e2f381a282e72f1c0b9819f05e60a8c097419f82e62ef4083812f1176437c02789d482e7041c09783f10519041e083819f1775041e097810702e62ef2083cbbb020e04bc0518bc916020a8e9228af683a321943a94107820e2eea0e6c38904cd04be0978bb882df07340e88334825f028c5e4812f21222f1a0b5c1d903ae24643a383ba825f0a8c5de8367028a028c2cb8bc30bce04bc0c981b1024a0c1c0b5412f95ee0a8c5de8367028a028c2cb83e5250e1e6c0b7802717921d4c3e4885d031a062c075812f199a1ea40238911122a1dea183d1bd10c20c1a190d51517650a8e151832117960d0c0cfcbc90146067c580432186420d0e5e38bb906572bdc0518597236215e45e48753212221845e185e710810c8615180a31776159c5e442a397922f1c05185970ea621848de82a3024a1d345dc42a38146165c3a9885f105e4e645e190910e0e2f3c358921905450c1e3a98bc885cb27dc1728bb28547162c2eb82a282e70fdc57b40a3978a0c1c5de80a3020b2f1c0278af68147021c2f28bc900a60aec0c9924502e606c42d68125020a2f645e980a307ba2e8c53b41059792041439e93bd108a2f2c18cc8ad0efd0c1e5e28bc91aa21ddc38b88731df509a61c185a3013209a443393d9210e12bc39f95210a65067e1f68bb2820b2f0c0cf8105271600540b9847900a62664181c68d22e9041608289f6833f2f0c08285ef073635441798af6820b178c0298303020a51440cf88ed027200b49a7419f820a178c029827e820b05cc6a88a6b177a167c2f18bc906ea19dc290810506023024228874f033d0c0e2f7805117810aee02982ab88020aaa15ac3f907a60a36803866d23c9069e17081a703690a1e38882871e920a5c78b428785260a7c7d1427f82724f2a031c063014909dea3b8fe320ba1b9482941f183e23f347ea86d51fad07c60f886df0db23f720f8c2771f9d06d682386dd0dc6415a0d3c6db0dca41320acc73b051e216a08fce4d29a20a3473e4117822e0a6414f8e8c822f38dc14e8e46816f509449a40b591e223cc01240a18b2e46d2005c0c50015025e2938096810b1b2428e8a1e80d721344fc40398f2a492a005c00b00d600e41fc856480e3169c042916a80d701ac01c83f700e22c82048c0c7182501c6038806b192d01c6038806b07ae00e41fc811f144227145ff407180d600e4005807123e22a7a038c3d700720fe40058431060601ac54f94f9060e32146498125107901ae01c83f700d613141eb800b07f210c408f83030cf2024429b851d0d163fdc1bb8071018e1e1ca2480b7206102461eb803907f2047c33c800b08620c0c1ab83f700d61314183807106ee3ab46a6809128be179c9b385a10ab202fc0ab847281230ddc276407194ca2a344e88ad70122)) (q (ReplayFast.packedGroup 6 0x6a6106800b11ea06a2100c00b1e4d07fe1e2801e816f002c05b807c83cf002c37c807c834300442bf805b0342431c01241df80a6206a0ecc01117b504de01482130a1104169e683a5033502169b58161041a002c360808100fa0fe409b86a90482090c184906b010a14dc8249035209e04146e840818016482c26b81d90016077c8eb81a903ce328499780810c8a482c0ed84d703fe1ec464241ff80a60efc005851703fe080442f85f1263e02849a28595153e324c1348c7a840320bc8b192190ead07fe005807d077e07fc42f87e305420b9c60041ff8a2e002c02985f1263e4d1463e8597192a09a455041df80a6135c005920b0352079c650932f0c8a02043d88c968353135c005807d2416077c3ec8d590351077e005920b09ae076617081de8353002c1e981a881931ad43598cbc8037226c06492a30036253a0d7c6b50d66338a0d4d0e1015e06a40d7954c82cf210c0b3850b0a1e29220b3c843148e148c68e40c5800a3b82010c021127a031449c816703fe23c40d180b31266236461b8960818b076406241ff809e256a0ecc1d703b20ef20fecfa31ed60b5483041ef8346259a0b3c16712a9068e39581d503b2100c0ad836082cf014c0cf808702ce23644b0893912b60f0c23788f1248a2fa20cfc747212d059e010893c823f03fc0868d3e818b256c02788f0817f188c30a86ba816b0b0449a807c8043188c30a800b0d7a00443118021016a02fc215800f003a18543138421040210b4005807d03ae074c0ec829109b21ca41978932817f00443118021016a0314214800f003a1854313841f040202fc49940c583a60754062843f120d0316040800b016a10dc1ed81d3077e01f40eb811e817f07540ec8670813b002c03e862303ae074c30a809c816b002c03e862303ae074c30a86bd0df102763618934812f02fc03e40938bca014c9e54071818a01f2035c60d0bd1012e04a809306e21a7c3458f36803f007c63880b316464e9c64d402387aa01f200fc01f0046326464d859506fe314c1c18b830cf2488c44a87f101662c8c9d08c008047007c1c18b831936002c03e9469190e1b0434f868b18fa1ad44d0810d21a5007e0118b8312c202cc5918c01003e314c38e8c951936163c46f401fa3e232544668c7d0b1a008c5c1804b27aa05f464c801f1935012e008804b12c204cc91e404ba3e201fc0be8a59024a326464a88cd00d631f2011c01100162584184896f0126012c0998071004607f491e40718126002c433830912de012c390944b18fa1f94308860d00e2082c410931b148101c6008896f027232540928961002601c464c806ba4f6321a011c09312de0c24005807d0c12004c0d581ad220e21d44d54001865a258438e8c9501662c8c07681610722021c64c858b0c1631c4005807d0046300464d88df17060c244b7809300960004304881103fe5094634400185ce09ac1c8886703de10743908f791b5e4e440008f7c8097099c96c825e80470e0c64d8b8311be300200fc067012a31f433e8c871302112c28892b68033050c1f283671d3e333200ac14506de1522008c01f12ba0054310861b0c261aec00880190d0a012c4c1898f130a144c33b86b1208a008c82d404b8022006400f895d00960054221924f289e179c3e385792a02067c17988d7240223e2011c5290ef100660258097002900460258443249e012c3e38613003e2574025861b0ef2008ca2785a1002202143428537086a2672008c04b0886004430d8613003216242d0809d010a1a1429b904b206e374c278909f09061b1c4658991060204c2011c01f0ef2184c31086bb0096263c4c4898524a21fac29b401f803e012c3e3806b033d007e0258443249e236c035804b0bce110c0088023003e00641468861237a068c151937f0abe0494462816701690a8e8ed804a8347012ca2785a1128625741468861001601f402581a3105646f42f3844326fe157c092874d128e242449b86ab29ae24ea146c1a3103e25720d1c04b289e16844ce800b00fa2574310801f0c36184c14280050d7a1a145db406b80960ceca27404b802a012c0359309066e004400c85e50bfa0274309861b0d0a068c14682b705ca01b415a8dd9054626da172c06b002a012c2f285fd0a6a266a15ac1a3056e0a3403682b4856f01ac02583370b6e239a15ac1a3002a012c0359309066e004400c85e50bfa027402986210c26372c3a786bb1bb50a3600a804b00d64c2414688d4834701ac30986250e263bea035c7f300960054035951b28aa14942e384f10eca350a035c1a30096014c31286130e2600548ad806b056a266c4ce86b10a6a1c2c81183c312ed0ad6025806b08861c2c15a89b72ae626ba15ac1a30096014c22182b507861ac48e9900f089626b215ac97f08d225ea035c613009600548ad81a300a6189438989a700d626944c88677203a0f0c3858978851b52a446841a38096068c4c787770096005498481a3051a263a0d1c2b5056e002c03e86b30c42184c35e81a2856f1ddc02542b5856a1f844c542b5856a0adc4c242b58c26188435d804b0c4a1c4c00a8443056e0ad4358945524ee456c3ff945f04b63f7a15bc6130c421aec02586250e26002ca2d877720c50ad64c5898708d2260a025c2b50096263c4c589870e0e0adc4c2404b8096249a035c8811349012e4b282e50d8e) (q (ReplayFast.packedGroup 6 0x61200ac1f106420c9c00a82e7077e0c1c91d8869101e106c176830317e10c9e00a82e7077e0c1c190923b10d2203c20d82ed082a0f6c61b8325a33e2fba190c303077e0054631832110d2203c19e8c00864316544984307802a0b9c0f880b3060e2a44011832915410c1e0f880b305ce165455088bd03a100561738407077e0c0c00a812f05e6284c1f09149031e45fc4df837329c2287200ac01501660b9c922939f020a16541df84dd0e2e17d4759886923de1cdca624015816626fc00a8305a48a284200ac30314260b9c2ca83bf028a30dc1ee87230f6e11b43c7917f024a2014404880d0dfe287487787f1109e46f48cd8a17067224b433a80148607013c09780b305ce101c0299171273e1de475a42e783e2101c05992450ded07c6027812f825e014c17381f1216a21ea0f8c02316462c4c3a081f100a62c7c1df8b21060a454a0f8c12f00a607c458f412f85ce014c58f83d31626002c59183032892000458e812f13ad0c0e0298b1f14aa165c1e98b1300162c8c1df86b323ed07c60f88b2085cf014c58f8b190bb22c441df82e700162c540118b23162630dc52a830310be458c4a883058dfe537c4ab430380e2014c58f93a913ad0b9e0408b1905ce1ae459142e7962a2c645888053163e00841df8b2117c62c8c0f883590756275c38e8b1c83e307c46388b2315420dd417981431446560c60041f183e2232454941f1903e2174075805303e22c541798a152b3a2fcc155d221216a31120f8c04f103e21a440783bf06ea106c0f8802305c62bfa0f8c04f103e21a440783bf06ea105445c8afe836b055c0e041a783e2069c37081b483573b14a838e92820b00842f381ab0022066c08282ab07ee51c4192855f0c222caa155c1ab004200440828d808517014c6728c6c81230a2c155401b8516006a03ec09100f90aee14582ba8017002c03e42e585160c9a163c28b28650b061458ad2857b29b403e42b9966a01f215bc28b28490ad6145932e8567389403e42b185161a92156c28b26690aa6145953a854f0a2c87942a5851650ba151c28b21b90a86145920a852b0a2c9d84291851619b2146c28b21b50a1615e807c85030acc03e426f851643d2134c2a900f9099e158807c84bf0ae403e4205855a01f2063c0c700f907fe152807c83030c1403e40bd817a01f2099c133030107a614594251ee9076e043877883930f8c25f41b9804201d2016d4df249e00b4a4940038faa000a0d7c1ad2059045e08b8ebf1c7a0a6c74140118022248a0d4c011060500b6008802c812300440484187802247320c2c01106bd05f60088cf482e700440e44157802249d2099c0111f29048600885be81fb004445840d980223e02064c011294d02de0088156813b00443c940858022494a03fc0110d9901d6008916a80cb00448d2404b802242a2020c0110e91009600890ae803f0044314401380220092000c01307060002009c01300962e02009c01100960584005807d00020d8c01083e9003e1c743598b7d0e2e1c1c9de812529c61a2cab1910720b10006008809d0266008491e80b70082004c042800b00fa0a0488380011269010604e8139030a15dc2b9807f1022054400980b7010a0584005807d06120a0402084970d8203fc08681e30d3e019414a90191bfe404403a8dc8816f06ac04ec17d021202dc029809d024102de010817d01fa002c4b792f1010a012c03e801f084a2dcc5bc86ab16ed0216008804b001601f41e98199010a25bc0be930d09e64bc403f810b0212170c2189097247a0534091804124b602da042c00b010a1b04184804107a602ec0d68871030e079a05bc953081102161e98adc80030044005932f0c9e191432581d301761c748af812100fa03b404080b701b205cc0be812522d60104184808504ce017408884fb00020b1c2dd8f928003020456e800b00fa00040ff8c608003002c03e800101920a3c7c440c99faa06e47d640018102002c03e80c917aa2b4c0d79263000105ce04080d900164cbc325807d02120562090c0110b4e49a40c2810b24ad036600587bc816f002c05b866d011502de00583090081022e00586c1010205ca032c0651e860a4c7ce4065853e0a5c788404b802206a401080b70102012c170820d001603fc0868f271d8a10bc21390ff02fa00ec06c888f01761c7434481a5026606b47c0916b145e1a2c2ba8589011601940ed835b2636048487586fb10de131c27b86c70d3e007c212901d026209ea0edc205281a41fc74c41a980960434010868903b606a4106869e8117012c05b8081001605f404581ad084e15f20edc20d0d16012c010810d0d1106a6025820d001601f40d481db1e4e3d120edc1db053e42e4153905a835302dc025820d001601f4217804103520a4c14f81e9045255440b88f8683d337540b88db08353012c217800b041a010472240b78212012a045c56f011608ac1168dc6811736a4799404b8102002c025820d011602bca9182848117012c106800b03d2004402580b70042083400580af02f201fc04a808b02ee042c99991df0a861ce4232888f215233640d885c109e9012e05b837f041a002c79380b5009641fc102404b8016083479380b5293e08340058f2700fa012c42c40b7841a002c02081a908620834005820b016a02bc142860f0c2e1a1c137820507e202da105c00b0d81) (ReplayFast.packedGroup 6 0xde410f41fb807a33a4005400586420a540058407000a3abc2a58cc51cc2216c77487b10666012432c82d106f61f6c0fd4321800a554a17cd1fd061207aa172d089096a055a149ce751d760a4c72142e39c863b8414f8eba85530adc0cc82a8855f03f404942998d3a0b9a147c159055e0a6414781291c690abe7348293025238da135c015022d07a603682ae824302dc912801281874f441fb8193001604841f980c3096a0b920f1c2e3000103a67628ef5053e393206dc0b927ca02d2066c0150361027617183c104d607a2042c3c70782318a017c2ed000100661b3917a80030064500802f14f600045f980b3013900be0178bfd003228040428bf31aa22fec3bb8bf70bba18145fa844b0b22002c98489f117fe122c5fc4085805e2ff400c8a01002a0084a348bf517ee03340d48093271602145fd81e3097a2fe2066c0191402027657f93a717fd00be06d8bf300322804600923b10ba03ac04e9195186e2bfc9228bee80371b1c098401981d22ff400d800b17ee00bc838885d01d6025c0638bf3004200645f8919515fe07641ed80cd180100660748bfd00362fdc0178097018e008400c8aff02ae474200cc0e900322ff2074c5ef17ee03a41908afe85774d3493e84d283a31e74864879e81d32fdc00d800b17e603b401080b30126031c04b819714f603f40be851b07b6032c07b879f0f46458c405841906ce2fbc8b88bf1106a300200dc32515fe03a45f881d1057603b400a80210bca024c07e803b05f20fec00d830f27b90c9619381d197fa036c5f982f5064a2bfc0e88bf10a7e3002192cbfd17ee036c0598a7b0b2e2fcc0748bf1078217641a483db07ba0c92193c5ef17ee0c860288bfe857703b400a82b701d2066457f81d117fa1794154c1b100760aa20e8c0db064d03a607482bb17f903a606d8bf305ea02cc53d8bf727524f5c43480cb101e0ff41948bee813b2fc401080e915fe100404e40e981b603a2017c0db14f602cc5f98aff275200bc42e80eb199a0c82066c59703a20dd45ff402f94f600bc19585b92752217c41785190bb2033422484d0819b146492785d517f500be9d4885f105e2494490832b0b72062c066802f20e90cae06d8bf327522174075908106432fbc06d832117e50336066894c8033036c5f98bf729b221a44078861237a2174075859700320c845f7432997e60d9c20d83c71801036e5ff800b06522fc406d8c008653002c00a81990e8e0fd41dc8c01063e0a8415688530e2e52fc7794327864e03a4500432797e60c845f783e5064e22cc600432782962fcc1f28015101a21dc8a7858b14f620cc5fd4321980217bc1808407009e14fc85a8c608377005476241ab802a06aa091c4b909fe0f9c06b81230376455c2b692a68393207c8be81c886371764382416982d21062185d2a10169087e10f8ac6860f13f41b24303806222aa0a3c1d5028d09fe2f3827e85cf34d400542c58a2a0d720dbc3c7036d0afe544924a855f145401c42ab8b862562046c021032602349d6817c851703b468791fb2859080e6e58ddd0e9e376a079c0f31d1237b40778d9683e30bb436241df9d123a342658e868307361c6c5820f1b09058e34980a714c5051e055805d002504be27286a0824703ac42e87c5107655042b08182821f088c6dc41058aa61c5a040c3410405008e4958023045a3c6a029c0030f95008e119892a802b00540298c97002a014c0408c6d0046013c58f402380a600540408c6d01662a740828a1f248a0a2c6278145077e048c0118c8b17fa0bb41f18411101246f48ea8c7901be03840108c970e9a049440287f10e460ce418a819b00264d9c2ce81df0975008e02980151932014c00a8105143e020463683010046317c64b8779164a043a011c053002a0204636802319321acc0828a1f0a1e0c040598a9d077e325c3bc8375096e1b1c3b8410f877e0054029808118da02cc54e8105143e313c1ee828b082220248de810f18f21674391830b0e9a0c6c15f8c9082470054029808118da0714859815b077e02cc0828a1f07b60c0414584110802317c4039163190620d464c410580a600540408c6d0166064c1df8bfd03c2313c14583e3020a320c20a880722c601c400a8053010231b464c81df2389005600a814702c62854091805317e607c40978c6f18e2207c42e80eb055507c60a3812300a61e5c09184010b0a41ea0b1c015028e058c157812e82c700540a39245016604142a7414787a6048e040801518aa048c097887b002a31bc6388595077e207c26d88611f1e209c8de814718ca058c2888c6682c7179c0598a9302c601c450a41478bce02cc54985a1108249146224123802a31bc1798a1518aa16543c08c668153048c00940158152008c00a8c9b0bb607c409783bf028e324c2c582e6828f005464d81f1025e02a401183bf0bb60b9c0108597153e1c746428359144102a600a8c9b0bb607c40978407077e21ec63083e10e822c0454f80a91926537c37f85390a5e1d52054c7410a7e063c1f085db0b1641f430591f709b6217407587fb100645849b8839f074202a40a382c529aa1fa491742e7973e2ffa0f8c015016607c46498407077e491462886f7173a2ffa0f8c105002a288400a80b3153e165c20383bf17fe0bb49228c510dee0f8c208880d23361d4c64d405f827614f4064817d00be))))) (q (q (q (ReplayFast.packedGroup 6 0x41520a5c5e70361047e08f85e700e2097c0d69431252219740a5838b000a065c271414b800a179c08f807104be06b4a1892910cba052c2f282050b8a170c2e08c9118d6287464a8c8123960c049eb83c319123a4c0658c5d29ea1d9419b414b800a0cac1af856918d5047e18f80050bca0a843bc8ef4812b025400d411b860e105c369846a813b12bc00d40998132006a047c0051845006e002808f023e0e9c08d809d18f2165c0a5819f184e242c00d8c2c833f0bb408d809d18f2165c1dc811f0e5a16f4406919b1f7628f20a5c2ed0236027463c83b906ce023c08f83a702960f6c20084191376277204ec08f029602742008b16813b0ee4176811b06ce0274047814b06ae0c541578b07169a1c8c17c411b811e046c20091f91529047e047814b023e2c5a047c08f18ad063e04b80c70792032c1c1409d811e067c4ba408f8772023c63c8087031e046c049812507220bb404e83c307562b4461693a3240e1d320c7c2ed06d20e7a04ec08f18f20ecc1948005010e0e2200cc01924e1023e63e82ed023602741dc83dd0bb630dc1e1895f011e271a08dc14b162d02760a58b1700420bb41dc81a9031e0d9c04e8c7909ba165c61b85f510d2203c9d18c2c813b063c0d4839105da0274616811b1855063e1c882ed031e31e4043809d1505063e17685ef00e20f0418c411f8e8e10041ae890d10da0d2204ec11f013a01c20a5c3b3188e0bb40a582fd18f5052e63c808705da0f940c781b314b60d9c1798bcd05de20143f8816f0296290c461807b1489052e17683e5029601c49d381b71a350bce0c7800518560bcc502418f85da063c1dc83bb18f2021c567882315050eee1dc8bf5261627f21dcc3b3188d0ede1f3933a831f0bb418083b3076e0ee466d8cb9031e0d9c51443b985da0c041d9903309be4a5c64f43b785da0ecc1c883b706ea137c1dc85eb09de301a1dcc2ed076e137c1d983e5180d0ede17683b319720d9c40e43b385da31ec02783b2876b1ac418443a7874e0bb21d9d245162d0eae1768d1b0786336a1d3c301142d0e9612f8e9287430f1418442ed800a31920e4c2ed03910e7e1b38ace83f7031c0fd430f800a0c3a18cc0050ef206ea08dc093024a00ec2f29245073e32dc4b5873d0236211418c8c9e873f024c092803b06ea021c96585e5277a2654157811b07b6335c1e187b68737001463743978296165c1b39426871b0bbc988438b9d22151c7074387833250e2104c3410f9a08221c2c1ad2b010e0e0c981728153012c0544025833200921bfc00518d90df6002838686f700141c2433b807605f2185c005080905ae185800b86f605ac005833a82d705ac2d5437b843e05ac7f04287892a0a1a137c31702b1005600a826e834300540d041b1802a06c208ec015023904ee00a813a86f300542074201802a080211bc015046d00b600a802c852b005414a4377802a43da171c01505c5080e00a8202813b005404e40db802a036a155c01505550dce00a876e833f00540cf4371802a4f720d4c015035109fe00a827e86db0054803436b802a21f2048c01501210d9600a896286c30054457435f802a2e6a15cc01505710d7600a8812838f00540e3435b802a405a1acc0151f350d5e00a9368869300548bb4343802a45ca012c01500490cf600a8ec08677005479d40b5802a02d219cc0151a9d0cde00a83b8866b00541db432f802a395a195c0151d050ca600a8ea4864f00541dd4325802a0eca14dc0151bd1082e00a901e80170a6c1844005800a002c10582a11de90a766648ae306de34ca0b5c29d02d50c8600a8eba8617005449f407580ea5272153c2a704d10c2600a8ebe85f30514177850707c64822149c01505250ac600a8ebc82b300540ac40e9802a03a2143c015050d008e01182b085cf0b9c82e905b0dae3f6a173d48f1fc21b4c3708fe2853f38bc71886d31c59068630a86230d76068214cd231190909be7138e23053e38820d8c09701920a5208bd05120961b847e9408b98aa0f146384005811602bc002800b002a0a6408b803d05ce183c137411da1aa06c408e8fa085a3161c451848f11310b1e6f78df30da637c2158cdc11b663692156c18702f90aa60028830852f0f6c9ce8732838b18ec31e903a80f300a403c93ec8343074c0eb80b48277179c004813b0529046e0d0811b23a106863a3840123a206840e2429583624a14025428f80ca1db2127c03f2aad093628c80fb0f46218c9d4423786161a8c34b80b4843f00547de41f9802a07e2100c5cb0b9212541dd41fb812e004a0f3c341281d059e8618cc8821300544a540c3846a1afa051c0150145022e002808a81470a3c051400581860c240028427085a087c084952309290426005810902e23af4722829f1dd10426184800b0212043425281fb0aee1604259869e81870014216800b040210b400582b70186002c0b382ad094a079ca7a82c72679059e00581e7000a10b410f817102cd087e005842d000a0806aa386f882cf14cc0b382e283cf001421685e50016551c15481e683f71dd497f82b0800b002c17c8201049a07ec662842d085e109c17c820103f60a5411b824d049e083400582d106420a5c3c48e610016152c024800b080e001410f432183f6002c21682f918e90b4617c81fb10b6002a14ac24f0016216c0058c7500160a5c774421f8666) (ReplayFast.packedGroup 6 0x6f4756821b1ca9062674582d31d01022e04593c882df08340b786e11d5a08bc10b8d991cbe015c10386690a0905be75782311dd104ce0e38325000d01d603a889328d901d60ea813300ae00cc0e2912f015e004c1358075013601c2099cde71cfe363407781c5225e09ac038412d869e0d041a3834d0d221bbc05285cb0672352c19a8393000d00662f2816e800f04cc1c58019000e04b200cc019025b04b4621401983120e2c099801905ee0c043fe841f162617941ba80930bfe049427d874d0f7246f43d1880901ee0e7420c4189825a0e2c099897d194a00641b381891672024c238812519ce305c2c88ad883130e2c0968ca50266001e17b80190bde001c099412d98c20e2c096813306ea16740c48ce31676014498f8869101e2f3460c418998b204cc0d18403055e317c2cb92b3019600441c582f503120042096c18b025a0e2a0c6c51b07ce0744a9841218e5604820c5c72b065a04cc0f7801108060abc2088c5f0d8e165c3a9852310c6220c3ac818983120bc418083368313004419681ef08060abc62f818f026505be20f83d882d310ac86c413395220e2c059812d98c2013c58940cf800a037200ccc630032004462f8b130d1e318200ccc630032317c2ed80b3025901ee161809502fd006600c8a9080d3008409c85a30bce01ec1a1800f06fa1744099400786ce0514ac18c1507ca0c041b38419100a03ac92580cf0fe205bc40491bd100e20bc0a2958309de28a40c6818b0b7216bc0c484e1072e484c0b4859100d203c467084d509a218d421e8006872f179409280cc85ef0d9c1cb83e5003217941ee8125019a01c40c482f714510f762f283dd242646f440494c100e10f762c4859b07b310ac2ff40198032317a1cbc0111625006600c807105ee0e5c1e3842300222cea00cc523060200641ec83c709110f66180852300321fd4291830100320f741f183db1252063a0dcc7c103710bd617a83d888e3017c157446f8e82140a076c0ed0c7111b6076853088d703b4697409b81da026a233c0ed19b90c46076853281cf03b4073411181da0c42037c11100dd1146228806e8107020c0374095812a01ba038c07100dd08ee294806e821b0434037410b821601ba0c0c18100dd02f605e806e8207040c0374011802201ba045c23b01150e5e1f2839680eb065403a405582ba015214cc29907f107662c581d885cb075c17242a5807e119a11cc239010107161528268827718c40e2400f801e04ea127c10d049d117e23c845e88c311e4230446588f21a2a00dc4b300351176255801a88b7116c00d44598936006a22bc49d00351146293801a889b123c00d44478d02006a222c4590035110e22e801a88831a0c00d443f8952006a21cc4a3003510de250801a886b129c00d44338932006a041c083003510c62d0801a885f11d400d435b91920d6a216c25d29b50f1e1e380dc87ff0db413783ff20d1109e2138dd28857006c295806e88530d14a5841ab895e006c214842b035636da215c47f090a36d2214c4af00363f346dc84811f95109e8258483206d108e1e080dc870712bc1c144218a4a006a1d5c4790a590e1671b8d8501de377a187c17101090b0e2d4801a856f0f141dc410f848a1c62061ce931dce1b9477740238046030c495810f1b4d0ad67708ee30dae3a22146c3c9001509be0cc832683c33754240903883b3175c94141ab9f92120c7e641098586000207fc0ed061d037618f82a106110306258801a81770bfc18083aa80ff01fc27c40a996e223bc1d58b7914ce1cb45bf40918cb2085488e408584de0422002c0850009004601080110a8602ec060817d01fe03740ab81d90d1a01c404882b7032607840d5875f08420ad4146860f070a02a2210d107016906ae05d80c102fa03fc0388091056e06aa1c1c48300350c168c394d88113022400d406f94420e0c02789d707060c14010806e860b287c51180b3137e0c1491d8869101e16f4000441387861d041ef869a880345ec938429588e2006a03dc5e70272168c97d829480df0abc51085ef080201bc1c18a21080201ec1ff8a21010e35fc4df407b8bde22d404389bf00020bbc4eb88c3117e01ea200c09314420f6c1c18087137e0dd42018401024a017c50e84131445107e2d2801a80bf024c2f2853d0b3e057c3af8763015a017a209c73d277a212c2b88a25101e0f0c209408b806e54d44434005800a022a14bc005052d10760028be683b700140ed441b800a1bda20bc005199d0c36002830c882b00146254411800a1dca1d8c0050761103e0028948881300147c74407800a485213ec00504f91016002898c8623001418843fb800a32ca1fcc00518cd0fde0028b3e87eb001467b43f3800a33fa1f8c00519f90fa60028c1c87c3001455f43d7800a2d021eac00519590f4e0028ac087a3001465743cb800a340a1e4c0050ef10efe0028d00877b001468443bb800a34121dcc0051a150ece0028cfa875700145ba43a7800a2e621cfc00515850e3e0028ac48717001462a4389800a0e3a1c1c00514290d7e0028c7086bb0014635435b800a2a4a1a4c00518490cde0028c108653001460d4307800a307a17ec00515010be60028b4685e700145a242ed800a2d0a0e6c005160906de0028b488363001458a41a9800a32c20cfc0051a0d0156002805500c205440e6419786b6)) (q (ReplayFast.packedGroup 6 0x18f401887d11032020428d84528103145428f83f480eb01340418070809b551c026807500e10136026865500521484291851b01023bd436f8eef04ce393431b808504b60442042c2671c9a0fd46cf80f11bee44a41868e6719a609640248d211d6a0dd403c408184be013632a80290a46013203ac43b094a0402026c31f05823bd2019c1bb0c7e190404040299dce004e00980750526355c019820d009a00a4755808502de4b72042c033041a119402083c8805300a43e587dd009a00cc006801300ea0a4c7218e750456084476f8e5d280244a4771912b1bd900a603a8e4300523b54009829306050136019800d041a01d472180291daa00c400982931cea365c0428213009a08a472e8ded1d56199489a91331dc23b9444687cb0fba09d41238ec88067004c73a8321012a00cc7448ec9013e1d94771409f80ea390c0148ed500260a4c0e587cb0fba39d4001912b1cba37b4894808504820444081403380663b7c36d8ee300ea004c17080b50792076c948876521b2179408e8132806701d400982e1016a18fc1e495451f1a0102014c09f0c86004c03a82931c864a746cb80c5016a3b8401f8463005218ac0888032805301d400980c5016a027c721929d1b2e00a41498ee10c6e07943e587dd0faa39d4190820d04b2090c7558e5d04e6000c54340c5a8624364062409f802601d476f809f1d1202d432486db272e3b8a062c3c91dcd028e21780590035027e00980750526097c7708edf0da63b8c61d80131cea0c8404ac3db072a022e1b6800680eb004c03a808b2a860312045c26700e9021676f8d9707063b5203ace8901060a147708037002639d4042823d00e902160428e8880eb042472e404d842608b472e91291dbd00ce09b8e5c802700cc04180c700663a2404182051dc209a47218637001a004c190807526463b9c1c8876518760b94205871b1b2e4fb43e78801009a1ac41e6404d86520bc40384013802600ce2528ee303fe05c477082e30b621b4c76f4013802602bc6f6800d1d1201bc01b808304d208147218ee11f521f2c3ea80331cba01349fb93f303ea3b8c76f825d1d560cc41998e9b075a3b22019c2490109004e0578ded03ae05c4770808b001a3a24037803701060b2416782cd006609a472e8ee31d92390c087805704920d4411b82611f52004c74d8391065a044c3e5408b82e207fc25282e31dc643c416f8e5c810b1b8c51f4083810605c4051408382b202bc1518074806f00dc05d8071063e09aa020c5e5083e17fa01bc03d063a02ec038400d801a08340208085057200dc045820d062d01d615a87f71d1e1b8c7784037801a010401b80b503da03ca01bc00d041a119403a80f3006e003417f80950216083432f838902cd01d61068317013e03cc019800d0c7e01040428d491d0210b47448179087e1a1c330866300ea01640ba809a80eb0254041843f0c3a198c03a837a82f3083402080850a4201c20b3c167042e398c36e8e5c82cf103475840f39b160bfc020820d010a01c205ed1e5000d010601b800d041a010415381830117022c10982191c6d022e01b821d1ca101060458041001a0834a6d80bd1c6e119421b8e87006218f418187d11032114c10281de817b0834006808b017a536c1078e430dba1b8c724865f1c8d02f601b800d041a02f4a6d8e5c817b003401b8e51041a02f432f86dd1cc502f601b8e510dc6398204fc037013e39441118e32813f085c1088e368117003410682a681033bd4031c74f1df500de106800d0e1e0034332820d006e38dc0318e810452501c6c540758066054c05b809b0179018e01b8d49001a199410684912846501c103806f29ce018a01bc00d006e02d41068665226901be079806e80830034135869d0fd900de1068037061e09aa01bc037041a0034248866500e2501c1c282250446363a01bc20d001a199416b8037001a091c10684910cca075403a83770082190431f826b00e20e1417d82e9069208941b54075806e0034123820d092244bc1358071070a0d9411280751b2500de1069403001b0834045800d006e05e4040823f02ce00cc02b81d5016a02bc009854327fe027a0b3c17102cd05be019805703aa01c40fd804b013605dca4e817b02ea0d04aa54167806e05e40068081047e022c0878037001a020411f816f0265020610d820f1c8901d6003839300e900de1068317006e0204045820d02ce14140fb82690265059e1068672806f022c0068037031609440c7816703123ba43a788e48313086c3708e60806f062c01b8cee81030034045820d0102062c01b910f0311063e732821b1dd90626106808b001a00f4886860d0312063c0c5c18b046621220c7c6110c1a08220c5ce5f043236620c4c00d011608340f380bb021621e437186e51dd1059e197821b056100360458e8b0312088472882151c6e00dc106910f041a085471b81eb010a0944748862d06563a343a7800d1cfe0dc437883cf0cf2222a006c20d03d60944748832b1d1a1d3c734808500ce00340388167067e0db20b3c20d06f62f44043824d02cd00361958007001a0e5419f8e8483133524045820d02de06241a3813303d605e402b93ff02e2027e04f81a683130834a02940d02f20c5c282416f811608341a08239280a05e2045c18902de3a2c74082350116362a0b7d3c9041a0c5c0b741898312) (q (ReplayFast.packedGroup 6 0x1d2c00340a987fa001a03ad13d000d01ae3a3800680d30664003406587220c2a00ece4b0415005e00b801c80971acc1d040438a7a0192011c19906c1003e034800f0046108421985e50c02024c07e80430326025c025844d03f20182034c07500d2003c21980230bca180404b842b084211642268045018a029403582a50a7a02a2052c0bb0516032406880d307d101d600784330046179404b842b0842113422b804501b255b412f80a50a7a2b342e880750342052c0298193052e037a029c15d00a5037e9fc830b01dd03260e683f70fce0f5a034c00f0866008c2f280970856108422b804500d2036412f80c881b3066456694308193192418080072ada029429e910303264fe41b283c305163792034c00f0866008c2f28601012e108422c804500d2031606d8505046e01ac0cc875d10a60a92034c04b03f201a203fc3c3076901a60078023085610cc2f28601012e108422c844d08ae0114034807f015202ec02e80c505161ac47748d9b1de2391c16c81ff1cf103162f2800105160f0c35880071de23b341d782db1cf102ee9fc82c681531794300809714362bf40978765094a1d843ae85870ba601f41c3813280ff4fe403f82c705361d942528deb012a378a03fcb0901a2034c61740698bca18040498193008603f4030c75f0ec65604311818480bb0ac409b83088097021c0114027a2e2001a011c027004200b40258027001e14f40118071089a10cc08880bb071201740548e8080bb008403e80538e56161a025c04b008a003c2198457089a116401380530a7a4e7c096826303fe10a40e1813280b701740a3865702aa038a025c00f004e01c422b804508b20c4484c826508b6111429e844d0866016c2e78195034a012c0a38b2b00c2161c379807e80b7003c013807108ae011422c83112132099404b85e708b614f4226843300b6139c02e81470ba60324071815503361a441a9865680b7003c013845708b24264219844d00a6052c35b841b07923ad2029c13914e601a2013c05301b20a9430a8053018a009c0118071001e115c21984fb08920b7408388690f4a05fc09281d9074e2bbc3c18b6880a70f2415286110e2e014c03884fb00b604740d6800103760bc477a8efb1c3e3a4c3a7804903fe025473e40d9854a18543088097007e003c22b843301b205fc6b9906900b50246089800080b701c40488111004e003c22c844d08ae10cc02280df27f2139c152809703fe183c071805d00b60994099812b07620c2c274838103f104ae0cc820105561d9a06fc071062201c40488111004e003c22684570866037c01f82a5012e07fc30a813306161adc09040df81220664007844d03fe0c9c3b483248123014c038800f08b2115c02280b506220a9404b860f0512024427583c905cd0246ab483570eca1412013c07106220a940c9800f0c2a110c013857f0a86061c0e040278792003c221864d0c2a115c0c98053004601c422c844d086601140138091012e06143b5817281230114007843308ae113422c80710046014c1e4864d0886009c30a8193062606d2024cc9906be2a84643824d02ca1002013c615037613ec27384eb030e037c1738155030a0444013809104ca0d541a9804881230d141a5804981fa066a013c2e705c24194065860f0cae09941b18771000e0a2402480fd053e009c07b87a31016218c08383bd044e17aa024c771000e195c832819307b61d9c0d6829f004e01246078349187e272c620404983fa01247b686d31ecd012677c86d305aa3e7a013ce4b04061d3c0138f491ed641847d1804904e20242089c35f07c6314a029c3c92862097c007845b0a7a1924011807108b2115c02282050bce55a40898053028e0654881405384c602ec7c18fdb1b763ca47aa8fe300a62402077ce851b2603bc6f540a5a86202d203ac649272d008e038800f08b2115c022820d025601c40528045001e115c22c8023041a01c4226843305fe01d46b88d65045a34da095c11110b10296106811080eb02948f6400f80e211ac03a864908c6117c2cf800e80eb01c40958075029b00fc23040758b3e43b402184630c2201d423681350042093c04b82ad029a1d1c1ff414d85c2001c04385ef083a00041ef80c306b625045ee8b2080eb00fc230859f08c61934876815f034a14f42cc85e500e904de369833c80ab1cac9cf4045808a0f2402a4075910a141202ac04500ea099c038828505ce045c0898054822f013408b411389d60c4202ac04500ea01c41428113026e015402693eb20a104de37086e3209638149f580ef1bb1044e022826700e201347e993eb215a36ea02ace0701de376a022c651008a118c0208651220a01148af8463050a099c03a843103a611340af814b00aa42dc3b0850480eb1944022846308b201d4038406580ca2e32031c0630375043e1e484651ddd0096012800681fb008407e401d803a039a085d249275a039a042c085013904261788000820720941cd41018842146c0144035806a03b207ac5ff0052148420f40f381fe097a078c3e10d960bf2062c151029a07ea061c007083a00041e18825037e137c550409f836e01441d940858a42109a041c0c10a4211ac21340818522056203ac0410052013628d8523190500de0148655009a3a4c041803700ea030c74980f51b3e003412a825d253a39341bc8edd0396) (ReplayFast.packedGroup 6 0x4cc037801d07f60efc0db831b10ba03ac1368348806700cc005406f811a01bc044800b025e00741c783c907720d242ce8143022a0fb403a408d801600741df40898016007492281b680df01bc26781b080f7144c014406f801604bc28b806f001604bc28b816500160084016812f02a6007403d812507720eec203886a810b0b0c04c801a8107002c1f593370635006e00d800f018101be1d5802880c70c7c20a8ef480b3002c289846b0051013e11d8028809b002c1e5827d05d9012e21080408067146c0b2401386ea4a62005cc8700160f2400583f9078e00dc0078edd00e200bc2358e9304ce0af43568e1d1c99002e1fc800b190a03bc0278b1880170fe4005801302c20f0c14c872480272a5c0b385ef07f20f2400981bb0786012c55380270065012e1fc83c7006e003c927817b04f63bea019c3f914ba013c56a40138bde0f241fc80131d6a0da464240258bca01c4066831f009601a2011c02301cd007600e8c970d620f240098033200a4a4401283c7003a109423e80112016146c8628ff9001e0172019c01d192e00941ba801d05d62a72012c37f003b00941e4801d020606ea00ec0250e82007428b80130792178435882830b2a217c34a91632aba0f143a886b1006e3bd4386800f2a8a52340198edd041a3e3433381291c9900961e48025009a1ac40348059006e3bd418f800f06ba179c06e805d00e101662f085170506217c358947c809b00941e4804d00ea06a2026c025003a145c2f086b1011e0fbc18d885d10be03ac417804c804b0004012801d0792016403a8c5080b31ac428b831b07ce217c417885d01d61784026d31d24b90096027801d8002145c1e4801d004a2c84026805901424d141cf827f0795016617885170d62217c431916311061ba436380d90206113a026c2f10a2e1784358936f122e218c44186e90d8e0362012c01d00222c8200ec6b10a2e178414188631106217c00983c9003a0044072866f0f161ac437f83a2803b145c2f0828310be458c1e4801d036220d40e48075162100762f085170506217c8b18013079206c441a85e10a2e0a0c43188830b2a1ac41e382ef071a449409886ed0d8e19bc33c801d00ea2f8a00ecfb11ff206042288aec802700741e4800b810e004c01283c700160d8c9cf924500aa01c4017804d1632255c3588e9101e63bca02ac0870bde1f7a026c4c10001004e00e80130b3e0f22009c00b0bce14f400e804d004a0f1c010855d114604d4007801303f62e3402c806e802700941e3800b1146003c2f3855d026a537c29e801d009a0084154807103f6028c2908012809b076c02a4025803a00941e4404582160232012c0870bde4e7c922841c803b013400e831f1de9007602682bd004a05d401280631dba0074726800b004a018c0228e9300e20bfc01780c7027600c40e587d10fa6206442a808508aa151404181772492026c1228eef1df6399c32c8172810b031c0388521010605dc076924900ba3b9a041d30f090e0d72022c025003a3a4c031800b00e200bc042804500ba102482f40638c92003c9cb8276808b021436d8ef92ad24fec2c9808704c60e2200ec02500160114142801c808b002c0268063008a01c4094906302561b94017819700ba1022031c2811de90176451945708d610c2012c025009b002c03140259dea06ec18f866f009a00941e183f900ba0dfc28b831b10c6220c376810900e101760af8408804b5514010863f11521a74012869901c60cfc18a8d7b00d2047c881404d80163bea01fc29508420472005c00b0c8200fc12c93070d0d010e12c8110807f0684005864115561c5c98386a70a82179c3438f8d04a610c405a9285015e00fc043939f016e124c86c403f87921c5c0058641260e3e3421885e70d0e094c942803f155602d4057846704ba44ec0d095690086052a01fc00b0c822aac38b93070d0e3e341298169051a01c2005c00b02fe2aac38b913b007e092c0c0804d07920a1a026c10d21b100fe38b803f21b200fc555800b079205ac1288cbf008a027201fc00b009a00fc1e4816b197e01c201fc00b22764c1c01f404d9556141201fc23b0da1002e0bf803f0aae04140108aab0e2e01341e4800b022e103c042400b862211ac14a808304a2095c044800b0295013601f871702724e7c09a81a50aaa14f4555803b0bde04f486c8885248a02f4061805c807f1c5c2f3803f019e01a4066403f8e2e2aac01f83c902fe054408b8257010a193487e9303009a060a0a8c46b001e05420c1c11703fe0d64083403f8bca1c5c0f9853d0b3e156c37a80ad007e17fa06ec6472aaa14f4881409f81ba0f0404f417f871205ee010802d0e2d05ae0b5807082eb3bd474986e11ddd02760d58175013a1b9437181e082f3191c35d403f801e00fc2334175884e02720b9c4550e0e19fa0b8c0eb076d05be07b80cb0369059e0438c8282cb0c44014415d8052055627d85230a42146c0208c82825b04b41a44151886250f20a7c1930a1a06ba0a3c14f033a06e204fc3c5013e0ada09bc051036d04ce179812f87ea01440cf412d871e06dc182951482573f9410f874f1fc1047620f845c804710bc06040078046001a067c391019d044e1ff800681870e44061410784de001a077c8a1000d00161c8800481c70dcc00340df8566001a06cc771000d03161c888b68177)))) (q (q (ReplayFast.packedGroup 6 0x2600b800d08420024228802f07923a4a004c00d08a203fc0068451002a0024210829504ce07fc00b80030016003c01784fb02220834042801f06320f2419182bd1dba3bbc6b18d5f1c9a39f42ec93a927ae1abc21e802b0992199c480885d10d2011c05387cb00f21f740e782790282049c0c883990231007e0058003002e00bc014824d01f62b8c61f81710f39005600b800b001a1084228802f002a15e401a862f27ad0056005800d08420f24aa380150d6a3bd200ac009052a006c0338017001600342108451005e093401a4009802e002c0068451005e108414a84fb0cde10d422c8439005a00fc00480312a8e16c40748111088e110400a815b0e4e1c5402e802111fe00d400f85d927ae1ecc2618148802b044412181ff008616c400b800b000600bc76e8d9f057a393473e8eb51cce133414e86071651002601682950012025c189831f010100260d0802d002a0024070817c802b005c00181a1001a11442108435087200b401f866f005e0a5427d803701960cec02280c7007a0c7c2118015015202440244045805a068400684fb052a1084228866f087210d401f8037019605f201fc147112100de00b800b000600bc07b93d70f461e9461f8ae31016222428387ad1992031c090403580063262018c00d08420f22016c0170016000c00684510cde00bc210829509f600b422083c9064617649b793d7049a218c44186eb231e1b1c2e684c30062240c147403180060344497828e805b0c34016800d08a210d421083c92ad100b600b800b00060034228802f0842032c9eb83228053005c001800b005e09345af402781fe3f3a00ec0031645003601b815d001a00641e4400d80f6002a001c01700161ac41e3801d00020bbc00180270a3617940188069001a003c7e78d6f017500360058017004e00c4034801d0bca021c000851b00060bbc35880291f9e35bc7e98fc9220222a40bc81ab28ae019c006803f08963c2c02580d107ce01dc0168fbf15521d9405e400d8016005c001802900020bbc013851b0fce00349fc8dfd01a22c6a014c00b004e00043f3800d00524fe458d8017004e000c0f8800080530074210800b002e00c4034801d0bca000c00082ef078e1ac47468d49040a44044548d771d26011400b83c7003a009c2f2803101be021c0018001001a1c6c01a80570595009e00b83c700e1000e00b83c700e2005c00583c704be01fc034801d0bca000428d800303fe00343588101005239e415e8d5927f237c416d88851de1000e00b800b0a2601341e38097018e00742f286b104be01fc133802700020bbc06f80291db2391c15e8d5908da0c0c2fd87cb00b6017409a80210dfe07ec1d1847710fe014c001927280b7005c0058027078e097c3588513009a3b64225801d010e00042f785e100b601440c68ade80b7002c00b8027078e097c3588513009a3b6422581ff1cf200740438309001a297c02580951281013608680288097003459040458eca022a018c0170016104c0004027802e00741e3800f21b20534020400d8016005c006807f01de0072001c01700161f74358802f1d1a044410683c703fe39e46ac807f0006058c730805b1be1003600b801d008a0f1c00881930bca024c017809701ea03f406381292a8e08141958d49001e17ec71b81a1001a39a41e18e87006207740da8157004e1d943e586571d1e000c72840458022002c00b83c70d6200bc1d28ef4803b00740054025804a024a016c1e90015009600581250576012a00bc00b073601142f7801d004a165400b83c900c601d41fd834913f601c200bc00b073600945ca800b002e00940d9801d025a04ba00bc00b004a005c043801d025e00b414a82c303b6020c6b0899f07f500b6005839b0cee0094043812f0a2e17641418861104e217c851801d080a043c016808307760fec1c087ee808b00940d9841c804b0094005801d06bd00960d88087002e00440499245024a03f402580250042017a012c00b004a0ee41e586b1057500960058025071e11a41e94025801601b4a4883d106de1c8c3c64017802e06c4005804d008a01bc00b85e5010e0be41dc83f3073e050c0308019004a0f2c29e8065000d018600585e508de034c00393f91a75011600b806f008a167c03082f900fa0f2a030c00b00de107c2cf801700c206dc23482ec80c3002c026cb9500dd0116022853d00de17bc00b8087082e0184026807d07ae0324012407d80160184358806f0bde01441f980250efa023a012c00b004a0064092811a80cb1f5c04740618016005c03785ef026e0ee2022c06f0bde005c2f285ff0c021d8c02280cd00d20654044846d004201842c3806f0bde005c2f280cd00d2008404f807d00c902262f7809f00e10186217809f03f5011603785e50bde005c300875f015a1d943b185ff010e06940d7958127ca183c30b86230c3e1c54022849305a2018404f80a500e101869f280b9020e029496d810d01b5011605c803b002e1d7c05b80650225005e03785e50326024c01d80fd008a45a43af80172166053c2bf85830162018200bc06f012603f402291690eca1d8c0088017015611c40738b8d1ab601bc04980ef248a049404380f101121d0404686cb07aa0fcc8ac83f0811b002c358808f11ee0c1a044c3bf0d960d22022c09300760044043859f008901be00580330022) (ReplayFast.packedGroup 4 0x24003916901264914077809701fa00f43b28763003601d402d833b0d96039c6ad8b8c8037005c049812500320424004806f0026021409f8145100a42cc0318837019601ea003c0170032042420f85e50bde0014004808f006601bc02880150d9601ec03e883f0cde203c00d802f0af60f6c04480068067005c00c8009003e016c04892a900f5009e02a8017801200cc0088009000200d400e808d007d000e0408002800b0194150831f1d1a00240028027002e0132013c05d00c2015a00bc31f00ca0a840aa8311004d001618f82a10612001403485e5003203346ac803b08ce01ac05640138026005a001c00317c2005a048c3b7002d023e001828a80170afc005408d8016048c00b408b858a002a044c01700060312042c5eb002d020e00583a9002d020600b80030a990146028800a80ff4d34005407d8e6a002a03dd363001501e6225800a80ef000c4744075800626d2037c375002d01960f1801680c7000c66040618a02002a02fc5130015017628b800a80b7000c6964057800634aa029c0031351012e001892e8093000c56d404780062b92022c0031519010e0018c94807f000c647403d87be005a01bc3e7002d00c61778016805f106400b402d800630d2015c003188100a60018c0e803f000c5b0401580062d5a006c003161d)) (q (ReplayFast.packedGroup 3 0x17c002804f002a020c00f40058006017c02a806d000a4d0400e40058f3a03ac048801c8007002400b801902aa0424003806700060014047802701f21e740758837012201ec00a40058006001c00b8019000a002400780411a1a02fc50d8053086a03541634003800e019c00b80190212055404380050012012c022802d001e023c0068073007205b436380bd0005003e04980971a1a0cea003c0170032042404385ef000e012c022802b00a200340499245055e049401483db028a004a003c007002e0064084841f010e0014004804900ee009c06a86cb012601f40208097067619bc0078022800f005c00c841f000a) (q (ReplayFast.packedGroup 2 0xab4057809701fe0562004c043000a004400180070bca03d423680930076049405981930062017c012807900fe0a840458847012e01dc3d1816e800f004402c8002800b000c002805900e20c7c15080310006017c770810d1d19001604385ef0006017c002804f000e014401b805b008e035c00540078006) (ReplayFast.packedGroup 0 0x40028007012600ec2f280110326000c07a846d0012167c09a8acd0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33192 : (runProg 6 (evenMask 217) (s33192,get4 s33192 0) p33192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s33192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,Z7763,(R u1 Z3 1)⟩,⟨Z982,(R (R (R Z4813 u26 26) u87 87) u90 90),Z982,Z982⟩,⟨(R u127 Z1614 127),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7142,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z173,Z3828,Z173,Z173⟩,⟨(R Z1089 u87 87),(R Z4969 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1850,(R (R (R Z5626 u26 26) u90 90) u102 102),Z1850,Z1850⟩,⟨Z2664,(R (R Z7333 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u70 Z383 70),(R Z4244 u124 124),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u56 Z1221 56),(R Z5223 u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2052 56),(R Z5772 u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2947,Z7405,Z2947,Z2947⟩⟩,⟨⟨(R Z614 u80 80),(R Z4548 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1447,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1447,Z1447⟩,⟨(R u107 Z2238 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3322,Z7576,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7791,(R u65 Z31 65)⟩,⟨Z999,(R (R (R Z4835 u26 26) u90 90) u124 124),Z999,Z999⟩,⟨Z1655,(R Z5546 u87 87),Z1655,Z1655⟩,⟨(R u113 Z2516 113),Z7190,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z192,Z3864,Z192,Z192⟩,⟨(R Z1121 u6 6),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1879,(R Z5655 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4369 u26 26) u87 87) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1292,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1292,Z1292⟩,⟨(R u56 Z2068 56),(R (R Z5829 u102 102) u124 124),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u43 Z3002 43),Z7428,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4628 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1490,Z5385,Z1490,Z1490⟩,⟨(R u107 Z2270 107),Z6779,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3394,Z7628,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R Z7829 u64 64),(R u65 Z69 65)⟩,⟨Z1021,Z4871,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5584 u87 87) u124 124) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z3998 u26 26) u90 90),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1143,Z5015,Z1143,Z1143⟩,⟨(R u45 Z1910 45),(R Z5691 u126 126),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7367 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4434 u26 26) u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3115 45),Z7474,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4739,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1521,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1521,Z1521⟩,⟨(R u109 Z2315 109),Z6843,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,Z7662,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R Z7850 u64 64),(R u65 Z128 65)⟩,⟨Z1037,Z4932,Z1037,Z1037⟩,⟨(R Z1779 u102 102),(R (R (R Z5605 u26 26) u90 90) u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z344,Z4088,Z344,Z344⟩,⟨Z1201,(R Z5048 u124 124),Z1201,Z1201⟩,⟨Z2021,(R (R Z5729 u102 102) u124 124),Z2021,Z2021⟩,⟨(R u56 Z2853 56),(R (R Z7384 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z565,(R (R (R Z4462 u26 26) u90 90) u126 126),Z565,Z565⟩,⟨Z1412,(R (R Z5310 u124 124) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 Z3242 127),Z7544,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z906,Z4779,Z906,Z906⟩,⟨Z1575,(R Z5478 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2337 45),(R (R Z7054 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3521,(R Z7684 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7767 u64 64),(R u65 Z19 65)⟩,⟨Z986,(R Z4820 u87 87),Z986,Z986⟩,⟨Z1626,(R Z5526 u87 87),Z1626,Z1626⟩,⟨(R u49 Z2496 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z177,Z3832,Z177,Z177⟩,⟨(R Z1094 u87 87),(R Z4974 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1859,(R (R Z5632 u26 26) u90 90),Z1859,Z1859⟩,⟨(R Z2678 u124 124),(R (R Z7337 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z4264 u26 26) u90 90),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1244,(R (R Z5227 u87 87) u102 102),Z1244,Z1244⟩,⟨Z2056,(R Z5781 u126 126),Z2056,Z2056⟩,⟨Z2960,Z7413,Z2960,Z2960⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5360 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2242,(R (R Z6766 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3327,Z7593,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,Z7810,(R u1 Z38 1)⟩,⟨Z1003,Z4842,Z1003,Z1003⟩,⟨Z1662,(R Z5552 u87 87),Z1662,Z1662⟩,⟨(R u113 Z2521 113),Z7235,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u70 Z1127 70),Z4996,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1883,Z5663,Z1883,Z1883⟩,⟨Z2734,(R (R Z7355 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z474,(R Z4378 u87 87),Z474,Z474⟩,⟨(R Z1305 u90 90),Z5249,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2084,(R Z5841 u126 126),Z2084,Z2084⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7433 u64 64),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4666 u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1496,Z5403,Z1496,Z1496⟩,⟨(R u107 Z2277 107),(R Z6792 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3412,Z7644,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,Z7835,(R u1 Z91 1)⟩,⟨Z1025,(R Z4878 u102 102),Z1025,Z1025⟩,⟨Z1731,(R (R (R Z5590 u26 26) u90 90) u102 102),Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4012,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1154,Z5022,Z1154,Z1154⟩,⟨Z1949,(R Z5700 u126 126),Z1949,Z1949⟩,⟨(R u56 Z2791 56),(R (R Z7371 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4442 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1392,(R Z5275 u126 126),Z1392,Z1392⟩,⟨Z2175,(R (R Z6246 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u109 Z3150 109),(R Z7485 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4743 u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (R Z5441 u26 26) u90 90) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),Z6851,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,Z7667,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3764,Z152,Z152⟩,⟨Z1041,(R Z4950 u126 126),Z1041,Z1041⟩,⟨Z1784,(R (R Z5610 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4114 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1207,(R (R Z5195 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2029,(R Z5741 u126 126),Z2029,Z2029⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7388 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4472,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1420,(R Z5334 u87 87),Z1420,Z1420⟩,⟨(R u43 Z2218 43),Z6438,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 Z3252 127),Z7562,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z931 u90 90),Z4787,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1583,(R Z5492 u126 126),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7059 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3557,Z7708,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7782,(R u65 Z23 65)⟩,⟨Z991,(R (R Z4826 u26 26) u90 90),Z991,Z991⟩,⟨(R Z1646 u16 16),(R Z5532 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2508 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z183,Z3849,Z183,Z183⟩,⟨Z1099,(R (R Z4980 u26 26) u90 90),Z1099,Z1099⟩,⟨Z1866,(R (R Z5638 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4317 u26 26) u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5235 u26 26) u90 90),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2060,(R (R Z5794 u102 102) u126 126),Z2060,Z2060⟩,⟨(R Z2972 u26 26),Z7418,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4592 u102 102),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1466,Z5368,Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R (R Z6770 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3339,Z7602,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,Z7818,(R u1 Z45 1)⟩,⟨Z1007,Z4854,Z1007,Z1007⟩,⟨(R Z1672 u80 80),(R (R Z5561 u87 87) u102 102),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7291 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3878,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1133 70),Z5003,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1887,(R Z5669 u124 124),Z1887,Z1887⟩,⟨(R u56 Z2748 56),(R (R Z7359 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4421 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1362,(R Z5256 u126 126),Z1362,Z1362⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R Z5860 u124 124) u126 126),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3067,Z7449,Z3067,Z3067⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4700 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1507,(R (R Z5415 u124 124) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2303 45),Z6813,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3420,(R Z7651 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7839 u64 64),(R u1 Z104 1)⟩,⟨Z1029,(R (R Z4901 u124 124) u126 126),Z1029,Z1029⟩,⟨Z1749,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,(R Z4040 u124 124),Z308,Z308⟩,⟨Z1159,(R Z5027 u126 126),Z1159,Z1159⟩,⟨(R Z1965 u6 6),Z5711,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7375 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4447 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,(R Z5285 u102 102),Z1397,Z1397⟩,⟨Z2196,(R (R Z6261 u16 16) u80 80),Z2196,Z2196⟩,⟨(R Z3179 u64 64),Z7507,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4749 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1547,Z5449,Z1547,Z1547⟩,⟨(R u109 Z2327 109),Z6872,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3495,Z7675,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3793,Z161,Z161⟩,⟨Z1056,(R Z4958 u102 102),Z1056,Z1056⟩,⟨(R u107 Z1815 107),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2633 56),(R (R Z7324 u16 16) u80 80),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z360,(R (R Z4202 u26 26) u90 90),Z360,Z360⟩,⟨(R u56 Z1211 56),Z5203,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2043 u111 111),(R Z5758 u124 124),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u49 Z2902 49),(R (R Z7392 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4496,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R (R Z5340 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2225 43),Z6474,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7567,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨Z941,Z4792,Z941,Z941⟩,⟨Z1599,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1599,Z1599⟩,⟨(R Z2456 u64 64),(R (R Z7064 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,Z7746,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7787,(R u65 Z27 65)⟩,⟨Z995,(R (R (R Z4830 u26 26) u90 90) u102 102),Z995,Z995⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5540 u87 87) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1106,(R (R Z4984 u26 26) u90 90),Z1106,Z1106⟩,⟨Z1874,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1874,Z1874⟩,⟨(R u113 Z2712 113),(R (R Z7346 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z429,Z4326,Z429,Z429⟩,⟨Z1270,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1270,Z1270⟩,⟨Z2064,(R Z5805 u126 126),Z2064,Z2064⟩,⟨(R (R Z2996 u90 90) u124 124),Z7423,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4604,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1472,Z5376,Z1472,Z1472⟩,⟨(R u43 Z2250 43),(R (R Z6774 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3357,Z7613,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,Z7823,(R u65 Z65 65)⟩,⟨Z1017,Z4862,Z1017,Z1017⟩,⟨(R Z1677 u80 80),(R (R Z5574 u87 87) u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1137 70),(R Z5010 u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1892 45),(R Z5677 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2754,(R (R Z7363 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4426 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1383,(R Z5265 u124 124),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6010,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3077 u64 64),Z7457,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4734,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1516,(R (R Z5431 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u45 Z2310 45),Z6824,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3436,Z7657,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z7844,(R u65 Z118 65)⟩,⟨Z1033,Z4927,Z1033,Z1033⟩,⟨Z1771,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,(R (R Z4070 u26 26) u90 90),Z328,Z328⟩,⟨Z1163,Z5036,Z1163,Z1163⟩,⟨Z1996,Z5720,Z1996,Z1996⟩,⟨(R u56 Z2846 56),(R (R Z7379 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4452 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1408,Z5298,Z1408,Z1408⟩,⟨Z2202,(R (R Z6278 u16 16) u80 80),Z2202,Z2202⟩,⟨(R Z3184 u64 64),Z7525,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4772,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5461 u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2331 45),(R Z6877 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3501,Z7680,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z165,Z3801,Z165,Z165⟩,⟨Z1067,(R Z4964 u126 126),Z1067,Z1067⟩,⟨Z1837,(R (R Z5620 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u56 Z2646 56),(R (R Z7328 u16 16) u80 80),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4220,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),Z5213,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2048 u111 111),(R (R Z5765 u102 102) u124 124),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2934 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z607,(R Z4524 u102 102),Z607,Z607⟩,⟨(R Z1434 u26 26),(R (R (R Z5344 u26 26) u90 90) u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2230 107),Z6522,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7571,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z960,Z4804,Z960,Z960⟩,⟨(R u127 Z1605 127),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7098,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3585,(R Z7758 u64 64),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7764,(R u1 Z8 1)⟩,⟨(R Z983 u87 87),(R Z4814 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u127 Z1617 127),(R Z5521 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7165,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z174,Z3829,Z174,Z174⟩,⟨(R Z1090 u87 87),(R Z4970 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1853,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1853,Z1853⟩,⟨Z2670,(R (R Z7334 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z385,(R Z4246 u126 126),Z385,Z385⟩,⟨Z1238,(R Z5224 u87 87),Z1238,Z1238⟩,⟨Z2053,(R Z5776 u124 124),Z2053,Z2053⟩,⟨Z2949,Z7406,Z2949,Z2949⟩⟩,⟨⟨Z615,Z4556,Z615,Z615⟩,⟨Z1456,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1456,Z1456⟩,⟨(R u107 Z2239 107),(R (R Z6748 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3324,(R Z7577 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7792,(R u65 Z32 65)⟩,⟨Z1000,(R (R (R Z4836 u26 26) u90 90) u126 126),Z1000,Z1000⟩,⟨Z1656,(R (R Z5548 u87 87) u124 124),Z1656,Z1656⟩,⟨(R u113 Z2517 113),Z7229,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z193,Z3866,Z193,Z193⟩,⟨Z1122,Z4991,Z1122,Z1122⟩,⟨Z1880,Z5658,Z1880,Z1880⟩,⟨(R u113 Z2720 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,(R (R (R Z4370 u26 26) u87 87) u90 90),Z455,Z455⟩,⟨(R Z1301 u90 90),(R (R (R Z5245 u26 26) u90 90) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2069 56),(R (R Z5830 u102 102) u126 126),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u43 Z3009 43),Z7429,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4632 u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1492,(R Z5388 u126 126),Z1492,Z1492⟩,⟨(R u107 Z2272 107),Z6781,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3395,(R Z7629 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R Z7832 u64 64),(R u65 Z70 65)⟩,⟨Z1022,(R Z4873 u124 124),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5587 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z3999 u26 26) u90 90),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1149,(R Z5018 u124 124),Z1149,Z1149⟩,⟨(R u109 Z1930 109),Z5693,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7368 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4436 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1389,Z5271,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6238 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7479,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4740,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1523,(R (R Z5437 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u109 Z2316 109),Z6844,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,Z7663,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R Z7851 u64 64),(R u65 Z130 65)⟩,⟨Z1038,(R Z4934 u124 124),Z1038,Z1038⟩,⟨(R Z1780 u102 102),(R (R (R Z5606 u26 26) u90 90) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4092 u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1203,(R Z5049 u126 126),Z1203,Z1203⟩,⟨Z2023,(R (R Z5730 u102 102) u126 126),Z2023,Z2023⟩,⟨(R u56 Z2856 56),(R (R Z7385 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z573,(R (R (R Z4463 u26 26) u90 90) u126 126),Z573,Z573⟩,⟨Z1413,(R (R Z5314 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 Z3244 127),(R Z7545 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4781 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1577,(R Z5479 u126 126),Z1577,Z1577⟩,⟨(R u109 Z2356 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3528,(R Z7686 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7768 u64 64),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),(R Z4821 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1627,(R Z5527 u87 87),Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R (R Z7174 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3845,Z178,Z178⟩,⟨Z1095,(R (R Z4976 u87 87) u124 124),Z1095,Z1095⟩,⟨Z1862,(R (R Z5633 u26 26) u90 90),Z1862,Z1862⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7338 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u70 Z392 70),Z4280,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1248 u87 87),(R Z5230 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u56 Z2057 56),(R (R Z5786 u124 124) u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2968 u26 26),Z7414,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4580 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5361 u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2243 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3328,Z7599,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,Z7813,(R u1 Z39 1)⟩,⟨Z1004,(R Z4846 u124 124),Z1004,Z1004⟩,⟨Z1664,(R (R Z5556 u87 87) u124 124),Z1664,Z1664⟩,⟨Z2522,Z7279,Z2522,Z2522⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3875,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1128,Z4997,Z1128,Z1128⟩,⟨Z1884,(R Z5664 u102 102),Z1884,Z1884⟩,⟨(R u56 Z2736 56),(R (R Z7356 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4384 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1306,Z5252,Z1306,Z1306⟩,⟨Z2093,(R Z5845 u126 126),Z2093,Z2093⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7440,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4676,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1499,(R Z5406 u126 126),Z1499,Z1499⟩,⟨(R u45 Z2299 45),Z6794,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3413,Z7647,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R Z7836 u64 64),(R u1 Z92 1)⟩,⟨Z1026,(R (R Z4881 u102 102) u126 126),Z1026,Z1026⟩,⟨Z1742,(R (R Z5591 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨Z1955,(R (R Z5705 u124 124) u126 126),Z1955,Z1955⟩,⟨(R u56 Z2797 56),(R (R Z7372 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4444 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1393,(R Z5277 u102 102),Z1393,Z1393⟩,⟨Z2176,(R (R Z6250 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u109 Z3151 109),Z7502,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1541 u26 26),Z5443,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2324 109),(R Z6855 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,Z7668,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z158,Z158⟩,⟨Z1044,(R (R Z4953 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u43 Z1789 43),(R (R Z5611 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4116 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1208 56),(R Z5200 u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(R Z5744 u124 124),Z2032,Z2032⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7389 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4478,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,(R Z5335 u87 87),Z1421,Z1421⟩,⟨(R u43 Z2222 43),Z6458,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 Z3255 127),(R Z7563 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z932,Z4788,Z932,Z932⟩,⟨Z1584,(R Z5497 u126 126),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7060 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3559,Z7718,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7783,(R u65 Z24 65)⟩,⟨Z992,(R (R Z4827 u26 26) u90 90),Z992,Z992⟩,⟨(R Z1647 u64 64),(R Z5533 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7179 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,Z3854,Z184,Z184⟩,⟨Z1100,(R (R Z4981 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1869,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,(R (R Z4318 u26 26) u90 90),Z406,Z406⟩,⟨(R Z1253 u120 120),(R (R Z5236 u26 26) u90 90),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2061 56),Z5797,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7419,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4596,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1467,(R Z5371 u126 126),Z1467,Z1467⟩,⟨(R u43 Z2247 43),(R (R Z6771 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3351,Z7603,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3675,Z7819,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1008,(R Z4857 u126 126),Z1008,Z1008⟩,⟨(R Z1674 u80 80),(R (R (R Z5564 u87 87) u102 102) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3879,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,(R Z5004 u102 102),Z1134,Z1134⟩,⟨Z1888,(R Z5670 u126 126),Z1888,Z1888⟩,⟨(R u56 Z2749 56),(R (R Z7360 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4422 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1365,Z5258,Z1365,Z1365⟩,⟨(R (R Z2099 u102 102) u120 120),(R (R Z5866 u124 124) u126 126),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R Z3073 u64 64),(R Z7452 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z724,(R Z4704 u126 126),Z724,Z724⟩,⟨Z1513,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1513,Z1513⟩,⟨(R u45 Z2306 45),Z6819,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,Z7654,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z7841 u64 64),(R u65 Z115 65)⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨Z1754,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1754,Z1754⟩,⟨Z2574,(R (R Z7309 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z309,(R Z4042 u126 126),Z309,Z309⟩,⟨Z1160,(R Z5031 u102 102),Z1160,Z1160⟩,⟨(R Z1966 u6 6),Z5712,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2841 56),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4448 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1401,(R Z5287 u102 102),Z1401,Z1401⟩,⟨Z2197,(R (R Z6262 u16 16) u80 80),Z2197,Z2197⟩,⟨(R Z3180 u64 64),Z7510,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4768,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1548 78),(R Z5451 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6873 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3496,(R Z7677 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3794,Z162,Z162⟩,⟨Z1063,Z4959,Z1063,Z1063⟩,⟨(R u107 Z1818 107),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2636,(R (R Z7325 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨Z363,(R (R Z4204 u26 26) u90 90),Z363,Z363⟩,⟨(R u56 Z1214 56),(R Z5205 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2044 u111 111),(R Z5759 u126 126),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2921 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,(R Z4508 u126 126),Z593,Z593⟩,⟨Z1431,(R (R Z5341 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u107 Z2226 107),Z6478,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7568,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨Z954,(R Z4797 u126 126),Z954,Z954⟩,⟨Z1601,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1601,Z1601⟩,⟨(R Z2457 u16 16),(R (R Z7065 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3575,Z7750,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z7788,(R u65 Z28 65)⟩,⟨Z996,(R (R Z4831 u26 26) u90 90),Z996,Z996⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5543 u87 87) u102 102),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z3861,Z188,Z188⟩,⟨Z1108,(R (R Z4985 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1875,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1275 u26 26),(R (R Z5240 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u56 Z2065 56),(R (R Z5814 u124 124) u126 126),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7424,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4612 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1473,(R Z5380 u126 126),Z1473,Z1473⟩,⟨(R u43 Z2251 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3359,(R Z7622 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3684,Z7825,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1018,(R Z4865 u124 124),Z1018,Z1018⟩,⟨Z1678,(R (R Z5575 u87 87) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2531 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3990,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1138 70),Z5012,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u45 Z1898 45),(R Z5682 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7364 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4428 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1384,(R Z5266 u126 126),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6106 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3078 u64 64),(R Z7460 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4736,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1517,(R (R Z5432 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u45 Z2311 45),(R Z6828 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3437,Z7658,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7845 u64 64),(R u65 Z125 65)⟩,⟨Z1034,Z4928,Z1034,Z1034⟩,⟨Z1772,(R (R Z5601 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R (R Z7313 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,(R (R Z4072 u26 26) u90 90),Z331,Z331⟩,⟨Z1164,(R Z5040 u126 126),Z1164,Z1164⟩,⟨Z2017,(R Z5722 u124 124),Z2017,Z2017⟩,⟨(R u56 Z2847 56),(R (R Z7381 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1409,(R Z5301 u126 126),Z1409,Z1409⟩,⟨Z2203,(R (R Z6282 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u127 Z3238 127),Z7526,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨Z883,Z4774,Z883,Z883⟩,⟨Z1572,(R Z5462 u126 126),Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R Z6880 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3503,(R Z7681 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z166,Z3823,Z166,Z166⟩,⟨Z1068,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1068,Z1068⟩,⟨Z1843,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1843,Z1843⟩,⟨(R u56 Z2647 56),(R (R Z7330 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4224 u102 102),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1218,(R Z5214 u102 102),Z1218,Z1218⟩,⟨Z2049,(R (R Z5766 u102 102) u126 126),Z2049,Z2049⟩,⟨(R u113 Z2937 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z611,Z4532,Z611,Z611⟩,⟨(R Z1435 u26 26),(R (R Z5345 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2232 107),(R Z6530 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3317,Z7572,Z3317,Z3317⟩⟩,⟨⟨Z962,(R Z4805 u102 102),Z962,Z962⟩,⟨(R u127 Z1608 127),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2478,Z7109,Z2478,Z2478⟩,⟨Z3589,Z7759,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R Z7765 u64 64),(R u1 Z9 1)⟩,⟨(R Z984 u87 87),(R Z4817 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1619 u87 87),(R Z5522 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7166 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z175,Z3830,Z175,Z175⟩,⟨(R Z1091 u87 87),(R (R Z4971 u87 87) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1856,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z1856,Z1856⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7335 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z386,(R Z4248 u126 126),Z386,Z386⟩,⟨Z1239,(R Z5225 u87 87),Z1239,Z1239⟩,⟨Z2054,(R Z5777 u126 126),Z2054,Z2054⟩,⟨Z2957,Z7411,Z2957,Z2957⟩⟩,⟨⟨(R Z616 u80 80),(R Z4560 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1460 u90 90),(R Z5355 u102 102),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2240 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R Z7793 u64 64),(R u65 Z34 65)⟩,⟨Z1001,Z4838,Z1001,Z1001⟩,⟨Z1658,(R (R Z5549 u87 87) u126 126),Z1658,Z1658⟩,⟨(R u113 Z2518 113),Z7233,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R u70 Z1124 70),Z4993,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1881,(R Z5660 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2725 113),(R (R Z7353 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,(R (R (R Z4371 u26 26) u87 87) u90 90),Z459,Z459⟩,⟨(R Z1302 u90 90),Z5247,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2080,(R (R (R Z5835 u102 102) u124 124) u126 126),Z2080,Z2080⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7430,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4640 u102 102) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1493,(R Z5392 u102 102),Z1493,Z1493⟩,⟨(R u107 Z2273 107),Z6783,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3399,Z7639,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,Z7833,(R u65 Z71 65)⟩,⟨Z1023,(R Z4874 u126 126),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5588 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z4000 u26 26) u90 90),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1151,(R Z5019 u126 126),Z1151,Z1151⟩,⟨(R u109 Z1931 109),(R Z5696 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z7369 u16 16) u64 64) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4438 u26 26) u90 90) u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1390,Z5272,Z1390,Z1390⟩,⟨Z2155,(R (R Z6242 u16 16) u80 80),Z2155,Z2155⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7482 u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4741,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1528,(R (R Z5438 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u109 Z2317 109),Z6846,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,Z7664,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7852 u64 64),Z139⟩,⟨Z1039,(R Z4935 u126 126),Z1039,Z1039⟩,⟨Z1781,(R (R Z5608 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,Z4100,Z348,Z348⟩,⟨Z1204,(R (R Z5054 u124 124) u126 126),Z1204,Z1204⟩,⟨Z2025,Z5738,Z2025,Z2025⟩,⟨(R u56 Z2859 56),(R (R Z7386 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z579,(R (R (R Z4464 u26 26) u90 90) u126 126),Z579,Z579⟩,⟨Z1418,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z6302,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 Z3246 127),Z7552,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4782 u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1578,(R Z5483 u102 102),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7056 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3553,(R Z7687 u64 64),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7772,(R u65 Z21 65)⟩,⟨Z989,(R (R Z4823 u87 87) u124 124),Z989,Z989⟩,⟨Z1630,(R (R Z5529 u87 87) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3847,Z181,Z181⟩,⟨Z1096,(R (R Z4977 u87 87) u126 126),Z1096,Z1096⟩,⟨Z1863,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1863,Z1863⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7339 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u70 Z395 70),Z4296,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5232 u87 87) u124 124),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2058,(R Z5789 u102 102),Z2058,Z2058⟩,⟨(R Z2970 u26 26),Z7415,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4582 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1464 u124 124),Z5363,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2244 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3335,Z7600,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7814 u64 64),(R u1 Z43 1)⟩,⟨Z1005,(R Z4847 u126 126),Z1005,Z1005⟩,⟨Z1666,(R (R Z5557 u87 87) u126 126),Z1666,Z1666⟩,⟨(R u49 Z2524 49),(R Z7286 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3876,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1131 70),(R Z4999 u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1885,Z5665,Z1885,Z1885⟩,⟨(R u56 Z2745 56),(R (R Z7357 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4400 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨(R (R Z2096 u102 102) u120 120),(R (R Z5850 u124 124) u126 126),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u107 Z3045 107),Z7444,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4684 u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1503,(R Z5409 u124 124),Z1503,Z1503⟩,⟨(R u45 Z2300 45),Z6801,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3417,Z7648,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7837,(R u1 Z100 1)⟩,⟨Z1027,Z4884,Z1027,Z1027⟩,⟨Z1744,(R (R Z5592 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u113 Z2556 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,(R Z4020 u102 102),Z302,Z302⟩,⟨Z1156,Z5024,Z1156,Z1156⟩,⟨Z1960,Z5708,Z1960,Z1960⟩,⟨(R u127 Z2827 127),(R (R Z7373 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4445 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1394,(R Z5282 u124 124),Z1394,Z1394⟩,⟨Z2177,(R (R Z6254 u16 16) u80 80),Z2177,Z2177⟩,⟨Z3175,Z7504,Z3175,Z3175⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1543 u14 14),Z5445,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 Z2325 109),Z6864,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3771,Z159,Z159⟩,⟨Z1045,Z4954,Z1045,Z1045⟩,⟨(R u43 Z1802 43),(R (R Z5612 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z4194,Z353,Z353⟩,⟨Z1209,Z5201,Z1209,Z1209⟩,⟨Z2034,(R Z5745 u126 126),Z2034,Z2034⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7390 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z589,(R Z4484 u102 102),Z589,Z589⟩,⟨Z1422,(R (R Z5337 u87 87) u124 124),Z1422,Z1422⟩,⟨(R u43 Z2223 43),Z6466,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7565 u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R Z933 u90 90),Z4790,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1586,(R (R Z5506 u124 124) u126 126),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7062 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3560,(R Z7722 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7784,(R u65 Z25 65)⟩,⟨Z993,(R (R Z4828 u26 26) u90 90),Z993,Z993⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5537 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7181 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3858,Z185,Z185⟩,⟨Z1102,(R (R Z4982 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1870,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1870,Z1870⟩,⟨Z2705,(R (R Z7344 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4319 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1254,(R (R Z5237 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2062,Z5802,Z2062,Z2062⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7421,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4598,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1468,Z5373,Z1468,Z1468⟩,⟨(R u43 Z2248 43),(R (R Z6772 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3352,(R Z7604 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7821,(R u65 Z63 65)⟩,⟨Z1009,Z4859,Z1009,Z1009⟩,⟨(R Z1675 u80 80),(R (R Z5570 u87 87) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u70 Z1135 70),Z5006,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1889,Z5673,Z1889,Z1889⟩,⟨(R u56 Z2750 56),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4423 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1381,(R Z5260 u102 102),Z1381,Z1381⟩,⟨(R Z2100 u120 120),Z5970,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z3074 u64 64),Z7455,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4722 u124 124) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1514,(R (R Z5428 u87 87) u124 124),Z1514,Z1514⟩,⟨(R u45 Z2308 45),Z6822,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,Z7655,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7842 u64 64),(R u65 Z116 65)⟩,⟨Z1031,(R (R Z4924 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1755,(R (R Z5598 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z310,(R Z4044 u126 126),Z310,Z310⟩,⟨Z1161,(R (R Z5033 u102 102) u124 124),Z1161,Z1161⟩,⟨(R Z1967 u6 6),(R Z5714 u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2843 56),(R (R Z7377 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4450 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1404,(R (R Z5290 u102 102) u126 126),Z1404,Z1404⟩,⟨Z2200,(R (R Z6263 u16 16) u80 80),Z2200,Z2200⟩,⟨(R Z3181 u64 64),(R Z7511 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4769,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1553 78),(R Z5452 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,Z6874,Z2329,Z2329⟩,⟨Z3498,Z7678,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z163,Z3799,Z163,Z163⟩,⟨Z1064,Z4961,Z1064,Z1064⟩,⟨(R u107 Z1819 107),(R (R Z5618 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2642,(R (R Z7326 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨Z372,Z4206,Z372,Z372⟩,⟨Z1215,(R Z5206 u126 126),Z1215,Z1215⟩,⟨(R Z2046 u111 111),(R Z5762 u102 102),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2924 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨Z1432,(R (R Z5342 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u107 Z2228 107),Z6482,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7569,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z957,(R Z4799 u87 87),Z957,Z957⟩,⟨(R u127 Z1602 127),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7066 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3578,Z7752,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,Z7789,(R u65 Z29 65)⟩,⟨Z997,(R (R Z4832 u26 26) u90 90),Z997,Z997⟩,⟨Z1652,(R Z5544 u87 87),Z1652,Z1652⟩,⟨(R u113 Z2514 113),(R (R Z7185 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3862,Z189,Z189⟩,⟨Z1110,(R (R Z4986 u26 26) u90 90),Z1110,Z1110⟩,⟨Z1876,Z5653,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4340 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1278 u26 26),(R (R Z5241 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u56 Z2066 56),(R Z5818 u102 102),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7425,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4616 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z5382 u102 102),Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R (R Z6777 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3392,Z7623,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3686,(R Z7826 u64 64),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,(R Z4868 u102 102),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5578 u87 87) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z276 70),(R Z3996 u87 87),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1140 70),(R Z5013 u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u45 Z1899 45),(R (R Z5685 u102 102) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7365 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4430 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6170 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3105,Z7464,Z3105,Z3105⟩⟩,⟨⟨Z750,(R Z4737 u87 87),Z750,Z750⟩,⟨Z1518,(R (R Z5433 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u45 Z2312 45),Z6839,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R Z7659 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7847 u64 64),(R u65 Z126 65)⟩,⟨Z1035,(R Z4929 u102 102),Z1035,Z1035⟩,⟨Z1773,(R (R Z5602 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2591 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z335,Z4076,Z335,Z335⟩,⟨Z1165,Z5042,Z1165,Z1165⟩,⟨Z2018,(R Z5726 u102 102),Z2018,Z2018⟩,⟨(R u56 Z2850 56),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1410,(R Z5304 u124 124),Z1410,Z1410⟩,⟨Z2204,(R (R Z6286 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u127 Z3239 127),Z7527,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R Z904 u26 26),Z4775,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1573,(R Z5473 u102 102),Z1573,Z1573⟩,⟨(R u45 Z2334 45),(R Z6883 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3517,Z7682,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z167,Z3826,Z167,Z167⟩,⟨Z1076,(R Z4967 u87 87),Z1076,Z1076⟩,⟨Z1847,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1847,Z1847⟩,⟨Z2648,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z380 70),Z4232,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u56 Z1219 56),(R Z5220 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2050,Z5768,Z2050,Z2050⟩,⟨Z2942,Z7399,Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),(R Z4542 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1444,(R (R Z5346 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u107 Z2233 107),Z6590,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,Z7573,Z3319,Z3319⟩⟩,⟨⟨Z970,(R Z4810 u124 124),Z970,Z970⟩,⟨Z1610,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1610,Z1610⟩,⟨(R Z2482 u111 111),Z7112,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3591,Z7761,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7766,(R u1 Z18 1)⟩,⟨(R Z985 u87 87),(R (R Z4818 u87 87) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1625,(R Z5523 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2495 49),(R Z7169 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3831,Z176,Z176⟩,⟨Z1093,(R Z4973 u87 87),Z1093,Z1093⟩,⟨Z1858,(R (R (R (R Z5630 u26 26) u90 90) u102 102) u126 126),Z1858,Z1858⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7336 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z389,(R (R Z4262 u26 26) u90 90),Z389,Z389⟩,⟨Z1241,(R Z5226 u87 87),Z1241,Z1241⟩,⟨(R u56 Z2055 56),(R Z5780 u124 124),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2958,Z7412,Z2958,Z2958⟩⟩,⟨⟨(R Z617 u80 80),Z4568,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5358,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6765 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3326,Z7592,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,Z7803,(R u1 Z37 1)⟩,⟨Z1002,(R Z4841 u102 102),Z1002,Z1002⟩,⟨Z1660,(R (R Z5551 u87 87) u102 102),Z1660,Z1660⟩,⟨(R u113 Z2519 113),Z7234,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,(R Z4994 u102 102),Z1125,Z1125⟩,⟨Z1882,(R Z5661 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2726 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z463,(R (R (R Z4372 u26 26) u87 87) u90 90),Z463,Z463⟩,⟨(R Z1304 u90 90),Z5248,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,(R Z5840 u124 124),Z2082,Z2082⟩,⟨(R u107 Z3041 107),Z7432,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4644 u102 102) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1494,(R (R Z5395 u102 102) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2275 107),Z6788,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3410,Z7641,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,Z7834,(R u1 Z89 1)⟩,⟨Z1024,(R Z4876 u102 102),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5589 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4004,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1152,(R Z5021 u102 102),Z1152,Z1152⟩,⟨(R Z1939 u102 102),(R Z5699 u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2787,(R (R Z7370 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1391,(R Z5274 u124 124),Z1391,Z1391⟩,⟨Z2174,(R (R Z6245 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7484,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4742,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1534,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1534,Z1534⟩,⟨(R u109 Z2322 109),(R Z6847 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,Z7665,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1040,(R (R Z4939 u26 26) u90 90),Z1040,Z1040⟩,⟨(R Z1782 u102 102),(R (R (R Z5609 u26 26) u90 90) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2613 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4112 u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1205 56),(R Z5194 u87 87),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2026,(R Z5740 u124 124),Z2026,Z2026⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4470,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1419,(R Z5328 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z6330,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 Z3250 127),(R Z7560 u64 64),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4786 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1580,(R (R Z5485 u102 102) u124 124),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7057 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3555,Z7701,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7778,(R u65 Z22 65)⟩,⟨Z990,(R (R Z4824 u87 87) u126 126),Z990,Z990⟩,⟨Z1636,(R (R Z5530 u87 87) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2507 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3848,Z182,Z182⟩,⟨Z1097,(R (R Z4979 u26 26) u90 90),Z1097,Z1097⟩,⟨Z1864,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1864,Z1864⟩,⟨(R u49 Z2687 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z398,(R Z4304 u124 124),Z398,Z398⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5233 u87 87) u126 126),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2059 56),(R Z5791 u102 102),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2971 u26 26),Z7417,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4584 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5364,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),(R (R Z6769 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3337,Z7601,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R Z7817 u64 64),(R u1 Z44 1)⟩,⟨Z1006,Z4849,Z1006,Z1006⟩,⟨Z1669,(R (R Z5559 u87 87) u102 102),Z1669,Z1669⟩,⟨(R u49 Z2525 49),(R Z7289 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3877,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1132,(R Z5000 u126 126),Z1132,Z1132⟩,⟨Z1886,Z5666,Z1886,Z1886⟩,⟨(R u56 Z2746 56),(R (R Z7358 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4414 u87 87) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1361,(R Z5255 u124 124),Z1361,Z1361⟩,⟨(R Z2097 u102 102),(R Z5854 u124 124),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3066,Z7448,Z3066,Z3066⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4688 u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1506,(R Z5410 u126 126),Z1506,Z1506⟩,⟨(R u45 Z2301 45),Z6806,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3418,Z7650,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,Z7838,(R u1 Z101 1)⟩,⟨Z1028,(R Z4896 u126 126),Z1028,Z1028⟩,⟨Z1748,(R (R Z5593 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2557 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,⟨Z1158,(R Z5026 u124 124),Z1158,Z1158⟩,⟨Z1964,Z5710,Z1964,Z1964⟩,⟨(R u127 Z2830 127),(R (R Z7374 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4446 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1395,(R Z5283 u126 126),Z1395,Z1395⟩,⟨Z2178,(R (R Z6258 u16 16) u80 80),Z2178,Z2178⟩,⟨Z3176,Z7506,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4748 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5446 u102 102),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),Z6869,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3493,Z7674,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3773,Z160,Z160⟩,⟨Z1051,Z4957,Z1051,Z1051⟩,⟨Z1807,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1807,Z1807⟩,⟨Z2628,(R (R Z7323 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z359,(R Z4200 u87 87),Z359,Z359⟩,⟨(R u56 Z1210 56),Z5202,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2038,(R Z5753 u102 102),Z2038,Z2038⟩,⟨Z2893,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),Z4492,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1423,(R (R Z5338 u87 87) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2224 43),Z6470,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7566 u64 64),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4791 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1589,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1589,Z1589⟩,⟨Z2435,(R (R Z7063 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3561,(R Z7740 u64 64),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R Z7786 u64 64),(R u65 Z26 65)⟩,⟨Z994,(R (R Z4829 u26 26) u90 90),Z994,Z994⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5539 u87 87) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3859,Z186,Z186⟩,⟨Z1104,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1104,Z1104⟩,⟨Z1873,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4320 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1267,(R (R Z5238 u26 26) u90 90),Z1267,Z1267⟩,⟨(R u56 Z2063 56),(R Z5804 u124 124),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7422 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4600,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1471,Z5375,Z1471,Z1471⟩,⟨(R u43 Z2249 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7822 u64 64),(R u65 Z64 65)⟩,⟨Z1016,(R Z4860 u102 102),Z1016,Z1016⟩,⟨(R Z1676 u80 80),(R Z5572 u87 87),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2529 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1136,Z5007,Z1136,Z1136⟩,⟨Z1890,Z5674,Z1890,Z1890⟩,⟨Z2753,(R (R Z7362 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4424 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨(R (R Z2101 u102 102) u120 120),Z5982,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R Z3075 u64 64),Z7456,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4724 u124 124) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1515,(R (R Z5429 u87 87) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2309 45),Z6823,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,Z7656,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7843,(R u65 Z117 65)⟩,⟨Z1032,Z4925,Z1032,Z1032⟩,⟨Z1756,(R (R Z5599 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R (R Z7311 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z320,Z4056,Z320,Z320⟩,⟨Z1162,(R (R Z5034 u102 102) u126 126),Z1162,Z1162⟩,⟨(R Z1969 u6 6),Z5719,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2844 56),(R (R Z7378 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4451 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1407,(R Z5296 u126 126),Z1407,Z1407⟩,⟨Z2201,(R (R Z6270 u16 16) u80 80),Z2201,Z2201⟩,⟨(R Z3182 u64 64),Z7522,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4771 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1559 78),Z5455,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2330 45),Z6876,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,Z7679,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z164,Z3800,Z164,Z164⟩,⟨Z1065,(R Z4963 u124 124),Z1065,Z1065⟩,⟨(R u107 Z1828 107),(R (R Z5619 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2645 56),(R (R Z7327 u16 16) u80 80),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4208,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u56 Z1216 56),(R (R Z5209 u26 26) u90 90),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2047 u111 111),(R Z5763 u102 102),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2928 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z605,Z4520,Z605,Z605⟩,⟨Z1433,(R (R Z5343 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u107 Z2229 107),Z6486,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 Z3300 127),Z7570,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z959,(R (R Z4800 u26 26) u90 90),Z959,Z959⟩,⟨Z1604,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3581,Z7754,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7790 u64 64),(R u65 Z30 65)⟩,⟨Z998,(R (R Z4833 u26 26) u90 90),Z998,Z998⟩,⟨Z1653,(R Z5545 u87 87),Z1653,Z1653⟩,⟨(R u113 Z2515 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z3863,Z190,Z190⟩,⟨Z1113,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1113,Z1113⟩,⟨Z1877,Z5654,Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R (R Z7350 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4364 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1279 u26 26),(R (R Z5242 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2067,(R (R Z5821 u102 102) u126 126),Z2067,Z2067⟩,⟨Z2999,Z7426,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),(R Z4624 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1489,Z5384,Z1489,Z1489⟩,⟨(R u107 Z2269 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3393,(R Z7626 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3688,Z7828,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1020,Z4869,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5579 u87 87) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z3997 u26 26) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1141 70),Z5014,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u45 Z1905 45),Z5687,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7366 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z512,(R (R Z4432 u26 26) u90 90),Z512,Z512⟩,⟨Z1387,(R Z5269 u102 102),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6186,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3113 45),Z7469,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z764,(R (R Z4738 u26 26) u90 90),Z764,Z764⟩,⟨Z1519,(R (R Z5434 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2314 109),Z6841,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,Z7661,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7848 u64 64),(R u65 Z127 65)⟩,⟨Z1036,Z4931,Z1036,Z1036⟩,⟨(R Z1778 u102 102),(R (R Z5603 u26 26) u90 90),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z341,Z4080,Z341,Z341⟩,⟨Z1167,(R Z5044 u124 124),Z1167,Z1167⟩,⟨Z2020,(R Z5727 u102 102),Z2020,Z2020⟩,⟨(R u56 Z2852 56),(R (R Z7383 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z559,(R (R (R Z4461 u26 26) u90 90) u126 126),Z559,Z559⟩,⟨Z1411,(R Z5305 u126 126),Z1411,Z1411⟩,⟨Z2206,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2206,Z2206⟩,⟨(R u127 Z3241 127),Z7529,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4776 u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1574,Z5474,Z1574,Z1574⟩,⟨(R u45 Z2335 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3519,Z7683,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z172,Z3827,Z172,Z172⟩,⟨Z1077,(R Z4968 u87 87),Z1077,Z1077⟩,⟨Z1849,(R (R (R Z5625 u26 26) u90 90) u102 102),Z1849,Z1849⟩,⟨Z2652,(R (R Z7332 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u70 Z382 70),Z4236,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u56 Z1220 56),(R (R (R Z5222 u26 26) u87 87) u90 90),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2051,(R Z5771 u124 124),Z2051,Z2051⟩,⟨Z2946,Z7401,Z2946,Z2946⟩⟩,⟨⟨(R Z613 u80 80),(R Z4544 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R (R Z5347 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u107 Z2234 107),Z6694,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,Z7574,Z3321,Z3321⟩⟩,⟨⟨Z972,(R Z4811 u126 126),Z972,Z972⟩,⟨(R u127 Z1611 127),(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7140,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3601,(R Z7762 u64 64),Z3601,Z3601⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33192 ok33192)
