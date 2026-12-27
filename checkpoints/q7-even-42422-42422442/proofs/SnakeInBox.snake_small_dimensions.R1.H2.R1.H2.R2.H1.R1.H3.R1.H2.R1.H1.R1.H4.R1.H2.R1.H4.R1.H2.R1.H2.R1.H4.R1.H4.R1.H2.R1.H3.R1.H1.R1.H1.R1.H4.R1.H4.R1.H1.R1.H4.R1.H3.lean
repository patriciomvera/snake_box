import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s23557 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214867447862) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 102266796671030) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443753096) (lf 7674701293364533772296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307833233580)) (node (node (lf 110511187370119) (lf 105564660170768) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125925) (lf 950350789967396872) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 828759099197292592) (lf 53331750395921) (lf 53331750395921)) (lf 25636552766)) (node (node (lf 1187857) (lf 1008908581313708056) (lf 1187857) (lf 1187857)) (node (lf 34638441930803) (lf 122606553661476) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385289) (lf 1071971073274806334) (lf 5973385289) (lf 5973385289)) (lf 3408201)) (node (node (lf 10268893319) (lf 100067101294632) (lf 10268893319) (lf 10268893319)) (node (lf 105015844192414) (lf 1044957720908464176) (lf 105015844192414) (lf 105015844192414)) (lf 1925315) (lf 878285499884830736))) (node (node (node (lf 7158066364012550996100) (lf 116560715481123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 1008922876843917396) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 882793497290637324) (lf 44535388872717) (lf 44535388872717)) (lf 202317387923504)) (node (node (lf 5033287691) (lf 1008908580776837136) (lf 5033287691) (lf 5033287691)) (node (lf 3288653839) (lf 1004393985764278284) (lf 3288653839) (lf 3288653839)) (node (lf 1008921229322191048) (lf 1062953976402378814) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3457297)) (node (node (lf 97316511015049) (lf 102265184911390) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015642742935) (lf 129756533358700) (lf 105015642742935) (lf 105015642742935)) (lf 614427) (lf 3424599)) (node (node (lf 88520954929301) (lf 954863182198259752) (lf 88520954929301) (lf 88520954929301)) (node (lf 1663171) (lf 950373883738456132) (lf 1663171) (lf 1663171)) (lf 15638241445) (lf 102264782217240))) (node (node (node (lf 11074117765) (lf 1008919579315667022) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 112163072458828) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 1071953477867274254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547829)) (node (node (lf 112709673787531) (lf 7822131139562495524888) (lf 112709673787531) (lf 112709673787531)) (node (lf 105564995944592) (lf 130856044822540) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308434414017740820) (lf 6789194542823244169252) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195173)) (node (node (lf 7674638247921714299016) (lf 102266662273054) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416639157) (lf 950367284655325222) (lf 12416639157) (lf 12416639157)) (lf 9224371956932425629850) (lf 3228003)) (node (node (lf 12550627475) (lf 927853678659469352) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 134156392325236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 105564056305694))) (node (node (node (lf 13355835527) (lf 864777999537651728) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 954875284074168396) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297806) (lf 1044925284241702948) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007257)) (node (node (lf 5301739535) (lf 819754098428919832) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 1044957718626762766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 1071957877524463654) (lf 1777875) (lf 1777875)) (lf 3359031)) (node (node (lf 117110136283283) (lf 927843788423544862) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078634) (lf 1044957720505810986) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15101206689) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 12886425772) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135164195684672269221896) (lf 7674584199774221926408) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846266603) (lf 12886311075)))) (node (node (node (node (lf 1106053) (lf 900827140072210486) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 1008906384169500726) (lf 303139) (lf 303139)) (node (lf 5302214667) (lf 8707800026287440527368) (lf 5302214667) (lf 5302214667)) (lf 131407344877774)) (node (node (lf 110511187435657) (lf 105565197041680) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 1004403881100640264) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416017) (lf 130853696176176) (lf 5436416017) (lf 5436416017)) (lf 3252619)) (node (node (lf 26939175837705) (lf 954868684320047128) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772698647) (lf 116010289201200) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 1071986467645784144) (lf 5973286937) (lf 5973286937)) (lf 3457357)) (node (node (lf 10671546503) (lf 116559775957032) (lf 10671546503) (lf 10671546503)) (node (lf 12953575601) (lf 130856850423856) (lf 12953575601) (lf 12953575601)) (lf 8929278100447367282850) (lf 878301992559493136))) (node (node (node (lf 4630585349) (lf 123158390063200) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 954865387798429750) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12248998395249496195084) (lf 7674638245168773726220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7852679219)) (node (node (lf 10403045515) (lf 954868683783176208) (lf 10403045515) (lf 10403045515)) (node (lf 4228210703) (lf 1004399483322499084) (lf 4228210703) (lf 4228210703)) (node (lf 1728595) (lf 1062957274937262148) (lf 1728595) (lf 1728595)) (lf 3408153)) (node (node (lf 114910844559503) (lf 927828389891735582) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651925142) (lf 1004393987374891044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810635) (lf 3440987)) (node (node (lf 6789122479188201341064) (lf 112162668904488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681079912863791333380) (lf 1044957723055947856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 927848735823216664))) (node (node (node (lf 13221798021) (lf 810731505474273296) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 954873084648259656) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854107422429315212) (lf 765699907515662356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543)) (node (node (lf 112711552868493) (lf 819738698689347608) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378164161762451490) (lf 116009215311886) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 9003002018649834406084) (lf 7674674287159932289060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326245)) (node (node (lf 3422724115) (lf 954862087652933662) (lf 3422724115) (lf 3422724115)) (node (lf 106115288703129) (lf 130856850341926) (lf 106115288703129) (lf 106115288703129)) (lf 123160135106764) (lf 3211625)) (node (node (lf 172045) (lf 100067639132214) (lf 172045) (lf 172045)) (node (lf 13893181639) (lf 7231790284410349322248) (lf 13893181639) (lf 13893181639)) (lf 7047274537) (lf 927848736225869854))) (node (node (node (lf 1122313) (lf 98965710503952) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1008922877649223764) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 801732003874881574) (lf 53331750412365) (lf 53331750412365)) (lf 1908921)) (node (node (lf 113809185431691) (lf 954862087250280472) (lf 113809185431691) (lf 113809185431691)) (node (lf 99517816152213) (lf 1098994317085540366) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 1071971071932629034) (lf 1777815) (lf 1777815)) (lf 3211577)) (node (node (lf 117110136283269) (lf 918839887703670814) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 130856850374698) (lf 1564735) (lf 1564735)) (lf 942187) (lf 3375485)) (node (node (lf 8191210140077751713934) (lf 123157785968736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 7674593206973476683784) (lf 114912455614601) (lf 114912455614601)) (lf 16040943819) (lf 123156846370912)))) (node (node (node (node (lf 1597573) (lf 954863182198366262) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 123157786034272) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 1071984263790657544) (lf 15772278987) (lf 15772278987)) (lf 16040902862)) (node (node (lf 900803497552822404) (lf 837769595913158672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 1062965519663857672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 936849888300892216) (lf 114912858316945) (lf 114912858316945)) (lf 3514795)) (node (node (lf 10035389090457605750796) (lf 7822338305145354944536) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015777091763) (lf 104464342736958) (lf 105015777091763) (lf 105015777091763)) (lf 14564368537) (lf 3490127)) (node (node (lf 31337759301641) (lf 12886376488) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526433) (lf 130856045133874) (lf 12953526433) (lf 12953526433)) (lf 7315693637) (lf 1008913528579162128))) (node (node (node (lf 2483200005) (lf 112163273834572) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 927847088569040950) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 8560226075896518934540) (lf 130305886871693) (lf 130305886871693)) (lf 2007157)) (node (node (lf 13624500363) (lf 711652306692849688) (lf 13624500363) (lf 13624500363)) (node (lf 1360121175547887630) (lf 1004407179904008204) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 1990867) (lf 1062977066146562152) (lf 1990867) (lf 1990867)) (lf 3391773)) (node (node (lf 97317584773261) (lf 819749700785061918) (lf 97317584773261) (lf 97317584773261)) (node (lf 1515577) (lf 1044957720103157796) (lf 1515577) (lf 1515577)) (lf 2056415) (lf 3375457)) (node (node (lf 7969822190145161576584) (lf 109964048269352) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125907840344261) (lf 1098994321514725456) (lf 125907840344261) (lf 125907840344261)) (lf 7047274535) (lf 98966649987102))) (node (node (node (lf 1543626759) (lf 7379382255796850196496) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999399) (lf 954876383183142990) (lf 57728185999399) (lf 57728185999399)) (node (lf 1504246261309063182) (lf 1071953478269927444) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 2023667)) (node (node (lf 918828891648401546) (lf 954846689523728408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102816485367955) (lf 1004396184921784334) (lf 102816485367955) (lf 102816485367955)) (node (lf 729159) (lf 1071971071529975844) (lf 729159) (lf 729159)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 7379517371482252951582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864792845495992472) (lf 950357389318963242) (lf 864792845495992472) (lf 864792845495992472)) (lf 1843297) (lf 3375473)) (node (node (lf 1288063580369010710) (lf 116560313548884) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 13893165191) (lf 765699906710355976) (lf 13893165191) (lf 13893165191)) (lf 15638257865) (lf 107214597963816))) (node (node (node (lf 40133852274697) (lf 900799095143464976) (lf 40133852274697) (lf 40133852274697)) (node (lf 837764100167843978) (lf 8265069198701746569292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465225) (lf 1062940782262845478) (lf 5436465225) (lf 5436465225)) (lf 16846250171)) (node (node (lf 113810124955787) (lf 7379517368183718068248) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025317) (lf 950356288330924052) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827015) (lf 8560118009296671146032) (lf 1827015) (lf 1827015)) (lf 3350935)) (node (node (lf 954862087049461892) (lf 7822320294045380313118) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516127) (lf 950360688256548912) (lf 516127) (lf 516127)) (lf 1990885) (lf 3359103)) (node (node (lf 106113677910161) (lf 116561118855252) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668906181) (lf 6789194527430081380360) (lf 128107668906181) (lf 128107668906181)) (lf 9224444023324234301610) (lf 100067638272054)))) (node (node (node (node (lf 1204363) (lf 13087801530) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 116561118920788) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 747685508469276684) (lf 1679437) (lf 1679437)) (lf 7315529777)) (node (node (lf 1006739467) (lf 7822239221555506102288) (lf 1006739467) (lf 1006739467)) (node (lf 3288686631) (lf 1004384090159480844) (lf 3288686631) (lf 3288686631)) (node (lf 123709085556937) (lf 1098979474886524984) (lf 123709085556937) (lf 123709085556937)) (lf 3293453)) (node (node (lf 88520417992845) (lf 8265096191712208519192) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015777091751) (lf 116012436684880) (lf 105015777091751) (lf 105015777091751)) (lf 1777865) (lf 3473749)) (node (node (lf 10330573011789929414664) (lf 105565330522152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 130856045183032) (lf 565315) (lf 565315)) (lf 6778560549) (lf 98966247596056))) (node (node (node (lf 10000343173) (lf 123158390112352) (lf 10000343173) (lf 10000343173)) (node (lf 100066766635142) (lf 7822338321638029361206) (lf 100066766635142) (lf 100066766635142)) (node (lf 130306155323533) (lf 6493920524759159963662) (lf 130306155323533) (lf 130306155323533)) (lf 16443662549)) (node (node (lf 1140957189) (lf 837756402310299672) (lf 1140957189) (lf 1140957189)) (node (lf 401425) (lf 1004417075508805644) (lf 401425) (lf 401425)) (node (lf 64327135043605) (lf 6789149506826970382372) (lf 64327135043605) (lf 64327135043605)) (lf 3473695)) (node (node (lf 114909770817673) (lf 927836091842150430) (lf 114909770817673) (lf 114909770817673)) (node (lf 171527639580696) (lf 950356289538883622) (lf 171527639580696) (lf 171527639580696)) (lf 1728667) (lf 3490145)) (node (node (lf 221195) (lf 123158187999272) (lf 221195) (lf 221195)) (node (lf 125908377182341) (lf 1099005866588143720) (lf 125908377182341) (lf 125908377182341)) (lf 15638257831) (lf 819744752982736926))) (node (node (node (lf 10134560903) (lf 711647908646338576) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 927851487286640712) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 765702107344224292) (lf 131405666967695) (lf 131405666967695)) (lf 16577781943)) (node (node (lf 1140973579) (lf 102266125352984) (lf 1140973579) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 1004403881503293454) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974919) (lf 8560081975002093977638) (lf 974919) (lf 974919)) (lf 3457327)) (node (node (lf 5704458261) (lf 8264961087021922041886) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 950367284923760682) (lf 105015911211163) (lf 105015911211163)) (lf 23623114832) (lf 3482023)) (node (node (lf 88521357615247) (lf 918834391085056054) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120437257) (lf 936836692550746120) (lf 44535120437257) (lf 44535120437257)) (lf 7315742763) (lf 113262784528424))) (node (node (node (lf 79791760605864921497911300) (lf 1008885487810969616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 1004380791356112904) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465169) (lf 828755800662409258) (lf 5436465169) (lf 5436465169)) (lf 3129462)) (node (node (lf 927820697673220230) (lf 105565599760408) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098979476296319124) (lf 1044951121959649300) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1630359) (lf 1071971072335282224) (lf 1630359) (lf 1630359)) (lf 3260741)) (node (node (lf 3691192343) (lf 7822347315643144585246) (lf 3691192343) (lf 3691192343)) (node (lf 105015911309471) (lf 950367285326413872) (lf 105015911309471) (lf 105015911309471)) (lf 1990887) (lf 3473791)) (node (node (lf 123705863905425) (lf 1008916279237279816) (lf 123705863905425) (lf 123705863905425)) (node (lf 7969930299079227113608) (lf 1071953477464621064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 893005) (lf 109963243708488))))) (node (node (node (node (node (lf 155655) (lf 105565331415094) (lf 155655) (lf 155655)) (node (lf 1008911880453079192) (lf 105565331554358) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (lf 1067481769849749676)) (node (node (lf 84122371432581) (lf 1008900884195442704) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 950352988990685192) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448785) (lf 855780696961564720) (lf 5436448785) (lf 5436448785)) (lf 1843393)) (node (node (lf 9346855575561) (lf 900825488791502872) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 122606687879206) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 1071986466437824574) (lf 5973385241) (lf 5973385241)) (lf 3424585)) (node (node (lf 12282175639) (lf 12483657768) (lf 12282175639) (lf 12282175639)) (node (lf 106115691389105) (lf 1062965522348212272) (lf 106115691389105) (lf 106115691389105)) (lf 1925283) (lf 878288798419763216))) (node (node (node (lf 1089541) (lf 116560716128340) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 105565600006198) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 936836692819181580) (lf 59928820162573) (lf 59928820162573)) (lf 202317119488048)) (node (node (lf 5033517067) (lf 900825488254631952) (lf 5033517067) (lf 5033517067)) (node (lf 4228259855) (lf 950352989259120652) (lf 4228259855) (lf 4228259855)) (node (lf 1008921229322190992) (lf 130854635700286) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3490065)) (node (node (lf 114908697059465) (lf 105563719794718) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 129757338665068) (lf 135802505322663) (lf 135802505322663)) (lf 190221015138330) (lf 3490135)) (node (node (lf 88520954912905) (lf 1008906378532012072) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 1062965523690389572) (lf 1613893) (lf 1613893)) (lf 16443613413) (lf 107214867202072))) (node (node (node (lf 13221601413) (lf 1008922877850550356) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 113262584086606) (lf 31338833174565) (lf 31338833174565)) (node (lf 8117504253868195217548) (lf 1071971070053580814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443416757)) (node (node (lf 112711552835723) (lf 8264852997332330070040) (lf 112711552835723) (lf 112711552835723)) (node (lf 12886352016) (lf 130856850128908) (lf 12886352016) (lf 12886352016)) (node (lf 119311307415701) (lf 7674638258362913259556) (lf 119311307415701) (lf 119311307415701)) (lf 3227941)) (node (node (lf 7674638256168252850316) (lf 105565197156382) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106115288719513) (lf 950373881725190182) (lf 106115288719513) (lf 106115288719513)) (lf 15101305045) (lf 3260771)) (node (node (lf 12550627467) (lf 1008918473160097832) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 7674476113383164837896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 107215269904414))) (node (node (node (lf 11208417415) (lf 7822131135164449013776) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 1008918479602712652) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 130852890869796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007225)) (node (node (lf 43432789794823) (lf 102266662223896) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973740197) (lf 1062965520066510862) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827033) (lf 1071961176059396134) (lf 1827033) (lf 1827033)) (lf 3424567)) (node (node (lf 99516071190661) (lf 954865386187816990) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998078618) (lf 1062965521945559082) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8302034753247350751392) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 109963646435400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 1071946880394756104) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091) (lf 13087801516)))) (node (node (node (node (lf 1138821) (lf 918841538581725238) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 12886425780) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 1071971069650927624) (lf 13893214411) (lf 13893214411)) (lf 16040935654)) (node (node (lf 684626317392527492) (lf 927840488949137424) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 950373879711924232) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 828760198708920370) (lf 6510223377) (lf 6510223377)) (lf 3285391)) (node (node (lf 44531361882121) (lf 1008911879848591384) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 122607358967856) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272277) (lf 1099009164921700432) (lf 15101272277) (lf 15101272277)) (lf 3359055)) (node (node (lf 12282224791) (lf 123156845821992) (lf 12282224791) (lf 12282224791)) (node (lf 12953575585) (lf 1098994319367241776) (lf 12953575585) (lf 12953575585)) (lf 7315726437) (lf 107214867136528))) (node (node (node (lf 1409392645) (lf 109964049014856) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1008908583326974006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531386380) (lf 8707655913298387664908) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443662515)) (node (node (lf 11476787339) (lf 1008911879311720464) (lf 11476787339) (lf 11476787339)) (node (lf 4228177935) (lf 950360685840629772) (lf 4228177935) (lf 4228177935)) (node (lf 696403) (lf 1044949473497514064) (lf 696403) (lf 696403)) (lf 3424537)) (node (node (lf 88520417976457) (lf 954849988058611742) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076626847213796245654) (lf 950352990869733412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056413) (lf 3473755)) (node (node (lf 7969714099905612644488) (lf 113262180548648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115941660810297348) (lf 1062965524495695952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 1008913529116033048))) (node (node (node (lf 7231862348606289805445) (lf 6715299469142098378768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1008916280176803912) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898083468) (lf 828750302298963988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974963)) (node (node (lf 112711552835717) (lf 102264782258200) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816619602099) (lf 122606285078542) (lf 102816619602099) (lf 102816619602099)) (node (lf 8117540287063797563540) (lf 8560118002699601379364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162407)) (node (node (lf 10134659219) (lf 1008905283181477918) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 1098994318696153126) (lf 12953526453) (lf 12953526453)) (lf 1843423) (lf 3342697)) (node (node (lf 156132396138508) (lf 12886376620) (lf 156132396138508) (lf 156132396138508)) (node (lf 15503794375) (lf 7674512142180183867400) (lf 15503794375) (lf 15503794375)) (lf 7047258153) (lf 954870333990141982))) (node (node (node (lf 22541666164743) (lf 819734300642836496) (lf 22541666164743) (lf 22541666164743)) (node (lf 1342130965958639626) (lf 7600977402648716738632) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5436465229) (lf 828753601639153702) (lf 5436465229) (lf 5436465229)) (lf 1777849)) (node (node (lf 87420906365063) (lf 1008905282778824728) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 116009215361044) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 7010564485504485965872) (lf 1728711) (lf 1728711)) (lf 3227961)) (node (node (lf 810731505810817156) (lf 927847086958428190) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309023) (lf 1098994318964588586) (lf 4228309023) (lf 4228309023)) (lf 106994141370981130044981282) (lf 3391869)) (node (node (lf 88521357598865) (lf 109964049088584) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595147913) (lf 8560036922513145774088) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787) (lf 123158389948512)))) (node (node (node (node (lf 1138823) (lf 1008906383028650038) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 109964049154120) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 6493920523659648335884) (lf 13893197963) (lf 13893197963)) (lf 131407344877774)) (node (node (lf 900803498022609030) (lf 864791193677381648) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062946280693907596) (lf 1098994316682887176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573321) (lf 1044936279357980728) (lf 123709085573321) (lf 123709085573321)) (lf 3547567)) (node (node (lf 10035389090457605750792) (lf 8265060162915189489688) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717107957927) (lf 116011228725310) (lf 101717107957927) (lf 101717107957927)) (lf 15101272265) (lf 3375445)) (node (node (lf 31337759285257) (lf 109963242962984) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953460897) (lf 1004407182856798264) (lf 12953460897) (lf 12953460897)) (lf 7315693605) (lf 878288798956634136))) (node (node (node (lf 4630683653) (lf 113262583898190) (lf 4630683653) (lf 4630683653)) (node (lf 3691323431) (lf 954868686333313078) (lf 3691323431) (lf 3691323431)) (node (lf 130306155323589) (lf 8707800028486463782924) (lf 130306155323589) (lf 130306155323589)) (lf 7852679253)) (node (node (lf 7453250302387237781643) (lf 774706007527112728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 950367282910494732) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 130857722708076) (lf 1728659) (lf 1728659)) (lf 3440925)) (node (node (lf 114909770817677) (lf 102266125402142) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772715033) (lf 130856850325540) (lf 31339772715033) (lf 31339772715033)) (lf 1826971) (lf 3408225)) (node (node (lf 7969822190145161560200) (lf 112163071557672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111478853765) (lf 1062977069569114216) (lf 117111478853765) (lf 117111478853765)) (lf 16040927463) (lf 98966650249246))) (node (node (node (lf 2617368583) (lf 7526956208386795044880) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 1008919578711687246) (lf 57727112241161) (lf 57727112241161)) (node (lf 1504246261309030414) (lf 1071971070456234004) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 2023655)) (node (node (lf 918828891447050372) (lf 1008889885857480728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213615283) (lf 950356287928270862) (lf 133603213615283) (lf 133603213615283)) (node (lf 974937) (lf 6789194543922755797030) (lf 974937) (lf 974937)) (lf 3260715)) (node (node (lf 1220629) (lf 7527091324072197799966) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 950360687853895722) (lf 105015911276715) (lf 105015911276715)) (lf 193520556769360) (lf 3408241)) (node (node (lf 1288063580369010702) (lf 123157383315552) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8486430125394151096454) (lf 792721504474628104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481) (lf 13087752232))) (node (node (node (lf 40134926016521) (lf 918813493921382416) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578930204834) (lf 8265096220299510841420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535523123217) (lf 130853025087526) (lf 44535523123217) (lf 44535523123217)) (lf 138004951548090)) (node (node (lf 113810124955783) (lf 7600878297068635340824) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 950360686377500692) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023647) (lf 1071957878195552304) (lf 2023647) (lf 2023647)) (lf 3547567)) (node (node (lf 954862087250813060) (lf 8265042151815214858270) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115691405495) (lf 1004403883784994864) (lf 106115691405495) (lf 106115691405495)) (lf 1876163) (lf 3383707)) (node (node (lf 123705863954577) (lf 123158188621920) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595131529) (lf 7010555456314998652936) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 13087752372)))) (node (node (node (node (lf 1597579) (lf 109964250529864) (lf 1597579) (lf 1597579)) (node (lf 1315073083908046852) (lf 123158188687456) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59928551710789) (lf 765699906978791436) (lf 59928551710789) (lf 59928551710789)) (lf 7047094321)) (node (node (lf 2885787659) (lf 8264961079325340647440) (lf 2885787659) (lf 2885787659)) (node (lf 4228259883) (lf 116009215295500) (lf 4228259883) (lf 4228259883)) (node (lf 114912724066449) (lf 882809991307231294) (lf 114912724066449) (lf 114912724066449)) (lf 3375377)) (node (node (lf 97316511015053) (lf 94568603516958) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015642841255) (lf 122609506451536) (lf 105015642841255) (lf 105015642841255)) (lf 14564270233) (lf 3490133)) (node (node (lf 10330573028832560988180) (lf 900819985864507432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 614467) (lf 1098994319904112696) (lf 614467) (lf 614467)) (lf 15906709733) (lf 107214464548888))) (node (node (node (lf 11074084997) (lf 1008916280780783688) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375714) (lf 8265069186607118663734) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306960629957) (lf 792721504877281294) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517)) (node (node (lf 5167521805) (lf 864778000074522648) (lf 5167521805) (lf 5167521805)) (node (lf 3288670225) (lf 1044951121422778380) (lf 3288670225) (lf 3288670225)) (node (lf 12544308436063486623812) (lf 7674593222366639472676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3490079)) (node (node (lf 114910844559497) (lf 954857689606422558) (lf 114910844559497) (lf 114910844559497)) (node (lf 171527639466008) (lf 1004399485067329574) (lf 171527639466008) (lf 171527639466008)) (lf 2056395) (lf 3514795)) (node (node (lf 10671579283) (lf 927851479636181032) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 130857723125868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 878301993499017246))) (node (node (node (lf 11208302727) (lf 810734804009205776) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 954873085050912840) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 828752502127525924) (lf 131405532717199) (lf 131405532717199)) (lf 2023669)) (node (node (lf 1140973575) (lf 105564660236312) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 950363984509779982) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 581655) (lf 1071953479477887014) (lf 581655) (lf 581655)) (lf 3162419)) (node (node (lf 5704425477) (lf 105565599809566) (lf 5704425477) (lf 5704425477)) (node (lf 138001528610987) (lf 950373881993625642) (lf 138001528610987) (lf 138001528610987)) (lf 193520556769360) (lf 3506545)) (node (node (lf 105014166282395) (lf 927841590339813430) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729259970569) (lf 1062937482117349384) (lf 57729259970569) (lf 57729259970569)) (lf 7181262891) (lf 123158389325864))) (node (node (node (lf 79791760605869319544422404) (lf 98967590404112) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 116009215262728) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 855777398426681386) (lf 5436448841) (lf 5436448841)) (lf 25636552766)) (node (node (lf 927828394321764490) (lf 900822190256619544) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098977826827436180) (lf 1062965520469164052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023575) (lf 1071984266475012144) (lf 2023575) (lf 2023575)) (lf 3293509)) (node (node (lf 3691241495) (lf 8265069173412979130398) (lf 3691241495) (lf 3691241495)) (node (lf 105565935583414) (lf 1004410480854859824) (lf 105565935583414) (lf 105565935583414)) (lf 1892547) (lf 3506559)) (node (node (lf 123708011454617) (lf 1008918478260535372) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560226109437932765320) (lf 7674674271766769500168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307900154029) (lf 113261778591822))))) (node (node (node (node (node (lf 155659) (lf 107215270101046) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 927841590876684342) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302231115) (lf 9002893888271801679880) (lf 5302231115) (lf 5302231115)) (lf 130307833036972)) (node (node (lf 110510650499205) (lf 819754097892048912) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 950356287525617672) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 936845490254381104) (lf 6510223433) (lf 6510223433)) (lf 1835200)) (node (node (lf 26939175854089) (lf 918839887301017624) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508531) (lf 116009886548010) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288969) (lf 8707800059272789360708) (lf 6510288969) (lf 6510288969)) (lf 3375437)) (node (node (lf 10671546515) (lf 12886310952) (lf 10671546515) (lf 10671546515)) (node (lf 12953575609) (lf 1062972119417978928) (lf 12953575609) (lf 12953575609)) (lf 1990851) (lf 107214464483344))) (node (node (node (lf 872488965) (lf 116560715481155) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 900822192269885494) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 1062937482385784844) (lf 59928551661581) (lf 59928551661581)) (lf 1657384043480219696)) (node (node (lf 9597722763) (lf 918839886764146704) (lf 9597722763) (lf 9597722763)) (node (lf 4228210727) (lf 1004396184787566604) (lf 4228210727) (lf 4228210727)) (node (lf 1008921229322158224) (lf 1098982773421408318) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3522833)) (node (node (lf 97317584773263) (lf 900806791724859422) (lf 97317584773263) (lf 97317584773263)) (node (lf 7010591510958326464662) (lf 15973736608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827037) (lf 3359067)) (node (node (lf 101715631349909) (lf 12886425640) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412161093) (lf 130856850587716) (lf 46734412161093) (lf 46734412161093)) (lf 15906676933) (lf 107215269855256))) (node (node (node (lf 11074183301) (lf 5829855753602429288464) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 116561118969940) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 738678309751390228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134705544077493)) (node (node (lf 95117487743109) (lf 94568200863768) (lf 95117487743109) (lf 95117487743109)) (node (lf 105564995944592) (lf 1098994316951322636) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704738771093) (lf 8560081973902582349860) (lf 134704738771093) (lf 134704738771093)) (lf 3260709)) (node (node (lf 7674638256168252850312) (lf 900818892124389406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953526455) (lf 1044951123167608870) (lf 12953526455) (lf 12953526455)) (lf 15101305037) (lf 3309923)) (node (node (lf 221205) (lf 1008919572671741992) (lf 221205) (lf 221205)) (node (lf 1630279) (lf 7674485120582419595272) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 900827138461597726))) (node (node (node (lf 13356032135) (lf 8264852992934283558928) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 954876383585796174) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 765703206855852070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443580601)) (node (node (lf 5301854223) (lf 105565197107224) (lf 5301854223) (lf 5301854223)) (node (lf 101716973740181) (lf 1062972117136277518) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777863) (lf 1071971071664193574) (lf 1777863) (lf 1777863)) (lf 3522871)) (node (node (lf 117108257235077) (lf 1008908581716361246) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 1062972119015325738) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 843877) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 112162669690956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 6494001586253917896712) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726059) (lf 109962706837576)))) (node (node (node (node (lf 1204357) (lf 927848737836482614) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 109963646500936) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 9002947931467330224136) (lf 15772262603) (lf 15772262603)) (lf 131407344877774)) (node (node (lf 7379382255801213173892) (lf 954862086713409552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 792728653582860428) (lf 1004417075240370184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 855781796473192498) (lf 114912858317001) (lf 114912858317001)) (lf 3293443)) (node (node (lf 44533509398541) (lf 7822320290746845429784) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638307680295) (lf 116010826072120) (lf 34638307680295) (lf 34638307680295)) (lf 14564368585) (lf 3408207)) (node (node (lf 12282159239) (lf 100067638165544) (lf 12282159239) (lf 12282159239)) (node (lf 106115288670369) (lf 1099000916437008432) (lf 106115288670369) (lf 106115288670369)) (lf 7047258181) (lf 105564056190992))) (node (node (node (lf 2483134469) (lf 109964250579016) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 900825490804768822) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124497688531337228) (lf 1071953477733056524) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16846315699)) (node (node (lf 13624270987) (lf 7822320286348798918672) (lf 13624270987) (lf 13624270987)) (node (lf 1360113478563840014) (lf 1004403881369075724) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 1745107) (lf 1062963872007028816) (lf 1745107) (lf 1745107)) (lf 3522841)) (node (node (lf 97316510998665) (lf 1008893184392364062) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361651826838) (lf 1004399484933111844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 3490139)) (node (node (lf 7969822190145161576596) (lf 116560715481128) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115943859833552900) (lf 130855843029072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 107212987236382))) (node (node (node (lf 1006706695) (lf 837753103238496272) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 954875283671515212) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 855771900063236116) (lf 1695823) (lf 1695823)) (lf 974951)) (node (node (lf 774698310208405636) (lf 105563317141528) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617462112403) (lf 1004393985898496014) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002018649834406036) (lf 1071957877390245924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211559)) (node (node (lf 10403094675) (lf 837769596852682782) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 950356289807319082) (lf 12416622745) (lf 12416622745)) (lf 1827023) (lf 3359083)) (node (node (lf 1302559) (lf 109963243782216) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 738678308946083848) (lf 13490512007) (lf 13490512007)) (lf 7047028777) (lf 1008913529518686238))) (node (node (node (lf 22541666164741) (lf 102264245387280) (lf 22541666164741) (lf 22541666164741)) (node (lf 102815948431499) (lf 8265060189303468556360) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523155985) (lf 855775199403425830) (lf 44535523155985) (lf 44535523155985)) (lf 1108019664322756792)) (node (node (lf 113809185431687) (lf 837769596450029592) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322573461) (lf 950350790772703252) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 7010591507102250238000) (lf 2023635) (lf 2023635)) (lf 3277113)) (node (node (lf 954846693886673028) (lf 954868684722700318) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516151) (lf 1099000916034355242) (lf 516151) (lf 516151)) (lf 1892581) (lf 3416479)) (node (node (lf 106113677910169) (lf 112163072344140) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 1071947979906400264) (lf 128107132035269) (lf 128107132035269)) (lf 16846250155) (lf 100067638165539)))) (node (node (node (node (lf 1204359) (lf 1008913531129298998) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 112163072409676) (lf 1400995) (lf 1400995)) (node (lf 15772246155) (lf 1071938084570038284) (lf 15772246155) (lf 15772246155)) (lf 7315726417)) (node (node (lf 900803498022609028) (lf 7379517363785671557136) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062944631225090188) (lf 1004380791624548364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858284177) (lf 1062950677867495480) (lf 114912858284177) (lf 114912858284177)) (lf 3293449)) (node (node (lf 10035389090457605734408) (lf 7822347312344609701912) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107957911) (lf 122608298491966) (lf 101717107957911) (lf 101717107957911)) (lf 1843417) (lf 3391829)) (node (node (lf 48932092846089) (lf 123157382692904) (lf 48932092846089) (lf 48932092846089)) (node (lf 869299194036617376) (lf 1044957721445335096) (lf 869299194036617376) (lf 869299194036617376)) (lf 7852564549) (lf 89620398538776))) (node (node (node (lf 4630814725) (lf 113262785462350) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 1008911881861857334) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 1071971069919363084) (lf 114912724033677) (lf 114912724033677)) (lf 7852564565)) (node (node (lf 1155085) (lf 810734804546076696) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 1004410478438940684) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 134156391809140) (lf 1744981) (lf 1744981)) (lf 3359007)) (node (node (lf 114910844559501) (lf 105564660285470) (lf 114910844559501) (lf 114910844559501)) (node (lf 1405154423445192728) (lf 950352991003951142) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1728715) (lf 3440993)) (node (node (lf 253979) (lf 113262583201832) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 1062977070374420584) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 107214464598046))) (node (node (node (lf 4764852231) (lf 7822104113566684741648) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061861) (lf 1008922877246570580) (lf 31339370061861) (lf 31339370061861)) (node (lf 1504245711217672206) (lf 1071984264595963924) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 2023607)) (node (node (lf 918828891648401540) (lf 98967590469656) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816619585683) (lf 1004399483456716814) (lf 102816619585683) (lf 102816619585683)) (node (lf 729111) (lf 7010555472807673069606) (lf 729111) (lf 729111)) (lf 3326251)) (node (node (lf 1677893651) (lf 7600878300367170224158) (lf 1677893651) (lf 1677893651)) (node (lf 105015911276699) (lf 950363986388828202) (lf 105015911276699) (lf 105015911276699)) (lf 193520556769360) (lf 3441009)) (node (node (lf 1288063580368977934) (lf 102266796605494) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1646665) (lf 828750301493657608) (lf 1646665) (lf 1646665)) (lf 128108541542600) (lf 12886237224))) (node (node (node (lf 40134926082057) (lf 927820693310341136) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053936882281627786) (lf 8265096221399022469198) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510223439) (lf 1098969579281874982) (lf 6510223439) (lf 6510223439)) (lf 958573)) (node (node (lf 711647915559436422) (lf 7822239225953552613400) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 828761849185206420) (lf 950363984912433172) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826967) (lf 1071961176730484784) (lf 1826967) (lf 1826967)) (lf 3178821)) (node (node (lf 1237015) (lf 7822338308443889827870) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 950363986791481392) (lf 106115691405471) (lf 106115691405471)) (lf 1876131) (lf 3408255)) (node (node (lf 123708011454623) (lf 927851485944463432) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 7674638242969750470664) (lf 128107132035209) (lf 128107132035209)) (lf 893035) (lf 12886376611)))) (node (node (node (node (lf 1335443) (lf 112163273785420) (lf 1335443) (lf 1335443)) (node (lf 1315106069458231330) (lf 954875283268862028) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 42336231399437) (lf 828750301762093068) (lf 42336231399437) (lf 42336231399437)) (lf 202317388120144)) (node (node (lf 5033271307) (lf 105565599694864) (lf 5033271307) (lf 5033271307)) (node (lf 3288686607) (lf 122606285062156) (lf 3288686607) (lf 3288686607)) (node (lf 123709085556881) (lf 936853186835775550) (lf 123709085556881) (lf 123709085556881)) (lf 3408145)) (node (node (lf 114908697059469) (lf 98966650028062) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841239) (lf 127557510103144) (lf 105015642841239) (lf 105015642841239)) (lf 1777817) (lf 3539285)) (node (node (lf 10330573028832560988168) (lf 918834384642424872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1614019) (lf 950373883335802942) (lf 1614019) (lf 1614019)) (lf 16443580645) (lf 819738698689306648))) (node (node (node (lf 13221568645) (lf 1008918479804039244) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 8265096208204882935862) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886822541) (lf 855771899660582926) (lf 130305886822541) (lf 130305886822541)) (lf 134706483601589)) (node (node (lf 9887797105876965343236) (lf 7379409281792660979736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106114751766673) (lf 1044957718492545036) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544182333624451366932) (lf 8560036937906308562980) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3522847)) (node (node (lf 114910844690577) (lf 1008900885134966814) (lf 114910844690577) (lf 114910844690577)) (node (lf 106115288719541) (lf 1004403883113906214) (lf 106115288719541) (lf 106115288719541)) (lf 1663131) (lf 3539297)) (node (node (lf 10671579275) (lf 954873077803057192) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 130857723224172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 102265521422366))) (node (node (node (lf 13355786375) (lf 6715326490739862650896) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 1008916280579457096) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 855774099891798052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023657)) (node (node (lf 2080514063) (lf 954857689203769368) (lf 2080514063) (lf 2080514063)) (node (lf 8929043885775664726162) (lf 1004407180038225934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 7674674288259443916838) (lf 974871) (lf 974871)) (lf 3227955)) (node (node (lf 99516071190675) (lf 900822190659272734) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816351084699) (lf 1004417077522071594) (lf 102816351084699) (lf 102816351084699)) (lf 15101304993) (lf 3539313)) (node (node (lf 88521357582479) (lf 954863188104085558) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729796874249) (lf 130852622237704) (lf 57729796874249) (lf 57729796874249)) (lf 1630362445917274154) (lf 12081004579))) (node (node (node (lf 84122371432583) (lf 819749699845537808) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577771) (lf 122606285029384) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388905489) (lf 1062942981286101034) (lf 44535388905489) (lf 44535388905489)) (lf 3129406)) (node (node (lf 927828394321764486) (lf 918836588766134296) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476296204436) (lf 130856044888084) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002143725928598) (lf 8707800052675719594040) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3342661)) (node (node (lf 10268893331) (lf 8265096195010743402526) (lf 10268893331) (lf 10268893331)) (node (lf 105565935583390) (lf 950373882396278832) (lf 105565935583390) (lf 105565935583390)) (lf 1892515) (lf 3539327)) (node (node (lf 123708011454609) (lf 1008919577772163150) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262138234951729288) (lf 8560117987306438590472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307497500845) (lf 113262785364046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900819985864507427) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 954863188640956470) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7181295691) (lf 8560226073697495678984) (lf 7181295691) (lf 7181295691)) (lf 130307430383788)) (node (node (lf 110511187370117) (lf 102266662158352) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 1004399483054063624) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 1062946279820984368) (lf 53331750363153) (lf 53331750363153)) (lf 3227907)) (node (node (lf 44533509398543) (lf 927847086555775000) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638441930791) (lf 122606956314666) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288921) (lf 8707908152260916215888) (lf 6510288921) (lf 6510288921)) (lf 3391821)) (node (node (lf 12282159251) (lf 109962706092072) (lf 12282159251) (lf 12282159251)) (node (lf 106115691323553) (lf 130856045117488) (lf 106115691323553) (lf 106115691323553)) (lf 1990819) (lf 819734300642795536))) (node (node (node (lf 2483101701) (lf 116561320296532) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 918836590779400246) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124497688531386436) (lf 7010501415318493364236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1990771)) (node (node (lf 11476770955) (lf 927847086018904080) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 950356287794053132) (lf 2886000655) (lf 2886000655)) (node (lf 1008921229187940496) (lf 936856485370658884) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3375385)) (node (node (lf 114909770817679) (lf 918821190502776862) (lf 114909770817679) (lf 114909770817679)) (node (lf 9076653869361651925158) (lf 134154579869812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810643) (lf 3391835)) (node (node (lf 101715631349897) (lf 109963645616168) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734143692805) (lf 1098994320709419076) (lf 46734143692805) (lf 46734143692805)) (lf 15906676901) (lf 900827138058944536))) (node (node (node (lf 13221666949) (lf 684626310882066448) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 123158188736608) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 747685509006147604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1103514964915290292)) (node (node (lf 112709673787525) (lf 98966247374872) (lf 112709673787525) (lf 112709673787525)) (node (lf 1378131176212152338) (lf 950340894765252622) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 134704470204565) (lf 1071953479343669284) (lf 134704470204565) (lf 134704470204565)) (lf 3309861)) (node (node (lf 7674638256168252833928) (lf 918833290633904158) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 1062965521677123622) (lf 12416639129) (lf 12416639129)) (lf 14832804045) (lf 3342691)) (node (node (lf 221197) (lf 1008922871206674472) (lf 221197) (lf 221197)) (node (lf 5302198343) (lf 6493920521460625080328) (lf 5302198343) (lf 5302198343)) (lf 7047274569) (lf 918841536971112478))) (node (node (node (lf 7305658333200028598407) (lf 94567663992848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 1008919579114340430) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 792724804620124198) (lf 1712209) (lf 1712209)) (lf 1908953)) (node (node (lf 87420906365067) (lf 918833290231250968) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 130856850145294) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023641) (lf 1071984265803923494) (lf 2023641) (lf 2023641)) (lf 3178809)) (node (node (lf 117110136316053) (lf 900825489194156062) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126002723126591642) (lf 130856045068330) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 942183) (lf 3219847)) (node (node (lf 8191210140627843072142) (lf 116560716202068) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 6789149491433807593480) (lf 128106595147973) (lf 128106595147973)) (lf 16846282987) (lf 109964250415176)))) (node (node (node (node (lf 1335429) (lf 954863182198259747) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 116560716267604) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 8707908112678497615880) (lf 13758980235) (lf 13758980235)) (lf 16040935630)) (node (node (lf 900799099506311300) (lf 1008905282241953808) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 1044957718224109576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 855785095008075832) (lf 123709085573325) (lf 123709085573325)) (lf 3350935)) (node (node (lf 44533509398537) (lf 8265042148516679974936) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 122607895838776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1777877) (lf 3457359)) (node (node (lf 1253401) (lf 12483723304) (lf 1253401) (lf 1253401)) (node (lf 12953526449) (lf 1062965522482430002) (lf 12953526449) (lf 12953526449)) (lf 7047258149) (lf 107215269789712))) (node (node (node (lf 4630618117) (lf 112163072270412) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 918839889314283574) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 8707745985290935238668) (lf 130305886871749) (lf 130305886871749)) (lf 9224480056519836713138)) (node (node (lf 11476885643) (lf 8265096187314162008080) (lf 11476885643) (lf 11476885643)) (node (lf 1360121175547920398) (lf 950363984375562252) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 1728707) (lf 130855843659856) (lf 1728707) (lf 1728707)) (lf 3375389)) (node (node (lf 114908697043081) (lf 98967590518814) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 1004403882979688484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827019) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 123157785346088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747322053) (lf 130856045379664) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 94568940027934))) (node (node (node (lf 2617319431) (lf 864774701002719248) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1008918479200059468) (lf 31338833174537) (lf 31338833174537)) (node (lf 1504246261309063238) (lf 130852622336020) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 974903)) (node (node (lf 918813498284261508) (lf 900803493189976088) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 950352989393338382) (lf 133602945179827) (lf 133602945179827)) (node (lf 9002984002601856041108) (lf 8707800041680603316260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162411)) (node (node (lf 12013707411) (lf 864791194616905758) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 1004399485335765034) (lf 12953526425) (lf 12953526425)) (lf 1826975) (lf 3285391)) (node (node (lf 1288046537603203086) (lf 112162267037772) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 15503843527) (lf 747685508200841224) (lf 15503843527) (lf 15503843527)) (lf 13282128667113555558440) (lf 11544059944))) (node (node (node (lf 22541666230281) (lf 105562780270608) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 8265069196502723313736) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412361) (lf 1044926383753330726) (lf 53331750412361) (lf 53331750412361)) (lf 16846315707)) (node (node (lf 113810124972175) (lf 864791194214252568) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973625493) (lf 950352989795991572) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728663) (lf 7674674293757002055728) (lf 1728663) (lf 1728663)) (lf 3326265)) (node (node (lf 954862087250813074) (lf 1008911880251244574) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228309023) (lf 950357389721616432) (lf 4228309023) (lf 4228309023)) (lf 1925349) (lf 3506557)) (node (node (lf 123705863954585) (lf 113262583971918) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 7674611221371986198536) (lf 114912455598217) (lf 114912455598217)) (lf 15772246187) (lf 100067639058486)))) (node (node (node (node (lf 1597575) (lf 12886425763) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 113262584037454) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 738678309214519308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315726385)) (node (node (lf 1138699) (lf 7527091316375616405520) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 950340894631034892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573265) (lf 130854233047096) (lf 123709085573265) (lf 123709085573265)) (lf 3244301)) (node (node (lf 79724190736521) (lf 8265069170114444247064) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 116011631378500) (lf 135802102669491) (lf 135802102669491)) (lf 15101272217) (lf 3424597)) (node (node (lf 10330428896601853558792) (lf 102266795638824) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 1062965522885083192) (lf 1597507) (lf 1597507)) (lf 7852564517) (lf 98966247333912))) (node (node (node (lf 9463472261) (lf 116561320345684) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 8265042165009354391606) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306960662733) (lf 720657313769357326) (lf 130306960662733) (lf 130306960662733)) (lf 1675403390463279188)) (node (node (lf 1140957195) (lf 6715326495137909162008) (lf 1140957195) (lf 1140957195)) (node (lf 401449) (lf 950373879980359692) (lf 401449) (lf 401449)) (node (lf 48933972254741) (lf 6494001601647080685604) (lf 48933972254741) (lf 48933972254741)) (lf 3440927)) (node (node (lf 97317584773257) (lf 900814494077878302) (lf 97317584773257) (lf 97317584773257)) (node (lf 171527639580712) (lf 1004396186532397094) (lf 171527639580712) (lf 171527639580712)) (lf 2056403) (lf 3473761)) (node (node (lf 221203) (lf 116561118134312) (lf 221203) (lf 221203)) (node (lf 117111747289221) (lf 130857454788712) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 819741997224189982))) (node (node (node (lf 9597689991) (lf 8264825971336519286800) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 918844288031883336) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 747687708834709540) (lf 114912858267791) (lf 114912858267791)) (lf 16577880247)) (node (node (lf 1171471) (lf 819749700382408728) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 950357387439915022) (lf 133603213631667) (lf 133603213631667)) (node (lf 974931) (lf 7674638259462424887334) (lf 974931) (lf 974931)) (lf 3359023)) (node (node (lf 5704425491) (lf 7822239229252087496734) (lf 5704425491) (lf 5704425491)) (node (lf 138001528610995) (lf 1004407181917274154) (lf 138001528610995) (lf 138001528610995)) (lf 23623114840) (lf 3457393)) (node (node (lf 10551816850382935736334) (lf 105565331488822) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874309) (lf 855771899257929736) (lf 57729796874309) (lf 57729796874309)) (lf 1925227) (lf 13087801384))) (node (node (node (lf 79790579942186610048679940) (lf 954842291477217296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 1004379691844468744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 792727003643379754) (lf 53331750412305) (lf 53331750412305)) (lf 25502318700)) (node (node (lf 7600770206283894702214) (lf 8264961083723387158552) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098979476296319140) (lf 950367283447365652) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023623) (lf 8707800048277673082928) (lf 2023623) (lf 2023623)) (lf 3227973)) (node (node (lf 2080579607) (lf 8265060166213724373022) (lf 2080579607) (lf 2080579607)) (node (lf 106115691372703) (lf 1004407182319927344) (lf 106115691372703) (lf 106115691372703)) (lf 1925351) (lf 3441023)) (node (node (lf 106113677861009) (lf 954873083708735560) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443769540) (lf 8560081958509419560968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 893029) (lf 13087801524)))) (node (node (node (node (lf 1597587) (lf 113262785413198) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 954876382780489806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162629) (lf 855771899526365196) (lf 59928820162629) (lf 59928820162629)) (lf 202317388120112)) (node (node (lf 2885804043) (lf 954865385248292880) (lf 2885804043) (lf 2885804043)) (node (lf 4228259879) (lf 950350790235832332) (lf 4228259879) (lf 4228259879)) (node (lf 123709085524113) (lf 1044939577892864062) (lf 123709085524113) (lf 123709085524113)) (lf 3440913)) (node (node (lf 88520417992841) (lf 819741997224230942) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802505322675) (lf 127558315409512) (lf 135802505322675) (lf 135802505322675)) (lf 680011) (lf 3408215)) (node (node (lf 10330573028832560971784) (lf 927841584031383592) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630403) (lf 130856850538558) (lf 1630403) (lf 1630403)) (lf 15638241477) (lf 878301993096364056))) (node (node (node (lf 10000375941) (lf 954876383787122766) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 109964049203272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 130852622286862) (lf 130306960629901) (lf 130306960629901)) (lf 16443547861)) (node (node (lf 95117487743115) (lf 7526983234382605828120) (lf 95117487743115) (lf 95117487743115)) (node (lf 12886352044) (lf 1062965519932293132) (lf 12886352044) (lf 12886352044)) (node (lf 12544308436063486623764) (lf 1071947981785448484) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178789)) (node (node (lf 6493974569610265067656) (lf 819754098831573022) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101717107974297) (lf 1004407181648838694) (lf 101717107974297) (lf 101717107974297)) (lf 2056347) (lf 3195235)) (node (node (lf 12550660251) (lf 1008916274136809512) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 1099008065611399276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 107214867251230))) (node (node (node (lf 11208351879) (lf 837756401773428752) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 927853686309896268) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 936838893184614436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007273)) (node (node (lf 43432789811215) (lf 1008900884732313624) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061900174174208146) (lf 1004417075643023374) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104419557378146326) (lf 8560118003799113007142) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3277107)) (node (node (lf 117108257235091) (lf 918836589168787486) (lf 117108257235091) (lf 117108257235091)) (node (lf 855786745484361882) (lf 1044951123436044330) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101272225) (lf 3277173)) (node (node (lf 105014166282383) (lf 1008906383632629814) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877828) (lf 6493992579054663139336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040960235) (lf 12483657891))) (node (node (node (lf 110510650499207) (lf 102266125287440) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 1004392885984198664) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 130853293522986) (lf 6510223437) (lf 6510223437)) (lf 25636552766)) (node (node (lf 927828394254614662) (lf 954865385785163800) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 1098994317488193556) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 8707800055974254477374) (lf 6510288981) (lf 6510288981)) (lf 3375433)) (node (node (lf 10671562903) (lf 12081004584) (lf 10671562903) (lf 10671562903)) (node (lf 105565935550622) (lf 1004417077924724784) (lf 105565935550622) (lf 105565935550622)) (lf 1990891) (lf 13087752227)) (node (node (lf 864779649745617040) (lf 1008922876307046484) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262142083443769480) (lf 1071957875511197704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 130307833233612) (lf 123158390014048))))))
set_option maxRecDepth 524288 in
private def p23557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85c36f822917c2085c16c82db05960c5418882d506262fa4604840105ca2f0c0168c01054a2fbc363872f0df6164c18b8a8b151a09b41558bc5070612d41738c03073a011c261806100410e0e16d82d905960b541728383178510061148be105b60b6416a82cb080200b41728bc2880308a45f08593087d0d4660184b505cf0e6421283ac85cb00fc6c9816a85b70b6c604840105ce35ca16dc2d9042e0b941a8835d06aa2fbc16d8c00885f002407a42e7842e0b9c31582dc85b70aa415282db178a017c5f442e5880236a410b822917c208242f0862d05ba0b941738bcb181a00c42cb82210d8e1cbc37d842f0512358a217c22917c230342cb86010c0a16942cd841918063014603435195162a341a88419085e10f46018bc304522f8401a8599073210041048383044212d436383ad1b571cbc37d438383922f2c5ec82e5034a05ba1a8c2d91b52181413e828906ca2f0c1c183509abf17fc3a3c56d0c151b2e2cd85fe86a307245e58bd905ca0d4221fc209044110f6218843f0a8110060a78bcb001a00646d48401087a3022313c3cb07fd10f60e48bd9178604c414480cc8803198c6b942db854a08e45f442d98c4e085c20082db0c56303416c814f087a2f2a200c31317d20c446008627042e100460686cb1add10063a3822917c20c4c5f4831118020bfc3138217048e36b420082df0d9700641528bef0c22302a200c57f04522f8410486bf0eca1b2c3348c07048e100402982a5178a36ac5f7475f854a2fba313c2e7181a36a410b86270ebe357c1708311062630045f482a517de09ec6b5c0a704e1357e00c800d17b204c406682891abd1d7e5e182e51ad518de1ea85ce8c4f0b945e582e7087a30321e6c3cd004110f6313857f0ae208a45f082090b2e00c411086c50e9e1d7c31b86750972302460185ff087a358a6d8c39909720eaa6d4cbf51b0236a418982171b6235c411f4db180be2f1414e8bef06a60a8c6004da99b020c4c6d48bf49b5f085c2bb857f047e00541704da9842e36a40098019047e15e41704da9842e35c411f801500be0b845e2857f053a36a26c0cbf5042e2fa41508d49053e2f146058c01015636021e1c5a304522f840118035006200b46018bcb17860e7426383c29b5b08242cb821c9b5702ac13b4da984ee2fba6d3c50d09f936962e084fc9b47177c3004da1838607040104d9f978a16f402f823e9b3b15fc3054d6983820d8a36dc5a70c0110ee1ce83c3887a0f0a217c43b085e1502356c7650db51a4e34986ac9ac314ec22347478cd2301a1a8c1a506a108a66b487470451018603084fc8e8f35843a34d99873a0f0a6b0c2811b3108a61148d609b37019427e4d6d8b66182a6b3c5b30ba91d1e1148c0d042235b2225cc0b178a02ac30842299b3208a422582810e8d08a62d58211045208ac1798d669b332fbc2258bf51a920a746cc805f1789366622582111aee35226cbc7650d95365610880490b5a08b23a3cc0917ea185c32f8c068dab1b54347c56b0d1e1d1a6c9c1a517b136462ff85e38bc2178c2a04d8f8bbe182a6c6cbef17ea352414d831b180108de2c48021046e16240108659031a0cb26bbc23d1ae316f46054d6584223594115856d0ade35da6b2c009001608f42bb8274889735c46b28c0d0422112c0208d6d8456169c6af444b889635b26b2c44b179635c410885ab1aca08aa6c5c5e504e9362636f8c009aa7052416346df854a354c5f7468b8d161b7a6a9c2ab1aa5361e2f58c0a9b0b0e7402485ad077d360e1ce80490b5a0f026c0c3530c2135f66be8bd89aff1d943674d7d824a0b02225cd71042201142258c090b4e08aa113c211044d35ee0988bd89aef08f46bac01304e9112e6bb80451ae208446ba822e888b112c29484449af3077c0ff46998e5e1a626bbc2f31ae535c61428bc3050e30246b881c90cea2f2c1798c0c8def1d8437b4d71850a2f0c1438c091ae208441168d758b5635ce33a8c0c9ae301146b54d6f8c560b7a6b6cbc31ad707245e54d69808a359e5e58d658082358e0e48bc29ac330346afc6751811357610880490b5a08aa6adc09f178a046c6acc2c11aaf0e1c5ec4d5580be08f23a0c2a717891a2634487410ad5354e5e28c0b015635462f582748c0f150c28585628c0b18142b786069a9f1a6c07ec7730d6903ee07d801301f930161cc8035075a0ea460283d709722f2a602cc0d07ae30126a6c0ab0bca09da6a5c5bd0bbe184a6a4cbe917ea0a645f74d478a96144c24f85629a8b152c256850b09f90fc62a5848f0816117a1f3c3f107ce13f25bdc5eb0c192ac65bd8b7909f92abe5578ab109f9350e1b38d418ce219bc2c44d3f9a3e07a469ec1bd004110062d8823487f7100427283fa9a7717a42f385409a73146c0d74d378a3606c269ac7331a671db438a4d31837a02ca697c4bd03961c5c3b186b29a5b072c2aa86b10eda1cca388c41308c91a4634887109a57137433d4d298a9a0f24205848d08bd349e1e4854b0926117a5f2cbe517e209445fb46118bd609da307c6110aee183a692c6b50ee61a9a691c3471a4314740d843618cf606ce35d873b0ef506a60d984e903510d7e1b0853f06bd347e0c281bb03d134760df81e29a370e64242847f0751346627f85569a2f05ec0e84d1589163442689c4811a23141c2a94d0f829e0b72686c209043d) (q (ReplayFast.packedGroup 6 0x1f3e26e86788e871bb42b5874f0e851aee4bf88c50ebe1cc43b98771130a2a2c1c589830d76192432a867b06da260235dcd730d7619b42a787cf037e36b40c5832d08b607a26d6c98b13012fbe26d81989517261437d897f118a2fbc48d86b582ee06d43af87310ee61ad45454d8980e206625f7c9850df6153c4bf88c50ebe1cc43b98771131626040c58d891305262e3278d8692ff26146b98683131625fc1c581ed03ee246c433848b0ab21cc43b98771151a26044c1865517dd25fe6d6891b036a25fc4c08d7786de35da4bfc51d0306348c4c18d730d761f3c1aa82cb12fd36b64c2817f130634762a78d1c9b53153c1bb8da900ae079a6d4c54f06ee34ac18881bb004135de6bb8d169b4b141424385549b3f13cc27d8d1d86ea3472173c515095a0b9a6c9c75f02ee1cf40e886bd8de61af26c6c545093a158a6c4c3791a39361e1b6867a9ae735cc4c246e38ec61b8a6c0c5070ebe066c6bec7351af71d8c3554d798ca619442c44d7783662a326bac4590c1935ce1a5897e9ae312b42a384cc9adf12b42664d6b875e13226b1c59b0c01349625684c88e731cec39c40959a4a066a049c093001202526afc0dd03a9356e31d86410b113566165835e9aaf0b2c1b14d498a3a06b2695c54f06ee30360c581e29813155c398877308971ad43b8844a980f14742184c05837a039c0f046bb93061aec4c246078a0612ac30346e58de61b92601cd1918032a345fdc7310ed71dcc3b846bb8d76246c3b589890c621a0c4c584ff0956346439887330ee61db43b88715151a12fc4c0815906e619541a288c517df25fc5f4c18317870b2c19446bb8ed626242558631178626140fa81ed1316231427f81590d752f8632a818b178b0b2c1a0832897872f0c2a78d1d031626044c2864f0ed626241b6867b0ee21a0c3b9898b0e6234625e1c37513092a36327836f0cf52a2e1b881d08ed7190c4bf476586f2062c68e475f8a0e155a3a3c3c907fd1d063b6876a8df71a0c4c546df87ca1c543b687008d9f054c0ac88c5087b14741a7843c8d8712ac27f86bb897e34d468c4607897e066c261c7150eda1aa2225cd2b03a110f60f6817f035910c60c181ac87871cec35d43578eda1ac21aac655065619b402d85b904790c6e0bf8d1c8627152c3034311837a078a10fc035043d0b962a383af09950b062098d2684e317ac30542218ca6369206ac5830aee016c11e406181aa360410b806118020c6c261406181aa2fd4030829b17dd018603080d517ea085c151844a80c301845fd822917c203545fa8255042e088460082710d821d9c374829f05462fa46058bc50b7a017c11f82ff066d09c60308bfb04522f8406a8bf504aa0f0a110c35306ae0d54605806117f608a45f080d517ea2fbc12a83c30d7e1d943678a8b151a09c42eb85d91812357c110843d051909c606a822917c22fbc10b820904d6027c6a48d8d1b3d08862eb85d918121d1c30040d584522f8406a8bc3005a0b94138822104120b041a98bef0436026c35f86c30eca1d84367869704d6175c2ec8c0918160c4420c80bd02023562188c7470c050b0618882c117dd0c4611082171b0e09ca160c271071208841608bd9024a2f141538be918160c6c6d785bd0c15035610b822101aa35ac5f78311023609c41108d5886230c4460482e501aa0f0c35f87650d9e09c41108217151a2f1404f82a717d20c6c1898c0b0b7a08fc306801500ca0b8422f85710862180a188c5d904522f8417283c30d7e1d943678271044208241c48d7d178a027c13540d585ca09c4110822917c208241a98bef07861afc3b286cf01aa30242ec8d5b04d50b96138806117f608a45f0824304ba2fa41728c0681ab2a34545827106ae0d5421e82211af60346068800b01a909c618882708707146427e427184e2300411089cb05960db44eb43518b7a17ac6ba823e84e330041a8806117f608a45f0825d04e2301a1a8c22113050c461c98bd884e308a45f0822100c22fec10b824317d216e422d8bc504e20aa45f7427184e2004c11e42e5842e0c6c2dc823a85b7085c1a8422180c22fec1728bef04522f84104827d1812164c13d8bc3005a088436087670dd20b6c0c782170cea303431581c91796053c17682dd05fe0ce2172c22906222fa417282a7178a09a45458a8d18160e2418b838302360c562ef8294862301845fd822917c2085c188825d180e16e422d8315178a0aa4600431185b6063c1e186c10ece1ba41888217098735c411d431180c22fec17f833485b70c445f482db00be085c6bb445b8b72355216dc31117d20b6c5f78bc50552300460584018b7a0c521e1c22917c208241e1431185b62fbc17283110e810f0e10e8dad0436164c60683c318110e0e1c1860b0c1e0df418b856d08b60d5c1aa811b0a820a542ff85450d090c466ab831117b10e0e30780ef062d0d460a782ed1add0c5e1c482c2862b085c18d823a8627175c1148be1041209aa188c1251af10b9e2a184cc85b709f4604827b178608a45f082090b2600b411086c70e5e1bec33a81c9181a2f2c176814f02d605bc023835085b302ac13a406185b60c4c5f48311180236a410b8061054a2fbc5e586df04f6358a030c2db06262fa41888c011b52018416c827d0ebd0b961528c0085b3085c16d831317d20c446c4406185b60c4c5f483111802) (ReplayFast.packedGroup 6 0x1b5e3b986d68de31bc43a546fd8de21bf234ac72f0d291bb63a786ec8bbb1d342ee456b8e8a15aa394c73f0ad5148e39585228e4f1ca429147258e5a148a391c7250a451c86393852289bf1c8426f471f8e46137a343c71f09bd001e3438006846b16c4105c20b046935ae28685471ad536e60bf81e29b1b152c6c643118a9e0c42603c347180d0c6e2a7831a85b3085416c4d55842635526a6c2151a992dee2de8b7a8e2315343884611842a1842117c211045d08b6108822c87770e741dd43c1873a0f02317c4b10c5d0546259815084570844115423f842608fa2b1c54b0ac508f6109823c8477084c11d4239842608e2265c4ad0995133e25684ce882f0e8420b43bd873a0ef21dfc39d077d117e2a6845e87a70e7c1e94277842a09da139c21504e509d610a827488c31534230445d8a9a1172231c54d08c511962a6846485bf085c16f42e1842e0b8216ec21705b9343e10b8d0e9a47060c69141e78a9e079a0f0c54f03c1078e2a781e283cb153c0f246b18a261ac26b9c3791ae5116e109845a9acb09e46b24d1f8a9e347a6c5c5c504be0fec6ae8c5e990f00f404841e98a9e07a2602c3c9092a0ffa5f4c4751baa371a4f8c9ed13de17e4202842692ff05e438dc507033a35f468847178816111a38ac03701151b862a683c909f9181e1aa850f095a181c4e5864302ce133c6ae82fc8d370db44334607869a272a264c5430a1e12b432f865d099235142cf8dce898306b40d8815f130d12f62a78c0486ab1f8435d89f1097a1464342835511b6272c260855d0ac2181c318869b13ae19541a0866d0ba627841658dc08d670fac27e469b8a060ccc0bc864f12fe1a9c3b986e1061d181e28189cb02b212ac25f87130e361c5c3b9873b0ec61c943b786b30cee17cc2fc89e113da1a6c30389d70caa0b2c38a81b5126a2ac61bc818b06511c5629181cb0e07100c05a84468c0f0ccc0bc86068d370cc41a0869b0c0d130625e86850a321aec35889ed0c0a17e415f82b7190d0d5625e86850a9614644f887e10d761c0c0f781f9126a220416281b5057635dc4eb865503060d1c1aa81531a72272c04384c10cda190411582f505962782260c5190cbe0fcc1f58dd91561112e25c8b8a86ab1a1438181ef126a06d425e851903f203ac6bb89d7068e195424c89f109560d5433686311396112c3b986af0e261da40e584c10cee02d41d185f308890d564e584bd0a321a14381865f0ba607bc49a89e1036a35dc4eb834703061f841658355035e058c11582f68e0712f434285190d62362c075c0eb0d751ac62a585450932158a355c3331b711a6e0bc89d6897b27c435d89eb0a0212f427384e90a3a145446d89f302b201d43af87350ec61aac0cb819906620ccc0bb89cb13ae24d44f08379178512f64f889eb0a0212ac35d86850d36236c0ac80750b9a1c0c5f4876d0d621c5439384bd07460e944f685450ac236fc0da893503e622041628093057612245fa4dbf8a46072c20180b508852fa638086a90332136c0bb83e3126a12246df47038d7627ac2e688db00ea152c4f887e31bc227b46c68881058a024c15d8bd28d3727c434289eb0a021aec2e6870303de07e449a8881036a0aec24480730d361dcc4e581ef126a112e1a68d770896275c4f0836917d11c0e4f886bb13d61a142e6854b0a021f8c6f387031bc310642fc83a50c0a32c46f08ca88eab06d46bb470393da15146c685631102123c15d807313de0f1c1f186230eaa1c0a6f3c54b08ce11ec2b1854513d93796379876e985716842ea4be98caa2fa2075c881058a0aec61540e781ce03ac0104d8b893e0afc6c54c2b910227b430280d10bf202ec6154de384c218926f0c59f0775246e0da891a9bbf07bc0d64ddd83de1d926edc17703a1376625c8b8b09f9375e3b187028ee31dcc3b8867a8dbb1d8436e4d178c9e19ea604cc0909aa134c68b4dd581de27ba063c0c70041374e25584bc9ba305643034dcf8b6e175234fc1130e061d8c34f46ff878e0f8a34dc6ff0d360f8c0898115078a0f1c06b80bb13de0fc44f64dcd8e161a6a3aac7630ea9372e0fc8d469b93084417b4dc788fe121423a89ed13d634a44f74dc185ee370417c468d800e1cbc3464dc5836a364a6a8c2151aa1370e2558153097d3706022822a9b17146c0448147028a02940698043007e0fe427c81aa8de71cec38d46a58de61a92385c7730e15067e10a8d8a832f067c26a81969b7f07cc440430f86da0c3a6dec76b0ea135ae2568d6a9b7702ec236811085cb12b417247578eb21d5a6dcc1791b0136de281897e9b6705fc2a781eb03c206c40d680e71b6536d62dc866c97cb33641338be49b6705744c3430f84660c3a6d7c7790db31d6436c44cd895a13326d6c16902c200826b9c54f031606fc0f444f789f213dc194432788161502192c32509f60c9a68bc36103a1303628881ac97f714ac29683628ecb153c3b24a8b8a5a14946064989811234da4c3c08300fa00824c2c7730dc1260e3bc870f8eb21c3a4bfc1590335246e1b58d16918b0d240d448678cf62fec2ab44cd82ce133237dc3710cf91b3e16582f88aa7141424285528d77261437d897f118a1d7c39887730d76246c0da837108951aee4bf88c50ebe1cd43b186ab0e621dcc3b889850a0e2a2c0f888670d76143c28c8989130e1b3c03889818332))) (q (ReplayFast.packedGroup 6 0x37de004823e9beb37d446e850713fd37d628184ff11bd1bf637e86c89be716941df4df1837a03c40f041d1836a07426f7c3d309f937b625d89d7085937ae02b80f89bd305ec546864f09be1dda6f3c183036137961e4845c9bc71194093845c9bc31ce42ac4dd980860ef227dc4fb035937561e384149b9f03b401049eb93d612fa303c3c10b4a111a075c60701d5371e2d68d989b871c3c39b4dc182fe06c26dfc521039d36a63b5870b1b4719e426c84529b171c3c3bc867e8dbf0e9436f8dd29b0f379433b471f82f2193c38f877b0cf12fbe22789830cf1130e26184be87cb0f941f184b917dd354e2b082069a7f00f40464d358e1e1ae2697c6311b85341e220804307811036206858899fb195c167862e85b306fc1658d7306c60d7c33882d88d0f12ac1ff83fb078a0e8c3438d33097533de0df81e8999f1a9c3b58d868d271a4c3be4cb1806e110a656c0ab1aa132ae2fb867693e70dbc4f98a8c9923136c1f04c878792117a642c0e1188530c6207844298231ca43a44c0f807a0ef25f4c2b902252f6e2d1866c97b3168c3004ba9881a15023b0c18d0ec12c8e28a8d8c93e71dec4f8c3c303a927be0bb81b5039d27b62ab81b50e6203f40e749eb9a661ccc2ab49e19306113a4ebc7090e31272e4c1867c92ff374c69987330aa91c96392877a926b113c30e86918d221d6a46dc14d03c122060c280208fc7079c1bdc1e1037e0dea3f0c5f90c411dce32485c50cd91db62d483be8ecf102c22e4763878e114a3acc58f1a191d3e2aa8d35097d1d2e0c281508e77361417e468d8d1a15aa114c06104520bda312c59f077d130e2618198899317e430e4415880a113a1efc2cb06490d566928d6f02d20efa162c66d074617141ef42c1808e0efa0cbc59f077504c61e483f681d7065c35d88db026222040378355058a03ac15d8bd30e76024a0cbc13111020d54287819708ce03ac244847913d627bc1d78d6b0792197c1fb41978262081c2b083550a861aec46d8131110201bc28780eb0582024c3ac83af05ca0fdc01c805d011504c620a813111b6065c4f585090d7601d41aa850f0b9a1d3c1d184c913da18142fc8cb10c4a27cc2a1865f1a49189609888db0d760d540cb89eb00ea105428485cd0e9e0e8c264860513da17e46588bdb1646119c256850f0c4a275c32a874b0cbe024401c84ce882b04c41aa831313e6065c4f5848502620d5418989f30d76236c0cb89eb00ea12b42878b1b17b218944eb86550e96024401c803d08291896199897e8263189409844c98a8e13223a7c46707ca1c046eb87070e6a15544f9849d092e27c2312c5610d09132628786251a49105631284ce82631aec46d819713d601d41aa8131023e04ac20a847108f612144f789ed13e60fc42a3840b00ba321c2214415832e1aec46d89eb00ea04c41aa850f082a197c2648091007200f426744c980b2132434244158d76065c4f585cd06aa10542a389ed0c0a17e468344158d76065c4f585cd11b601d4098812b18622ea408f8355095a143c20a89f303e624d40da8d7713ae19543a580910e9b00e401e84ca8e97063439fc05d09f9105646d86bb0aa2105410141318d7627ac2e683550a1e0b04238847b090a27bc4f689f303e624d40da81310e7e151c28787e10fc635dc4eb865f0992349427c818d030e0edc1f880e900411cfe2a38bf70c32304460785df0c02168c1dac3b51a4904c62a3840b02620494223844308c20ed46d142c18e961aea0cbc197093e1a120cbc2c1032e236a39dcd6b0c4b190c4e5419786aa0c4c4f986bb0ebe1ccc39a87370e0e35ec3ab8625032e11fc6e389ed022e1cfa0cbc19713da18142fc8cac832f01a4287854705ca1cfc3ac8153025a32ac0cb82631909189618989f30a1e189423f847513da27bc1d783c907f1189628786bb17b21cec6c586690cbe32446b5826113da17e431242c18d76236c1608467024e125424d849f13de27b44f98203080a17e468887330e0e10ac20ac1c90d5627846b989d685830d54256850f0d761f843f18415023e04ac09b807f010a1cfc4f686050bf21d342a181f3126a06d46bb89d70caa1d643a7846b13de0b043708761830e00823a7ccf70e9e341a3acc50f0cbe0fcc692474f84b2098c6678cfd0682089a3a6c6bb13e6080c5f482b719ed1cfe2a383af1ad6111422185a3081a180220ac6bb082a27cc101873f17d21d2e15f82b717e910561aa84ad0a1e1f843f1854b0a8607cc49a81b51aee275c32a874b0ba6174432f8d6f1a4a0ecc1f3818d030e27840b580211a820b2c0e1862f0a8210542c4474b87fe0fec60283c507460ebc4f789ed0e8b101423585f9084e113c38587048e7f0d5428786bb11b627cc1018be90ebe1ccc39b87070eae1cec2e286690cbe35ac4f686050bf2378c67e473b87f630141d183af13e1130628884c08e5f062c6d4472d8a9e34fa395c4ab1a5d0c3e327830e843f166410f4351842a0d42107c20f1aa50b2610782c8858f083c163426b841a09aa1d4c39907510eae1cc83aa875b0e641d6421d8412087225fc4ab097d12ee25584ba8437082410d47258e761c9238fc73b0e3d1a8e39d86a2800f1d8400346eb8ec21baa394c7670e511b063b386c08e131d6438446a18eb21a8226fc76309bd1c863b687208e0f1db438345dd8ee61772391c7730e45) (q (ReplayFast.packedGroup 6 0x5ce29985310a9605cc4d783670596268c0bd89f282e70a6c2a685330a6205cc26e864f03aa03f4398855b1356267c433c2cb06cd156e26984770ab505ce2a68867135611dc0b9855890cf14cc298852509c60d9c16582e905d635bc43384d509fe27cc4d04e9396ba153c2a5892d0a9a24a423b85590e620a6c5b24e8f853a2d725b6c36916cb1dac33e4b618a9a153c49080df13552d761458a9d0a9a152c2a78e8f1d262d845b28205026603245ae89b9136a11a44d94b6596ca13d4271834916da06ba5b0c28b16ca088c2a6854f02563a640618b611d2e2b425b0cb61011e016c74dc2a1166d2d862a6854f16c22164072887496c3041c5ae83f50c2e2d8274cc12b1c8e2b4474c8b5d020e3a5274cc54b0a9a128a74bc05701ed3a562a6854b10f221d423488729d270a2c5b2854b0a9e0804099861916b92db6179867516d93a3e7478b4f050a2a92747c27904fe2aa254eca9d04fe0a145838b251d1e2c2a748c54d0c1d3a3e14e829915962c0c746c5bd1aa93a2e016821a9d1315342a780ab00be03fa743ce87172a2dcc12c8b2e9a3f347c1c581e09d0f3a1c5c0825d16593a1e12a826316613a161b889329d07009c6864e8180ca017c22f4d758bbe16f46ba4e7f805a3432315c51703f2363216ec62b05b9391e01b81171c8d29ae23f8a6a94db11ac2388a6c94d711d42428a6a9a6303c46984e7d87e6167c01e83c09ce714740b38d711ce6133a6f6c5011bd939ee282846f0aa902a60a680a9004139e60c5837703e2079a6e1c4751cf219e426984d90aaa370c2274e798ef21dec3878739089e13442aa4e779baa193c6c54e758a0a1214667427384e609dc05382969ce719540c1866d035e39c601e859f07e60efa069c27f0082034a737c12b0272110a736c277051939ae3ab8736885f10bc0674e6985fa053c1704135823604d422f4e67801600640b64e65801200540b64e63803600440694e618346022a72fc5a704551d3e27f874e9cbb1a9439e4e5b83da078a72cc0bb0229395e2f582729cab08cc6354e539a4a05c2728c03f02e1214e245847f10a5393e02380209c9b11fc2aa4e4b81e603c40104e498086391e05280ce9c8b18c46b54e43814e033a720c0450092132a306c57b0b021832600cc010aad38ee6928e3b1add38fe0df82009c7b35bc692814f1c77011c0b54e398a5614b41b2436186de0d8448d4e378012033a71ac221047d1cb668f8e3503d21cb429e83d108bd38d627c818908be38ce20980208a1b14341724c29890602ec6144e31854231ca340c36d0d01278601f804309951a061e3840513c21a02073ce2501ce34f671281e703ca062469e4c1180823042717c0a501f138b61ba81bf06c538ae0df81e49c5313a427c83fc81db0f44076845e9c4f193c4334e25837606140f14e238dfa0ea23a5c1bb0e9538860c28d1c9c3f11642514e1d880a114270dc0dd05720442316c62d05b922060c488809bab11ec6ea4e19878e113a70ac513093e0ffa709c1b51bb534d60728d3503ad37b61d28dec9c070a346a68296845f01142d5822e9bf70db41b8894c812b05dc04a8dda9beb16dc2da84fc8dbf11ec36f490f89fe140c280890e999f05cc2aa4c118b4e0a2c11749e5874a374a0cfc283033d274613785888dcb1b943be49cf891615624e6c37305962fea4c0c17b1c0505ce3b8873082df05cc006816e91bb05646c048d585ae0b2c323419b833621fe34180ea8d5f1c8c357487d8082033243dc2b90c451f3e055802085b317d434641cf86ee0b620cdc1cf01d6066c49d87cf13ce0ddc1a2865503160ca416589d08f9f27fc6fa86eb8d3627720cdc1cf1bea03ac0cd88df11661a6c46b83450caa0ddc0c5832911b20b2c46a419b839e37d4075819b0dd624f41bb83450caa062c19487cf13d11f7622c84a48f9f0b2c4e946eb81d61d7c39986eb03e203ac3af87330dd6056469984bf1ba616541cc87370eae1cf435287351af61cc43b586330f9e21fc4e689808f9f19541bb834503160ca43b58d730596035c43d87dd09160ae433c86210226188c32685f500de01c460885ce8dd7056469984bf0c6224cc70b892e8337073c6fa86eb13be05643e78df503351f3e19986ba8337193c0bc8ccf03351bae07586eb0ebe1cc43b588dd10fa1f3c0ac875f0e6a35ec0cc89cd80de1aea46ec1591c251bae0ac81f11c2624c236dc5e50db5073e0e788dd0d6a27fa0e7c1cd040206d46fa81cf11be0dc460441cf9c2a0bfc0758393139a27a40bb8159095604040da875f1b021cc4399873501fa0d5c6998d7b039e072c6e9819901ae02d404c802500d20504391841d13ca02f424d86970dd6278a4e6c0eb02b227344e98e170c6237ec25f49cd85fe05dc0ac84ab020206d4075875f1b021cc4399873501fa0d5c6998d7b039e072c25f8dd30332035c05a802f013218c403481411c2e1c8c20e89cf017a126c34b89cd0dd71bac03a83369c2f19541a28bc3059619b417c82f7008a16841154e158eaa1ad44ef4e138d561aea69acd3508a5384605382748d4f26143534e0f80b61c52706c3a10a81382e39e8e098d4a044a6afc3711abd381e07084528d37193c34d4e058b6616742c44e0386d6357a5e1c4e909ce0dcc5e14e018b4637fe2ef85889bfb15ac6d583a89bf71c4c6fcc76b0df536fe06f8dbf08a1) (ReplayFast.packedGroup 6 0x2c2a271c4e30df12b2e0208e5e958715bc1154ab98b422ad6020822a955316e411d4aa184b21aea54ac5a1151f00ec1154a8985960dfa543c6c70d2a01da271c4e3151e095c59844e384b2138a53fcb010482096458186a9163d29de2028dc290cf219c53b8b2d04b62a1a53bc26104aa29fa433cb73165e095c54446f9965a2a1c12f8b808d5316e427ac05b047d138e1328a7e850716f411d417382e615342a78a77155213d456a828301f6138c59d8a9516e6093c37c44f589ea05cc53b8aa9155a138c54a838b1606092458744f582e629dc5548aad09c61aa427a8a9515c91aa60b98a7715522ab4271854d0c1e219a27ac4f309ea1aa253cc05f0471219e14f8b4889c715342a784e315aa03ec02f8d55047216e419e8b8116e6099c37cca87023e2c2a271c4e30df22b842dc823b047a0cf402d8ad904c229e237cc26304ca2b6453c833d1579138e2a6854f01f6017c6aa82390b720cf4271811f163e098c58744e389c62cf454744e384ca09845ca428389c60a0c55481730df23a240558b3b15422a1c129824f170219a45b946f996ee14cc29883650a9e0dc44ad428389e613d42a7837f10ce2b7c744828289c72aa453b81730a9e2b5437c837f06fa219c56f826f15722b645948ab509c6098c17c865f15c12ae62a78ab88df32b5456e8acb053e2b0c37c8acc95972b7414d8ad0955329dc2a586850a9a153c15e80fb07262b2a53bca7715522cfc53b854d169e183c5924b4f8a9e0dc41b6895b155e253a592c39316492cfe53b8b3f169e0a8c14e8b56969f2ddc1548b4e967f29dc06b8ac30df22d7459f82a316752d7615582a116ed2cf6131826515112b965bb8b93049209841318ae5167d2abe29985311aad2a6601c808e89c7085429884f309c608941798cfd155d29de556838514ee0e2c5874a7782e62a64131826104920e2c53b8b02966f16e45524a7794fa29dc58f4a9987122a62594ce8716522cf45b9824304b62cda594ce87165a2cbc1248261165229dc53f4b3d8482095412b8b3d14ee2a2259bce87167629dc5434b0780b608f2572c23b047216e402d8a8e957b016c11c4a7780b627162dc823c82e72ab40b9854d0716183c59241738a6214cc0b98363059629dc55449ab8206013403b446986e20db448f4173955a05cc4e2854f15ca2b744d5846910b20af45cf8b770df22af24d5c0e513552b960558611173d11a62a6854f01c203744944173955a15342a78173057a03ec3078b9f16d20aa4573417382e602d41498ae5160e11a45ab4b078a9a0a6c14f8b371a962da2572c54d16ee2d3c1528b891a962cea4d5c54d13552b7e2a7835306f92b0e5738b9f05462e2255ec2a1167d2ae61a0837e956b14cc29884f309ea153c1b1832b06fd2abe6da8aa5847a005c2c444f180b616f411e44698a9a2e7c14c8d4b167d05ce2a684690a9a183c0b9428386820caa0b9c4f102e62a941418bbd0c2e2edc32f867517812ab62a58684954b0acc147828d0a9a153c55280a501fe03ec02f811916060a645834aa58a9a2a946a58aad15a20a645664aad853a3a6a552cb69053a2b9a550c54d0a9e015c07f4a958a960d2c34244f189e213cc2a584f509c62a545508aa504f62abc1c48684954b2a8454a8aa515533a445cf4aa58712219e2a7886706fd2a867488b88953b06d46044a9987162c2a54ac5330a620da44e28363059629de1b8836d0a9e247a4e2c3710a9e24824e0c33f0361219e433837c935317ec2c446f98a9a2dea354c33d065914be055861082e705cc13f854d08d3183c5614173953a14cc298854f135201a40b9815305d2068c1b384691242232c0bb850703321aa41ab82e5836a072a0b9c17313522a9454e854b0a9e29dc1728201057a047c554829d15290b9654e81731352149453b8a9904461534297854b031e0d240fb82e515721be425184a507de112237ccaad0a9a152c25184a5083210cc1ea83f5156a2af4019858d07521be419dc6ed06750b9653b8aa50a9a2a8456f8aa915ca0b944e28477090227024e2c54d0a96271423689c285cb119c297852509c60b942218e7d0c362af2572c54d0a9621d423a887895bf119c2a685330a6214bc2a78525050e0e1c22380fb06ca3a545b08a949543023c02b805b152a0a9c5504a778a9a152c2a78203040a022409c8ab9137226d423789b0935305cc54e854b0a9e26a41c8834d040526a653b85330a6213cc27a854f09c626a40d782e902ce0d9c23489a5071624844d683291806265a4d4caad0a6614c427984f50a9e26a4174836708d2248446589a50a0e0e2c6008329132d26a629985310a96153c54c820303260e2c1b288ca88d314cc298854b135105ce29985310a960a2c142817308d22b944d4c367135d11a6145828502e62a7456f8ae50a9a14cc298836716c226ac436813301922dfc23489a895cb2e14175867517192b7e1428173153a15342a78ad5023203ea0b9ca9d1d1e05cc56f8b5c90cf14cc298886695bf0a2c73985330a622b7c06481b5181221b41b4836495bf15342a58ae51d2a128c2a6854f01f62b7a572c13302322b9430c8ade9ce715342a7892910b204cc0648119124e11a456f4b5d82e63a3c54e854d0a96271443c8133019204644e1846b15bd05ce7478b5d02e63a4a4f9c6bd0efa19f24cfc3410c8639ca2adc4ff0aa9)))) (q (q (ReplayFast.packedGroup 6 0x23160fb80891189351e0f98d469e1336fc783ce5d02213c1628e834f015306c40d68057007202a24f0c21113c208b2781c03b1e0316841164eff896612b40b841ab8a2205940d54efd82fe12f40f081450376261a72fc2f31cbd3bee0d3808a9df3380c0228d87045a0a4c2b78277815609da77bcdad05cd133628884cc96372c6458d85409bb719f40d98dda9deb08cc15845e18bca17841b24d519aa2004c11e4ef395ca191a778c2f11781332e04c80bc99833304665824d19713bbe1108dee9bc305fc0f68d36826312340984dbf890215626ddcde10eb511b6202846d01c211446e68dba86f707bc0bf837b1dd92cfe2448b3e9b17121c6df41c181de07040f985290a5a117c27c81e089b70d0c4c4445583aa074c26d84dd0a42362c22a4eed82fe07bc0f34ce386da08cc6714eeb87b60ea2767cecf13153ba60808ec50912297275ec34d1b6736cc0dd8b3c812b056404a4e1d960e06c2397c1ed03060d0c69b80870e5d383e19285790cae383a6dac1830caa0d1c5c244d18d723af438784d108a50ed631f850f076913962358e1c838307cc27241518382054225dc4ff0975279628089e496f7146c5bd4185837606122f7c5ef1b690f9628483e48d03193c34044c38a06130a773c4d90cf13b7e1b88ede9dcb16f4138474d81561d3234fc69f07c53b8e2e883cb07ed3b8623a85589dbf2d943984edd866219b24dec2931b0e0a3243bc87700e226f26becd7d03313b6e2d186469db30b5419449f186e219f44f8877b09aa1ce42ab49f18cfa1dec07289f09daf0f3c22f4ed59a76182a187c333061d0f4620583d0833b01bc0ce4ed38cfa1dec39c875e9da3143c6b84ecf9bc21dea766c519079212341ff419d86660672765c6330c6a15aa580cb0108593b260108b9f892a2e7a763c40f016538362578e0c9d8b121424588a282a30b540a84b95842e2e52761c40b08c10c9e2a68326876f0edc2654ec185721f8275fc40b091a37926dfc071022534466df870b0e62344275ec0fd0e62155275dc9c1086201a40a986de9d730f3c27e4eb78b8a187225fc159097d36662d28d989d6b01140b845a9808e16a23b6c4cb0eda35ba5c6c15d1719012e28d8165009539ae73586229d67056c3464eb184460a32757cd6b11f93ab610b821506bd3a6624d8e989d570dc40e94ea98b4a168c6924ea7807e05b272ace191ca93a962bb86008c7b18f467e4ea380ae0082395c0bb074a1caa5c6c1c117193a8609d82c28c0f181c2214e9f886a376274ec49d06252b0e02080a704fe2b0a744c49115b1353e6a781d29c8301f405f814293c315cc0104431867e10c23a6c05f01e9109e4f080ce8767109c744867680970ecc3a689e11c82012a74dc0c908893a6606481469d2f123c2b14e958a2e158a348c6230d22114a38ec6a50e390eee2d283ba97030f2424a8b80882f17bc20b4e938a260f2424983f8879b0e7c1e64e9188fa0452621cc430ac230fa747c57f052d353e6a7811081db125c0764e89874618c45964e87892e0c4a742c40516fd2a261b38a8906c9148e38785229ce7051c22c813e9a9715b46a54b1f8af60e7c2c083a1163d39a60528e6180ae03d26e3c32d064a195c16f48d191a201cc42a47278092371a26fc4df0e4d397e022822c9cb739a417b4e33829e0b7a70cc2390476018c1104e0f847a018c19443bf87de1d341df4dcf8ed6262a6dac0b104ed369e1088215051918961f686249b0f169c1164d578bca17fa6a5c5770bfd139e27384e9065134c602b808a956b16ac1428ab4863f0c7c18e84fc8aff15c42bf85fe9a3f03a46e74bc384da0d925e0c5ab04590f461e8846496af15341e48b56977b088c14b4b9f87922b625cac21105e906ae3a681aa8ee31dc43a84b938cb20f3c6a240c5873e12bc27e40bf817e03140104b8d85a205460be81509713138427781ac89f7139c27d4b85842e084c1954b8187fe0fe42cf8d9896ff12ac39049c1830627023dcc7b90f7600825bdc181010206aa5bbc495190d2dce28984930ac5139624b856309ca13a422f853d03c12a961098aa4966f084c59b46df8a021b7a536c47514d9219e01c8e60830b061468f45a98b52219a5b4c17f1cb5104e2098d3081a7029c0694b618076089a10fc33d17850826104821e92ff13fc4bf4b5d82fe2d7253ec50b14f908be179822e88c7118c23083d11c652d760f68d1c96af12b46d34b4f88de38625a4c1bf03c12cfe0388be8967b07ac0bf81b1097a261a59dc5070a06210a598c64f1ce92cbe3ba87410ced2cb628585431a492c961d08581073e15ec24b8b2495cf126c5734b258c16117258fc60b08c92c2e1ac8540960711f46f6427384e60a3a580c7090e6d2b9e1ce839f0112146c1fc4ae58a1e132a570c51d095e0e7c32a818309f92b7e1a78d4895bb20c41d2883695b303a4209845e955b361c25f47e189061f8253ec5430995219e26383c08df305cc35d8aad0df22b644338391160229f458546f995b22b7419e8aad07221be256ecaad1651138e55484e28877010c2d2843a95b305cc0754ad181be2b9a566c06902292ab65568393159a2b4458a4ac3958609d2568c1730a9e0dc45688aaf1d092b56174836295a3153c1b68930959b05cc1c480ea833f029c0cf45f18be21622096c12d1c1d29fe02d808a94fb095c53e46f994fe) (q (ReplayFast.packedGroup 6 0x5ac3d3c54715c91e7e3d485810af6344430987650f4e20145ae83750f3e38ac3af80d70e62362e23a8da88f4f193c1b68f5f0cfa1dec39c875f0f4e2b9c5ae882c8f4f1e943d3837508ea126c6804d1183e23af2268c17701be11dc2688d1099cf313c5dbc56118a521060f5817f13111be63218d6a85bf0d3c2c2801f0af6005c0c18ae10caa301c11e832b05be0ba437c483b83ee0d3c2bd857303062b844c487db0baa20ec2e68bb6907f07cc6c64835901a20da40fc683106120361ce8011003e29f4596816b8c8605aa062c65501891ff62878f7a8f531ea441a47d98c8614447bc40c58a96145406247c98af6005c11e47a98ffa207c3d487c9101a0dcc5578ae08f932d743aa87c88f530d2c673883f0022007c3d4816d0fb21a0c42047d98a0605644f5863105f20b2c40686ab0fb1339e1ce850f0ffa190c5968d25099e21040b387a90a0e207c4e6869b1019303632a854f0316031256fc371153927d629b853109f9236e29285271be91fae78385548fcb39746c54745878e0e943a247df814a38dc71747098e1210a2323c1671819134e2698556861f1f7c35d81f105fe08cc187823b06da31b2187c6bb0c8e0da41ba88d902f20c3c37187771a2d1f7e35d8583042615f43ef83750c16338a323c1f102fe12f42a7834f0a3a1f942b685790af615f43298db3167a130425986470fcf37d433647e582fe0bfc1a781f10a3a06c455e8adf16ba1aec3f28a950fd51f960bf82ff069e07c428e81b1157a020c35d87e5044e236a3f2c17f03e20d3c4c4851d06da1f946d985810fce182c11985cd19cd1f9632786830fc9236e0bf81f1069e2b7c28e8b5d0fd71a0c0bf89890c9e0db446d87eb1cea1f9a46dc17f1312193c3f28f1311b63bf465d80ef13d239d44fa47e58fd239d43f249f588ea27d277ecf1311b63bf233dc4750cf53e060ba8cf688e7120c2394f7f848633c27bec60f195d3dee32184ce9ef3059c2674f7583063cbc16a88989e770d0c6f34eef85960f7c19486591c39368e0b38f529b37190c1734d899b46037c22a4cef8cea188266ec33d1e75335e2848d88981f3dd460781a89993366c777471d82b201c44f2871d1cb111ce0da80dd08e5330e32a84fc98df31bc12e8c56997732ec6778cdd0482332265dccd71986092465d4cd78486095466b4e4f82f20c3a6e6c5790cb20b7c1944d4f8112262469b81a902fa393a2c6c0290b1911ce15c80bb1a9d114e03883c701c211cc0898dcd08a5096666f825919a53dde24d844686330c641414f75808e0ef204ac1b50a0602527b9c507033b05e40ce423b847629e411c857b001234f27b8c50700de0ad423b80e102261a8439b85548c4b10d43124f6f8a2234926d8c0331b613db66ae84ce9b471af43be86b90e1e037c6d14eab9d5606cc37d4f6b8b320eac37ec6fd04113da644084fc9ecf0f1c23984528cf719ec2ad4f658c9e3d7a59ccb7116de0c0c59c4f6397063d8633a8b8a9ebf39ec398876b0cf13d760ac8dd29eb714641fc4f59857a3d5e0f883949eab143c6924f538c863b427a8c2b307293d3e24784429e9b05640e54f4b8a3a0d340d74ebd8aa21a126ecc0e11b51329e28e8ebc98470f541d2847d184637646534eab81ba3aaa266c64309992cf61a7851d16793d261d1863109753d1e28a85629e8b14641ff4f4388b2183a7a0c371124137f60bf8dfc9cbf16ac72f43eb89fa0fac0d84eeb842e084c192458d8b1a3baa2b3c567041507461b886fb0366074279fc2b51de93cf60be815d1a913cee165837307be0d7c17b8d659aca0e5279cc4b105bd3cde0c1832d036206b402d8a989e6b05fc0f0469181c21a42056c0ad01f13cce56e882c9e5b060439f4ea58ada3a921e9c3e900ba0f4a5f0c37917c13ca606b837a8b6b16d46fa83e70a1e0f02793c5d50caa0e0a74bc0ef1cf1236e0bf81b1167a048446d4e7f837a07825e1c14f1a1e0dcc16f40878102021c0108da1178522be2c98e7e915305fc0f78b48913f1c2c3b584159dce105244cc3450caa0ca2446c1830651218e2a28e9690ab227c454888d069622641b982cb0caa2f14558818310c6215476f8f2891333c9c45788991e5a3c8c42a4f2d913e3cb44544f3188fe1562797cc071a4600e40b84f2d96ba1d544314f2b8ada16e4323866c9e533c9c3af88ae9e4f1a0c4544d35878e34d2792cf0503cd3c8e3af8f219b9e1cc2776cba90b113b0e2478ec29bfb07bc28b8dfd1dd92f1632a8bc49e3f019411e4dfd8152078a6a4c34d1a9119ee6d4873089a7134c33d4d378302020469b490d81ca3102061c0c301960082468c3991bf922b602d83f501262a646a481830d5117c625784b10a6a14dc2f8487791a221dc03a806f11592346468890c9e3b167c1e04e318aee1752644c5d904d530fe6448e31187d004e009800b01153c6e1218d0c9c93392472383f89e3334042b08ca283ab05ec0ea4e77808e110a1b7c36f1ced3c5e15e81469e2b015c7174f1382fe06c459e8123037607826eac57905bd30c619e82cb07be0ca42df8d5489af17e420283c71baa2fbc38684d70e0e1c841e6c1c70855070624b81c08097022428d8547075e143424d804b07f2057c1e680c118610efe0d483bf06253c461e583fc9e1b002c7864f0f801200540b88b7a9e1b02ac4de4f0b8bf2249a271c4e31c31) (ReplayFast.packedGroup 6 0x1a540188aa3077a12b411a85b115060fbc1e0856d0ade182c5b345b1805a000412184ad0966013c1db87a300ee2bbc0c7816c876f040c1db43bd8002090c01e804715062bbc02781930f4600941dbc109159e2c143c88b4c846b00c4551802d04862d6c11a803d008e2a0c577804f02161e8a11acb5b15461b2437886c70d2a14d42568527046a2d7c2d885cf07aa181c1de4235895a39f478e8a8307aa013c3bf40318d921bc43638695048612b4021823516b600c45af8e7d1e3a2a0c1ea8027009e01ec1db8565831e1ea45774235808612b4312843516be0ef42d88636806312b421d80238c2a2d8a001c0230005000600080238b2e163c5b5865f16bd000600086cd0d82000e78d8023004e00c45418aef0f5a2c12000cb55060e090c25680030d5a1afc000823504162d7c2b28f1b006a009c5ac8e7d1505000612184ad0002013c78d8759150616645af8e7d16b1159e376833680072d5418384ed066213bc118832d048614e429b84b109660d941708b51058e0b2400185668f6b00dc25784b3014a3a8a3d6c4ad0966068c0b647ab866213b4277821704262e545c28b51166a0c0c3f747a9895a12cc75347a795e2064c54247a3848a009c0c98a871e351e7e0da8eaa8f230e1c09282c28f1710945d047898ada15bc305442388462e8a07ac017003603d23c2c53508b91e0e2b084a6862b182c13883148f030d6c585477f821601e23a7c14f02d91bfe0528f0c88db0ae42364209806a0822012c025135503de27f80f68deb00d47b546db8a063d72349c1371df50eb62cc83ac8d130a0436d4681822e39a225fc503097d18362ca8db08c132c7c06f45d9964a037a2e3c03b1de1105e1458aca816302c420b43b58a8e0ed211bceeb046d0eb601a83ac89a319e44c18f668947120478443b7832601ea12cc5d901361bd46bf826a841316647118208844f0114177822684a7151c1db42418482094c5f2826304c22faa129c24117ce334c1328cde84830904129824b049a2ff2129c24117e2094c6784241849209441278bf6815709040558cc10492094466242418482096412a825d19b1090665c8cb704c632f2055c241048e3dfa005c2150016006c0558d3c882b164c74141bd8a5e07940de86108813062c6e3436f8cea32d216fc37501de38aa11fc34f0a3a07b46e040f782b227aa06fc2df0d0608fc3e182df0d060b7c06f85450f5220c423582df01be150c41b81b50f521514418840516fe1dd4386841481bf0b7c11f87a90b02006c2bd8017094618241b780f70f1e037c23c8c4286df14542a5840909a22b846e5862b100a20b41b7883088130e741d0839f08ce11ac23885631062102441644d1906a1e9425a8011003e05640b68ce689471a0c16f44099cde0fe21cbc4791b11074e0da81d285bf0b7c1cb87ab047e1f341d3c17703a10e5e16f823f0f9a06d441c85810af618241cb8d7710290e5e16f823f0f9a1ea400d801710762b8407b8ad10f2108fe11f84a30d0620641d383970f4a1e3c008801f0036005c406883702da056420443a78f1e1ea423c8011003e07bc3d2880d02da20dc0ac85810af615841d344a385be20e416f84d110522d743d5823f0f2200442c0801f0af618242e384a3017620f40b5884302da2cec0ac87ff07262f846288815021205e44c586930331171e5ae87ab0f22004400f801b019e05ac421816d02b20e4c62882bb0fb5128e16f87910f5211e43d58011003e30d4251816b108605b40ac8c1489a30b7c4148375037e08fc00d801701f2079211fc2df0b0215ec00b84d1105220e40df837503e234ac40a8613047e338c3ed44d18a2a07cc6c687a90b0215ec304881f08d61344341881889a307cc2b985810a2a36342ff8c0d09a2127c2fc8d0889a3134426b880889a30db4340882d06ea17e468144778a2a20fa16fc2df08ee134453b87a889a3134423a87a889a320743d48ecf0ab2202c3988d7301ae36a223bc2df15ca1ea453b87c6872f05fc00d801709a10b7e23b82df072e2b943c14397872e0b7c2e387810a0e155c398876b0f0a2f844c587888b8f2d743c744778f5211be23b846f0ab1134607c8b4888df3764398440981f21ea40708c36872f0b7c3d4878b08ee0e5c40d85590e6a35ec20487a308de13443df446f8a3230344008f730fa510263d482df0f160e5c40d8409104e11dc2ac87f3069a1f4c15d87370eae1cf4352846f0392206408a811100d2037c6f087be88df33bc3a74409873a1e9c0b387f2872f15443d4878b08ee0f54252878b0f52006c00b80f90c1a321216fc46f05be1e8c3d480110b02007c2bd8475072e206c24d816b02da209c0ac83a78c12314a1cbc7a908de11d416f87a30a0e1dfc0808419072e3b840b58dbb0e621ccc413870b1a66056425f8f5d0b2a0e9c3198475169e148420384091a5a02f433a86970c3a171c34442df88de206423781f705be11bc57388010f523d9440d446f95ca1e7c3dc87a90022007c3da846f0f2605ac3e5816d02b216042bd8609189d11be5738d230f8a01a43d6850508de39ec39a8dd70b9a1bfa3dac79f0f861e7c3dc8011003e0d140fb879302d6141c3e5816d02b227ac3da86310d9d1ee63dc8ae593e21ea23dcc79f0022007c00d80170f72193c33c877b0e721d7c2a9879315ce1f120b5c39d0022007c28785471a4a))) (q (q (ReplayFast.packedGroup 6 0x2a8c31b856d00022cac0018023169a0bbc5a985370a720ba41b38a83009b09844d240258c6e2a8a001c04d1546000c5418001165601040118b4d1e022d7c1328024806b12b427584e107fa0ffc21a8726800700045958c1100823c0c01a8b5300022cac5e08002806b2d8c0008b2b0b8e00d2026c001165618dc018c4ad09663ad2012cb5f00d2000459584eb09c236545ac83fd07b6264a011c0011656008c1438b63006a00045958023050a2a8c72f8636804700045958023045e2bbc55a804c80472dac01180011656011427684e1044e08ac2d0866c804700045958aef00462d7c55c804c80472bbc0008b2b1aba2d6425c8023150612b427584e10b8a0f6c1fe89f6804700940008b2b09da13840188e5f00462a54336402380022cac0188e5f004500c60008b2b15de00c4142804d83922a8a01ac67516d500c60128001165613b42708a8f152a009e2d5866c804b0004595803b1de22dac0128a8f0b4e0432012c001165600ec778802396d60a1c0864001960a008c0008b53004a04dc026402580022d4c01181a7004a2b3c01a8219169a0a3401b812b054229fc59a40258062008c01a800116a6086402b8025160a069c01380910519009e0008b530046086401a8027009b0e34161402580022d4c0118057007a09540128096804f048408b828c804b00c45af8023007a00d410c84ad169a0a84567802507820fbc30d8b5a804b15d42d287b50521008e0008b530cd20414541802716be097c1eb86c70d2a013c080802307aa0f7415f807116b62a8c0128acf094a11645b3402396be008c5ad804d16cd008e0278a8300ee2d3401a810b15460a24011404d96be013c0808a83004e097c1eb86c70d2a01dc5a6810500022d4c03c8acf009a01ec582818f071a081a03ccb5f009e0404541825f020a00d410c84eb09c2116470f84a5085e0ff42198294809f2a0c013825f07ae1b1c34a869900ee2d34082810916b62d9c04c8079009a013c5678e8d1669026654183d5057e2a8c08e8419017a026456781290fb904761ea83b7094d04261ee8079009a013c5678097862e2cd203bcb6700ee2d6c04b861b16bd025e541807716b6043c013825707ae1b1c34a84ad0b66042404b8213001e2cd4027807907aa0f6478e8b58821301dc5ad861916c501de54182b300ee04940188b5e80ef2a0c013825707ae1b1c34a82b300ee2b3c08e8aa3021201e402783bb166904765418257004e0f5c363869500ee2b3c082811d085e387c5b343bb806a08641488d7516cd049601a8219057e0eec1484105824a0412217c419086a08245ac43179d1a2d9a082cb4d062e00045a98b5b0c360412092c00116a60e3c09243bb895a0f541ed8b5908660eea092c12505850f5e0008b531a1a165c2c78b6b0cca2d7a1c3c5b3012d049609283178ac22c12092ca8300022d4c29a84eb0a4e13845ad856303e60494567845f062e19a45af8e1507ba26ec0728924862f2a0c0008b5304be041215fc4ad062d09563498b04826b36ac765410d8cea2d8a01ac10d057e00d2086c03500022d4c1c68b04820b19a45af4035969a00c45508b5e806300043348b52800308640008b35042604d45a680310b72116c56782a316ce2d5404b828f006a2c1204bc4b1095e166c6ff4035871603aa018c135169a095410c8031051e1aea018c03500622c1201ac4ad006a00b45ac843b154500c60008b35020a2a0c02d8135169a09545af858f043a1b1c34c8213095e12b42598387007a00c41f78d99087600845ad84191546025c08680bc870f04145418135169a2d7c10c8b59070e0a345504387806e04ac3d68aef070e0f541eb8b5b08721e0a1c3c135169a09542c7821d0d8e36ac0008b35042612c4257860d16ce2dac2de8e00820b2d7c09a8b4d04aa086425686bb020a0a341ed843b16b104d61c38134877b04f4161413580022cd45b385bd04260cc425884af09da138409a85df0b12166c5ed413589d614d41de821901d60a5409a82c2877b183c5b343b7827a2c121c3c3931609024601b84eb09c20244045812f07ed0c5e1ea83db07ba2d6474f8b5a820b009c12a821b0d8e1a540008b3500ee2d9c7468ace80ef01340828078806300f425683c10b4a185c5b14003866213b4270866c8003000412184ad00061b1c34a80310b32164c2cb858f16b22d8c5b58b5f087639f45518a83005a013c1db807900ee0f540c985a915dd00c6000831700621e4458240318486000c363869500622d6401a83bd154618941818b51042e0c5c3da8a83009e1b24052800104322d3436686bb160a0a3c0ef8439085d0c5e1de8aa3070e0c5c0958b04862f2b3c18b82a116990c5e18b8000870f000c0188b59006a2b3c0298001077a2a8c363869515061bc42b28105070e2c122b2c2430f46159403b46f1848612b425981010f4601dc577818f1d4d1b365418b5909d613845ad83f907b2043c43846c98202047403c83d916b5189658283bd1546000c36286ed0002090c19a818f0f522bbc3d58193150604ac3da8acf05420e1e5a6838705850ef631283bc8c6f07245774625895a12cc0e48aef007216c60b6856d83462c121dec00300622d6401a86c70d2a1a6400082431506013c1db8079160a2a0c1ec8b5b076e02d401a8219095a08d409e879110aa2b3c1d28cca846b0a3435d40318d8e) (ReplayFast.packedGroup 6 0xdc60f80a317ae2af4636810b1a620cd2085c0390415028e081810b187a32747a18ca2806f2c440c780b5050a0a2462e8ca10b26087435f8d7f006e32245eb81b90146064c35781ca83230e241c78c8f00a6063c07e82bd061632840de8c1f050a09ec62e8c7b0b26087436286ed006e2f5c038819103260654626803f067630f405280cf0832082433a8c9b194a269c2638435066e193c330865f0d0e26b219dc593043a1afc6bf8c7b013e322201bc037025a34c46368335854e30f20dec38906160c6c029818f01fa02d465081c9038e313433a8ca505e63aac14a8ca3037a2482185c38916220a1c144827d18ba307c63d8e8b01361afc6bf81c704d6176c392867c8417307c0e48c4c80a70e241c78053050e0a241058c8f18ba307c745833b0d89082e1c4831b071e0f64185820b0613087c19a420b87120e3c775830880a70e2418d838f057a014c1ec8eeb0616082c28d83351e821f4c397433583063bba185c37111961d94458420b87123bac105838906133d043e983b68417060c10f83df1e6e16fc70e4053857a0e24184838f191e0cd437386e90d8232840298615193e197c18540538aca32746518f43041630f4423805318da13c4691420b9e8630f40298c6d09e22f5c0818415183e0a1462e40539b2e0a9c029820a8acb365c4358ca3050631b41b08c9d1e8630f406d82a70417082c63d85af04e10d86241848b091226744d186b113350c261c482ff07b232842b28308861719d46524309871e0e2417f83d9191e0af4651828318da0c2418585850b320d8442c45999946183c2cc877b0cfd166639c83c313021664496848b1b7e154c64e8927091a24922ccc51710c63c2a2c2c0fd1162262c0d98d5e8acb0e3c1c482ff07b2323c1598e250aca03f43ca898b04761de46518c6d0db2183c1818c8d09a60b8471580d71e860abc64e82690916122471c88d316e6233a2b2c3891c4a323c17f8b5d02fe079c53c8c6d0606323410b82e10b0a15921ecc3d908d22d741ee459784d20aba2c7cca1060e31c22b8c9af119608644d3456d84422c1a22cc35f06ca0b2c0df8468887f11643b289ae81fb0af442382bd01fa1a0c43c40fd8a0e0af42b8843f08ea121443a88711a52035c2ab873101fa1dac4f78859131615b22b8c507057a155439880fd0ae221641b88e128ae30af4767856d90d61d94436456587120eda18dc3890635136e078871089a715e46ce431b857a263c43484d3123a0c6c3b288c7131a1a0c4ca8f211a29134e15e879f10d113263a88620895f2cbc37d445b86be18b41b2445986e224b221fc48b08fe21ca18ac5bd062910e60228e33085f15c411644238d7a1df44c544099c4a062c0f384091b9a35521eec36d132d0f661b688c8810707dc04181a887af0b4c31743bb8a8e3d521dbc1ed02fe3c946dc438d8a3630121a9c47f09910d4633c83319b7a187218cc76b0e72134a173c4ed1a7635e2160cb2d05820b9a18bc1ef02fe352217dc591005e0ea215fc307060633aa150c2871ab90a7e2a3832684cb143c27e425f8c8a35ba12bc0c9088d04ae72f812a84ab16d42ea422f8b3e1674692422781922f6210cc7e51b49069e0fb818309b504ae6ca85ab1de504962598f38823f123c2058d070e2d0416082878b1755047657d8bbf09722e8a084c6751771013e29a84ad0a4e1c9c6c183ed088d00960e48afd004a000408481c9009e2b1c05a82a115da16f418a811c809f07247468aed053e04240e4804f15e60094000852f15ea0d4c33182fa823b16f46a84109823a0bc40128001023e072457f812b195a0a04084411f823a047c18c8124823f04741718025000214e429b83630a5e069c08f8124834f17ac10a84b1095e16f42c482251cad047602781c915e5013e0278331004a00042f58215096212bc08e85bd0b1208942d582830d9e395a08ec04f004a00042f58215096212bc0d38589044a168408e86ba834f16cc08e804f0d760094000828103922be430b8afa82570a84563411f853e0a8456d411d8492098c5a2404f866200940008215056602d408e82fd052e013c2de811f06620bd4012800106a6049414f81c915e9047e1598331004a000410a82fd023a02d414b804f0b7a14bc08f82a1024b0724576411f83922b1a08ec331004a00042f5821505660bd417e8e5705960d4408684b1095e3812086c0ab0d75042633a8afa820b108421140998cea2ec2048c597087d00960e48afd004a0a6457640259d1a0092027c4b1095e3802012c29d158d008e36a826a800700ec77d400180022cac001802500460bcc0484023809e000459580250082000c0118b4d0a7214dc20b8b630cea2dac77882eb16a60d9c32f8b5f012f098c4d2404f80022cac001809705d62dac0128001009e2caa04bc09700060be429b853906ce2d445a98023169a13b42778b050716197c5aa832916be0c041318996812f0094001800116560bc4048cb6b009f105c086402580022cac027803b095a12cc2d8802480f70bac336404f9506008c027800300022cac27684e100f60a4c048802505e619b40008b2b04220e1c5b3409180060d2c027407b80462d340008b2b0d760994125826116be2cd45a985a10b720cf46fb822a809f000c0008b2b009e088c075404f895a12cc027816d004901e61248303133101de08f8d30809f)) (q (ReplayFast.packedGroup 6 0x19fc3bb86e31c9e271a0aac17b0826031c0aa876503e221546b980d7055602ec15c84a282ab104c0638be11441031e0aa80c7081105560aa84091e460c0216cc53b0a7a0d8a0aac40905b210240aa841394aa05ec22c8a0f055623fc283841311fe1d7c4f3873d0d4a0f8c42a8481082a26b222cc8ff14aa1d7c39b87570a0e05ec15589631b8a05dc4f6847f0bf20a8a21fc19d0d4e393a20ac2bb08290f8e0f882bd07c510560378e5888271a6c51442a3854618820bdc68302f50dae3aa8a3c82f710640158a55082610545108b5d12fa06d41848a3d02f60dac3cf8a8d10aa1dec1e181d713fe035c07282bd019229d4248814286130d241b98308882b104c0fb8855083200ac52a8b5d0f3e25f2209c4190056288420c802b14aa10542098765147a0dd448c834b072a193c1b6867f0eee1b8c727800b13fd105620c802b1232295420981f110aa0e441c98a2106ea2f8451e836d057233b419989c688271064015840992320e9c4be43e386ee0cf41ca43dd878e0ae434843d9891221ea1d9c0891d310eb665d8234871b3be40c2438381121752096c2230ec100ae096802b148a2b7c4b1830b904e208c1a783b706ee28a44c5877b0e72154c524884106150cee0728762825b04b475e40cb81962ef2148c0c90bfa0a42013c5a1004d0c5672f866c825b0aac015812d15be2d740c18373178a2522186c0cb1d6104b65ae8adf12ae193c1b68e7512e224ec767848b08ea21544bc81f70112032415e8e731d7d036e24d808901923c5a06cc307140d00ae06d8a4501b600ac06c8be11431036606c80db0d6a25b206dc0d900560aac18680db0a0e155c39b87570e7a1a94398831510aa04b406b848b057221ec59f8da9021617145248a5100d23b32096c5070aae1cc43b5870b057219e4096848b09b2381c528412d8a0e155c39b87570e6a375c398876b104a20846948ee71492121c03883e30b9a04b218ace971cf2294406b8d8a81b70c3406d80d8861b036401582ab061a2f843b281f11ae6062c28385570e7a1a941a283730caa0cb418a805f10aa035c746823d1d7e170443b876708ce2fa218ac05f01f2066c1c986fe861b00ac06c830d02ab0dcc19e8eeb05960c941af821f178a05d4165875f0e6a35ec28386b50f9624ec137826d0ec2088c17b82f51ab6054c02380390b720664788815500ea25c2186c0d905b31d7c398876b0df625220aacadf1255036e35a896281b300ac47f80c717c223a2063cadf118100ae186831500563c8c51940c18182031a015c31500563c8c514402b862a0cec56f895706ea141c2ab87310ed6203c40889a1069619e44ee84dd0c9619340158f5910a900ae15b85070aae1cdc3ab873d0d4a1cd46bd806f0916042c08a81990c42036c06c802b02aa17dc16c4361886a0a5a19dcf23062b23fc48488f5062a0cd619a8ecf11e90cd6245847510aa245418dc1f105bd0c563aa88c0861b23a47918a0686172154183c48b1d9d0c0635a89568557293450e8301055629cc56f8be112e90c0651c8a610eaa25d40df837516d224441558f2314e50aae3418a60854b02241c642899db23cba128c297051a3aa46ab40b181621e02123c3210646332211dc765081108765f7851f0e3d086e2fc8405113e1c143b483b284171bf41d6420991ca286c7918a0283c7037c2a68e0c837b14b41b3419594f22af409f401d873e0e8422e80de801f003c00e816d17290646007801d02e1040e7758e9701be039a07ec47b074a10b2057c0af03c102e632a832c816b08846fa80aa814713bc276832880a716e45838d22806f00dc6378c6a806f00dc649824318c100de123825118b5002e18d8389006e002c05c80b50206014c0c780fd02e60e3c15981c903223ab422c8e3906be0b2c29d853f0ce211a405181e503c606543078f430c16104c2bd888104460a546a58e7718920a94623419598fe0a9463941919e820f7432a818b1a561a0c19681e70a7215c46aa85c10705042e2458e0b1a29040e05c80370016014c0c780fd0206042a096c6790c421374327864d0c9617dc2fa871b0e860cda085c2ab0552319463f84f117a102e601b800b00a6063c07e838f01720bfc08582ab055231e460d8c65066e0a14144812d0dd2316463e8bd10d821052085c2b302161a0c21f410b89163c1c68a40b987120acc23483dd1c56035c1b6836102221a0c35089a30e6e3452005c27b04f209f401b805307120c6c1c780b9192a30740e4867518963264176800b064a0c5464b400b99320bb4645821508d20f740518d1d001631ac0ba8189061a37443e88dad134102e613d827904fa085401b8053031e03f41c481910216072405c8c4504361b142b382ff060e028c62341918712309460b8593043a1b142b382ff060e028c60c410b84f209f401b838902163d041ee800b05fe18442b38cb318c61b14457410b84f209f401b8053031e03f41c4831b071e042c1ef84691c56064474586c50ace163c18083070cea31a41768c748323315c183836118c63d0c62f410b84f609e410a803707120c5405182ff0ace1b147458c62814708ec234403780a6063c07e8389063605cc1c782bd191e2c4c0c8803704fa09e413d8ca118ba307c45786c50dda072433a8c4d194a0cdc17682ff191a0c0c6368e19047213147324037991e063c63d835f0596) (ReplayFast.packedGroup 6 0x48408d85390a7a0cb435d8565047a1464752844714d601843e288d890030d2c1ca45e18c62190c07b80c681833ab41a580c104a6031c400875f01ee1ccc3188d330cda1b6c1d184450bc2358a400c67b11e510360bf8f3d081902a60bf80a91b711fce3aa8a2a8fcb060c5e2476995be22e218cc76906321dba3eec9591c2623da3e9cedf1a311f4625e82cd130d1f2e27f869a8f8f039448b47c580ea278a1f2c075090a17341f247b9895a143c2e047ad8c86143c312463b8c7633f2162c50f058a0eea38cc30f11ad1c2638c85210e111eae0ac88e48f5301c474847a38caa060c1a3832a8f2b0ae422947459a7e32c21f8c96912ce25ac3a2896c80bb01741f8478b893a11123c1c50302b2066216ac2d503010efe2a184cc84bf145c2a1816704be0efa3bfc5171bcd1cfe28b8dc08e5711e46d442818502357238bc1171e29188e53587168b43024c6988519007a0fda1d0c39f0742188a0d7c4ef035d12962d08aa90b722714032877e814f029c13f887c80b3016439f43d180762f02047c03b0e560fd4252808f0e5e0f423a3c52b1ac10f2e28c8f450e8e0f2a3bfc0631e4d1df628c80928bcf179c30545e98b66183c30587890bd2321c6b34265895a09923b8c54f1ed11d9e44081e88eb300ec53f474b8ec20caa3a1c08f01261474796427b8bd609ec708472f80ae1cba395c3f50e55169e2d38287151d1cbe091808e8e5716cc61547258572218238fc37112cd1c7615b89b88e3722ac15d89b88e2301bc388471794da29bc23d8a7080e7213c481807311991c4603889be8bfb17f44b146bf8bf225a2339c5f913f517b62f68672889f1014235844e8a1301c42848dd71af61afa386c5170e21113e390870d0eea3b9c22743bf94fa142c2a183be8e2305fc6ef470b86ee3d5a381cb290b811bf60f88764815302a40f346f199ae2892376ce3d1c76061c44c46eb8eaa277a36ac34303ee0af4367c37307291b36364886f00ea228a364c07100de26c2362c1d91a4d19be6a0866e8d83054c0ac8ed1018d09ce2ff82728d7f324466b4637895a18da10ec4710a12193c10e421b88d6086a10ec3c70439195e32b82d715611af615b8ef4882b0d0c1bb8eeb0a9e1052209c64f0bf2120c20944e593961392357c0bb13650b3606f80ef0c1105760ae82cd0e951a9e6f982968d2b39040a2469381ae22a2337c9d106c9118e00e8462818b377406244598692116221cc2e908710bee21282fa87af19bc1eb45058a221412043cead010d146e25a8c2287d7146c1f546918af23caa343c39d1a9d19c61b98c308c7b19bc31e425382d2094a0a8c15f02a119662a686591d71115e22b84fc806f197c01b466589f22b62330c1f91d0d13ee1a6851d0c86059c6d187d9035213ec330450582ca094a1f4c75514110f4e28288bc86a315642a9847f1d5e23ea062c1ef02fe150c0d583130cca12b428a854f0caa03146da8347180e348c6a2815f06a20fa466483d31baa0caa332c167062d198e1b4867c8cc339c43364637844218be25683b50a8e3504776462d8ca635e46a08ba8864f0c9c3388d411af23ae21aac64306aa08bc312c655068219b2311c45f01bd11462fc84508bbf126c77144c7898e158a23ec47d0e3917562ea82f689cf0b2c6ac832509ce028c137822115490d460bf854f1be20d442ef80208c2b03dc46e86311db9184e13689bc8c23195444641818b820caa03ec18100fa06c2306c97713ca25ca2fec95d074a257a2efc51f1e59103673f80208763161422284470762103208fc545023d132623c8b650991176e247840b1d0208f41e785bd0ecd175669782f48b8f123c3b345c189fa088478f45bf8332035c7c045b58a8a0a5422484470932360a2d8c89b0eaa21922d7c67d1d0a1dd22cfc49d1d3516762ea80aa8b3336840c182cb171a0cac0108b0704da17044fa836685130d1c0c18655178a0a220e9c0d703a5164e5ba82331c3233522c7c5010e5516162fe89a8867711c419d40af8c2214bc057457181c23cfa00ac01502fa37ba2b3c15303922b347a545658442355228fc53903c1131e29681e089471734311445188fe18821b5c5f90c3d0d466f880f300410c2e0708f66822311e4070862108a204442f9870282f7146c0448b80818f0dac063830b16ba05ec155835110aa02ec2408dbf0e7a1a942518e1b1291128e0bd82ab06d60c2c1a888550902031c5ae84c709463b3c4ab44c78616031c262c18306e62f121a8c36b0616031c5ae817b05560d444a484a395be0daa1a8c1f716ba0c2456f89570bf211fc53b864f06da25e473a835112e21714152436b8616031c251868316ba0daa251c0c70616060c1b98bc51eea07ec51044739c860a3a1b5c36b12f911660b18082882b2b841db430b882a031c341830b14a9105620a88550f3e258a20ac0c703ee258c37d877b0e72279c50782bd06920e541c081a71492154c3418a5487970f2c309441385720db43b8862088130dc4239433584de2cda180c46b195d0b7e23584d682ab00ec14640c78d06031a06cc0bb0945031e18088e90602055420980c702f60aac510875f0e621c2c16f80d910a90b7e1ba81f11c560b7c06b84e5143d0c060aa8413018e0c0419a834b082605ec15583010ebe1cdc3ab850702aa031c1ba86eb1eb23b0442a430182aa246451e836d0c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x55c759422782ce0d3432187d91b461cea104c3111bd6079a0c8c2171b91048632e86b2822711cc14b40ef80123af2011c553090a1734735400980120d3c01140af80762782011c00902fe07b4011851d0226045c11f806901de0e240048b5d03da05fc4e7848b05721cf470480d718ce30fc15380af18ed044e004823f01de07b40bf81e701ae01a44e7848b0e7a1a947a88112822f153c53c851f1c31043672f8d95008a394a077c00901de2d7400a888681df0054004834f00462d740f6817f0c8e031c27f869b11210056004834f004607b40bf80150c8e089c0634015869e08fc0f6817f108200540f381e106d206ec3e887f916621fba00ac54f02fe14740f6834f00fa10f411f80391dfe38d416684bd108203bc00a84c10ff21fbc7b287fa802b08fc08b8121024603bc166817f03da0d3c420843d007214745ae854f0aa206440b88f05002a04342a48209088a0f046c18f1d0ade02ac13b82348413147476d8d871a9a082432988db0cd90826118856f0706082200ac51d0af2194400a410d8322045c090812300723bfc11c810d14d608ec2f685ef0a8108ee01c89bd16c20eb2086c607088a17bc1e08d831e3a0a4408642399db6361c6a685e30462194c3f342318b12166c104422789fe07b40bf834f0c8e3cf421e823f007214745ae855110821f4403e8239042e15d42be8211042a160c2c383c10706175472d860b1a661ccc2ad846704120784296853d08c2188c2218227088108260908117015608d2011c4150013002401185510412008c004823b0aa2081c3b28a0a821701bc15d810a81b309b422d4023846203641ba80230ebe1cdc3ab873d0d4a1cd46bd87310ed6141c004858d0d360ab43f687f109160ae443d86790c42162c325864d0bea1ca43a4856500de01c42e742ad86ea0ab22b8c6550ae11636011875f0e6e1d5c06380f70637122c15c8cee84630364004823b0046141c34d88851ae6035c0c583750ebe1cc43b5854f1b1619e4445864909ba03cc1a2832d0f721d7c39a8d7b0a0e031c0b7815911ba06644348e8d138a099c62a40d981b2008c004831b06ee00240118231018e0024011831b055b062c14fc6550a9e0d142b8423186360d1432a80f70c620564245875f0e6e1d5c39a8d7b0e621dac43d86790b8a13743368cd70a32283206cc23b0012221a05bc4ad053d008e011800911c208ec1838848804719542c6837503160d141968eeb0cae35cc06b81bf047600242a7879b1092008c063850f0c6e239c06c82bb118d008e2c6865506ea062c1a2832d0462346439b87570e621dac36b84ff001208ec42487990f2e35cc06b848b057219e43f58621055a192c32680b70bee17d401145718f720cb211dc23b1d790c6e3af87310ed6262c500423b83e200242b8875f0e6208ec0df83750dfa0c6c0f280d71b9e1d7c3988d8b140908ee2b8800904763c8c0048a008ae300242c683750dfa0c6c081857111c1163600488e28ae3183c67188c6847707c41bb83450475114615b875708a112066c286a680db032403640098aa2002434242419a2639742404077848202ac009822300ee1d9a240c4811cb11596283848b022a042c0e485be8a3711ac44f44e987421cb225dc5190bbd0f8e0f7873e87bb031c4b64355868e1842193c54d064d044615c811086a313b4316401589660052029c05315510b9e27982e68633106428d42198ca61a420c4c36d0ae1056e2878354826b12241ee403f84460bf401f828c80db161414b4009801204d4283806d02b60adc15c869b10d5056e5f082b7057221b209ac06d026a056c15c884b1d9e1a6c1b684850c32214c27f831910a219dc72280c682b72f8415c884c826b01b415981f110020adc1ba88ca81cf0d2c0a9815905fa190c06340c1857a0c3a03ac18b0ce235ca036c00901ce03040ad83750ebe1cdc3ab873d0d4a1ccc69987310ed61784283834b0d3619e432484dd0c961934228806d091621ec31085c50bea19b4274850f0a3233dc06380d70db603dc089821907321634403813480db1d7c39b875708a21cd46bd87331a6617842838787112e1b040cc8d8110d601b403a8267112a187c6b585f70bea031c46886da82b717841a5875f0e6e1d5c39a8d7b0e621dac283869b0cf2224432484dd091621ec3f085c5144e19b436085190de1030600480e701820db434d8ecf0c9e39d427f848b10a6214437c80c68183212c24589cf0e621ccc39b876b1a661d5c33c887b0fc21884324864b0c9a17142fb85f50182173446440c18f3a0d2c47885190cda18c432180c1018d046e6d786bc820729e411c818919ed039e073854f06ee062c1a58655065a1ee406380f702b21d7c39b87570e6a35ec398876b0a0e2f8433c84dd1b6e066433a86210c3e122c133886c81cf0d2c1bb818b0caa0cb45f0854f0f72031c68c87310e661cdc42687a111961dac6998757091621ec3f085cb0b92173433c86210c9619d42fa80c18d8612ec0ad88d080130b340f8834b0012040c3af87310ed6046c18d8375037e3ab468e8e211b3e38ac7ac880101ce13a40c480d702520c3c06089db14ee276208dc6631eb20c3c4ea41038696040c1ba8f590e31040e476898b0d361dec27f8739018e190c1a84009869607c42a78377020639e474b818b0dfa1c2c44c83e31a562a2c32a80090252) (q (ReplayFast.packedGroup 6 0x18f40a082f505ee05a40b08645046d05066ac826d155e3ab411182250ec2139a098c441033e110a08cc33d06e60b2c1928aaf095a190c3d684a505ed02160a0808501de04c44a040858282021401780ef023213ec3ec81f7074606dc3aa895f02ae217a0dbca271122055e23f85f9139e02ec580411982820214077811912be253445c864f0a0e11fc6fd8cce823305040da81191b2603bc6fd4141810a2b7c077895f02ae03bc1a2802f0a1e190c4cf88b9042e1d7a098c7551401021656f80ef128200bc6d1808482331d54476408581de021401786431ad63d4c0a983bb07462b7c45c895d1a2a122c284873481c7143c376408595be0214017854701de217c07184cd1281038e077802f1172141c3af87310e6a1dac6eb80e3068a25043218d6b12ba1214287864304a605cc3df87bd0caa0b141e283c704ca2584744876081ef2ca438180b50b39028e1d78d6b0976126c31c83b0810b2b7c077893280d718c433a8eb70cd900be06384ff0aae3b7c01780a301de0ae424587b10f66031c27f80850aae1cdc3ab87330e821cc43b5806b031e0c1c43d82910cfa24fc33c86210b8a0da41a186490c9a192c2fa851d05120d54336868f072623543778789067233ca051c0a300d6021428e80ef018e00bc2628349023203dc15c848b09fe155c39b87570e6634cc398876b060e11bc43d89550b8a19e43f0864912a619b47a48130823303bc06384ff005e155c26287370eae121c34d887b0b9a247a07bc30712a10216051808502ad014e1c481830caa14741a48355065a03dc16d86250726014a07bc393180d021603580f7005e122c06384ff0aae060c39e86a50572159c04240f7818e13fc2ab87310ed603bc071cdfb0cf901ae56f806b0aa203bc01781010402031c27f85570e6e1d5c071816f116a056407b892f0cea0464096c307127d04662458373068a1b3c626800b0546042a071c34b018e13fc2a880ef005e040410085570e6634cc13380e3018e03bc27f802f025a155c07b87370eae1cc43b585510202080433a81190016050208cc48b05761882071c02f01de0c1c498406b80d6021601780c70d8613fc2ab87370eae0c6a035c0c701de056445c402f818e1f4c014c03f01de216c56f803f018e00a407787cb127d00a6063803f010a038c0b7834501de22d407b84ff0aae1ccc69986db0b2a0e640ac87351af61cc43b582ff01de18cc3d8802f0a4206e40db892f0cf219f415e86cf09ba19346db8199005201ac2fa85dd05520a6c0e38c390232304a13bc163047606a2133c2cb06e60cf41ef8d591aca175211dc03b00720bf206dc98b116d00fe0638085007e2b7c06d42178e6e1d5c398876b0cf21dcc1a940db89fe036c26280ef0d36217206dc0ef0aa2211410085e119ba1f2c42e403f807e028e3e980c6807f021406380a3007e0d2c0fb851d1e7a036c32781f700fa116427f80ef06da262c6678e750eea1de423384751a661b6411c823b042e0af41334217842e08442ea426780421a5406b80e90d7a24a211dc7af126e3b2449c40db83ee13fc07780db0cfa0da41ca82bd1261036e0fb80ef0ef61ce472685531262254c06d8950807f031c3e5803e843f1d3c17e403f818e13fc04280a30aae1ccc69980ef025a1b6c1cc815901ee18cc31a85e10e6a35ec398876b0696003c3db87bb126219f433c82bd06d2137432688dd033200a40178521037206dc6e189550cea01ac2ee826905520a6c1af803f05a205b468f8c3880d71ca434686e900d60cda017c4ff0aae1cc4399835701ee34cc36d84ab1e9a1c8c33a841d005d04b634d88b681470d2c06384ff01de0b2c1b98eeb06be2f143f285570e6634cc2ea812d06e62f140ba82cb0696028c557865507be087c2528614825b1e4c459826d0259028672f83d10351021604280a10476031c27f8c011402038c443423b810a055a050c085018e055c0778d190e621ad4050415781de2502071c34f0a3a07dc03e8db51e5e19546038019001a007c0a7874b043208f2042c0c701de021407187d310bd038e0fb8f3d08b20d2c28e81f700fa13fc56f80ef0f7a1efc01080e30e621dac49982bd0283198c1ca40e38aaa154c23a895d173e2582050cdf911710216063834b01c6028413b81410d6a03bc68c87331a66003c0a086db0746056439a8d7b0a9a13fc3df8157083217f428c83c9173e12547ad808507ee2484034807f004217442e986ab033212cc4a681751e4d055e0778d190e6634cc0a086db074603dc39a8d7b1bae257c24880c9088a17ec0ab895d07ca24820abcebf0976182a017c0f70c6a34643998d330db6056439b87570e6a35ec1ab87310ed613fc25587231e9a00bc04e80bd0d2e1bdc68d83a90cf2187426e83db0331050607787688143031c071823b14ee0282071c0ef109a1ad442f40a181de028447e86b512bd0286063827701920af468c87370eae1cd46bd87330e8234cc1ab87310ed613fc23a867b1b8619e406b80a10736101c26e864d0c960a44071815901ee1b6c46e81990cea01a430e814104ce0f6c24d89a681c703bc3d088b901c615ac34c815705ca25fc01780bc852318d46554277818e03bc68c87310ed61bec499423b81de3464398876b0df6258211cc57b0b020076305801c8237046c4c54235869a14741668db2846306246d7898a82af) (ReplayFast.packedGroup 6 0x6600c80e701b200bc56f85710a9a11bc494401990f22b7c42c40138d060034009818f0016080400489a310f21f6c2a7898b05720db43bb87791af61d5c4d787e11c7e0dd4096810313860e4c0bc818f01b233b466a8cf5057e183c02185770b6600643c18bf3018e1be4049401980d21c4424683ca80270034005801303f607d446487551161004e006800b00320034009891f125a0c1c42c401983da00244694013801a07340da815108d23022006c68301b2003400c837703160024005854f0ae20adc0638075114205040ac806f072603641bb818b0caa0cb444c81ed0a9e004c5428029178e170421c866717be09745fb40758a9e0ddc0c58571018e1954196800903da01d46b988eb02de3554447815904320e4c037877d178d0066006800b003200240a082a314550066005800d03da00240968019072603640f6800906ea040c15b8ead1c7e035447b881500de05dc0ab80770b6617440498bf882ef1e241128cf319b6090c663415786ea3ab46a0866f05a638b206ac37502060aa2021c2d31d5a19bc2c2862f0c820894065821e8033055c42b400d801608040068019008622843cf896480870dcc3f283248033003400582010a3a0e4c2d8829102e60adc021838b0031010e3cf895880330db42c9400d8016080428e80d9010a00bc0db800d03060dcc11b822f0ae21494095839316510036005820107260214017800b071606dc256851d0016036402180191652003408980ab076a14142a3865f1ade3dbc6b581a104a9004e02d80d50eb2004c38a8e6c82af0a8c44d4141801207b4480412d80120b12014c39317e1008e06c8373046e055c16581410baa031a005c0d9004600a400586cf072a0ddc3418117810a21e4073c79f125903760bb81170d6d014e43d8dbd0cf100a6341802300a60364014854f0eca0ddc0c58d2b0012079c29c8655065a1704746851901262284480806f17b900a6014808500a622844b280e700de09341c480dc81cf1e7c461402980a6008c01480d90d9e03d4096806f01ce01bc1b980dd00de0acc0cc894a81cf03641b9823702ae2f1466e8141018e05d431880e7098506663af850709161cc439a873d0ed635ec3528679022a13740e4819881bb0dc406e8bd7055a30f2096c79f118600bc08c88b4822f35ec3c14029822e0e9c43280290232216a08bc85702172b7c42240238d06008c08589af01b2002c1ca837502a1042e011805301de11a401b85071b8a021e713891e806f03bc56f88b08047014c08b80231456226c47b806f1026205406c879f12b206fc1ba81031c4207940438a09006e2f745e7860f0486392c1118bcc806f34c411180370475021e68e84f901b20dd40df81e517aa325c69882c51e8608ec32f85a0804703bc15b812d010e01bc12080ef15be042c06b89531ee225540118d2912a104b60778adf116d045e096811700a603641048900825b045c02980d9025a0826199820906da323a104c2b706660e24640412d90ae1e7c08d88c301ae0dd4715411b86da046a08bc05301b200bc256850f022e0ccc188411781de2b7c137408790ba2b7c44d405381b2014c0058683010e1b3c08b408780a6021c08bc085135d021e0298b5d02a200bc27d82d080a71a0c08b841501b203d4043808514220adc0b980531612301c69180390caa060c28e85c103021d0c1f582e90155021e06c83730d9e021c1444117825a0ac4515812d066a0ac415b851d0eaa25940bf8117041208cc1c48c668413036411f843d02fe14740f38b69041203cc29c8a990dc2196c0c88829076d0ac65ae82b112b21e7c44d42b1856e1d54432898b06da08cc3bc86d90eae062415887e112f6035c4bb8d2912e617341ec433594220b14192c88f0f3e252a096c02f09f60024096831b95be24fa096c0090eaa04b442d4311961e395206cc6830696036416e42e58fe6259216ec085142109c622f8461079e09c216bc2b70045093615a80dd17a60ab461d41c388660d8206cc683049900660e1801901b10b464c68755123905560aa89bc855b004c730424d855a09341a58345058b2d74475899505462822156c0ef04990aa6119836d056e3352126c24d06960d14148c3e9129509361a7838f07220e141a583450cd619a41268469123a3714463424d85220934153875f0e622614727893e854f0db445b42a39c9e1b944c5429186e209366418b13162a327c126827f9c3231b2137c8b7060e21120a8c92d0eaa268a089cabd09c5010e288826502a10036089800d0085099e56f88f684a338f46b48e3a8227109c128400d8a8e2fec71c82dd04da003406781130b46085a132cd951cbe2f04265800d05ba2fea021c5110a8e2fec02184cf02ca343c2bf8112808709941dc8043042d099606781130b4a085a0a8c5111b2a3dbc2678bfb02ca10bc68740878a221b540a8818307263cec2b886550a62021c79b40f581ea1822117c2370ae2195429285310a6619b41968365045e0cd211bc2d71c1d067e0b385110c860bf40cf82f8836f0d240b3864309f6133417e82f907160e4c0db8e38825f1a0409783a1017d085e146829704de17fa0dcc50702ee35f43af41278c12049c11c41b784de0d7416986430322143c1748223044a09fc76884cf09020e743378d790ba219b20cfc2e91ed9055e16583250f923564137826d0596))) (q (ReplayFast.packedGroup 6 0x3641b982cb1ab20f7c27b82d91dca378a01fc8eb118600fc1b98bc5006f05d40e84029805e021400c8adf008600a408c8507010e1d7c39b87570e661d04398876b0a1e036423f85f90cee19e4324806a8053010c06c8adf005e143c00c80370caa1d7c39b87570e661d040148946810f1a6c4a94043810a002400681f715be00bc00c88bf08fe1564398876b116a046406d40238e26008a014c5f908fe010a00cc00d00520064004808383fa07dc0a840198012003400c8127057a03246d381fd03ee03640418373059604645e28d59018e06340c3826d0042088c06582f705ea17cc318865f02a600e40238e29121e2ab2041c00d005201b600481f703fa01b201fc03f118501b60a083a7007f1d5447b402980320034042802f1ea6190c08c8d6b02a600240fb8adf005211a415386ab05ae254201bc75f0e621dac4c5831a8033002400681fd05ba00dc2a38009001a07dc0b582bd0192369c0fe80d901060dcc11b80e30c6204ac14b806d0be600fc00c800903ee2b7c33b876f0e721d7c1e985568107002400681fd052200dc0068adf0106141c0438009057a03246d381f701b20e2c04a408788d2021a04ac50f095a025432f8265022602aa04ac3b50a8e05ac28784ad1ae20eec71d82511b2a052c29880b51a81020e00481f7116900fe1d784ba806f002400681fd03ee00bc00cc8eb00270e9c4a5400d8026003404a40138032004c00482bd01b20e541b9800d06d21a0c06e891311ee230c0a788d30bf2345c06b8233056e1de43ab862108ce319c55e81448033002415e80d900260e541b9800d06d200da009c009057a03641ca8373001a0da434180190012032415e819501ba004c461401980120af406c839506e600640068369005e190c6b5802995be3b4c05040198d060b7400482bd01b20e541b986830522002415e80d9072a00341b48116801b00fc006815f02ce12b425a80190a3a002406c807d057a1a0c1ca83810caa36d40c18f3b034e04bc77c8143005210642a383b50922043430780f703860eec16d8181174a082c599402980120af406c84a10a9a06045e184391d1d003600482bd01b2006404286831422116479e8173018e147401f839506d20e0432a8db51e762b840d3806902a60034525850100521c043ba867f010613641d2847b07c1020e37d8976805334cc4f28a4e801b01f4010812f030605cc20780291c06048c21c800d0a4e0602014c695092200a433e87790e1e259419d8a528053183c4b989bf14de0adc48640198a3a002406c807d007e0af4341802902ce057c0b280b1015e00643ff8082815f147403e80c91b4e035405784910dfe03fa058c16700120af406c83950a3a01f41b480e70032020c06f8239092a02c2073c3b3016103566d38239028e0084136815481632a7433e877b0e72154c4a2408382ca057c0b38021017e184a014c009057a0364341851d00fa0e541b9802f01ce3cf422c80c7007e054c1b4867d0eea34cc05880190a92020c306867d0ef60f0c3ba84ab036a1c8420181d30c12008405f8da1005102c63bd83c30ef21c3c06483b31b4e02bc06b80b112b2205451b8d1f067628ea058c1d5025902be0648103027d020e0b9898902f613bc06f80b1017e36841468293044a364201fc009057a03641ca8683007e143c0418085142205cc7a98643099e0be417e8d8505ca12b432a87ad063a0f9a041c03f0a1e002415e80d9072a0da43418373010602bc1488f530c86133c17e8d6f1b0a14a406a80dd8cfa1dec1e187dd1c26037206ac0d5118502be01f808300120af406c839506e60da4057803795be3b4c45f80db006e11443bc411795be3b4c45a40af8a1a3d4c56f80a10a0e389c18d40a1917a2cc445b408380120af406c850f036e020c0d481ad00fa02bc044817d003204bc24084cf0c7e028410b40958d0602140a8403f812a00fc341811702a324041d38964822f00fc042409581b200fc00482bd072a301c1c0403f80120af406c839506d21a0c1b980e7012a00fc0a0867d0ef60f0c48d87dc81ab053c06b8b770f8d025607380d900120af434180950a9200641ca80c70a3a3cf446284591a9206a45c4807d02ea04bc01783690cfa1de43ab80d512ee25cc49685cd056e0daa06ac1b502e60da43ba877b16fe0f0c20181d70f02035c14682930c1208946d08d90812b002415e80d9072a0dcc1b480e7022e002406482bd032a031c341803f02820354034813f01ae053c04a815902a2093c623414f91a6046c13341419186256406ec2a31259035600480c9057a065406e801391a6099c009800901920af406a40dd81ba384a01fc009020200fa08bc0e700120af40648da701b20e541b983690d06147479e84591a9206a403e81750206035c08b802f12b204b608d892c822f06d44f981d68207032430489871b4209b476340e781b2002415e8683072a0dcc07340d582860354248860e81cf00bc14840d580120af461f40af80120af40648da701b20e5428e8083035206b403e89bd02fa09b41ad8359015e261c0f18297086e08e203bc6d90b2d01d62118980808701ac33b402984da02ca00cc575042208542c18ead0bfe0e24147401381ae046a006cd8308820a2c303400b85fa053c17b40098d06004c006800b001226545f089ae8017004c006800b0402060c00c8373022d) (q (ReplayFast.packedGroup 6 0x105c021816b0932126c27584e1040e029c59083fd0cea197c59340a7840e084425684b3007605b45758173014e03fc3da800116120a74564417383922a6a0b5c5350a4e110420b844282cf160c3054165962e2bac25c8b26824b031c50c40fd824a13f2072c9e513ae03f205ac0e50169017e109805e8033085400c400f801e007a072c191003d033619f80cc819f3ab406740c189e6030201fc0e5007d055e29581bc82ab19d425f4073820201ca02ec40b0a8a0172039c6cd00e505465a386751695042629b85350212054200dc057003502960f7817f098d00166bf86ad058e0b24002856904d5017e052805f004105465da8bb30a81053e27081ae803316cc00c414b85960cfc17a41478caa01b20a2c0ef1469023607788aa80bb01743a2808c80bb015c02e41438346081a0a0c85511460e94452413f808612e4015c02b14d104be0978a6708f222aa097c48b08ea229a096c0890a3a12541e482a5173e0fe433486868257009c32082f68253356406f80a0802b095c00a40118022005206dc0db002900360068014824f167c00a40c381860052067c0cf002903360668014823316d400a40cb8196005208bc30d0029028e0518014822717ec00a410d850e0052081c223002903fe142801481ef09e400a40f584fa0052075c2970029039e112801481c70a3400a40df84da0052064c0c9002901de03b86b8816b02d433640dd85960bda00cc5eb01090046008801881b700441d8400d80220032061c011018503660088e4a81ab004420640a9802202a2068c0110e95033e008866e819b00442cc40cb80221612060c01106a102fe0088326816b00446bc40b180220b9a057c0111bf902ae0088ef68147004405f40a180221d8204ac0111ab5022e0088d40810f00446a1408580221622010c0110041020e2fc8a2e80df3b1477488aa80db1474336402f96f2112c5784029850a3572004c0090c09007e02187f4803b369c00a401b802208543e7401797da338412d8cbe8023005c004801b0b0215cc00886031cc6007c03640118022037c2c0857b0922007200fc239002204a430440178d0a1764008c029005e1e94014878f0022054c1ce8159106e1ff43fb4011802e0044017808b00521f5c037801f107203bc0dc87c2803f00a401780df073a004400f880d1d2605b44168bc909122b742478bca805300a42b98009002208aa014c581001215cc30080090022006c066802880db09d4035402f805e010e0048014805f00bc021851d01be1534570839d0f1e20143fb87d9106e01b441c80ef18061f0a036c0df073a16042b98863106217fc05d84830bf230cc61784931e6500be07a81ef03da00ba014c581003609d4014406b85260052021c0df002216041cf801b0af60334067800901ea182c2e3802f81de20e2014c2950029008e320802705f9005600a887f01d6274c011864300d6385c4ef8043061e005443f80eb0086153c04287e9005e008c03581bf13a6190c70b89df0a1e0e7444180290cda1944329862f082627ea014c06d01a21814014406d90fe00544e980230c8603ac04287e9005e01ac32e83d70086153c0df8e1713be067c46f850f095a0e7412983af0c5e27e42d985b7043a1dc426d89fc8053005443f8883010a27ec33980bb090630cc1f68028808721fc00a89d301d6008c321806b1c2e010c4ef402390fe00544f4887f002a274c075806d13be008c5ae8042804721fc00a806d13be008c46f808507461b6c6e7871280db005407581cf098a066c043402f802a03ac1a5806c802b020c075802f002a03bc050408581d60214017806d10fe03ac042802f012a066c0f6893d0dd603ac43f84c513d10256075887f010a00bc0438095010a03ac017887f010e0d2c4ef806b06ea2d741ca88df0182220c4c580230a061ddc6bd819d0d75021e43f893d0dd621fc49e80eb00d60c241d388de810b143c043808500da190c69283bb10fe03ac051893d0eaa277c4e6806a814714b443f80eb1a56277c1b686730c0a01ac1ba8ca0810b03ac0778015010a02861a5819f0145021e07580a1002a021c0fb81f101472b7c4598f2312610286075808703e2143c43f893d00da1d5432189df1a4a27344f4408790fe03ac042834b033e190c10083bb01de0344441808713be02560e789e8810f03bc43f8643077627ec05d80eb0696067c46f850f1a4a14b429584cf02a612d40bc898b0eea1ddc1ab87071af61b8c0e58cd700d614841ba8ad5090610a4727836d0dea309a042c06d010703ac00a80ef125e1d544e4406d90fe274a035c0eb010a27a2021c755127900fe37d81b308a900a62fc84a70c0a30ca011c0c701d5006610a89d0802b00bc00a818b06ee0a7a00acadf002a0024497401582320212006c0c90a8e028a004c6830012003406c8f5906ea0ddc15e80230052006400a890114560a8c4d7401980120b3411f8019167a391c0c240298aea08442c182728047002406c800d1eb20dd41bb80c9003200541b489010cfa1ddc3718a2b1c9e26ba00cc009057a369c06c8f59059a0dd421e8b3d194e0e3200ac009002a0032009c2b70945003600980290012020c00640138052002400681fd00d600644bb87cd03ee00fc009806d0232010c063897b0a06146c011406d801a00a4036406b801a00240fb81fd00520e9c01f40438012) (ReplayFast.packedGroup 6 0x13bc03381df065a0d9417040298006006456184ad0e4e084425980c30b5a00d43da805b1a52183c0174019800612b4393853509da149c2708f77009e111c1f78499062a001402184ef1a720062002c003008612b439385350a4e0a840148004805f13ac27681328033081c25680030e4e13ac27083ff08662c2458e86171641001e012861b156d00167bb82c28007000c00382f3003200147b08003000e0bbc1798005005e17cc29c85270062098c1308249021205442dc8b070cea2a4a018c005008601b42fc89b2805f19d45cd4005800a00043448003000e0bbc27684ef05d200bc1958ee51775001627684ef0006001c17782e9005e0cac17f801901ce0bcc022806d042209a40198005172e105c0188387173100ce5c58b6f170618a420b82c9154e1a2c04d86d304d6175c2ff40058006001c17482ef005e0bcc27682ff008a1384002866d09da13bc19585b91aaa0202002c4ad09660014373816d031e0ce2017c0190006039c021800705d20bcc17782110a7214dc019800106ce00bc20b8b83172e2e3c04b8a231766174418185f105060542019c0190006010c00382e905de1a245c18b97171e00cc03c8b46806713ac2708aa9157a0ff2018c4eb09c20ff41fb803100b6219c586402f842201b4001800705de0bcc1748019005e09a403584eb09c22aa41fe8d4b09e900be27684e10cda09a40358043070e00bc1fa8051053200cc54f40518a6e14e4134836700832ce451140338a6e14e4134836705322d045a18421148100be5cc8043172214dc29c826906ce26945118b390606098454040198006039c021800705d20bcc177804500da0f5410885390a6e13b427780ff01ee04340008367005e00cc1958019172e2e3c55f8b470606289c4cb8105049e0fd45484033895a12cc27584e10b7217c427882c315520fe409e8de702d9006633a8ba700322b12017c4eb09c20fdc1fe813b0013010c16140078006010c01782f109de001c69c800905d614e429b803301662ad41b38b710f4e23e2019c003008600bc17884ef000e34e427084eb07f200240be80a7027a354a003c009000e169c578841702ed001e0048007000203dc059817c800f0f54001802f00120bc4175806d042212a41068041156a1ed45b88af116f22dbc5c18ad3029200cc1cc8591013e322436886dd0dee001c10783ab075201540288305096e106c0e284de808314dc29c826906ce010c1ea806b00822a5c5598abf038a2904053841f083601fc09b889c80ff01a42548e590e421a72020c04103922bda020c1230033096417d4009805e084425980410032002403f8003008614dc29c82eb06ce269415a889c81030a7456b40098a6e14e4001802f05d600641b38041004a0acc178806d095a13b42778aab152e01ac0048a45134a056409c826311f20cac55d8081138900660208003004a00bc2d580b300321a2455f4019896213ac270808907ee0064560408987ea185c55d4041805e1384275865f07f900be0698089005e02cc5c5800300862bfc02084ef011e2a4c08e82e31a722e6c13081931199047600080430a7214dc2598367053a2ba402f8b4b04962692047c0d3011200bc0598001171608443da808e81a703fc0174089805e022420b8675170502260178417011219d408e40b380da034a044c02f042212b42598043082e02cc03f808910a904ce2e185f080ff01fc05140b3808612b427584e107f2022442a81330cea2c82044c2bb136d00be001821109d6138405983fd005e045c09f8089070e2b0209fc025027d045e5628025171500be01784ad018e138427580b3022e0fe2044c675157d00be00184e109d602cc1fc8089005e010c08b4089856602240128ac48167000c05985a700da002429c8537095a050c0448689136e29141b382e3059604e40be413f83922bc209cc0251556098c1248abb0d522a7a044c02f004a0222091cabf03922bea059c00300da010c25680b30556048c55f8025020a3a845c141238246109433a8ba6824719d456240b3800604741ea8675174e2b1417d802504b200bc07b800081132a5c25c8ab2806314e429a84b300fe048c0598020800700c41e880310076361c2708031007613b409c8089010208b40138003027d050e57f81c9158904e602184eb09c200c478183f7027e04e46a9413f964219d459340318086138427583fd0cbe00c409f84ad02ca286209fc0430062138427583f909de04fc69c81430ac206120a1c203093e07fa09fc4e109d619a41fe4117877a029e54d81c915d5023e14e8ae880db01b401885350a4e05cc22484ad096201b476d814302d6126420c84ad162e2c9c09f8aea80db050c29a852702e6112408682110962032c344804302d6126424d84eb09de138408b806d1a92174405383fc80db12b425984ed09de13840b682ef05e606c4047806c828714d429381730892084425880cb008605ac24c849b09d613840bc81430ba20ff20bcc16b0936126429a852702e611240868178830b03bc50d4179808608140bc817d95e205de0e48aa682e705ac24c849b042212b425984eb09de138402080c302e602041fe817702fa3d2c780417d8086081456180ff082e14e429b84ad0966394417982e9034a05ee1b3817b009b2e0c5cb804d152105ee0218f6102f303bc38d417796f634dc1778f0e82e7)))) (q (q (ReplayFast.packedGroup 6 0x295c0ad84131459019e02180070082284c2a184ad0f3e259c2a5882b0626190c6cd816902c20364274846303b6134c3c48d3b058201ac04240078086284c0338043007e0384003860f057236a4321875119de342a033c043007e03840208a1308ce15843078da90ea20ae4321836f0c410106021804100f62b7c4b340418086297201fc04314b10096021803f004a248c56f89b8807f010c047803f09261264020403f808600fc4378067136a01fe23c807e80cf010c04785131322019c0c7803f10de1f5404685450d623afc69481ff03be07640ee8e8d00520b0c15c8789133202c41b68b750dc102360218991007e21bc03389b3074e02344918be108262662047c097008600fc0478067031e024c43786c905860ae45fa4097808600fc033818f012621bc36482c3057215845e9408f808626c4244886e80ff010c16182b90c1e33e2033c043119a019c021803f10de01fc04786b080ff010c04b8517007e21bc4d982c3057201fc2048c290792248c72480a4812f124c24c807f808601064da803f008221bc16182b90c1e038461687df1881019e02188cd00ce010c01f886f1362122404b8f470a8a010403f4097808600fc437808f83de1e7c4914067808600fc43789b10912233403389b3008201fc0f78409124501fe02189b3136217e44c883bf069a26dc60783a51bda03946548c210c62054c20b82fc80cf010c4c88561091e26d44d88517007e21bc2a5807f1332019c327892309a21a4c4d2407f80860d3443789c10862195479b816306d21d0c39783970a723cd4491403f808600fc2a2862b093a3d1c46681f3074e248a01fc0430faa26cc04b809b136e023c04c85f9007e26d40e08923074e233409689b100fe065c23d83a50d96341204dc097011e0c4a04cc043007e26d40e089230bf212bc021803f136a070449181b5132218c428a86251aee266201fc0430bf21014235851b04361c144db803f0855025e021849f092e26c416f89b4811f010c0f981f912460e9c466408d8086269203dc04300f5008606f80208117010c0778a628113010c34240818f22117a03fc56f1c6101ee0778a5c80f303bc533406d8a321744313406b88163b5a033c75513310196043835f037e0dfa02bc0570159018e1a08095059e0bda02fc63b0109014602880f880b717ac6b64055811616ec4fa40518a9a115a027c0fd065d0136077890a809309145ff40418d5e21ba01fc4ab038e113a00cc0bb003100ee05d858f13ca0e94384403180ca018c6618e18805f224c23c8a30800f11e42448a58800b0014455803115be2182002c005000e00c41d38860800b0014017403586e200fa019c3310cfd00be444802f077e2152017c8890a2e152c1a6802f11262704218818300d2054c01981470b8a00d47a385270a8a048445286df114500d628b89c1069a22b43d182cb113900ce28b8889005e224c4e0843105da1e8c02d81630caa1e34066889c805f00bc018c89d006a2154046888917c200c4003888917c200cc4494035806a224c0468889077e00cc003403591122f8444e4033854621ba018c4ab1126145c00280310a8a218c3588e95114e228c233898b078e14043bc8de90e1e21847948762806322240028f3d069a229444e802f0a2e1e341f180a90e1a05fc5a4803906d2035c06c84e5114d001644481ef10c21d54449833f113a0b2c0c185170a9600145e283bf0caa1e8c0a9836910aa37e401f81d10e26229c26a8dd30302176c2ea8001028100be3aa8860803f007c50b802f0062086c50a40318d62126428683af1ad6068c32f83fa805f007c50b8a13005e07e474e82df142900be509801f142e22240178a0300621d544a140319416193c45480d709a100be44480c5005d007e3308889003e00be3cf8942803f007c285854303de05fc5b9886303561db40af80d91152282a014c3410171009607789b8803317e45814007909e001c3418856800f03bc08540058a3a19540c18f4b1b6a0b2c0a587a30076016c0664003818e2912000c0050006000401482f105c6010c2568727042214e429b8007087610d456180c906ce3d8c00c8bab113a043c0838a910f6a2b8a00cc6190131001e00c817d000200a41788019022e19d400184ad0e4e08442588025157e10cc0658ac10b66001c55d40299b2a000a00cc0030092000425684b305de05c2000c00309da138400c83f3062a000c00c83f3095a1c9c10884b10002032c140843b000a365402184ed09c200a42de807b0a7214dc1b38b87004a2aac04b8aba8053000c6ca8005095a000421d853900320a04021853709da13bc01483670656010409c89a4805313b4001801907e63654270807a8033000c00084ad0e4e084425880cb086613ac27085d107fd000600280030086012425687270a7214dc29a84b30a4e006421a80c9005239f4000802f02da081c58d8aeb14f62c24586810f03260984423402f8002000c25680291cfa00645618727019200146ca80430a7214dc27784e1029e06c472f82e902f60812000c003095a00a473e80191586000439382110966030c0648435000a365402180490b5a14e429b86b10cbe00bc0a782e906ce01347b0803105320542018c4b300be16e42f485f0805f14e425684b309de05b40ff82f9005e017c2dc81e9080217c2017c5390a6e12c425984eb09da) (q (ReplayFast.packedGroup 6 0xae00d802b01d6001a015c44d0a8a12646a3807f0009006e0098105006a05245f080b8802700f401580130036027c0178033008601d40024043805e004c0fc801b0056027c1b680431d2a125c3078ca28087006c015801306da027c28a8025046600bc0fc854b0a4e09fa019c36d13161de438786a10eae00cc003804b0292151424c862b000a044402180de8097043c1b6804d03f204b4025846b01bd01364c587790eae001409c87e08097127c0fc812d0c1e3402019c3d5006607e4315813f0292125c23d8c9c80670f54002813909120c2c31080df0be604cc247811f0f123402017c02b003600bc019403d8056006c01e8755006700cc050403d80260efc00f402b8056006c019c2a3004900ae01580050026006c0198007007a1514358849903de262c3bc870f0d421d5c08880e7008701f4694403d802600ac002801b007a104c065403380560014019801a807b01f409040338912193c07180528057004c01581f3093e11dc0e0801b0c1e00cc07b811d131608d43bb806701cd00ce4c587770dc60c0409d8105046a018c065402b802611dc0e0801b000e038c01581070c9e0db423d85f9006500ae0158dcf0ea100ae238808c802700ac077801b13161ddc3bc86e30db21d5c08b81291c9e046c02680d702fe025c0f58005031201e401e80651a52004c003403d800a1f84045402b803600bc0a3898b0ef61ce40158f31029100ae0a3898b0ef61ce43af80a1139e00142a98007021e10640258d19005500be3aa801b814e051400d81f30382034c01e802f164603fa01ec0a7028a006c0e080d303e61ac424f80ff08d63df2017c2df000d006e00282b9014e0514056801b018e00f4069802f08da114c070872b01fe001c38987510df218840aa80cc807b00140538145015a006c06382b9007a03fc04180bb09061f843a9875b0e0e1a8c21681150f520e8c0348e93000d00f605381450086030c0df8369000a02b400d80c70a2a0ae4084854500ae123c205806b1a523afc0ee878909a6030405f80550966033c1b280d900da00f4098406b891e0014003805d091201c40308c0b17ea0d7c1b1827b01ea1d1a021c005014e0514056801b018e145415c81090cfa1de438786a10db21d5c3f080ff00ae02bc069848f081602c4003805d09122cfc03880d700c2302c061827100d61e2402140b1828a151428a8109079234a475f80d703b207740ef8789055e02c44fa826906ca030a057c5450572114c0888499000d015e3588863000e1e54069401b800a0ae4084831702fe07bc09083bf069a3cf40b1812f01b202bc38b801b00ae034c1b4846d099203fc2f98118814f029c0af8151014e0584063814103f205920b0c1b51bb505060b08151014e04240b5814113e204b4069416b8a32042424f8d8d01fe05ac096846b01a50586053816102cb2b7c0a04161800e054405381b502c2034c19d84711a6a1c3c26e87790cf10586003816102a2125c0b280ff08f605ae041809f19fe352c6c78d0082cb054405381b50c56376c0634161814e057e3cf800482a30dc40534135813e0b2c054404f8caa14542a581df03b207741b28029009d03ae09a80e38b9a009201cc17f1e7a04bc6a4803901b100fe2dc821301c603ac2f2859b007d002e230846308220254005412f869a348206ec34101b903f607585a301d6355c071406f81fa01c40654065825e34a4037404380860192015c04300550136021804c829f010c472400580860012017c043005d007e021801e829b010c0c24073808601ca0a2c0430289052e02189428293010c4b44147808625ba097c043025d050e0218a4680df010c03740838086020a0a0c043146904fe02183f0827b010c3d5413b808620ba09cc0430e4904ce02186be8253010c38e41238086205a090c04306f504760218832822f010c4dc410f80861f02085c04303fd04260218802820f010c52f41058086285207fc043145d03f602188a481f3010c53240f78086285a073c043120d037e021896a81a7010c51840cd808628ca065c0431209031e02188ee818b010c50540c38086288a05cc043148102ce02188f8815b010c50140a980860df2053c043129d0296021895a8143010c45d409f80860dfa04dc14d1d4d02661a080a10301025e02187e28127010c521408f8a8a3d1a03cc04300f10236009802481030adc012407d81ae046c01240678dc6018e7278024808304a45e2403f80c60212010c4eb0a6a2c645ce808116f9001e021882b000e228c0338903004208d450940218086259c0da871f000e228c0208067120618ac52b81f90a2e20ac5098227069a3cf452d807d0b5e17e437d803f0eea125c3a08e950cee14ac2968a3f0c622a2413b802080cf010c00388a30082019c52b83a712ce070401f808d0436296a046c04300ce295c020800711460e9c4b381c1007e101425585f908d601ee227851b0e0a0f32033c04300ce0e9c4b340678086001c45184770081001e0218a130086001c01f879f12ce019c51682311361019e021808e800f019c04680430f3e259c003807a811f2f8451f40078086001c52d879f12ce01042a285150ac607bc4818503087e26c2046c0430f3e259c52b841300f728fc5f08a2c80cf010c3cf8967008215842478a570086104c51f87651459001e02180410a86284c0038067091e) (ReplayFast.packedGroup 5 0x7400384890042002c293854509fa000c1e28501003218c4312855d0b8a078406b802300de1a7a011c0bb0631008600681c1000a004c004801d000e12245f0818b068219545c28515002e123c00185611be2078407980510966036400c863102060bf40a9803b0171006600c80b8801700340e080050026002400e800709120ae40c583410caa2e1428a80170036153c01181e900160da401380210cb200ac76a8460805714ec208805e804700340118f468017001c244818b068219545c2854f03d20da401086591daa0d04230800b0822025411d80730451008e00681c1000a004c004801d000e122415c8be10682195400b801b0316077c19480b3000601c423e806100ba02e200ec18b0caa2f8428a83c909261b844fa85270a6a3d1c6f28d270a5e3a34027401b8316145c0f7815d086207840b18db501b1005e00680090a9e004c29c80170a2e07bc19f84311bce058c32a8db50072016406a4017801a006c00381bb037e070400b8153003a026c0b680470046001400180b9017617e407240238a7a14b47a7401d801a006c29680090026062c2858b9302d2056c247886303b6076427481671d85005e0068017003714f429686c516e5005e00681c1000a0ae40df853f0a720024009818b000e02cc09185150caa0d0431d8d9b0cb2008c001808508fa02e4089811e8013004c00680170036070400282b9031603146b98379037e053c06b85150caa0024003806b167e0414352875d0fc100260e086e116ae04940b7813d00122bc200dc00101ed005e00680131bba0312006c14d00262f84077814280030224006800108d6005c24f84d7000d005e226860f000211ac5d685f908d6101403d400d800a11b4000c44d0c1e00ac000810108f2038407d8c428003006c226860f000a1274315802b0a8a152c0098f470a2a00b400e83410df2003c064800d000200bc01282b7002e04dc086806d0e8e18ec06d4017985a0724628400d804a0adc0648013001a005c09b84b100da036a00ec0350295005e0098025001a04dc036801d002e00c45f1824f199900c61218048803b00c411e400d804a032400e8cc7185a33cc00681c904ba090c6288cfb19b600fc0b7402f8caa0844022800d1cce05bc3a78098805b006c2a28005093a3d1c226860f0a2a004c0038471019230d40e48bb7005a00bc0938d090b5219d4685402f975e152c086868919f233a414c829b19ca091c78c402d800e11c4002849d019230d40e48bb7038e2eb4668802d005e16a468580910d8e1a6405e8ccb013a148c3b1402f88e2001424e80c9078e15143c584430be6100c07189348057006c01584770009))) (q (q (ReplayFast.packedGroup 4 0x84c165854b0256003c0438539030100461e786590b7a1e12007c49705960c8c09583211dca003c1e787850cb1003e1ad863b0021002e00982cb0006001c0da84970a960c4c0478f47001e149c294852b0a5a03b428a86550c760d8c1b3812b00160c841108010801714a413880e901ae1954095832b01a205d427c818708ba17ac02d800b016a028c08182b301f900361d380b28017149c1b4831f0152075c03b8156800f125c2a581830a2e0cfc0fc877f1d2a149c2b68029026a1e8a000c009000a0004009800b01ce060c28b862b067e07e4083898904be009400380f90b9a3aea005c00300020e9c06f4009801600241d3814e801700142a580010026060c28b81f901ee007c06284970ac6149c32a834705aa3cba002c00502be0026001814a800b0024001815f014a000c0028013002e042c0058149090604cc09c862106821d445b6800c802f004c16580030272001419f800d06d219f43bc87570fc205242ed87a2801b0b2c6ac84f707be0b643a68ee508c9002e2a2848f1e8d0026002800300021e7c06f40038002004c004800317c2024a001c0130006003400b80090016062c5c9848f081602dc2f384610caa0d0432180f101e62e14055400b8a8600740ad400380260034004801700360704002818b0a9e145432a8be10572) (ReplayFast.packedGroup 2 0x114020800f06561994068400d8c6219dc3b786f3097e190c1ee400b80260b2c7a3852917f6055c138836904d2035c33e87790db2020415740078026000c00280090002001c006834100260b2c24b800b05b20f7c27b8d591dca1172005c00b00260b2c2af800f0caa00dc195400f8026125c19080110646)) (q (ReplayFast.packedGroup 1 0x7e4050855d001a102c00786310c860f742818159155a17cc00a400d8006125c00581f90142043c099800d001f004c16584970a2a19541a080dd05f2) (ReplayFast.packedGroup 0 0x89000600140048001092e001c08780a50016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23557 : (runProg 6 (evenMask 217) (s23557,get4 s23557 0) p23557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h56 h62 h63 h64 h78 h84 h87 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u22 := (R u62 (R u30 (R u14 Z1539 14) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s23557 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4472 u29 29),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z825 u78 78),(R (R Z5587 u26 26) u29 29),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1889,Z6857,Z1889,Z1889⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z176,(R (R Z4803 u22 22) u32 32),Z176,Z176⟩,⟨Z1128,Z5974,Z1128,Z1128⟩,⟨Z2064,(R Z7333 u16 16),Z2064,Z2064⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,⟨⟨Z353,(R Z5007 u29 29),Z353,Z353⟩,⟨Z1361,(R Z6236 u16 16),Z1361,Z1361⟩,⟨(R u43 Z2244 43),(R Z7805 u55 55),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3653⟩,⟨⟨(R u107 Z547 107),(R (R Z5315 u22 22) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6476,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u113 Z2516 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4529 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z5638 u26 26),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1956,(R Z6925 u16 16),Z1956,Z1956⟩,(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z207 1),(R Z4854 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1154 23),Z6048,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2096 u120 120),(R Z7373 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3395⟩,⟨⟨Z385,(R (R Z5197 u29 29) u84 84),Z385,Z385⟩,⟨Z1403,(R Z6278 u16 16),Z1403,Z1403⟩,(R u45 Z2310 45),Z3719⟩,⟨⟨Z592,(R Z5357 u84 84),Z592,Z592⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6630,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2552 113),(R Z4077 u29 29)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,(R (R Z5709 u29 29) u32 32),Z990,Z990⟩,⟨Z1990,(R Z7115 u55 55),Z1990,Z1990⟩,(R u124 Z2987 124)⟩,⟨⟨Z277,Z4931,Z277,Z277⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z6090 u55 55),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2180 u46 46),Z7424,(R Z2180 u46 46),(R Z2180 u46 46)⟩,Z3489⟩,⟨⟨Z402,(R (R Z5236 u26 26) u29 29),Z402,Z402⟩,⟨(R u124 Z1443 124),Z6374,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2328 109),Z3769⟩,⟨⟨(R u109 Z663 109),(R Z5390 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,(R Z6704 u55 55),Z1781,Z1781⟩,(R u113 Z2617 113),(R Z4214 u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4774 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R Z5762 u32 32),Z1006,Z1006⟩,⟨Z2046,(R Z7302 u16 16),Z2046,Z2046⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u23 Z310 23),(R Z4979 u26 26),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1306,Z6152,Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z7528 u55 55),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3572⟩,⟨⟨Z495,(R Z5261 u29 29),Z495,Z495⟩,⟨(R Z1514 u94 94),Z6432,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u128 Z2481 128),Z3854⟩,⟨⟨Z772,(R (R (R Z5454 u22 22) u29 29) u32 32),Z772,Z772⟩,⟨Z1859,Z6787,Z1859,Z1859⟩,(R u113 Z2712 113),(R (R Z4330 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4480,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5593 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1905 45),Z6870,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z185,(R (R Z4828 u26 26) u32 32),Z185,Z185⟩,⟨Z1137,Z5992,Z1137,Z1137⟩,⟨(R u56 Z2068 56),(R (R Z7340 u16 16) u55 55),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3322⟩,⟨⟨Z365,(R Z5015 u32 32),Z365,Z365⟩,⟨Z1368,(R Z6246 u16 16),Z1368,Z1368⟩,⟨(R u43 Z2251 43),(R Z7837 u55 55),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3675⟩,⟨⟨(R u107 Z556 107),(R (R Z5321 u22 22) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u128 Z1660 128),(R Z6484 u55 55),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2521 113),Z4004⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4536 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R Z5657 u29 29),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1965 u46 46),Z6976,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z231 65),(R Z4862 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1162 23),Z6056,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2102,(R Z7379 u16 16),Z2102,Z2102⟩,Z3433⟩,⟨⟨Z389,(R Z5201 u84 84),Z389,Z389⟩,⟨Z1409,Z6296,Z1409,Z1409⟩,(R u109 Z2315 109),Z3737⟩,⟨⟨Z612,(R (R Z5365 u29 29) u84 84),Z612,Z612⟩,⟨Z1754,Z6656,Z1754,Z1754⟩,(R u113 Z2556 113),Z4096⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4738 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z994,(R Z5719 u29 29),Z994,Z994⟩,⟨Z1994,(R Z7175 u16 16),Z1994,Z1994⟩,Z2999⟩,⟨⟨Z289,(R Z4940 u84 84),Z289,Z289⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6106 u16 16),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2202,Z7447,Z2202,Z2202⟩,Z3496⟩,⟨⟨(R u1 Z414 1),(R Z5241 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1451,(R Z6392 u55 55),Z1451,Z1451⟩,(R (R Z2381 u78 78) u126 126),Z3794⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z5431 u22 22) u26 26),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u107 Z1815 107),Z6757,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2635 56),Z4228⟩⟩,⟨⟨⟨Z141,(R (R Z4786 u26 26) u84 84),Z141,Z141⟩,⟨Z1042,(R Z5774 u32 32),Z1042,Z1042⟩,⟨Z2051,(R Z7309 u16 16),Z2051,Z2051⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z330,(R Z4985 u26 26),Z330,Z330⟩,⟨Z1341,Z6162,Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R Z7620 u55 55),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3582⟩,⟨⟨Z505,(R Z5269 u32 32),Z505,Z505⟩,⟨Z1572,(R Z6440 u55 55),Z1572,Z1572⟩,(R u49 Z2499 49),Z3873⟩,⟨⟨Z776,(R (R Z5459 u22 22) u29 29),Z776,Z776⟩,⟨Z1870,Z6800,Z1870,Z1870⟩,(R u113 Z2719 113),(R Z4350 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5603 u26 26) u29 29),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R Z6875 u55 55),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨(R Z191 u84 84),(R Z4838 u29 29),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1144,Z6014,Z1144,Z1144⟩,⟨Z2079,(R Z7356 u16 16),Z2079,Z2079⟩,Z3337⟩,⟨⟨(R Z377 u16 16),Z5030,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1387,(R Z6261 u16 16),Z1387,Z1387⟩,(R u107 Z2272 107),Z3686⟩,⟨⟨Z573,(R (R (R Z5342 u26 26) u32 32) u84 84),Z573,Z573⟩,⟨(R u128 Z1670 128),(R Z6522 u55 55),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u49 Z2528 49),Z4032⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4560 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z5665 u32 32),Z936,Z936⟩,⟨Z1979,Z7022,Z1979,Z1979⟩,Z2946⟩,⟨⟨(R u65 Z239 65),(R Z4921 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u23 Z1173 23) u55 55),Z6072,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3452⟩,⟨⟨Z393,(R Z5210 u22 22),Z393,Z393⟩,⟨Z1413,Z6332,Z1413,Z1413⟩,(R u109 Z2320 109),Z3758⟩,⟨⟨Z616,(R (R Z5373 u32 32) u84 84),Z616,Z616⟩,⟨Z1769,Z6666,Z1769,Z1769⟩,(R u49 Z2579 49),(R Z4201 u26 26)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4742,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z998,(R Z5732 u29 29),Z998,Z998⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z7235 u55 55),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R Z297 u78 78),(R Z4946 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1286,Z6120,Z1286,Z1286⟩,⟨(R u43 Z2212 43),(R Z7476 u55 55),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3521⟩,⟨⟨Z455,Z5249,Z455,Z455⟩,⟨(R Z1460 u84 84),Z6406,(R Z1460 u84 84),(R Z1460 u84 84)⟩,Z2435,Z3826⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5437 u22 22) u26 26),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u107 Z1828 107),(R Z6766 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 Z2662 124),(R Z4268 u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4790 u84 84),Z159,Z159⟩,⟨(R Z1089 u87 87),Z5818,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u56 Z2055 56),(R Z7316 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u109 Z3151 109)⟩,⟨⟨Z341,Z4993,Z341,Z341⟩,⟨Z1348,Z6186,Z1348,Z1348⟩,⟨(R u107 Z2235 107),Z7647,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3613⟩,⟨⟨(R Z510 u78 78),Z5279,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z6454,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,(R u113 Z2508 113),Z3880⟩,⟨⟨Z811,(R (R Z5467 u22 22) u32 32),Z811,Z811⟩,⟨Z1877,Z6819,Z1877,Z1877⟩,Z2731,(R Z4423 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4516 u29 29) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R (R Z5611 u26 26) u32 32),Z883,Z883⟩,⟨Z1943,(R Z6918 u16 16),Z1943,Z1943⟩,(R u56 Z2856 56)⟩,⟨⟨(R u1 Z195 1),Z4843,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1149 23),Z6036,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2086,(R Z7360 u16 16),Z2086,Z2086⟩,Z3378⟩,⟨⟨Z381,Z5042,Z381,Z381⟩,⟨Z1391,(R Z6270 u16 16),Z1391,Z1391⟩,(R u124 (R u107 Z2276 107) 124),Z3712⟩,⟨⟨(R Z587 u16 16),(R (R Z5353 u32 32) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6558 u55 55),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2532 49),(R Z4071 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4572 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5681,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1985,Z7041,Z1985,Z1985⟩,(R u124 Z2975 124)⟩,⟨⟨(R u14 Z258 14),(R Z4926 u29 29),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6080,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2175,Z7401,Z2175,Z2175⟩,Z3464⟩,⟨⟨Z397,(R Z5215 u22 22),Z397,Z397⟩,⟨(R (R (R Z1436 u26 26) u32 32) u60 60),Z6354,(R (R (R Z1436 u26 26) u32 32) u60 60),(R (R (R Z1436 u26 26) u32 32) u60 60)⟩,(R u109 Z2324 109),Z3762⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5377 u32 32) u84 84),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1777,Z6682,Z1777,Z1777⟩,(R u113 Z2605 113),Z4206⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4768 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,(R Z5754 u32 32),Z1002,Z1002⟩,⟨Z2032,(R Z7294 u16 16),Z2032,Z2032⟩,(R u107 Z3045 107)⟩,⟨⟨(R u23 Z303 23),(R (R Z4955 u22 22) u29 29),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1301,Z6132,Z1301,Z1301⟩,⟨(R u43 Z2222 43),Z7507,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3540⟩,⟨⟨(R u14 Z472 14),Z5253,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1506,Z6422,Z1506,Z1506⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3830⟩,⟨⟨Z752,(R Z5446 u22 22),Z752,Z752⟩,⟨Z1850,(R Z6773 u16 16),Z1850,Z1850⟩,(R u49 Z2688 49),(R Z4288 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4794 u84 84),Z164,Z164⟩,⟨Z1122,Z5960,Z1122,Z1122⟩,⟨(R u56 Z2059 56),(R Z7322 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R Z349 u87 87),(R (R Z5002 u29 29) u32 32),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1356 u94 94),Z6214,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2239 107),(R Z7675 u55 55),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3637⟩,⟨⟨(R u43 Z522 43),Z5292,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1610,Z6466,Z1610,Z1610⟩,(R u113 Z2512 113),Z3884⟩,⟨⟨Z821,(R Z5476 u22 22),Z821,Z821⟩,⟨Z1885,(R Z6826 u55 55),Z1885,Z1885⟩,(R u62 (R u56 Z2748 56) 62),(R Z4434 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4474 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z826 u78 78),(R (R Z5588 u26 26) u32 32),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1890,Z6863,Z1890,Z1890⟩,(R Z2783 u120 120)⟩,⟨⟨Z178,(R Z4808 u22 22),Z178,Z178⟩,⟨Z1131,Z5978,Z1131,Z1131⟩,⟨(R u56 Z2065 56),(R Z7335 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z354,(R Z5012 u32 32),Z354,Z354⟩,⟨Z1362,(R Z6240 u16 16),Z1362,Z1362⟩,⟨(R u43 Z2246 43),(R Z7812 u55 55),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3654⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5316 u22 22) u29 29) u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1656,Z6478,Z1656,Z1656⟩,(R u113 Z2517 113),Z3984⟩⟩,⟨⟨⟨Z35,(R Z4530 u29 29),Z35,Z35⟩,⟨Z926,(R (R Z5653 u29 29) u32 32),Z926,Z926⟩,⟨Z1959,(R Z6926 u16 16),Z1959,Z1959⟩,(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z213 1),(R Z4859 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1156 23),Z6050,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z2099 u120 120),(R (R Z7374 u16 16) u55 55),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3397⟩,⟨⟨Z386,(R (R Z5198 u32 32) u84 84),Z386,Z386⟩,⟨Z1404,(R Z6280 u16 16),Z1404,Z1404⟩,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z3722⟩,⟨⟨Z602,(R Z5358 u84 84),Z602,Z602⟩,⟨Z1731,Z6638,Z1731,Z1731⟩,(R u113 Z2553 113),(R Z4080 u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4676,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z991,(R (R Z5710 u29 29) u32 32),Z991,Z991⟩,⟨Z1991,(R Z7160 u55 55),Z1991,Z1991⟩,(R u124 Z2988 124)⟩,⟨⟨Z283,Z4932,Z283,Z283⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z6092 u55 55),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2196,Z7428,Z2196,Z2196⟩,Z3491⟩,⟨⟨Z403,(R (R Z5237 u26 26) u32 32),Z403,Z403⟩,⟨Z1445,Z6378,Z1445,Z1445⟩,(R u109 Z2356 109),Z3771⟩,⟨⟨(R u109 Z664 109),(R Z5392 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,Z6725,Z1782,Z1782⟩,Z2626,(R Z4216 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4778,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1007,(R Z5763 u32 32),Z1007,Z1007⟩,⟨Z2047,(R (R Z7304 u16 16) u55 55),Z2047,Z2047⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z318,(R (R Z4980 u26 26) u29 29),Z318,Z318⟩,⟨Z1335,Z6154,Z1335,Z1335⟩,⟨(R u107 Z2227 107),(R Z7543 u55 55),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3575⟩,⟨⟨Z499,(R Z5262 u29 29),Z499,Z499⟩,⟨(R Z1515 u94 94),Z6434,(R Z1515 u94 94),(R Z1515 u94 94)⟩,Z2483,Z3861⟩,⟨⟨Z773,(R (R Z5455 u22 22) u29 29),Z773,Z773⟩,⟨Z1862,(R Z6790 u55 55),Z1862,Z1862⟩,(R u113 Z2713 113),(R (R Z4332 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4484,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5598 u26 26) u29 29) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R Z6871 u55 55),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨(R Z188 u84 84),(R Z4831 u26 26),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1140,Z6006,Z1140,Z1140⟩,⟨(R u56 Z2069 56),(R Z7343 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3324⟩,⟨⟨Z366,(R Z5016 u32 32),Z366,Z366⟩,⟨Z1369,(R Z6248 u16 16),Z1369,Z1369⟩,⟨(R u107 Z2269 107),(R Z7840 u55 55),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3680⟩,⟨⟨(R u107 Z557 107),(R (R Z5322 u22 22) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u128 Z1661 128),Z6486,(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u49 Z2523 49),(R Z4008 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4554 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R Z5658 u29 29),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1967 u46 46),Z6978,(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z232 65),(R Z4863 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1165 23),Z6062,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7383 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3434⟩,⟨⟨Z390,(R Z5202 u84 84),Z390,Z390⟩,⟨Z1410,Z6298,Z1410,Z1410⟩,(R u109 Z2316 109),Z3738⟩,⟨⟨Z613,(R (R Z5366 u29 29) u84 84),Z613,Z613⟩,⟨Z1755,Z6658,Z1755,Z1755⟩,(R u113 Z2557 113),Z4104⟩⟩,⟨⟨⟨Z87,Z4739,Z87,Z87⟩,⟨Z995,(R Z5720 u29 29),Z995,Z995⟩,⟨Z1995,(R Z7178 u16 16),Z1995,Z1995⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨Z292,(R (R Z4941 u29 29) u84 84),Z292,Z292⟩,⟨Z1281,(R Z6108 u16 16),Z1281,Z1281⟩,⟨Z2203,Z7448,Z2203,Z2203⟩,Z3498⟩,⟨⟨(R u65 Z434 65),(R Z5242 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1452 124),Z6394,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 (R u107 Z2409 107) 109),Z3800⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R Z5433 u22 22) u26 26) u32 32),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u107 Z1818 107),Z6758,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u56 Z2641 56),Z4232⟩⟩,⟨⟨⟨Z149,(R Z4787 u84 84),Z149,Z149⟩,⟨(R (R Z1067 u22 22) u29 29),Z5789,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u56 Z2052 56),(R Z7310 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z331,(R Z4986 u26 26),Z331,Z331⟩,⟨Z1342,(R Z6170 u16 16),Z1342,Z1342⟩,⟨(R u107 Z2232 107),Z7635,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3583⟩,⟨⟨(R Z506 u78 78),(R Z5270 u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u23 Z1589 23),Z6442,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2505 49),Z3874⟩,⟨⟨Z808,(R (R Z5464 u22 22) u32 32),Z808,Z808⟩,⟨Z1873,Z6801,Z1873,Z1873⟩,(R u113 Z2720 113),(R Z4352 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4494,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5608 u26 26) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z6905,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z192 u84 84),(R Z4839 u32 32),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1145 u94 94),Z6022,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2080,(R Z7357 u16 16),Z2080,Z2080⟩,Z3339⟩,⟨⟨(R Z378 u16 16),Z5031,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1388,(R Z6262 u16 16),Z1388,Z1388⟩,(R u107 Z2273 107),Z3707⟩,⟨⟨Z579,(R (R Z5343 u26 26) u84 84),Z579,Z579⟩,⟨(R u128 Z1671 128),Z6540,(R u128 Z1671 128),(R u128 Z1671 128)⟩,(R u49 Z2529 49),Z4056⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4562 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z941 23),(R Z5666 u32 32),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1981,Z7023,Z1981,Z1981⟩,(R u62 Z2952 62)⟩,⟨⟨Z244,(R Z4922 u22 22),Z244,Z244⟩,⟨Z1201,Z6074,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7392 u16 16) u55 55),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3454⟩,⟨⟨Z394,(R (R Z5211 u22 22) u29 29),Z394,Z394⟩,⟨Z1421,(R Z6340 u55 55),Z1421,Z1421⟩,(R u109 Z2321 109),Z3759⟩,⟨⟨Z617,(R (R Z5374 u32 32) u84 84),Z617,Z617⟩,⟨Z1772,Z6674,Z1772,Z1772⟩,(R u113 Z2602 113),(R Z4203 u26 26)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4743,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z5733 u29 29),Z999,Z999⟩,⟨(R (R Z2021 u47 47) u55 55),(R Z7280 u55 55),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z298 u78 78),(R Z4947 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1287,Z6122,Z1287,Z1287⟩,⟨(R u43 Z2213 43),Z7502,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3522⟩,⟨⟨Z459,Z5250,Z459,Z459⟩,⟨Z1503,Z6410,Z1503,Z1503⟩,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3827⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5438 u22 22) u26 26),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1833,(R Z6767 u16 16),Z1833,Z1833⟩,(R u124 Z2668 124),(R (R Z4272 u29 29) u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4791 u84 84),Z160,Z160⟩,⟨(R Z1090 u87 87),Z5823,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2056,(R (R Z7317 u16 16) u55 55),Z2056,Z2056⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z344,Z4995,Z344,Z344⟩,⟨Z1353,Z6194,Z1353,Z1353⟩,⟨(R u107 Z2236 107),(R Z7649 u55 55),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3620⟩,⟨⟨(R Z511 u78 78),Z5280,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1599,Z6456,Z1599,Z1599⟩,(R u113 Z2509 113),Z3881⟩,⟨⟨Z812,(R (R Z5468 u22 22) u32 32),Z812,Z812⟩,⟨Z1879,Z6821,Z1879,Z1879⟩,Z2734,(R (R Z4428 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4520 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z904 u22 22) u26 26),(R (R Z5612 u26 26) u32 32),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1949,(R Z6919 u16 16),Z1949,Z1949⟩,(R u56 Z2859 56)⟩,⟨⟨(R u1 Z200 1),Z4844,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1150 23),(R Z6038 u16 16),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2088,(R Z7370 u16 16),Z2088,Z2088⟩,Z3392⟩,⟨⟨Z382,(R (R Z5193 u22 22) u84 84),Z382,Z382⟩,⟨Z1397,(R Z6272 u16 16),Z1397,Z1397⟩,(R u107 Z2277 107),Z3713⟩,⟨⟨(R Z588 u16 16),(R Z5354 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6562,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2549 113),(R Z4072 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4604,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z5688,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1986,(R Z7056 u16 16),Z1986,Z1986⟩,(R u124 Z2976 124)⟩,⟨⟨(R u14 Z262 14),(R Z4927 u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u56 Z1220 56),Z6082,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2176 u46 46),Z7405,(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3465⟩,⟨⟨Z398,(R Z5216 u22 22),Z398,Z398⟩,⟨(R (R (R Z1439 u26 26) u32 32) u60 60),Z6356,(R (R (R Z1439 u26 26) u32 32) u60 60),(R (R (R Z1439 u26 26) u32 32) u60 60)⟩,(R u109 Z2325 109),Z3763⟩,⟨⟨(R u109 Z657 109),(R Z5383 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,(R Z6690 u55 55),Z1778,Z1778⟩,(R u113 Z2613 113),Z4208⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4771 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R Z5755 u32 32),Z1003,Z1003⟩,⟨Z2038,(R Z7297 u16 16),Z2038,Z2038⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u23 Z306 23),(R (R Z4956 u22 22) u32 32),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1302,Z6138,Z1302,Z1302⟩,⟨(R u43 Z2223 43),(R Z7509 u55 55),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3553⟩,⟨⟨(R u14 Z477 14),(R (R Z5258 u29 29) u32 32),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1507,Z6426,Z1507,Z1507⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3831⟩,⟨⟨Z753,(R Z5447 u22 22),Z753,Z753⟩,⟨Z1853,(R Z6775 u16 16),Z1853,Z1853⟩,(R u49 Z2700 49),(R Z4296 u84 84)⟩⟩,⟨⟨⟨Z165,(R (R Z4800 u22 22) u26 26),Z165,Z165⟩,⟨Z1124,(R Z5966 u16 16),Z1124,Z1124⟩,⟨(R u56 Z2061 56),(R Z7324 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z350 u87 87),(R Z5003 u29 29),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1358 u94 94),Z6218,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2240 107),(R Z7679 u55 55),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3639⟩,⟨⟨(R u43 Z531 43),Z5293,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6468,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2513 113),Z3885⟩,⟨⟨Z822,(R Z5483 u22 22),Z822,Z822⟩,⟨Z1886,Z6842,Z1886,Z1886⟩,Z2770,(R Z4442 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4476 u32 32),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z827 u78 78),(R Z5591 u26 26),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1892 45),Z6867,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z180,(R Z4826 u26 26),Z180,Z180⟩,⟨Z1133,Z5982,Z1133,Z1133⟩,⟨(R u56 Z2066 56),(R Z7337 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z359,(R Z5013 u32 32),Z359,Z359⟩,⟨Z1364,(R Z6242 u16 16),Z1364,Z1364⟩,⟨(R u43 Z2247 43),Z7819,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3671⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5317 u22 22) u32 32) u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u128 Z1658 128),Z6480,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2518 113),(R Z4000 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4531 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R Z5654 u29 29),Z927,Z927⟩,⟨Z1962,(R Z6928 u16 16),Z1962,Z1962⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z4860 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1159 23),Z6052,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2100 u120 120),(R Z7375 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3399⟩,⟨⟨Z387,(R Z5199 u84 84),Z387,Z387⟩,⟨Z1407,(R (R Z6284 u16 16) u55 55),Z1407,Z1407⟩,(R u109 Z2313 109),Z3733⟩,⟨⟨Z603,(R (R (R Z5363 u29 29) u32 32) u84 84),Z603,Z603⟩,⟨Z1742,(R Z6644 u55 55),Z1742,Z1742⟩,(R u113 Z2554 113),(R Z4084 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4734,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,(R (R Z5711 u29 29) u32 32),Z992,Z992⟩,⟨Z1992,(R Z7173 u16 16),Z1992,Z1992⟩,Z2992⟩,⟨⟨Z285,(R (R Z4937 u22 22) u84 84),Z285,Z285⟩,⟨(R (R Z1253 u84 84) u120 120),Z6094,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2197,Z7429,Z2197,Z2197⟩,Z3493⟩,⟨⟨Z404,(R Z5238 u26 26),Z404,Z404⟩,⟨(R u124 Z1446 124),Z6382,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2357 109),Z3773⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z5398 u84 84),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1784,Z6742,Z1784,Z1784⟩,Z2628,Z4220⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4779,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,(R Z5768 u32 32),Z1008,Z1008⟩,⟨Z2048,(R Z7307 u16 16),Z2048,Z2048⟩,(R u124 Z3093 124)⟩,⟨⟨(R u23 Z320 23),(R (R Z4981 u26 26) u32 32),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1336,Z6156,Z1336,Z1336⟩,⟨(R u107 Z2228 107),(R Z7554 u55 55),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3579⟩,⟨⟨Z500,(R Z5263 u29 29),Z500,Z500⟩,⟨(R Z1516 u94 94),Z6436,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2490 49),Z3866⟩,⟨⟨Z774,(R (R Z5456 u22 22) u29 29),Z774,Z774⟩,⟨Z1863,Z6794,Z1863,Z1863⟩,(R u113 Z2714 113),(R Z4334 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5599 u26 26) u29 29),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),Z6872,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z189,(R Z4832 u26 26),Z189,Z189⟩,⟨(R Z1142 u94 94),Z6008,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2076,(R Z7345 u16 16),Z2076,Z2076⟩,Z3325⟩,⟨⟨Z369,Z5023,Z369,Z369⟩,⟨Z1371,(R Z6254 u16 16),Z1371,Z1371⟩,(R u107 Z2270 107),Z3682⟩,⟨⟨(R u107 Z558 107),(R (R Z5340 u26 26) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1668,Z6488,Z1668,Z1668⟩,(R u49 Z2525 49),(R Z4010 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4556 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),(R Z5663 u32 32),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1969 u46 46),(R Z6979 u55 55),(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z233 65),Z4870,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u23 Z1171 23) u55 55),Z6064,(R (R u23 Z1171 23) u55 55),(R (R u23 Z1171 23) u55 55)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7384 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3439⟩,⟨⟨Z391,(R Z5203 u84 84),Z391,Z391⟩,⟨Z1411,Z6304,Z1411,Z1411⟩,(R u109 Z2317 109),Z3739⟩,⟨⟨Z614,(R (R Z5367 u29 29) u84 84),Z614,Z614⟩,⟨Z1756,(R Z6661 u55 55),Z1756,Z1756⟩,(R u113 Z2558 113),(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4740 u29 29),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,(R Z5726 u29 29),Z996,Z996⟩,⟨Z1996,(R Z7180 u16 16),Z1996,Z1996⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R Z294 u78 78),(R (R Z4942 u32 32) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1283,Z6116,Z1283,Z1283⟩,⟨Z2204,(R Z7450 u55 55),Z2204,Z2204⟩,Z3500⟩,⟨⟨(R u65 Z437 65),(R Z5247 u29 29),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u124 Z1455 124),Z6402,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 (R u107 Z2419 107) 109),Z3801⟩,⟨⟨Z724,(R (R Z5434 u22 22) u26 26),Z724,Z724⟩,⟨(R u107 Z1819 107),(R Z6764 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 Z2647 56),Z4236⟩⟩,⟨⟨⟨Z155,(R (R Z4788 u29 29) u84 84),Z155,Z155⟩,⟨Z1076,Z5791,Z1076,Z1076⟩,⟨Z2053,(R Z7312 u16 16),Z2053,Z2053⟩,(R u124 Z3102 124)⟩,⟨⟨Z333,(R Z4991 u29 29),Z333,Z333⟩,⟨Z1343,Z6178,Z1343,Z1343⟩,⟨(R u107 Z2233 107),Z7644,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3585⟩,⟨⟨(R Z507 u78 78),(R Z5271 u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z6444,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,(R u113 Z2506 113),Z3875⟩,⟨⟨Z809,(R (R Z5465 u22 22) u32 32),Z809,Z809⟩,⟨Z1875,(R Z6803 u55 55),Z1875,Z1875⟩,(R u113 Z2725 113),(R Z4421 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5609 u26 26) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1936 109),(R Z6914 u55 55),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z193 u84 84),Z4840,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1146 u94 94),Z6032,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2082,(R Z7358 u16 16),Z2082,Z2082⟩,Z3357⟩,⟨⟨(R Z379 u16 16),Z5036,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1389,(R Z6264 u16 16),Z1389,Z1389⟩,(R u124 (R u107 Z2274 107) 124),Z3708⟩,⟨⟨Z585,(R (R Z5347 u26 26) u84 84),Z585,Z585⟩,⟨(R Z1672 u94 94),Z6552,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u49 Z2530 49),(R Z4058 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4564 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R Z5667 u32 32),Z960,Z960⟩,⟨Z1982,(R Z7024 u55 55),Z1982,Z1982⟩,(R u62 Z2963 62)⟩,⟨⟨Z247,(R Z4924 u26 26),Z247,Z247⟩,⟨(R u23 Z1207 23),Z6076,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2155,(R (R Z7395 u16 16) u55 55),Z2155,Z2155⟩,Z3460⟩,⟨⟨Z395,(R (R Z5212 u22 22) u32 32),Z395,Z395⟩,⟨(R (R Z1434 u26 26) u32 32),Z6350,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,(R u109 Z2322 109),Z3760⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5375 u32 32) u84 84),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1774,Z6676,Z1774,Z1774⟩,(R u113 Z2603 113),(R Z4204 u26 26)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4745,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1000,(R Z5738 u29 29),Z1000,Z1000⟩,⟨(R (R Z2022 u47 47) u55 55),(R Z7284 u55 55),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z299 u78 78),(R (R Z4953 u22 22) u26 26),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1292,Z6124,Z1292,Z1292⟩,⟨(R u43 Z2214 43),Z7504,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3525⟩,⟨⟨(R u14 Z460 14),Z5251,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1504,Z6418,Z1504,Z1504⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),Z3828⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5443 u22 22) u29 29),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1837,(R Z6769 u16 16),Z1837,Z1837⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4274 u32 32) u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4792 u84 84),Z161,Z161⟩,⟨(R Z1091 u87 87),Z5838,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u56 Z2057 56),(R Z7318 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R Z347 u87 87),Z4996,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1354 u94 94),Z6202,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2237 107),(R Z7664 u55 55),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3632⟩,⟨⟨Z512,Z5286,Z512,Z512⟩,⟨Z1601,Z6462,Z1601,Z1601⟩,(R u113 Z2510 113),Z3882⟩,⟨⟨Z813,(R Z5474 u22 22),Z813,Z813⟩,⟨Z1882,Z6823,Z1882,Z1882⟩,(R u62 (R u56 Z2736 56) 62),(R (R Z4430 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4524 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z905 u22 22) u26 26),(R Z5626 u26 26),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1950,(R Z6922 u16 16),Z1950,Z1950⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z201 1),(R (R Z4849 u29 29) u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1151 23),(R Z6040 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2090,(R Z7371 u16 16),Z2090,Z2090⟩,Z3393⟩,⟨⟨Z383,(R (R Z5195 u26 26) u84 84),Z383,Z383⟩,⟨Z1398,(R Z6274 u16 16),Z1398,Z1398⟩,(R u124 (R u107 Z2278 107) 124),Z3715⟩,⟨⟨(R Z590 u16 16),(R Z5355 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6606,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2550 113),Z4073⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z5693,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1988,(R Z7060 u16 16),Z1988,Z1988⟩,Z2982⟩,⟨⟨(R Z270 u22 22),Z4928,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1241,Z6084,Z1241,Z1241⟩,⟨(R Z2177 u46 46),Z7406,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3467⟩,⟨⟨Z399,(R Z5217 u22 22),Z399,Z399⟩,⟨Z1440,Z6364,Z1440,Z1440⟩,(R u109 Z2326 109),Z3764⟩,⟨⟨(R u109 Z659 109),(R Z5384 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,(R Z6692 u55 55),Z1779,Z1779⟩,(R u113 Z2614 113),(R Z4210 u29 29)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4772,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R Z5756 u32 32),Z1004,Z1004⟩,⟨Z2043,(R Z7299 u16 16),Z2043,Z2043⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u23 Z308 23),(R Z4960 u22 22),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1304,Z6140,Z1304,Z1304⟩,⟨(R u43 Z2224 43),Z7525,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3557⟩,⟨⟨Z488,(R Z5259 u29 29),Z488,Z488⟩,⟨Z1509,Z6428,Z1509,Z1509⟩,(R u128 Z2477 128),Z3832⟩,⟨⟨Z755,(R Z5448 u22 22),Z755,Z755⟩,⟨Z1856,(R (R Z6776 u16 16) u55 55),Z1856,Z1856⟩,(R (R Z2705 u55 55) u61 61),(R (R Z4317 u22 22) u26 26)⟩⟩,⟨⟨⟨Z172,(R Z4801 u22 22),Z172,Z172⟩,⟨Z1125,(R Z5968 u16 16),Z1125,Z1125⟩,⟨Z2062,(R Z7328 u16 16),Z2062,Z2062⟩,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R Z351 u87 87),(R Z5004 u29 29),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1359 u94 94),(R Z6222 u55 55),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2241 107),Z7755,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3641⟩,⟨⟨(R u107 Z542 107),Z5298,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6470,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2514 113),Z3886⟩,⟨⟨Z823,(R Z5489 u22 22),Z823,Z823⟩,⟨Z1887,Z6843,Z1887,Z1887⟩,Z2779,(R Z4444 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4477,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z829 u78 78),(R Z5592 u26 26),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1904 45),Z6869,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z182,(R (R Z4827 u26 26) u29 29),Z182,Z182⟩,⟨Z1134,Z5984,Z1134,Z1134⟩,⟨Z2067,(R Z7339 u16 16),Z2067,Z2067⟩,Z3321⟩,⟨⟨Z363,(R Z5014 u32 32),Z363,Z363⟩,⟨Z1365,(R Z6244 u16 16),Z1365,Z1365⟩,⟨(R u43 Z2249 43),Z7833,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3672⟩,⟨⟨(R u107 Z554 107),(R (R Z5318 u22 22) u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1659,(R Z6482 u55 55),Z1659,Z1659⟩,(R u113 Z2519 113),Z4001⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4532 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R Z5655 u29 29),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1964 u46 46),Z6938,(R Z1964 u46 46),(R Z1964 u46 46)⟩,Z2893⟩,⟨⟨(R u65 Z226 65),(R Z4861 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),Z6054,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2101 u120 120),(R Z7377 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3432⟩,⟨⟨Z388,(R Z5200 u84 84),Z388,Z388⟩,⟨Z1408,(R Z6286 u16 16),Z1408,Z1408⟩,(R u109 Z2314 109),Z3735⟩,⟨⟨Z608,(R (R Z5364 u29 29) u84 84),Z608,Z608⟩,⟨Z1746,Z6646,Z1746,Z1746⟩,(R u113 Z2555 113),Z4088⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4735 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,(R (R Z5712 u29 29) u32 32),Z993,Z993⟩,⟨Z1993,(R Z7174 u16 16),Z1993,Z1993⟩,(R Z2997 u126 126)⟩,⟨⟨Z286,(R (R Z4939 u26 26) u84 84),Z286,Z286⟩,⟨(R (R Z1275 u26 26) u29 29),Z6102,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2201,(R Z7431 u55 55),Z2201,Z2201⟩,Z3495⟩,⟨⟨Z405,(R Z5239 u26 26),Z405,Z405⟩,⟨(R u124 Z1449 124),Z6386,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2360 109),Z3774⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R Z5403 u84 84),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨(R u43 Z1789 43),Z6752,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2634 56),Z4224⟩⟩,⟨⟨⟨Z139,(R (R Z4784 u22 22) u84 84),Z139,Z139⟩,⟨Z1009,(R Z5769 u32 32),Z1009,Z1009⟩,⟨Z2049,(R Z7308 u16 16),Z2049,Z2049⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z328,(R Z4983 u26 26),Z328,Z328⟩,⟨Z1337,(R Z6160 u55 55),Z1337,Z1337⟩,⟨(R u107 Z2229 107),(R Z7558 u55 55),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3581⟩,⟨⟨Z501,(R Z5268 u32 32),Z501,Z501⟩,⟨(R Z1517 u94 94),(R Z6438 u55 55),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2496 49),Z3868⟩,⟨⟨Z775,(R (R Z5458 u22 22) u29 29),Z775,Z775⟩,⟨Z1866,Z6796,Z1866,Z1866⟩,(R u113 Z2718 113),(R Z4336 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5602 u26 26) u29 29),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),Z6874,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨(R Z190 u84 84),(R Z4833 u26 26),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1143 u94 94),Z6012,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2077,(R Z7354 u16 16),Z2077,Z2077⟩,Z3328⟩,⟨⟨Z372,Z5024,Z372,Z372⟩,⟨Z1385,(R Z6256 u16 16),Z1385,Z1385⟩,(R u124 (R u107 Z2271 107) 124),Z3684⟩,⟨⟨Z565,(R (R (R Z5341 u26 26) u29 29) u84 84),Z565,Z565⟩,⟨(R u128 Z1669 128),Z6518,(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u49 Z2526 49),(R Z4012 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4558 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R Z5664 u32 32),Z934,Z934⟩,⟨Z1975,Z7018,Z1975,Z1975⟩,Z2942⟩,⟨⟨(R u65 Z237 65),Z4889,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u23 Z1172 23) u55 55),Z6070,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7385 u16 16) u55 55),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3451⟩,⟨⟨Z392,(R (R Z5209 u22 22) u26 26),Z392,Z392⟩,⟨Z1412,Z6312,Z1412,Z1412⟩,(R u109 Z2319 109),Z3756⟩,⟨⟨Z615,(R (R Z5368 u29 29) u84 84),Z615,Z615⟩,⟨Z1768,(R Z6662 u55 55),Z1768,Z1768⟩,Z2575,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4741 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R Z5727 u29 29),Z997,Z997⟩,⟨(R (R Z2017 u47 47) u55 55),(R (R Z7185 u16 16) u55 55),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R Z295 u78 78),(R Z4943 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,Z6118,Z1284,Z1284⟩,⟨Z2205,Z7475,Z2205,Z2205⟩,Z3517⟩,⟨⟨(R u65 Z440 65),(R Z5248 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1458 124),Z6404,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 (R u107 Z2421 107) 109),Z3823⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5435 u22 22) u26 26),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u107 Z1827 107),(R Z6765 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2652 u60 60),(R (R Z4254 u22 22) u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z4789 u32 32) u84 84),Z158,Z158⟩,⟨Z1077,Z5797,Z1077,Z1077⟩,⟨Z2054,(R Z7315 u16 16),Z2054,Z2054⟩,(R u109 Z3150 109)⟩,⟨⟨Z335,(R Z4992 u32 32),Z335,Z335⟩,⟨Z1347,Z6182,Z1347,Z1347⟩,⟨(R u107 Z2234 107),Z7646,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3587⟩,⟨⟨(R Z508 u78 78),(R Z5272 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u63 Z1591 63),Z6450,(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u113 Z2507 113),Z3878⟩,⟨⟨Z810,(R (R Z5466 u22 22) u32 32),Z810,Z810⟩,⟨Z1876,Z6812,Z1876,Z1876⟩,(R u113 Z2726 113),(R Z4422 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4514 u29 29) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5610 u26 26) u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,(R Z6917 u16 16),Z1939,Z1939⟩,(R u56 Z2853 56)⟩,⟨⟨Z194,Z4841,Z194,Z194⟩,⟨(R Z1147 u94 94),Z6034,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2084,(R (R Z7359 u16 16) u55 55),Z2084,Z2084⟩,Z3375⟩,⟨⟨Z380,Z5037,Z380,Z380⟩,⟨Z1390,(R Z6266 u16 16),Z1390,Z1390⟩,(R u107 Z2275 107),Z3710⟩,⟨⟨(R Z586 u16 16),(R (R Z5352 u29 29) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1678,Z6554,Z1678,Z1678⟩,(R u49 Z2531 49),(R Z4069 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4568 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z5675,Z982,Z982⟩,⟨Z1983,(R Z7037 u16 16),Z1983,Z1983⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u14 Z249 14),Z4925,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6078,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2170,Z7399,Z2170,Z2170⟩,Z3463⟩,⟨⟨Z396,(R Z5213 u22 22),Z396,Z396⟩,⟨(R (R (R Z1435 u26 26) u32 32) u60 60),Z6352,(R (R (R Z1435 u26 26) u32 32) u60 60),(R (R (R Z1435 u26 26) u32 32) u60 60)⟩,(R u109 Z2323 109),Z3761⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5376 u32 32) u84 84),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1775,(R Z6680 u55 55),Z1775,Z1775⟩,(R u113 Z2604 113),Z4205⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4746,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,(R Z5753 u32 32),Z1001,Z1001⟩,⟨Z2029,(R Z7293 u16 16),Z2029,Z2029⟩,(R u107 Z3041 107)⟩,⟨⟨Z300,(R Z4954 u22 22),Z300,Z300⟩,⟨Z1293,Z6126,Z1293,Z1293⟩,⟨(R u43 Z2217 43),Z7506,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3536⟩,⟨⟨(R u14 Z466 14),Z5252,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1505,Z6420,Z1505,Z1505⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3829⟩,⟨⟨(R Z750 u47 47),(R (R Z5444 u22 22) u32 32),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1849,(R Z6771 u16 16),Z1849,Z1849⟩,Z2681,(R (R Z4276 u32 32) u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4793 u84 84),Z162,Z162⟩,⟨(R Z1094 u87 87),Z5956,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2058,(R Z7320 u16 16),Z2058,Z2058⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z348,Z4997,Z348,Z348⟩,⟨(R Z1355 u94 94),Z6206,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2238 107),Z7674,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3635⟩,⟨⟨(R u43 Z519 43),Z5287,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1604,Z6464,Z1604,Z1604⟩,(R u113 Z2511 113),Z3883⟩,⟨⟨Z820,(R Z5475 u22 22),Z820,Z820⟩,⟨Z1884,Z6824,Z1884,Z1884⟩,(R u62 (R u56 Z2745 56) 62),(R (R Z4432 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4528 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u22 22),(R Z5632 u26 26),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1955,(R Z6924 u16 16),Z1955,Z1955⟩,(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z206 1),(R Z4853 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1153 23),Z6046,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2093,(R Z7372 u16 16),Z2093,Z2093⟩,Z3394⟩,⟨⟨Z384,(R Z5196 u84 84),Z384,Z384⟩,⟨Z1399,(R Z6276 u16 16),Z1399,Z1399⟩,(R u45 Z2306 45),Z3718⟩,⟨⟨(R Z591 u16 16),(R Z5356 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6620 u55 55),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2551 113),Z4076⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4652,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u87 87),(R (R Z5708 u29 29) u32 32),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1989,(R (R Z7065 u16 16) u55 55),Z1989,Z1989⟩,(R u124 Z2986 124)⟩,⟨⟨Z276,Z4929,Z276,Z276⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z6086,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R Z2178 u46 46),(R Z7408 u55 55),(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3488⟩,⟨⟨Z400,(R Z5235 u26 26),Z400,Z400⟩,⟨Z1442,Z6372,Z1442,Z1442⟩,(R u109 Z2327 109),Z3767⟩,⟨⟨(R u109 Z660 109),(R Z5385 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,Z6694,Z1780,Z1780⟩,(R u113 Z2616 113),(R Z4212 u29 29)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4773 u29 29),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z5761 u32 32),Z1005,Z1005⟩,⟨Z2044,(R Z7301 u16 16),Z2044,Z2044⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z309,(R Z4961 u22 22),Z309,Z309⟩,⟨Z1305,Z6148,Z1305,Z1305⟩,⟨(R (R u43 Z2225 43) u47 47),Z7526,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3559⟩,⟨⟨Z489,(R Z5260 u29 29),Z489,Z489⟩,⟨(R Z1513 u94 94),Z6430,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u128 Z2480 128),Z3847⟩,⟨⟨Z758,(R Z5449 u22 22),Z758,Z758⟩,⟨Z1858,Z6781,Z1858,Z1858⟩,(R u113 Z2708 113),(R (R Z4326 u22 22) u29 29)⟩⟩,⟨⟨⟨Z174,(R (R Z4802 u22 22) u29 29),Z174,Z174⟩,⟨Z1127,Z5972,Z1127,Z1127⟩,⟨(R u56 Z2063 56),(R (R Z7329 u16 16) u55 55),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R Z352 u87 87),(R Z5006 u29 29),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,Z6226,Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z7804,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3652⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5314 u22 22) u26 26) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6472,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2515 113),(R Z3930 u29 29)⟩,⟨⟨(R Z824 u78 78),(R Z5494 u22 22),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1888,(R Z6845 u55 55),Z1888,Z1888⟩,(R (R Z2781 u120 120) u126 126),(R Z4452 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23557 ok23557)
