import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080976073842098252) (lf 90117) (lf 90117)) (node (lf 106115557187757) (lf 1117005968829251662) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876131) (lf 15973638254) (lf 1876131) (lf 1876131)) (lf 3326221)) (node (node (lf 1220629) (lf 1116991671687872540) (lf 1220629) (lf 1220629)) (node (lf 15503843527) (lf 136353133035596) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 107764757299268) (lf 16846266603) (lf 16846266603)) (lf 3490121)) (node (node (lf 1400995) (lf 11544018974) (lf 1400995) (lf 1400995)) (node (lf 15101206735) (lf 9298239982621621616704) (lf 15101206735) (lf 15101206735)) (node (lf 132507124990160) (lf 107764756545584) (lf 132507124990160) (lf 132507124990160)) (lf 3383707)) (node (node (lf 1369155863667154984) (lf 16107044904) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 761883) (lf 104464342736958) (lf 761883) (lf 761883)) (lf 136905708339416) (lf 12483584058))) (node (node (node (lf 2885787659) (lf 1080987063388209219) (lf 2885787659) (lf 2885787659)) (node (lf 69823350956091) (lf 136351522422836) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 1237141) (lf 1080966172666970140) (lf 1237141) (lf 1237141)) (node (lf 44535388921869) (lf 138553498501216) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 1071984265401319528) (lf 139104396091621) (lf 139104396091621)) (lf 3539285)) (node (node (lf 15436406946) (lf 10603790366) (lf 15436406946) (lf 15436406946)) (node (lf 102762974726248130400632900) (lf 1117024657037197384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 114361826410552) (lf 66528305913909) (lf 66528305913909)) (lf 13086818332)) (node (node (lf 1482805) (lf 1116998268757737512) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 14161313828) (lf 1810525) (lf 1810525)) (lf 17114816699) (lf 15033720928))) (node (node (node (lf 13758472331) (lf 927828389891653660) (lf 13758472331) (lf 13758472331)) (node (lf 1441187619047669808) (lf 9298239976024551850036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274535) (lf 747687708834709540) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 15944730714125) (lf 138546787188764) (lf 15944730714125) (lf 15944730714125)) (node (lf 130306155323589) (lf 9150539925943575281722) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 11006246948) (lf 140203907735787) (lf 140203907735787)) (lf 3309923)) (node (node (lf 12550774955) (lf 7527136360068471586846) (lf 12550774955) (lf 12550774955)) (node (lf 679959) (lf 9372081009808703979598) (lf 679959) (lf 679959)) (node (lf 139104664461493) (lf 15973449838) (lf 139104664461493) (lf 139104664461493)) (lf 1080971123556745246)) (node (node (lf 103915996881045) (lf 1144052852273938472) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353229) (lf 14966734898) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703804) (lf 17046986878))) (node (node (node (lf 1319055) (lf 139646432772124) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 127554087092272) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 1135030259721961500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8191291231262545068174) (lf 8265060184905422045248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 11140464678) (lf 62129856913489) (lf 62129856913489)) (lf 3252619)) (node (node (lf 1062944631225090188) (lf 9371900839435329765406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002143725928598) (lf 950350790370050062) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 134156257230956) (lf 17114783987) (lf 17114783987)) (lf 98967590559796)) (node (node (lf 11585104751532957909018) (lf 15033794656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013431976714764496) (lf 14161526846) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9408965512754617893054) (lf 1008913531800387648)))) (node (node (node (node (lf 1597579) (lf 1008919579315667022) (lf 1597579) (lf 1597579)) (node (lf 139100906021037) (lf 1144037462198173792) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (lf 3293455)) (node (node (lf 10182981059645083369476) (lf 12885426204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12101532535098593321030) (lf 123159127523406) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040943787) (lf 130854501482606) (lf 16040943787) (lf 16040943787)) (lf 3440973)) (node (node (lf 10773348927599102173218) (lf 1116987276192055326) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16174948557) (lf 9372081002112122585152) (lf 16174948557) (lf 16174948557)) (node (lf 7986896947) (lf 13959299120) (lf 7986896947) (lf 7986896947)) (lf 3506559)) (node (node (lf 11289668610479358230546) (lf 864793387331960872) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1810643) (lf 1826976) (lf 1810643) (lf 1810643)) (lf 8389615731) (lf 12885450816))) (node (node (node (lf 10403045515) (lf 1144037461594194016) (lf 10403045515) (lf 10403045515)) (node (lf 106115691405471) (lf 864790089333997620) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906709733) (lf 97866467393556) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 1777825) (lf 927847081589604380) (lf 1777825) (lf 1777825)) (node (lf 59928820162629) (lf 139654083887216) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 15839002732) (lf 132507057627309) (lf 132507057627309)) (lf 3490139)) (node (node (lf 31339370061863) (lf 123155906297886) (lf 31339370061863) (lf 31339370061863)) (node (lf 134705007206549) (lf 8265069198701746569292) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 13153894456) (lf 139104933028083) (lf 139104933028083)) (lf 131954482479132)) (node (node (lf 29140480991253) (lf 116553870278696) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321693) (lf 122606687027238) (lf 6510321693) (lf 6510321693)) (lf 2072701) (lf 16107462768))) (node (node (node (lf 43432789794823) (lf 1134993975837704220) (lf 43432789794823) (lf 43432789794823)) (node (lf 175926222979120) (lf 12482838586) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638257863) (lf 1044925284241702948) (lf 15638257863) (lf 15638257863)) (lf 3244337)) (node (node (lf 1279072873654468628) (lf 1008918473160097820) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8707800064226900869260) (lf 9371954898024021098554) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735759) (lf 936838887815708708) (lf 140203907735759) (lf 140203907735759)) (lf 3342697)) (node (node (lf 15772115115) (lf 8855301933377975222302) (lf 15772115115) (lf 15772115115)) (node (lf 974871) (lf 9298239993616737894484) (lf 974871) (lf 974871)) (node (lf 9298276040563618513076) (lf 8707800059272789360708) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1335336)) (node (node (lf 846776247694688404) (lf 918833291573428276) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1040479) (lf 130856044576824) (lf 1040479) (lf 1040479)) (lf 1139544861982818492) (lf 918841538850160698))) (node (node (node (lf 1712269) (lf 112161729380380) (lf 1712269) (lf 1712269)) (node (lf 55530505183301) (lf 138551351017536) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117024664621465828) (lf 97867272749106) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408193)) (node (node (lf 12953329823) (lf 1135043453861691420) (lf 12953329823) (lf 12953329823)) (node (lf 1712209) (lf 9371864829330008408128) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 12617826342) (lf 62129722499121) (lf 62129722499121)) (lf 3449251)) (node (node (lf 16040583339) (lf 1409064) (lf 16040583339) (lf 16040583339)) (node (lf 8120901717) (lf 14161133582) (lf 8120901717) (lf 8120901717)) (lf 66528306077753) (lf 136352529481848)) (node (node (lf 105016045559979) (lf 17047060606) (lf 105016045559979) (lf 105016045559979)) (node (lf 1013431976446263456) (lf 14161576004) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227907) (lf 112163272884296)))) (node (node (node (node (lf 2483134469) (lf 1080980469741125716) (lf 2483134469) (lf 2483134469)) (node (lf 139100905971885) (lf 102266661453876) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990851) (lf 9395699724) (lf 1990851) (lf 1990851)) (lf 3293461)) (node (node (lf 116560313360530) (lf 14227767324) (lf 116560313360530) (lf 116560313360530)) (node (lf 99740291179273090748661770) (lf 139651802185806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662989) (lf 12751994942) (lf 62129722662989) (lf 62129722662989)) (lf 3440975)) (node (node (lf 98967590576290) (lf 810734799177547806) (lf 98967590576290) (lf 98967590576290)) (node (lf 942163) (lf 954876376337989704) (lf 942163) (lf 942163)) (node (lf 9224480056519836713138) (lf 16375513136) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939072540)) (node (node (lf 102816485367955) (lf 1135009369000722472) (lf 102816485367955) (lf 102816485367955)) (node (lf 2056415) (lf 122606552743972) (lf 2056415) (lf 2056415)) (lf 8523833451) (lf 1597512))) (node (node (node (lf 42333143932939) (lf 1135043458626453624) (lf 42333143932939) (lf 42333143932939)) (node (lf 140200686117023) (lf 8855301945472603127860) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443613413) (lf 12617678868) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 3959660571) (lf 1116998268757737500) (lf 3959660571) (lf 3959660571)) (node (lf 100344827939109294114947140) (lf 7527136375461634375738) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 747687701855387684) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408225)) (node (node (lf 57727649128485) (lf 139648580960286) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002018649834406036) (lf 9372026965513663807564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 15838576696) (lf 139104664576181) (lf 139104664576181)) (lf 10940039198)) (node (node (lf 64325255864357) (lf 1144026463994478632) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369933) (lf 1098994318696153126) (lf 8389369933) (lf 8389369933)) (lf 1711436586065690716) (lf 16644333688))) (node (node (node (lf 1171595) (lf 105557411561500) (lf 1171595) (lf 1171595)) (node (lf 106115624304800) (lf 123157785346106) (lf 106115624304800) (lf 106115624304800)) (node (lf 15503777959) (lf 11141382182) (lf 15503777959) (lf 15503777959)) (lf 3227955)) (node (node (lf 1302559) (lf 1008919572671741980) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 918839882200711232) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 104464611000356) (lf 17114718439) (lf 17114718439)) (lf 3342701)) (node (node (lf 130304812884139) (lf 1080950779504295966) (lf 130304812884139) (lf 130304812884139)) (node (lf 1777863) (lf 9372026976508780085344) (lf 1777863) (lf 1777863)) (node (lf 9298276040562678857908) (lf 134153572876356) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 102265520603176)) (node (node (lf 1098981675319459988) (lf 1116991675178090548) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2089183) (lf 116011228954686) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102) (lf 1008913531397734458))) (node (node (node (lf 1543675923) (lf 139649520484380) (lf 1543675923) (lf 1543675923)) (node (lf 125908377247941) (lf 15033172040) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549880550) (lf 12617777208) (lf 136355549880550) (lf 136355549880550)) (lf 3522881)) (node (node (lf 15101075617) (lf 837756396002148382) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412361) (lf 8265096213702441074752) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 11408965674) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3219847)) (node (node (lf 16040583311) (lf 1144013269854748712) (lf 16040583311) (lf 16040583311)) (node (lf 15101272277) (lf 116011094409236) (lf 15101272277) (lf 15101272277)) (lf 13872496543862660726840) (lf 12080930868)) (node (node (lf 138001394393267) (lf 1116994973712973882) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 1062977069569114216) (lf 876647) (lf 876647)) (lf 3293443) (lf 131954482479176)))) (node (node (node (node (lf 1543626759) (lf 1144030862041055267) (lf 1543626759) (lf 1543626759)) (node (lf 1135011022429913260) (lf 113261777895476) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7852597349) (lf 12617629710) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 1237139) (lf 16912449564) (lf 1237139) (lf 1237139)) (node (lf 13893197963) (lf 138552693194836) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 1044949473497514064) (lf 139104396091627) (lf 139104396091627)) (lf 3391829)) (node (node (lf 1324080283297005574) (lf 9150395795362336374814) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1990867) (lf 1080980466318344264) (lf 1990867) (lf 1990867)) (node (lf 68727329415221) (lf 12617924658) (lf 68727329415221) (lf 68727329415221)) (lf 1335324)) (node (node (lf 1089973376486105250) (lf 927847081589604392) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 2056395) (lf 950363985986175012) (lf 2056395) (lf 2056395)) (lf 16980599019) (lf 14228414548))) (node (node (node (lf 1207006483456303114) (lf 10603446300) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 17114325151) (lf 9371900851529957670964) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 127553281785876) (lf 16443547813) (lf 16443547813)) (lf 3162411)) (node (node (lf 12550660251) (lf 113254932742172) (lf 12550660251) (lf 12550660251)) (node (lf 100344827939109294114897932) (lf 9371864826031473524794) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 93469494558756) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 1342104577679573002) (lf 9150422816960100646942) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 974937) (lf 8855392031758801862734) (lf 974937) (lf 974937)) (node (lf 136905641205973) (lf 13154877508) (lf 136905641205973) (lf 136905641205973)) (lf 878304192522305566)) (node (node (lf 103915996995749) (lf 1144037459110920232) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101305037) (lf 14965735472) (lf 15101305037) (lf 15101305037)) (lf 139104664527037) (lf 16912769148))) (node (node (node (lf 1695887) (lf 123151745089564) (lf 1695887) (lf 1695887)) (node (lf 1597507) (lf 139650460008506) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 855777398426681386) (lf 66528037642313) (lf 66528037642313)) (lf 3178809)) (node (node (lf 10551960982613777367054) (lf 1080980466318344220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100948774286038799349235726) (lf 1116998268757803072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 134151425392676) (lf 1974385) (lf 1974385)) (lf 3482023)) (node (node (lf 130303739076749) (lf 9371864810638310735902) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023647) (lf 9372081028500401651824) (lf 2023647) (lf 2023647)) (node (lf 8523800679) (lf 129757942218856) (lf 8523800679) (lf 8523800679)) (lf 123158389325864)) (node (node (lf 66524816023593) (lf 1409096) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517712) (lf 1728700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443678942) (lf 927847087293972544))) (node (node (node (lf 12013707411) (lf 918833285130780700) (lf 12013707411) (lf 12013707411)) (node (lf 1026937276964839618) (lf 17046683720) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315742795) (lf 129753110380600) (lf 7315742795) (lf 7315742795)) (lf 3342661)) (node (node (lf 352291) (lf 1116979577059868702) (lf 352291) (lf 352291)) (node (lf 62127843418185) (lf 9371900858127027437632) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 11945787440) (lf 132507192074449) (lf 132507192074449)) (lf 3441021)) (node (node (lf 130854635782286) (lf 13690830888) (lf 130854635782286) (lf 130854635782286)) (node (lf 1843417) (lf 1098994317488193556) (lf 1843417) (lf 1843417)) (lf 1121531563521933528) (lf 1008913530995081268)) (node (node (lf 9224227824150619963546) (lf 136350985551944) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 1071986467847127148) (lf 1892581) (lf 1892581)) (lf 3178765) (lf 139651063988296))))) (node (node (node (node (node (lf 155655) (lf 1117004870861127756) (lf 155655) (lf 155655)) (node (lf 139101174472891) (lf 1080980470345105492) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 15973736558) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 46731190509587) (lf 1135006070465789980) (lf 46731190509587) (lf 46731190509587)) (node (lf 99135754527527676485877828) (lf 138552156323916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 114361827065936) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 1466531) (lf 94568603779102) (lf 1466531) (lf 1466531)) (node (lf 16174948559) (lf 9372026958916594040896) (lf 16174948559) (lf 16174948559)) (node (lf 132507124957392) (lf 134153036005424) (lf 132507124957392) (lf 132507124957392)) (lf 3408255)) (node (node (lf 167133284016168) (lf 16643981352) (lf 167133284016168) (lf 167133284016168)) (node (lf 1007691) (lf 114359947386960) (lf 1007691) (lf 1007691)) (lf 136905574121688) (lf 13087752250))) (node (node (node (lf 5033271307) (lf 1080987068958376032) (lf 5033271307) (lf 5033271307)) (node (lf 69823350956063) (lf 138550545711156) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 93468420816916) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 1319063) (lf 1116994970222805020) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 139653010145376) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 1099005863165591656) (lf 132507057823917) (lf 132507057823917)) (lf 3424599)) (node (node (lf 26940786663461) (lf 112160789856286) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762089264516544363790356) (lf 1135043453861691464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 127555966140472) (lf 68727329300565) (lf 68727329300565)) (lf 116559171977244)) (node (node (lf 31339638579237) (lf 1144019866924613672) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321749) (lf 14966620196) (lf 6510321749) (lf 6510321749)) (lf 16846315707) (lf 15033172035))) (node (node (node (lf 13758734477) (lf 954849988058529820) (lf 13758734477) (lf 13758734477)) (node (lf 175926223028280) (lf 9372062981116543303732) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449927719) (lf 90170691354660) (lf 7449927719) (lf 7449927719)) (lf 3326251)) (node (node (lf 51129237020685) (lf 139646433034268) (lf 51129237020685) (lf 51129237020685)) (node (lf 130306960629957) (lf 9371900854828492554298) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 7674647265562168016932) (lf 16175194347) (lf 16175194347)) (lf 3342691)) (node (node (lf 11611234443) (lf 7600923336363444011038) (lf 11611234443) (lf 11611234443)) (node (lf 778263) (lf 8855446078252865290324) (lf 778263) (lf 778263)) (node (lf 139104664330421) (lf 16376103028) (lf 139104664330421) (lf 139104664330421)) (lf 1144003926154002462)) (node (node (lf 134702859460773) (lf 12081004596) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232471756) (lf 14161510456) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1139548161054572732) (lf 17046683715))) (node (node (node (lf 1712271) (lf 98967589650460) (lf 1712271) (lf 1712271)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 129753110380592) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875)) (node (node (lf 1319071) (lf 1117024657037197340) (lf 1319071) (lf 1319071)) (node (lf 8781650092566125297806) (lf 8855355995265201438784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 936839987327336486) (lf 62129856913457) (lf 62129856913457)) (lf 3375481)) (node (node (lf 1062952877763674252) (lf 9150666011339979096094) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777753) (lf 950357387439915022) (lf 1777753) (lf 1777753)) (lf 17114783975) (lf 107214464712756)) (node (node (lf 11585104751532957843482) (lf 16107536496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8302034753247350751392) (lf 14966833214) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162371) (lf 1135012670153392192)))) (node (node (node (node (lf 1597587) (lf 1135020366734786638) (lf 1597587) (lf 1597587)) (node (lf 106115557138605) (lf 1117024660526923888) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990891) (lf 103364831576076) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 12147925139) (lf 589852) (lf 12147925139) (lf 12147925139)) (node (lf 12101532535098593321028) (lf 131955220676686) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9224444023324234301610) (lf 134153036365940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125)) (node (node (lf 10773348921001831055364) (lf 1144008873956327454) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079633) (lf 927853678659469384) (lf 16175079633) (lf 16175079633)) (node (lf 16443662515) (lf 15570108464) (lf 16443662515) (lf 16443662515)) (lf 3539327)) (node (node (lf 11289920815357093109794) (lf 918836583665713192) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1810635) (lf 950350791846445092) (lf 1810635) (lf 1810635)) (lf 8389615723) (lf 13087801408))) (node (node (node (lf 13624500363) (lf 1144037463741677664) (lf 13624500363) (lf 13624500363)) (node (lf 140200686117051) (lf 7600923348458071916596) (lf 140200686117051) (lf 140200686117051)) (node (lf 16443580645) (lf 103364025581588) (lf 16443580645) (lf 16443580645)) (lf 3260709)) (node (node (lf 118757994446996) (lf 954868679756480540) (lf 118757994446996) (lf 118757994446996)) (node (lf 44535388872717) (lf 138555109113976) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 15973220462) (lf 139104127590573) (lf 139104127590573)) (lf 3539291)) (node (node (lf 57727649128487) (lf 131951999451166) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704470204565) (lf 8855365009061525962828) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 1044949469739221048) (lf 136905641320661) (lf 136905641320661)) (lf 136352529055772)) (node (node (lf 64324987412517) (lf 131948912115752) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820749) (lf 116011094556710) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347548) (lf 16107044931))) (node (node (node (lf 1216014781350232070) (lf 1144001175226662940) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 106115691421857) (lf 112162668904506) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257831) (lf 11007164452) (lf 15638257831) (lf 15638257831)) (lf 3260721)) (node (node (lf 1279072873654468620) (lf 1117004865827602460) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8707854109071898132620) (lf 9298276008120105762874) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 1044925280483213348) (lf 17114734831) (lf 17114734831)) (lf 3178861)) (node (node (lf 8633913990596238000266) (lf 9150449838557864919070) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038938879508502) (lf 9372026969911710318676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9298276040563618382004) (lf 114362363281476) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 548904)) (node (node (lf 1098981675319574692) (lf 954862088592457780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778271) (lf 134154579509304) (lf 778271) (lf 778271)) (lf 2089087) (lf 954865386523361338))) (node (node (node (lf 14027071629) (lf 116559775957020) (lf 14027071629) (lf 14027071629)) (node (lf 46734143692805) (lf 139650862661696) (lf 46734143692805) (lf 46734143692805)) (node (lf 1117024664621465828) (lf 855781796473192498) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440961)) (node (node (lf 15100813471) (lf 1144050653250650140) (lf 15100813471) (lf 15100813471)) (node (lf 44535523156041) (lf 8265069192104676802624) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 8560226090190170095654) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)) (node (node (lf 16040419471) (lf 136350985551912) (lf 16040419471) (lf 16040419471)) (node (lf 6510288969) (lf 950349691261059092) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466164312) (lf 138551552737404)) (node (node (lf 105016045559963) (lf 102266124697658) (lf 105016045559963) (lf 105016045559963)) (node (lf 843877) (lf 1062963868517163088) (lf 843877) (lf 843877)) (lf 3252619) (lf 113262784528456)))) (node (node (node (node (lf 4630618117) (lf 1080980471888609364) (lf 4630618117) (lf 4630618117)) (node (lf 864795044787683500) (lf 105565196386356) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8929278100447367282850) (lf 12617613324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375389)) (node (node (lf 1237015) (lf 15033171996) (lf 1237015) (lf 1237015)) (node (lf 13893214411) (lf 123159530176596) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930637) (lf 936856485370658884) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 1026919682631049378) (lf 7527082316872943042590) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 679955) (lf 1008919572671742024) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 103366038847538) (lf 2007157) (lf 2007157)) (lf 13086556188)) (node (node (lf 133603213615283) (lf 1144016568389681192) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728715) (lf 116009483042852) (lf 1728715) (lf 1728715)) (lf 8523833403) (lf 13691805772))) (node (node (node (lf 42333143932933) (lf 1144052856904466556) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819325087) (lf 9150449850652492824628) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 104463537258516) (lf 15906676933) (lf 15906676933)) (lf 3211559)) (node (node (lf 3959676955) (lf 1135012667535654940) (lf 3959676955) (lf 3959676955)) (node (lf 100344237589254090412032012) (lf 8265006138411358617658) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368015970476) (lf 7674593222366639472676) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3440993)) (node (node (lf 57728185999397) (lf 7084387480700872769566) (lf 57728185999397) (lf 57728185999397)) (node (lf 9002984002601856041108) (lf 9298276018015710412876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028069) (lf 15972810808) (lf 139104933028069) (lf 139104933028069)) (lf 10603749406)) (node (node (lf 64325255864341) (lf 1080980466318344232) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241755165) (lf 14161330214) (lf 6241755165) (lf 6241755165)) (lf 14020088513050675347548) (lf 16643981379))) (node (node (node (lf 13892706443) (lf 4832165916) (lf 13892706443) (lf 13892706443)) (node (lf 106115624304800) (lf 131953878499386) (lf 106115624304800) (lf 106115624304800)) (node (lf 1908841) (lf 93469226172458) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 10551960965571011592206) (lf 1080977167783411740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 61028331806735) (lf 927847081589669952) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911055) (lf 114360215797796) (lf 16040911055) (lf 16040911055)) (lf 3285391)) (node (node (lf 130303739125901) (lf 1116979577060130846) (lf 130303739125901) (lf 130303739125901)) (node (lf 2023641) (lf 9372063005305799114848) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 8707908152260916215888) (lf 2023543) (lf 2023543)) (lf 102259078152232)) (node (node (lf 35737953542185) (lf 1144013272942362676) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826975) (lf 114361826435152) (lf 1826975) (lf 1826975)) (lf 14093884494345342271550) (lf 1144021520219095098))) (node (node (node (lf 3422724115) (lf 12080021532) (lf 3422724115) (lf 3422724115)) (node (lf 116561924366530) (lf 16107044936) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880548) (lf 104464342564920) (lf 136355549880548) (lf 136355549880548)) (lf 3547567)) (node (node (lf 15101075617) (lf 864777994169024542) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434569) (lf 8855392024062220468288) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 12617859114) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375485)) (node (node (lf 104465014505614) (lf 12482723880) (lf 104465014505614) (lf 104465014505614)) (node (lf 16711885013) (lf 950363984912433172) (lf 16711885013) (lf 16711885013)) (lf 13872496542763149099064) (lf 13087703092)) (node (node (lf 7010609527555859234970) (lf 1144016571477246010) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1099005866588143720) (lf 942183) (lf 942183)) (lf 3318163) (lf 136352529055816)))) (node (node (node (node (lf 2617368583) (lf 1144030862041055299) (lf 2617368583) (lf 2617368583)) (node (lf 1135012671898681516) (lf 116560312827956) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047258181) (lf 87970862792724) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 1302679) (lf 17046683676) (lf 1302679) (lf 1302679)) (node (lf 8634004080183119200394) (lf 139652204838996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873069) (lf 1062963872007028816) (lf 132507057873069) (lf 132507057873069)) (lf 3424597)) (node (node (lf 1324114368224616482) (lf 9371756724247253647390) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1728659) (lf 1117009263874179144) (lf 1728659) (lf 1728659)) (node (lf 68727597867109) (lf 104465550524466) (lf 68727597867109) (lf 68727597867109)) (lf 1597468)) (node (node (lf 1089970077883973778) (lf 954868679756480552) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1663131) (lf 1044951123033391140) (lf 1663131) (lf 1663131)) (lf 16980598971) (lf 14227767363))) (node (node (node (lf 9887797112474035109892) (lf 864777994168942620) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1144019871287689374) (lf 8855446060660679245876) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15369543845) (lf 129752305074196) (lf 15369543845) (lf 15369543845)) (lf 3195179)) (node (node (lf 12550627475) (lf 123151745351708) (lf 12550627475) (lf 12550627475)) (node (lf 130306155323595) (lf 7822347331036307374138) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929871) (lf 90163711967268) (lf 62129856929871) (lf 62129856929871)) (lf 3539297)) (node (node (lf 1342130966965346338) (lf 9297996769550045495326) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 729111) (lf 9298113889528636407886) (lf 729111) (lf 729111)) (node (lf 136905641205941) (lf 13960183888) (lf 136905641205941) (lf 136905641205941)) (lf 107212987498526)) (node (node (lf 134702859460787) (lf 1117024657037197352) (lf 134702859460787) (lf 134702859460787)) (node (lf 16980386013) (lf 1826864) (lf 16980386013) (lf 16980386013)) (lf 139104664395965) (lf 16912449603))) (node (node (node (lf 13892837519) (lf 131948911853596) (lf 13892837519) (lf 13892837519)) (node (lf 565315) (lf 12885491776) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 11409817642) (lf 66528037642281) (lf 66528037642281)) (lf 3309881)) (node (node (lf 8191075032088930599054) (lf 1117009263874179100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100949364644900102929465358) (lf 1135012667535720512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 91263223595046) (lf 62129856946281) (lf 62129856946281)) (lf 3506545)) (node (node (lf 130304812884109) (lf 9150512888952648220702) (lf 130304812884109) (lf 130304812884109)) (node (lf 2023623) (lf 116008006967310) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 130857453863016) (lf 16712130803) (lf 16712130803)) (lf 136352529055784)) (node (node (lf 1405189058262892584) (lf 13691617356) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1585320401457348696) (lf 1827004) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838) (lf 954868685058244672))) (node (node (node (lf 12013723795) (lf 927840484519739420) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 116561923440716) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 134151156957240) (lf 7315742763) (lf 7315742763)) (lf 3408201)) (node (node (lf 417827) (lf 1134993975837786142) (lf 417827) (lf 417827)) (node (lf 62128917192781) (lf 8855446067257749012544) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 114354578456624) (lf 132507057856721) (lf 132507057856721)) (lf 3506557)) (node (node (lf 130854635749518) (lf 13825065000) (lf 130854635749518) (lf 130854635749518)) (node (lf 2040025) (lf 14161182740) (lf 2040025) (lf 2040025)) (lf 136905708437736) (lf 1135014320561684532)) (node (node (lf 9224218816401005428890) (lf 139649520484424) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925349) (lf 1099008065611399276) (lf 1925349) (lf 1925349)) (lf 3195149) (lf 927853686511222860))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135019269370642508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103916399665325) (lf 1117009267364134996) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990887) (lf 16376291444) (lf 1990887) (lf 1990887)) (lf 3211535)) (node (node (lf 46731190509573) (lf 1144013269854748700) (lf 46731190509573) (lf 46731190509573)) (node (lf 12101460473106039095364) (lf 139651667968076) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16846282987) (lf 127555966599272) (lf 16846282987) (lf 16846282987)) (lf 3375437)) (node (node (lf 1351717) (lf 954857689606422558) (lf 1351717) (lf 1351717)) (node (lf 132506252353741) (lf 9298276011418640646208) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506990739664) (lf 1540144) (lf 132506990739664) (lf 132506990739664)) (lf 3441023)) (node (node (lf 167133284139057) (lf 16912449576) (lf 167133284139057) (lf 167133284139057)) (node (lf 1007643) (lf 134151156957267) (lf 1007643) (lf 1007643)) (lf 2056315) (lf 12885426211))) (node (node (node (lf 2885804043) (lf 1117015865977405536) (lf 2885804043) (lf 2885804043)) (node (lf 69823216705567) (lf 139650057355316) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 9932505108) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 1319061) (lf 105557948629020) (lf 1319061) (lf 1319061)) (node (lf 42336231399437) (lf 136355548954736) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 15570567272) (lf 139104396091597) (lf 139104396091597)) (lf 3359067)) (node (node (lf 31338833174565) (lf 113260301500446) (lf 31338833174565) (lf 31338833174565)) (node (lf 102762974726248130400632852) (lf 1144050653250650184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1540152) (lf 68727329169461) (lf 68727329169461)) (lf 116561319460892)) (node (node (lf 31339638579221) (lf 112155286896680) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321741) (lf 122606686961702) (lf 6510321741) (lf 6510321741)) (lf 16846250171) (lf 15033983072))) (node (node (node (lf 1171471) (lf 1008893184392282140) (lf 1171471) (lf 1171471)) (node (lf 175926223028272) (lf 9372080995515052818484) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 855774099891798052) (lf 16040927463) (lf 16040927463)) (lf 3178801)) (node (node (lf 1279038238836817932) (lf 927853678659469340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8707854109071898132676) (lf 9150593969139103825978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735783) (lf 97867541135396) (lf 140203907735783) (lf 140203907735783)) (lf 3178857)) (node (node (lf 15772000427) (lf 7822284265248361283614) (lf 15772000427) (lf 15772000427)) (node (lf 974919) (lf 9371954912317672259668) (lf 974919) (lf 974919)) (node (lf 134705544077493) (lf 134153170223166) (lf 134705544077493) (lf 134705544077493)) (lf 1144021518340046878)) (node (node (lf 134702859460757) (lf 837768498280611892) (lf 134702859460757) (lf 134702859460757)) (node (lf 794719) (lf 116011227922488) (lf 794719) (lf 794719)) (lf 1139548160517701820) (lf 17047249022))) (node (node (node (lf 14027071631) (lf 1409052) (lf 14027071631) (lf 14027071631)) (node (lf 1613893) (lf 131954281152576) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 130852622024752) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 12953329823) (lf 1135039055815114780) (lf 12953329823) (lf 12953329823)) (node (lf 8781650092566125265038) (lf 9150503900445091135552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856716849) (lf 1044926379994841126) (lf 62129856716849) (lf 62129856716849)) (lf 3408249)) (node (node (lf 1062952877763625100) (lf 9298275992726942973982) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510288981) (lf 1044951121556996110) (lf 6510288981) (lf 6510288981)) (lf 1144050661371822310) (lf 1409187)) (node (node (lf 11585104749883086422042) (lf 16644407416) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1013431976714764448) (lf 1044951125180874820) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3187075) (lf 1135014321366990912)))) (node (node (node (node (lf 106663500726410) (lf 1008922875703066708) (lf 106663500726410) (lf 106663500726410)) (node (lf 139101174472885) (lf 1144046258291196016) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925315) (lf 10738565132) (lf 1925315) (lf 1925315)) (lf 3227925)) (node (node (lf 14295408787) (lf 13690830876) (lf 14295408787) (lf 14295408787)) (node (lf 1663051) (lf 136353267253326) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1540256) (lf 1941613) (lf 1941613)) (lf 3359055)) (node (node (lf 10773348927598900822020) (lf 98966650126366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1080987069898670284) (lf 1008918473160097864) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16577880243) (lf 15838576688) (lf 16577880243) (lf 16577880243)) (lf 1597475)) (node (node (lf 11289920812058490978322) (lf 954865381221548072) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2056413) (lf 1004393987374891044) (lf 2056413) (lf 2056413)) (lf 8389615675) (lf 589859))) (node (node (node (lf 7453250302387237781643) (lf 1117024662070427760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953575583) (lf 7822284277342989189172) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 936830091722686484) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 1269787) (lf 1008911876090232860) (lf 1269787) (lf 1269787)) (node (lf 59928820162573) (lf 139654620758136) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 16375873652) (lf 130307497500845) (lf 130307497500845)) (lf 3318163)) (node (node (lf 57728185999399) (lf 136350046027806) (lf 57728185999399) (lf 57728185999399)) (node (lf 9003002018649834406084) (lf 9371900864724097204300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320629) (lf 13959299128) (lf 136905641320629) (lf 136905641320629)) (lf 138551552344092)) (node (node (lf 64324987412501) (lf 139646433034280) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369941) (lf 1062965521677123622) (lf 8389369941) (lf 8389369941)) (lf 1711436586065756268) (lf 16107724912))) (node (node (node (lf 1216014782356905994) (lf 327708) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 106115624304800) (lf 113262180548666) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911015) (lf 91270202982438) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 10478164980977407000588) (lf 1135019264605519900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8707854107422429315212) (lf 9372062984415078187066) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 11006312484) (lf 16175194319) (lf 16175194319)) (lf 3244397)) (node (node (lf 103915460059301) (lf 9298023791147809767454) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777875) (lf 9298276022413756923988) (lf 1777875) (lf 1777875)) (node (lf 9150688575524852891828) (lf 127556503011396) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1597480)) (node (node (lf 1098981675319574676) (lf 1008905284121002036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843423) (lf 1728568) (lf 1843423) (lf 1843423)) (lf 14093884496544902529118) (lf 954870335869190202))) (node (node (node (lf 1712289) (lf 131952938975260) (lf 1712289) (lf 1712289)) (node (lf 97926681115941660810297348) (lf 13825065032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582820) (lf 936846589766008882) (lf 131957033582820) (lf 131957033582820)) (lf 3473729)) (node (node (lf 1581217) (lf 1144052852273938460) (lf 1581217) (lf 1581217)) (node (lf 53331750412365) (lf 8855365002464456196160) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 103365501911082) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553)) (node (node (lf 12819161231) (lf 12080021544) (lf 12819161231) (lf 12819161231)) (node (lf 8120967257) (lf 950350790772703252) (lf 8120967257) (lf 8120967257)) (lf 13872496543863466164280) (lf 139649520787582)) (node (node (lf 103916399648939) (lf 1008908582655885370) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 13959323728) (lf 876645) (lf 876645)) (lf 3260675) (lf 116561319460936)))) (node (node (node (node (lf 4630683653) (lf 1117009268907638868) (lf 4630683653) (lf 4630683653)) (node (lf 1135012671898730676) (lf 12080185396) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 134149814779916) (lf 1876069) (lf 1876069)) (lf 3391773)) (node (node (lf 2080563219) (lf 16107044892) (lf 2080563219) (lf 2080563219)) (node (lf 15772262603) (lf 131955623329876) (lf 15772262603) (lf 15772262603)) (node (lf 13429788193594314408036) (lf 1062957274937262148) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127)) (node (node (lf 125355869642914) (lf 7822230222052832739358) (lf 125355869642914) (lf 125355869642914)) (node (lf 1745107) (lf 1080977167783411784) (lf 1745107) (lf 1745107)) (node (lf 68727597867123) (lf 936846584397103154) (lf 68727597867123) (lf 68727597867123)) (lf 13087637532)) (node (node (lf 133602810945683) (lf 105557948629032) (lf 133602810945683) (lf 133602810945683)) (node (lf 2056403) (lf 122606552809508) (lf 2056403) (lf 2056403)) (lf 17114833147) (lf 13826023502))) (node (node (node (lf 1206980094170578948) (lf 86864103194652) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 17114325179) (lf 9298023803242437673012) (lf 17114325179) (lf 17114325179)) (node (lf 15906676901) (lf 107762072190996) (lf 15906676901) (lf 15906676901)) (lf 3227943)) (node (node (lf 10671579283) (lf 1144019866924613660) (lf 10671579283) (lf 10671579283)) (node (lf 100344827885064449117683724) (lf 9371810782835944980538) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 8560036937906308562980) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473761)) (node (node (lf 57728186064937) (lf 7822257243650597011486) (lf 57728186064937) (lf 57728186064937)) (node (lf 729171) (lf 9372081008709192351820) (lf 729171) (lf 729171)) (node (lf 139104933028053) (lf 16375513144) (lf 139104933028053) (lf 139104933028053)) (lf 13087522846)) (node (node (lf 64324987297813) (lf 1144030862041055272) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369885) (lf 93464058789930) (lf 8389369885) (lf 8389369885)) (lf 1711436585663037532) (lf 16644595832))) (node (node (node (lf 1302671) (lf 112155286634524) (lf 1302671) (lf 1302671)) (node (lf 12953567392) (lf 136351925076026) (lf 12953567392) (lf 12953567392)) (node (lf 57731273269289) (lf 801734202898137130) (lf 57731273269289) (lf 57731273269289)) (lf 3309875)) (node (node (lf 10551960982613777399830) (lf 1117005965339246620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 61028197556239) (lf 1008911876090298432) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718415) (lf 127554355527716) (lf 17114718415) (lf 17114718415)) (lf 3375473)) (node (node (lf 103915460010125) (lf 1144001175227007006) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777815) (lf 9372081019704308629600) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 127557308317776) (lf 8523817079) (lf 8523817079)) (lf 105564055535656)) (node (node (lf 66524816023605) (lf 12483657786) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 127557510332520) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718) (lf 107215269199936))) (node (node (node (lf 10134659219) (lf 864790088797028380) (lf 10134659219) (lf 10134659219)) (node (lf 125358017388738) (lf 16643981384) (lf 125358017388738) (lf 125358017388738)) (node (lf 1925227) (lf 114359947362360) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 303139) (lf 86866250760222) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 9150539929242110165056) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 114360618450986) (lf 132507192107241) (lf 132507192107241)) (lf 3391869)) (node (node (lf 130854635782310) (lf 12885426216) (lf 130854635782310) (lf 130854635782310)) (node (lf 1777877) (lf 1062965520469164052) (lf 1777877) (lf 1777877)) (lf 136905775554793) (lf 864790095440904244)) (node (node (lf 9224227824150620029098) (lf 116559775957064) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 15570985064) (lf 942187) (lf 942187)) (lf 3350935) (lf 138551552344136)))) (node (node (node (node (lf 1138699) (lf 1144030866671910996) (lf 1138699) (lf 1138699)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 10738630676) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 10671546515) (lf 864793387331960860) (lf 10671546515) (lf 10671546515)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 13959954512) (lf 139104127639725) (lf 139104127639725)) (lf 3473749)) (node (node (lf 10847144904496058220550) (lf 102265185058846) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1744981) (lf 1144030862041055304) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 130853829984306) (lf 68727597867093) (lf 68727597867093)) (lf 105564055535644)) (node (node (lf 8929061900174174208146) (lf 1008911876090232872) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2056347) (lf 1062965521542905892) (lf 2056347) (lf 2056347)) (lf 17114816755) (lf 14228676692))) (node (node (node (lf 1207006483456303108) (lf 86866250678300) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1581121) (lf 9371954894725486215220) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 130851816718356) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 12550627467) (lf 131948912115740) (lf 12550627467) (lf 12550627467)) (node (lf 130305886871749) (lf 8265096210403906191418) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897103) (lf 936838887815643172) (lf 62129856897103) (lf 62129856897103)) (lf 3162467)) (node (node (lf 1342130965958639626) (lf 9371783745845017919518) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 680007) (lf 9371900865823608832078) (lf 680007) (lf 680007)) (node (lf 136905641074869) (lf 15570796648) (lf 136905641074869) (lf 136905641074869)) (lf 918841536971112478)) (node (node (lf 134702322573477) (lf 1135039055815114792) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832804045) (lf 950363986925699122) (lf 14832804045) (lf 14832804045)) (lf 139104127525053) (lf 16913031292))) (node (node (node (lf 1171597) (lf 136347495235612) (lf 1171597) (lf 1171597)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 12617777200) (lf 62129453998121) (lf 62129453998121)) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 1135023662652096540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100949364644900102929432590) (lf 1144019866924679232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946257) (lf 936839987327270950) (lf 62129856946257) (lf 62129856946257)) (lf 3228021)) (node (node (lf 846771849111306380) (lf 9150539910550412492830) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1630359) (lf 950340894765252622) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 134155988795496) (lf 17114800375) (lf 17114800375)) (lf 139646432772131)) (node (node (lf 1531963) (lf 13825835086) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348688) (lf 1062965523287736382) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555359906676926) (lf 954870336271843392))) (node (node (node (lf 12013756563) (lf 1008905279020367900) (lf 12013756563) (lf 12013756563)) (node (lf 5302198343) (lf 123158993305676) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 1310776) (lf 7449960491) (lf 7449960491)) (lf 3424585)) (node (node (lf 1351843) (lf 1144001175226744862) (lf 1351843) (lf 1351843)) (node (lf 62128917192777) (lf 9371954901322555981888) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990184) (lf 127550328602672) (lf 132507124990184) (lf 132507124990184)) (lf 3539325)) (node (node (lf 62126769446953) (lf 14227767336) (lf 62126769446953) (lf 62126769446953)) (node (lf 761931) (lf 14966489108) (lf 761931) (lf 761931)) (lf 136905708437720) (lf 1144013272338382900)) (node (node (lf 9224227823600260169882) (lf 1117004869317623884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 15839420524) (lf 1990885) (lf 1990885)) (lf 3244301) (lf 954875284275494988))))) (node (node (node (node (node (lf 1204363) (lf 1144026468625399884) (lf 1204363) (lf 1204363)) (node (lf 139100906021045) (lf 1117015864433901664) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892547) (lf 16376389748) (lf 1892547) (lf 1892547)) (lf 3244303)) (node (node (lf 46732801187861) (lf 12482723868) (lf 46732801187861) (lf 46732801187861)) (node (lf 12101532535098123534404) (lf 116562057658446) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943819) (lf 129754989854828) (lf 16040943819) (lf 16040943819)) (lf 3391821)) (node (node (lf 10773132748219717271556) (lf 1080958479173025822) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15101206733) (lf 9372062987713613070400) (lf 15101206733) (lf 15101206733)) (node (lf 7852679219) (lf 1044949469739221040) (lf 7852679219) (lf 7852679219)) (lf 3473791)) (node (node (lf 1466419) (lf 17046683688) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 1310803) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523849851) (lf 12886237248))) (node (node (node (lf 5033517067) (lf 1135030264486920288) (lf 5033517067) (lf 5033517067)) (node (lf 12953575611) (lf 9150422829054728552500) (lf 12953575611) (lf 12953575611)) (node (lf 6778560549) (lf 7674647256766074994708) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 1777813) (lf 918839882200645660) (lf 1777813) (lf 1777813)) (node (lf 59928551710733) (lf 138554572243056) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 1071986464424575084) (lf 139104396091565) (lf 139104396091565)) (lf 3391835)) (node (node (lf 57727112241189) (lf 116558836432926) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726246480931749908) (lf 1144052852273938504) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434528969722038816768052) (lf 936856480001851448) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 123158389325852)) (node (node (lf 64325255864371) (lf 113254932742184) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389402717) (lf 116009617260582) (lf 8389402717) (lf 8389402717)) (lf 9372081034555501134010) (lf 16107044899))) (node (node (node (lf 43432789794827) (lf 1080950779503951900) (lf 43432789794827) (lf 43432789794827)) (node (lf 1441187619047669808) (lf 105565599039546) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 936838893184614436) (lf 16577798375) (lf 16577798375)) (lf 3211569)) (node (node (lf 10478164980977407000588) (lf 954875276826345500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8117504253868195217548) (lf 9298167921729048674362) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 103365099323428) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 12550758539) (lf 8265006123018195828766) (lf 12550758539) (lf 12550758539)) (node (lf 581655) (lf 9150666041026793046100) (lf 581655) (lf 581655)) (node (lf 9298276040563618513108) (lf 8560226106682844512324) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 327715)) (node (node (lf 134702322458773) (lf 98967589814324) (lf 134702322458773) (lf 134702322458773)) (node (lf 778319) (lf 127557509644344) (lf 778319) (lf 778319)) (lf 9335178535360133824700) (lf 107214866546746))) (node (node (node (lf 1319053) (lf 11543314460) (lf 1319053) (lf 1319053)) (node (lf 46734412161093) (lf 136352327729216) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803301) (lf 1310768) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 15100813471) (lf 1144046255204073500) (lf 15100813471) (lf 15100813471)) (node (lf 8781650092016033906830) (lf 9298077853035035983936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 11140530214) (lf 62129722695729) (lf 62129722695729)) (lf 3424633)) (node (node (lf 16040419495) (lf 9372080983420424912926) (lf 16040419495) (lf 16040419495)) (node (lf 5973385289) (lf 1062965520066510862) (lf 5973385289) (lf 5973385289)) (lf 2039929) (lf 1597612)) (node (node (lf 105016045559987) (lf 16912842876) (lf 105016045559987) (lf 105016045559987)) (node (lf 1013431976714698912) (lf 13154017348) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195139) (lf 1144021520621748288)))) (node (node (node (node (lf 1409392645) (lf 1008922877850550356) (lf 1409392645) (lf 1409392645)) (node (lf 139101174472877) (lf 1144050656337707128) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 14295670933) (lf 13825064988) (lf 14295670933) (lf 14295670933)) (node (lf 5302231115) (lf 138552290541646) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 936853186835775550) (lf 68726792478797) (lf 68726792478797)) (lf 3408207)) (node (node (lf 125906229502117) (lf 6862999530218191224862) (lf 125906229502117) (lf 125906229502117)) (node (lf 696403) (lf 1080976068271767624) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 15972810800) (lf 16846315699) (lf 16846315699)) (lf 107212987154460)) (node (node (lf 92487031319405306755432466) (lf 1080966172666970152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810587) (lf 90165523906596) (lf 1810587) (lf 1810587)) (lf 8523833459) (lf 589891))) (node (node (node (lf 1155085) (lf 1135039060579942512) (lf 1155085) (lf 1155085)) (node (lf 17114341567) (lf 8265006135112823734324) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 9932570644) (lf 15638241445) (lf 15638241445)) (lf 3326245)) (node (node (lf 2080612379) (lf 1080969471201902620) (lf 2080612379) (lf 2080612379)) (node (lf 59928551661581) (lf 139654889193596) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 747687701318516772) (lf 139104127393965) (lf 139104127393965)) (lf 3375457)) (node (node (lf 31339370061861) (lf 138549069316126) (lf 31339370061861) (lf 31339370061861)) (node (lf 8117540287063797563540) (lf 8855446073854818779212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 15570108472) (lf 139104664576213) (lf 139104664576213)) (lf 139651063988252)) (node (node (lf 31339638464533) (lf 1080976068271767592) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820701) (lf 1071972720931880998) (lf 6241820701) (lf 6241820701)) (lf 1711436586065756252) (lf 16643981347))) (node (node (node (lf 10671480971) (lf 102258474024988) (lf 10671480971) (lf 10671480971)) (node (lf 12953567420) (lf 116560715481146) (lf 12953567420) (lf 12953567420)) (node (lf 16577781927) (lf 1044926383753330726) (lf 16577781927) (lf 16577781927)) (lf 3195187)) (node (node (lf 1279072873654419468) (lf 1144026463994478620) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8707854109071898083468) (lf 9372080998813587701818) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 12617809956) (lf 17114718443) (lf 17114718443)) (lf 3309933)) (node (node (lf 130303739125925) (lf 9371810767442782191646) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827033) (lf 9298240000213807661152) (lf 1827033) (lf 1827033)) (node (lf 9298262528114529304756) (lf 129755526299716) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 102258474024995)) (node (node (lf 1098977826827436180) (lf 1080962878159061044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827023) (lf 1826872) (lf 1827023) (lf 1827023)) (lf 14093884496544902398014) (lf 1008908582051905594))) (node (node (node (lf 114359947870348) (lf 136350985551900) (lf 114359947870348) (lf 114359947870348)) (node (lf 97926681115943859833552900) (lf 14227767368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355080093924) (lf 11946688562) (lf 136355080093924) (lf 136355080093924)) (lf 3506497)) (node (node (lf 1843361) (lf 10603528222) (lf 1843361) (lf 1843361)) (node (lf 62127843434573) (lf 9150512907644345892928) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 97867943788586) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3187075)) (node (node (lf 16040583335) (lf 837768490630152232) (lf 16040583335) (lf 16040583335)) (node (lf 8120901705) (lf 116008409301012) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466033208) (lf 139651064365182)) (node (node (lf 103916399648923) (lf 1080966176693944378) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 14966980688) (lf 942181) (lf 942181)) (lf 3285391) (lf 123158389325896)))) (node (node (node (node (lf 4630814725) (lf 1135023667417153620) (lf 4630814725) (lf 4630814725)) (node (lf 1135012671898730668) (lf 112162266251316) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315726437) (lf 103363622862862) (lf 7315726437) (lf 7315726437)) (lf 3440925)) (node (node (lf 2080563207) (lf 16643981340) (lf 2080563207) (lf 2080563207)) (node (lf 13758980235) (lf 136353669906516) (lf 13758980235) (lf 13758980235)) (node (lf 13429734148749317144652) (lf 13154648132) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375445)) (node (node (lf 125356406513826) (lf 8264952079822667284510) (lf 125356406513826) (lf 125356406513826)) (node (lf 1728707) (lf 1008922871206674504) (lf 1728707) (lf 1728707)) (node (lf 68727329415253) (lf 11945836594) (lf 68727329415253) (lf 68727329415253)) (lf 107214463729692)) (node (node (lf 837768498751226002) (lf 918839882200645672) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728667) (lf 116011094540324) (lf 1728667) (lf 1728667)) (lf 16980599027) (lf 14227767331))) (node (node (node (lf 1207006482449645572) (lf 810734797835190300) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 140200551866527) (lf 8855392017465150701620) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547845) (lf 114359142055956) (lf 16443547845) (lf 16443547845)) (lf 3260711)) (node (node (lf 10671579275) (lf 112155286896668) (lf 10671579275) (lf 10671579275)) (node (lf 100344827939109294114947084) (lf 954865381221662778) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 91270471270436) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490145)) (node (node (lf 1400875) (lf 8264979101420431556638) (lf 1400875) (lf 1400875)) (node (lf 729159) (lf 8265096221399022469198) (lf 729159) (lf 729159)) (node (lf 139104933028021) (lf 12752224318) (lf 139104933028021) (lf 139104933028021)) (lf 837759151492251678)) (node (node (lf 11363716797751741530148) (lf 1135030259721961512) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101305045) (lf 14161362986) (lf 15101305045) (lf 15101305045)) (lf 139105067180221) (lf 16912449571))) (node (node (node (lf 13892837519) (lf 113254932480028) (lf 13892837519) (lf 13892837519)) (node (lf 12953551008) (lf 138550948364346) (lf 12953551008) (lf 12953551008)) (node (lf 66528037642341) (lf 103365502828586) (lf 66528037642341) (lf 66528037642341)) (lf 3391797)) (node (node (lf 10551960982613777399822) (lf 1135020364117164060) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100949364644900102929465414) (lf 1080969471201968192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017742) (lf 130852890460196) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3457393)) (node (node (lf 130304812884133) (lf 9150503881753393463326) (lf 130304812884133) (lf 130304812884133)) (node (lf 2023635) (lf 9298276037806919712880) (lf 2023635) (lf 2023635)) (node (lf 8523800691) (lf 130855843250256) (lf 8523800691) (lf 8523800691)) (lf 123156241842216)) (node (node (lf 66524279119913) (lf 12886310976) (lf 66524279119913) (lf 66524279119913)) (node (lf 12986944728738600517712) (lf 130856045215854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383) (lf 918841539252813888))) (node (node (node (lf 10403094675) (lf 98960878764060) (lf 10403094675) (lf 10403094675)) (node (lf 125358554259650) (lf 16912449608) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449976939) (lf 127554087092280) (lf 7449976939) (lf 7449976939)) (lf 3260741)) (node (node (lf 319523) (lf 1080950779504033822) (lf 319523) (lf 319523)) (node (lf 53331750395977) (lf 9298113881832055013440) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 134151828045866) (lf 132507192107217) (lf 132507192107217)) (lf 3416479)) (node (node (lf 130853293572238) (lf 589864) (lf 130853293572238) (lf 130853293572238)) (node (lf 16711950553) (lf 1071972719723921428) (lf 16711950553) (lf 16711950553)) (lf 136905641238745) (lf 954870335466537012)) (node (node (lf 9224227824150620029082) (lf 123156845822024) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 15571083368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795) (lf 139648916504648)))) (node (node (node (node (lf 1006739467) (lf 1080987063388209187) (lf 1006739467) (lf 1006739467)) (node (lf 35738356244511) (lf 131953475846196) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852630117) (lf 7674584206371291693076) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 10805764245) (lf 102259413696540) (lf 10805764245) (lf 10805764245)) (node (lf 59928820162635) (lf 136354475212896) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900154029) (lf 1062977066146562152) (lf 130307900154029) (lf 130307900154029)) (lf 3490133)) (node (node (lf 10847144904496058220550) (lf 105563719991326) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 64327135043605) (lf 1080987063388209224) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 134152364916786) (lf 68727597867061) (lf 68727597867061)) (lf 107215269134364)) (node (node (lf 1089973376418857106) (lf 1080969471201902632) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956932425629850) (lf 1071972720797663268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816747) (lf 15033172003))) (node (node (node (lf 11610988683) (lf 918821190502694940) (lf 11610988683) (lf 11610988683)) (node (lf 35738356228145) (lf 9150666023434607001652) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449944167) (lf 134150351650836) (lf 7449944167) (lf 7449944167)) (lf 3260715)) (node (node (lf 837756402512576650) (lf 136347495497756) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713566560397) (lf 8855392020763685584954) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 1044925280483147812) (lf 69826572574799) (lf 69826572574799)) (lf 3228003)) (node (node (lf 10994736881380117200906) (lf 864777994706092062) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 974931) (lf 8855446074954330406990) (lf 974931) (lf 974931)) (node (lf 139104664461525) (lf 15839232108) (lf 139104664461525) (lf 139104664461525)) (lf 954870333990141982)) (node (node (lf 134702322573461) (lf 1144046255204073512) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353237) (lf 14161428530) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703836) (lf 17046683683))) (node (node (node (lf 10805698701) (lf 138546786926620) (lf 10805698701) (lf 10805698701)) (node (lf 1614019) (lf 113262583201856) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 114359947362352) (lf 66527500509225) (lf 66527500509225)) (lf 3391803)) (node (node (lf 8191210140627843072142) (lf 1080987063388209180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8781650092566125297862) (lf 7600977398250670227520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 1044926379994775590) (lf 62129856946225) (lf 62129856946225)) (lf 3277173)) (node (node (lf 1062952877763674276) (lf 9298113863140357341214) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2023575) (lf 950349690858405902) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 130857722298476) (lf 16712130791) (lf 16712130791)) (lf 139646432993320)) (node (node (lf 34638576115755) (lf 14228488276) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315920) (lf 1071972722542493758) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148553160883421374) (lf 1008911880586788928))) (node (node (node (lf 7748434236364146507923) (lf 1080962874132037660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6912860231) (lf 131955086458956) (lf 6912860231) (lf 6912860231)) (node (lf 16040960235) (lf 104466222415934) (lf 16040960235) (lf 16040960235)) (lf 3457353)) (node (node (lf 1368227) (lf 810742501530304542) (lf 1368227) (lf 1368227)) (node (lf 14027448525) (lf 9150666030031676768320) (lf 14027448525) (lf 14027448525)) (node (lf 1085498367919587536) (lf 458800) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3359103)) (node (node (lf 167130062790696) (lf 15033172008) (lf 167130062790696) (lf 167130062790696)) (node (lf 1007709) (lf 12617777235) (lf 1007709) (lf 1007709)) (lf 1121531563521933528) (lf 1144021519816441908)) (node (node (lf 106115557187765) (lf 1144026467081896012) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876163) (lf 1099009165123027054) (lf 1876163) (lf 1876163)) (lf 3293453) (lf 1008918479804039244))))))
set_option maxRecDepth 524288 in
private def p26169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99c1904ead899e3aae2b0856308253aa6718824686630dd41984ea78ce619c2349c6d90d253a962528ea386120b2a750c5950bb53a7e2a183bf0b853a7628f856e9d37083412b4e9986da0ea41ed4e978b9e38bc1ed4e9586160f9a6b4c3d3046e35a2749c08f06613a461b784590ae10f5e1b582fd07ad3a3e18c839e9d1b0c0c1724e8b868a0a22744c3b9060a0f82743c4671d0a104a73ac2031ce93a1624c85990b7d380621781129baf02bc2c382250192375c7004e838192375c37f422987a608a46b44e81877e0cc2727c6670cde1c0435c861d0d6e393c06a4dc9862a3722311c6730c4539fe1dc830707c539f61ce85c29cf7157c2ad84129cf31c047004e778dee1bd42d84e758b36170a739c6670cde1c0435c861d0d6e03541c083da9bc3378406a4ddd9bba1bfa738c3d31cdf08cc6ea4e6d87a208c406e839d0bb538e671c861c9cd7167c2ce84129cd30c642ce85109ccf0c541de83309ccb0c541984e63874e0f1433386af0de609141ee84e90b610cb618a832c9cc31ae435b4e5f80f2065a72ec0b10191396e10e82449cb30f4411c8e578996177a6f8c4671be1395630e8e538e02394633382449c9f0cec1ed4e4d9a32333c0d18d249c9714ac29c8e49899e13442094e478a5a14ec2094e458996176271fc55d07a214a429985951c7d37e61878df89c8710ac2a74e418b1a16ba71fc5d91c7b130426284129c770dec0554e37879238da71cc7010d5d38061e48e009c6f0f6c35787011c03187437f8e009c430f247104e03876a380a713c3cd1c4d02de05b804f01b538d66b38e33848638c635b86b90cdd38be3578e2d8e021bfa715c0871c1938a63578d669c07088c7014e138192384c30c4e2786e60edc1f24e258b9e1bfc38086670485388e11183cb1c430e9c6ed8e070dea0ce437b86b107b5387e1e68dfa9c3b1bdc37a4e1b8796087c05980d49c331be434d83249c2f1ac46b34e158d3e384e35c86fb0b5d384614586998d3219ee37b867a9c1f16bc6bf8d669bef0dec6fb469b8dd21a6a706c3af1c130c3c7044e0b842e14dc1094e0986ca0c946c48d669c0f0f242c38ddb0b9e381637a86f70e05380e1e485871bb61bd437b861f0e06380606a83490b9d37fe11a85da9bfb16842ae83d10456176a6fdc3771bcd37e6192869b0dd2185c0644df781ca026c0554df5888a17626f9c5af07b635fe6bf86f49be315741e884650826167c26085d89bdf0c5429c8487082537b629485330825188635c86209bd736040644de98dee18526f3c3bb07c937962b78de38d6e1ae43764de18486377e30e8ddd8e02199a6edc5870b5d376630e8dd78e02184a6eac09b1ad1365e1e68d969ba7157429e810b86e615f200bc0170215113e228844f06c1374607f84510241373e0a284129b9b050410d4dcb8c9a18926cec29d092d12d62dc8431096918c60818d9c87d710dc2a4411d88fa372a084c01b01ea18c408e83eb07e204246e38dca8c6303d431886330dde1bc4312863b02120fb46e54d9d80f206fc6ce4dcb804a04f26e4c3b70661371e6c68624892b136c24a45c989b617226e2c0210075370e12d831f04d9370610f890c8303189c31c81809acb040c6b2449588ee12526dfc01f006936f6215846c8b070cac048457b8af60d4c2c145fb817a02ec00645e38de217ea221c5e30009046e07b8443023536ee07b818a8bcf179c0024db9887e1b7627184608d9b1b7437086cc84df096c212831f04dd183630686e10bf90b0e16182bd073d1936377864c9b6f0e641654db58ca21b8431e45c988ee10fc24a83f70d961bbc35e45c18b820e342e4427984be09e236fc44508d919de33b86d30dbd17ae010813d0c7a17ac328818c8bcb11ec07c85e48da317ec31cc6f10c8d179601082af092e1b2c2f28639027917d62fa86d09b671bbc3184db181fa10ec08b4daf8d96125a31ac5eb0c691b0e6d7847b0c860fdc2fa86c29b5f11ec09d4dad896212062408483073d191631886ef0c8936ae28585489b53008409c4da78c66194e378863a831301cc0c445ef8bde194a6d2c64d0dde19622fccd8d0bf1368e12f843b04e9368612f843b04ed184607b811a8be702242f986109b1b1bbc31c464f8de2193a167c0fb025a3634001818c85930b3c1c582c89b3f00ec367c6cf0bff1ab42ff4d9d8a1606726cdc0fd087604526ccc6cd0c531b8431446bf8bd61afc1fb4d97876e0dc41f144b782b612ce25983fb096d3656380861c9aa710b423449bd886616fa4ddc50b037a15324b5c2f908b2354a4a8c96b08ba27e247cc9bd137614744d9402b80560e7a47ac5550ae2091c37386e90cd511ce23988f512a6116c4a848f78dd619fe36c867e88e711cc47c845911ed11ce22e845f12c511c623983f908e1364e1e6837707c936462d285a30825363e05b800c9b1b110408f4d8b84be0cac21b8278890f121c242839e9b131ac46c3c6f70d31361605b802c9b071a6c37486169b0318546bfc6f70d6135f654e849315411a5614782b28bef17dc34a434386920d0c2e74d7b828205e26bcc59b028208240fc4d778b4217726bac59b0b8d35ce2e786210d721c220fac0b103c107ce0fa839d03e535c604e80b501c135be21584689adb07541214d6b893a12ac2094d69817203726b3c3c506ca0e8c1ed4d6580f2066a6b1c0f50215) (q (ReplayFast.packedGroup 6 0x28244f5817d1a0927ae1a789e2939f14dc2be46ff93ae3a4c1a785090dfe3c544f0461d88b6187237fc9691e060ea41e283d10dfe1c2c4838a0b049219bc35c86b707ae27e2483c3c51db91c2e1e2817d14163a6435b86b90cde090c10e821f120e026c0718f2c8dff0f144f88eeb13dd19c60408e648a13275c74989690a1219c41bd837913d919c62848f0713c1185604080aa8b33087c6f0833b0c39150e22f85708a130d3c4eb8e9312d2150c1bd83751d76142450781d90c29150e4eb834f1d2625a44f581d313aa16642a189e90a130f142c982210a120ce41b285cf14061bfc0be8e528b330f144e789d302fa164c1108509048a0ce433885cf0ce61c2a2cbc5990b2e104a30ac3c506da3a6435b86b90cde1bb44f98615049205f450649f393de27cc22d85550ae127ae1d489d7078a0d3c749896913d6185450689f513f527ae1d483c513de27ac4fac17d1db60f5a1a7c34f06f627d233ec6e90cf9382e78b857a93eb0d3c7a189f49413382c2be4615844218524fac9691d26275c4fa8a0913c127d64ea8e4503a627d428489e893eb0d941b589f50a86271a722c9d51c8a18544f44e45844227a230ac5930a1217ae19c8e24869f275c74989690c2a0d3c1a985eb0b2a39124fbc6bb1cba186e339861a8bd70d8c1bc89ed078a17ac75d49ed93da27da75dcf4713d5185675d83d11dce18527a5c5950ed918564b48e9313ae18544f04f49838a02aa75dc9691d26275c30a8f4913f227ec4f581d9140f0f2475d49ed940e27b27a4c9691d26275c7a48a09140d3aee2c98eba9e9327b4504c3cd07760c2c1f04a07940e282422f836f03b215542c982210ae21b8c78ec70107921bfc2e74ef7879a379a30ac3c50c2a0f442ca8f1d13f2076474c86b70d7219bc77b82429e3b0f141b5876d0aa627940ec8e9908be3d123b6c3d11c89185630a89f913f627ac1b685088c2b0f141b58f470bd71424507876f0eda076474c86b70d7219bc121821f1e6e242a284c0b107520f142c9822107b61abc35886b70e021bdc35c865d0dfe185433781e103c6173c2e88e5d01963c7407d80730a1211f42f546518dc219427a3c36b078a27c44f981d91d32117c2aa8f459bc615c27a1c5951e830f442ae8e449e7f0ea42c98f3d8162089471bce371e770cec19c86389e7314dc2bd4f3781c6026c1e9805501b6363e05a8d8e9e6b026c1e9838f00aa036a799c3750a853cc61e9838f04720372191c30f06453cbe1e983bb06f2039c1f24f2d80aa037a795c96902fa278a6fdc3cd01de37ea6efc3cb1bbd18761e582470cce19ac38086e90c3a1b9c06a83490ae13c8e6f486689d273a4c78ac3791e0f0f34773c3bb1e0d3b8613e82889d030dcc7404e939d2627826fcc3af1bf13a4e78a8ee106ca25a477389d71e463cac1bd89c31d26277a795c5370a6a272a770cf151dce275c77089689e4b160422483609dc30dec7918f250b36270c1038e9313be3b844f48f298aba15f2770c3a907961d943b38ee113c60f6c35986e90cfa1adc35c86db0d5e1c0437f861d02fa02bc11180d501ae0d1c1a480450ba612e425f89dd079e3cac794835b05ce0e2c2e3848d09e611744ec4f298eca1d9c77089e30afe114c7944f2b85fa2762794c4f3091a171c1e089db13b23c9e13382829e4b14dc4e14f239e46166c4f482351dd13c8e1d480af0796088c7278f1c9e43021c0644f1f810e37e278acf1513c117c600286ad0be13c662cd8f189e2b3c544f245438a863a4a78ec1d304853b2626784d11d910cc618a83bf06613c6e11182429e2b275c77383cb1d321adc35c86ed0b3625a478a8f1b07a207641b689e302fa116c7548571043a154c2ed4f1b83b2278c4f4817d04463aa278acee713ae25a41e58e990d6e1ae4376836d0b363c544f48f19846a3c0277bc21d1ded3c5e27a85c09e2b07642aa85711e27117c4ec4f1183b231f2787c6b10dee18540654f0d840e323236cc571097e1b64375469f8d721a7a785c47119493c261e683791e0f03bc1f2468d8e021a32782c59b040e14dc2e14f0383b22792737c3cd01ce39ba780c3d11ded3bfe1c2837f01913bf60d680c89d030c547404efb861e0da40438521075e0c9277cc3c51d3238c46b64ef78996177236cc4f10daf1b6436b4ef586aa0d7c2be4ef3878212942df4ef18abe3bbe23285789ddb0f042df4eeb9d3205f476d4ea9878a3aa2774c3d10aba176a773cee312013b9604080ad01913b862e08ee10af93a0629a8e809dc708cc76c4e93862a0efc7494edf81360f4c07180db0156013c76f4ee18942126473d4edf8116003276ece991db71adc35c866f04913b661e980e31ba93b5e75382469d533aa474c4de18796378276ac3151d253b0e6ed856f1d861bd2769ce1d0cd118e61e486389da33ad42b74e2587923892767c5871d9b147c7584ecb85260e7a764c53f0a5e104a763c36d1ace14846f24e97878a0e9c2c38e969d8b021c1d785211bf1322625f8c889d871bdc3724e138a3e384a760c6190d721bea6b9c58d0c77147c2d746399ae603520bfc63b0c7205fa75fc37501553a861e88ea09d7b0c3c28e83249d7715541108e249bbf03546ef82469d7337741224eb7810203226f5c3c51bd63a6274ac3cd1d293ad66c386e49d6715547034eb1878a0db41d38df28cbf1bdc32f4eaf861e) (ReplayFast.packedGroup 6 0x3ca42c0859f0b3a3f96222842b08253f8e05982250b2638da7f0c5550add3f7e218847f08253f7611785da9fb705240fc4fd99c3a0eb42d74fd7892621a27eac32d0b7e3f4e219827493e3021c4f84fd188b20dbc147827d097e0b5c7e486909f9f02bc06a4fcd8de616aa7e5c58d0d053de634887051ef13f2633e82889f2b36543468f9501a53f1e21b82789f8b198c37e4df986d214746fc4fc386d227ba7e0ca0b1f7f36041ed4fbd9cc20f6a7ddc3bf0a6a3eaa7dcc6a70add3ede2d085e09f6b165c2df4fb38d4e19f47274fb18df639841ee4e9389423a4a7d7c28f0d05141625283090a093eb61af80aa9f570dec7434fa984fa383a7d3c3a306ca0bdc1338f529f4b09dc21982ca9f47013c0704daf8b36081c2e343f787ee36ba7d0c55d0b0119ce26686729f3f38e41ec4f9d8b2a3e6e2ae85d89f3310ec13c4f978d261ad27cac34705b13e4e1768e0e9f2308742ed4f8f843a12e42f04f8d89a2133c6f64f8b84ca144c1964e1184ce0eac70883229f133b441924f87899617827c2c02f05993dfe2aa8f7e9f0716842ed4f81869215ba7bfc4bf0b993df61ad85809ef73bec2908ed09ef30b5c7bbc3830b993dd61c285ce9ee7051c0fc4f718b0e3dbe2aa85cc9edb02e407046998d320c827b5c5931ed315542e746718a2619c27b3c5551d2d3d9613e82d89ec70a541cf4f6186ee0fa27afc05905c53d761d1851d1ace3d6e6c483209eb30ea41ed80af0d5e36540694f579c5e0f6a7aac3a30a423c7a7a9c3231b0e3d4635883d893e30eac13389f1064517de16b84ed0bee1b6a33dc2830cf60ac27a7c5551e9b161c2e74f4787360b9a2a8c43704e9152e2a883fd0a9506060c08d629e5b10746b14f1f87b23624192409d813a01fa78bc5f10d493c1e21682749e070ed47204e4f9c9e15aa74cc45905153a36221860a9ce710ec0894e4f868a0a0a722c5950bb138f671e85d89c1f0a3c16b4e098d1a0b5a6f7c2750659375e2bf826508a60a0a6d4c2b1070616c2377c6ef006d1c0600f84430cb11bde25f82d68de310b413c46ef8bd217f2374c0811ccd1b9e138832c8dc30204199468585de124c15882d70d1a1a12369c52b1bdd1b261ba8e448d8703e4361452d86f614b2360c3af1e3d1af61d38e0e8d730ed46eb46ad878a39ca355c3c51c9d1aa61d18e088ce70f3c7464017884e005a24ac3c51d31062620b849481f703ec0c4411981f236a206bc3cb01ad03de07b811887bf0f141ef418d81f606320c5c0fb0315063e07d818e827b03e409e413981f204e209dc0f9027504fe07c813e84db096c136410d81ea043216cc3c705b10c96187832486430c3c1904327861e0c9a1eec3c507b9173e1e485ce81a70f2c06940d9879603622e8c3c90ba117361e485cc8bab0f242ea42dd878e0b7216bc3c705ad0b6e1e382da820f03d408346638ce6198a351c6b90d45186635c86188d031ae434045e98dc217a22f3c6f10bcd19d637886748c4f1bc4313434b8dd20d2a353c6e90dcd17b637b85ec8d0f1bdc34346578dee195a341c7010d051976380865c8ccb199436446798cca19e2304c6ad0c11183e369860e87ef1bbc1fb42918dde0a42221c6ef0885180e377860287ef1af41fb46a58d820fda1c3c6ab070d1a8e35483868d071a941c345ed8d4e0e1a1a5c6a306950a463418290800b17b400245e98bd2001208fc0f7023d0f5e1e283d681ab0f2c06a43d9878a0f62775c50b00f6066a774c09b01b9174e1e485d29beb0f446fa4e7f879a39fa72fc5951e01379e0818e5e9bab0f4c6ea426f87a2379a00ac01504dd047607c811c937710e44dd4d7787a235da08bc0fd022d09de12f82768a230c64288407f863601fa089c0fd0225045607e8114822303f4088412181fe04821f3c3cd07cd0f961e683e487c70f341f143e1879a0f82197c315065d0cce18a83328537098c14d427384be09ca13ac25f04e90b861e782e087d30f341f4414b8202052a171c3cf05c50b7e1e782de85cb0f3c17242e7879e0b9a2f0c3d10bc117661e885d88bbb0f442ee419d820606720cfc103033d066e081819a832f040c0cb41998206066206fc3d301bd036e1e980da81bb0f4c06e45db87a2176a2efc3d10bbd3b9e2ca8ee89cd315847344d7187a635c2743c57d0af63bc42ad8e8681c30f4c0704e5787a2087472b4edd8966124c6544ebb851e0ac26fac5631be938f629f852f1c793a4e24c8eaa9d13111c2374e538cbe187a722c0ab011a003205bc3d3016d386624682c893eb14944fa4e01876a282a6ffc3b51cb927be29289ee9be71bec345c6b90d1527d618783b513e935a634f86fa941f0f34744467b8cf61a1a505c0af019128262ae89f293f7161c1da85ae93f30f146f949f58b5e021c70c452d8aba15f42c0852d1be127ce1e885a11bfd27c634c8282809f013c00649ef876a3c7a4f6c09b1ad10f6e1e283da92a31634758490781ce02aa385c3cd01ce375237ac5550b0e0ed428f86f48dff15542c383b506d2147437ac56f0dca1bdc37a85ae8d6f1b942b5450988be0d8e1788ee0869f14241a789d71d261bfc1a9836306f60de44f0859507a225a41e283a90e1605f41ed86b70d7219bc36d8245049208740ec85e113f2254425c82fd09e11c2e50589ef03b21c2c48349eb81fa380237fc5090dfe15744eb89691d26))) (q (q (ReplayFast.packedGroup 6 0x9841bd855d06c1443e1178ea0a21b14dc2e04777a21a1ddc28e877aa21b148428f88169c2b149470a504186ca4102885c7031c3a16aa884c21d0499441e1b883b70659441613182610602016417051038a3a3572880c20b04ad39fe1bb8e7ea1ff15746b74d2b845e0952675cd2b1a0e04a467550fd84be10441ff8375065e0cb404785488b4f169c1cf50fb873a17123f7c7ef104543e605990f7844a43d62e790f386920352878c20f04ad43be18490088ff70ba480487eb8ff60bb417b87ea8ff71fec17887e8a013097c13190089fdb0c0c13182611fd943b625382110b8143ae1d18f0f1fdd43a61b9832ea01b403406a50e78a6e43961bd8f28a1c7201c3fc82671039014e029829905c14386102814102be06f40f950df876e0cba86ec32b04ed436e1028141021e0572242c445090a104a2dac3770aba3f9a2d6c5ad06fe16d2137c37904dd436679f89e0a1af02bc71b4e3987ba38e406b50d5898e130c20950d3820604040fd50c58916104a6e5cdcb031d36666e38d98974b141c0c74b8d971a25a45d290c5219e1792862cb8d17ed2e965d28bba8eb31d643ab800c8d2b0dbc34a4bf7885e04525dcc14300192ea62268120974b2f3c09a8bf6972b101c0064b8d97b6082c1028b8d21920f441e98b91923e29ac1128a46971b081410590c48bcb17945dc8b91024a2e922f2c5e5171a04bc5d445e58252048c5ca442188421792868cdb50319433e2258120a19b11ec09e47138e260032864c3d32192432e1118221123943261e883d314b2087c49850c78b0e38da862cbe307a20f4c11d50c3843e25ca79ec3b50b1a3cf2860c1df031542fe012813ca17b11f409e50bb8446264a85cc4d9216942de24f8412818f02bc1d480c6a03316042be84651c8d3fbe1b28fee933326744cc82ed132d3666008810687cb0de41f24d6f86f616026b1c4230da2366424b411f8042047a368c0111ac5047e23e8183203204f200dc01b023d19160c186d1006d047e22081830c8a047a68ac0210279330e1bc80ef1cfd30b613e82f105b1309e285819a983f307c6168cc903523452595c4050a5635ba58acb15161e0bc45954c1f983e309c0d78cc2983f068c0d28c1e96170bec5854b0d85de0bcc5864b0b85ea0bf45854b1585da0bdc58a50b588fe12c2859c2df00c60b9a60ecc1d189606bc63e4c37986e334c0d78d2ca1630dcc1df8535065942be2168276a15b0dac17883d8805301dc014800ca10b0dac84250ab86d60f7a2e4c4170b9142a619b834707b238e406a50a786de11647d950a58e0e1c243498e6105ae0cdc1ec4e33875238cc1ed4dbb86d60bf48164ca78a0e36ea632cca718ca139c65050a38e52116439050a18dae1ad2750cea1049d427e21984370b81427645e845b10a51a5617b869490b7216c22c8852a137074403c819ea1331e043c18eaa8fdf209422c87ee9013202484c87f105f61fa284cc2fd05ee2002404c8230fde0bcc4044f1f86ca3c7a84bc0e501b940361b2900ca12b03c477b49bd877e14fc4de832c9d4309541078ea101e22782849c0b10d81400e78783d89d43083c77389e5041e21941b690030406083c1d483db0d6237a46c38efb1d4202c44ea4ea1841e032404087670eca3a844ef5003841e400a848c1df18b540960d18c4a9e8b40942b84c7386da116c7a283da988b31cc0d18c448227001c04840cf886a044a062c0c50702033a847c36d07b542361df84a10a7e16fa845c3a507b142261d282fb07b1421e26483030a0538f62e28e3d0b8540ce81986b0a10b0e9c1ec508386e20edc1f2508187060b5a83fc50b20fb10c42a4507b8a9210dc1975079871a0e3c0fc50778282057a750c3bf1d4216541a985dd1cca133c29f8eaaa0eb16541cf50738532003271ec5951d2638f2838ceab0bbd41be028800ca0b339ac756c5db1d5a17727a8c6650c5d03a607490588d2b099c1d186950d0e3d427c4c5551f11394e72981e0a0db1494354506b8d660f6a04ec0b5013941a60a08162a0cf0f0425785c4a0cb0a3c16d4f7b86d23dea831c3691d8941860a081f2a0bf02ec0cd46f785f20a3c13e86f6860f0ee4183505d95561494510505b86020f9a82cc22d20af015406f5055845a037a829c4cb09f9407e100901ea0a31a9c2b8504f894e1702183c30707cd4136249858d0b61412e24985b0a093099c64b4ed19da20c82823c22f0bbd411628f8950a0871a8c37d5041875a147470ace15064940fe21c8112a07b0dfc1ed503b8ba638bc1ec50398892111c1b0503789ae05da81ac3a3064940ce34382b6a00310ac800503181f2005a817cd431a3206ac667502da0220f627c4c3a31f1140ae1338322a05335a46ed50278aaa2a6a812cde307b1408e2868d64a043009409c501f844e05040fc501d8282057280dca210a3a288a80cc6530c8d405e05883b50195282e1d48a0a9ff70ea47fd8494a02b15042e050138162032a702c587044a3c0c70285cea0233c74357500f8c3219826c4cd891df5403671c8feea01737a470b5009878212941625007875e3fec6b350058a3a16ba801c20d1385400621485c09fff016c1734ffd8b0e27d27fdc6b11bd2282a7fcc263073d3fde28e8eb09feb132c2ef4ff3899635da7f8c227049d3fbe1d183d89fdb132416f4feb8a4a39027f4c22f09aa177a7f3c5db0bbe) (ReplayFast.packedGroup 6 0xf6c75886b1070a32b470e85ad1afa226a8b4c14118b535f61b683db0d6237a414e80cb055e154464b4afda38e2bf406991b72106464a069d1c70a3e07541d880d306da0f6c35986a7233e15ba069c5a1238e147c0ea83b115fa08748e68893015e27cc1a9835f0aa635f426591cf0c26185c6ca86a70ade0cec4f0916901a5473e30a80c89afb1e843d28d7d1d5a32b42188ca8a39b420c8db51cb8282058257ec51f03aa2bf4121914d8cd60cec8a651c79446471c44c8ef91ff6088c0408aaf23933eb44f951c7a36e420c550457388b20dbc3538573068a3a428e2c17d0491470e18583e8a3830be434e51bb86d214848dd51b7a36e286c8e085670a96147c65651c1953246de8db851d0ace46f62a58caca36f159c8db91bca37f050483c51bd94460da444c91bb815e1b028dcc5850bb546de290901aa36b076463951b3843e090a8d8c21f1ad946be2aa8c72a35b07644be51ab843e2842340c36f08b21a0234cc28f02fa1a62340c681209946a622d84591329469e13391a68d3b0eac13384590d39469e1b483ab064146961a380d4a34707644bf459982fa116c0ec8598a343351c13cc43304f11a761b7869ca33f154c4f94fb9844615548a4824306763ee4335519d847632428cdcd1b186606a46684fcd8a8214c42094ed386de0eac13383210ad20a0a727c1d50166087c727833b1bc1393e10f80b303aa35b46f0914d0cd51b960ea8a068d3b0c8434e8d870cfe1b947274ac988b615b2352c21f1c823b4c121445785de124c14783b1079602cc2c68e411f9a1bcc37d86f9066a0cf419f831106261a34564868b0d4e15ac16c84bd09760ac415b8457008e012435280130be146661118f4ea29b1a9c7c04ff3843e45327c5c27d0cf51a0617c86fb0d023b825a4c2351fe529061b88dc88b572d242d58a409473147c51c45738d4e19f42b98f8b0505453e8a786e4a32f0a3c7e64ab58b0e163455a5195851e38228c9c2231545456610f8a509a2716548ac8f4a998f15042988e4895fb0ec48a84ac9851e1a34341833d1c1d2ace57e8ab304462b2257ec21f044a2bf2615ccc71a2606a4615519187fe10442a44b498b5614845a4518f889e0482201c3f90805463620384110aca427281bc0ff206d169e208840d04c6169a234c3ff080e11a251cc51d1471426e84d81caa31701e40ce518988e231da8c3c19f07fa09d2595cf071656441a86fc3711b92154486f42b981fa04040ae42b5856a0df415c518594a208945514ebd86d23af28c1c433090612c28c0c6a70ae545fe21a8116a2fb12cc654517b885211a4201c40309612cae2158b2b0a9145e6205907ca217161c885516d881645b27e6c58d1f963f328bbccff1a66138c697510ba2163d3a205c3fd081612c27e5c3cb1f952c5e1b4836f162d45d6176908aa2e701640375171891a058a8b7c439022d45b62188546a2d7144c0c381cca2d301146bd4f5f860613347af5167828205d28b2c36d074a148451b51639afe39028b0c2a30e063d3a8afc51d0a3e286a24dc49b08253fd61178ff4a2bb08ac1284fc59f8a078a8adc2251ed5456674985c4a2af08bc127515585da2bb27adc7a90f5a00326a5c2671a950a8e70e8d8707620da428e83210546382251bc2f704ce3d6c1ec402b87a2168401581f88b57147428f8a3685470a8c2d5515388b23f22865c21f14b124f68659127127945461218de10cd20e148a7ce1d0c7545361d8904d1bbf3b4c12248f58446377c19d88f48b3302cc2cc514b82fa25a28a4c2231bc20e147124ddf8aaa088c1238ddf0cce0e1478e51478a3e451624985aca287365471680d7070a3da28a0c45914c944fe2aa8a6a946b28d428f851d145928d651a852115ed40de2048101081e40da84ec261062e0d8242dd09d08be216a89ec3a507ad44ee01f800ca273064489a513787f6100c2375135813201fa7d6c3531f592e565ca8120a267099c22f8d4c9da315547685127843e449a704c30f075617b2391c7230e4a003236cc71b0e32003234cc4bf0d3213c419b8e090da91a662aa86d889231a64141426985f2124413482b08adb15b419c85729f9702cc7e551318e621cd40064ed186de0eac13385211da13ece1108fb2a25f15541118e06937b16542ed8ead06a626f2344c2ef051e124c22c8688a25b15840cd45f78926116417c828f04fa17da7d9c55507561474703468986de0ec428e82671f661a24158512b876214741338e411ad20c82894c4bf05de13ba1aac30107c60d441aa82e10736036a815c3ab2055449e1108930803704ac00d4f8986da3e227aec3b120993d561b68f549c230d9c70846bd8a4a1af25cac0ff17292c565858b14961b0bd45864ca7834e329a78fc3a31e3d0a461b28f5c84bb09741484e03815e380a888c3d122214496106910ca1bb10dc86e50978136425a07ac3771e51005e07a80169ea70d941d18f528453026c11450df86e2437a84ac3792129448e2c982211ed13a7e2cd82071d3d44860c98e68a23f0da488a5007810e401a88ec587044638da87cc1e10cc2197c310870321f141ce83982e289e70f5c17e86b50dae13ca88dc0f1210508a60728228a2330bc413e82d6a22f36541e5858d1c3602cc1a086829d8715547614685851e0ec4342511593de0e144fa511381c6026c05b800c985b0a3c6165111862e)) (q (ReplayFast.packedGroup 6 0xf5a63cc51d23812cb646e88c104ce2332563d03d1ed128e605d913881a7034c63e89af83b22612352cfa5058d1a260648f230489115e8ea8fac84e3087c71940d381a60684138845723321c245c38e61110a224c8cc87090c421c0c70e8de90b0e088c1e580af1c060ed40658e0101aa035c2f6851d0b62003c00f8095054e1836044860d006d1a0605990f88be70eb428e8e4088af09c43408aa30d0209c406989af015e115c040808f1bf22a4a22bc0d3034209c434089af2392115a28ad0510485115e8ac8a51234602bc2c686891c02115c1da80cb001e145435286550a3a17ca4d7c68104e2224a340c0d303421a044d78a59191a08144f449af94723fec04089ae94db01cc7dc4a3981a60db48a886b11b0e0e9c4d78081011e3af444849afa39226ba506c2350f1d26be06981a10d0209c44d78a4f0a3a28341b691510d6238741d385af0b0a1aec75382431bca3e424d7c0d303421a044d78a0d83b225ca4d7c0d303421a044438ffb01020e9c1b691510d621aec75386b30d4e38741388243043a26bc2898de5237216ba4d7c3751cca0e342ed85530ae225cc470c45f1491231e1ff800c8f1f08148df468186da45443588e1d0d5e19746ca83a701661a0228ac0af0b1a1a247008457076a46cc35286670a2a19740c681e088af01c403988e0860b1abc3588e1d1b510aa62498a0c84e30de4138855523321c0c38287091bd21a9c31082a9060a115c1b4851d0ade0764426445786f246643818de90e121884182830b0f1d0c1611183b5239d0aa6138837921060f941d083b91f52466438486210e0638746f485870446473c46c904b118d09c61bc827108ae28e4154837907d20c144d742a988ae09c41bc82a91473221c28e83ad1c821bcc37d8d950d3e386c8e68ebc8553115c13882a901a526be069845721be2242154c2a90f1f365c44842a99986437c154878d876229ea22bc27108ae1a761bc91c28d13186c37e86130cba36541da80af0d03087c2c68e41222e386c0f180d703c216c428a8479012a00946da445799861a041b4851d08ae1a2434e8493158e16b44b986f903b2116c8c0469d876a1e32344c3b514a61a744c044578d020ba428e83b506021a2422b878d949625e434ec1d90d49115e28e869d14921e343c7845714d91a261b48a7314a644ac53f468181a60ed41548d97149e29ec5638a9485530c0486f8a4f14f62a545378681150d09c618380d306f209c48e186890ace0c7428e8a3908e209cc5968205190e320c6428c81055226ba596c9db165a31e464a81d91817099c4bb4b2d8926278a344c567063a147451c831d060201a41398688947345b4259820519151a2651c82050d1128e62b38471190e32146058c81055e26ba344c9d913c6276c34489dc84e30c1c8a6827116922a6a138d14d01a609c472a8b2c84e3034c53d8a95092609c40698a7b152a124c174830114de2a1c1b7827d046a454c3488a38a29b034c86fc08f21bd44be2a88e64a09b08d472943ef831e0fbc0864fb98be619527d4c51d225d38666f48e1d019616b40178e189dbb087c8e84e55991a2d2c1028edc9ca708148304d7d9caa0352563c3b5015e087c82686f30df6365430c80d70196011451ec02f00dd28e651c830104e309c417c8a6e84e3320c1388c9a947328e417c82ef162128e65378a8704fa0a3c50382d9097201146bd89de940f0bac7d448e19ca6386a138c2050965034e0698a2301a609c48e391990e12398450e888586da45422c5c3ad1d7909c613880d30b1609c484185670a9628e4656458b947a0e9c6be888481a745342c5822301a646f41118c9103aa281c2aa8ac711c202bc6b68c8d1f72389433481e706fe37a477e8c6e8b1709c40698aae882f117c2b640d38a3e09c411e914d01a607546468e4f042a086c8e9836d22a23ac435886b30d76162c70e86a71d4e16b42b68249082e139c24b86cb1b1a04ec8b451d3a3263e028a6c307229945ce02182c8961f0eb472049afa2e62c3c22f89aea2e7116c22c89a484e345cc511917304e2474c8eb8a110b1a28748af8eb0a3af46ac50e837506da0e9c8a886af0d6236546f491cf10e547560408ffaa3a7159c841854b22be32b28e8c58d1bbe16ba8e7c0af01aa03248e6c0930c2909c61388235192109c62d0917301a608748e68513142e457c3b98771077a27cc1a9832d04e23ab28e6d1c722e628741b683a722a227cc3588de91d623eb41c28081019221ca8e3d17301a6330c50b51bd9df222628dbc2950292122a6f2c55314a20db46f29150a33f1614758517383aa31f28a8c3a707b545368a680d315053e0628f81d5048619ac3538f8122a20e046f04f8186763e028a6c51f0ace420c8de5051a29a37826dac18d1b6a04f26d4c3b10d060a9c2d84d998692414243ec23d10f930b610f8a5687d70cbc1f58e6481a708f4069887d842a3232069cc2d01a6471c1d891b7210621f46bec0af143a4474512487d90fa0db41ed86af1c5a46644424c2d985a034c4394c2d81a6471c1d891b7015e420c50e836d07b61abc358868d1bd23874065802f006235f44e18a15185a28641819172985b30b41479119008a12e411a8d7a9afb0ec40ee8c8d143e270c24985b11952162c0a8815718b6319c625813f02fa366257ec3b11b51034e06991c70762147c8978afd06da) (ReplayFast.packedGroup 6 0x1a40298ae307821a4c18484a519464024164839907360a5c13b83fd080210dc00685c7013201fc0cc820913ad1a96897836f15d9105e040836f19860c242528ca305920a4c13290dd0866105c8b4885103ae22d220bca2d14560bc47a942bf882e2142063ca2d1ace1a9435982ff0cfa3b845154069a25e1a4c788869315c6014c1e0912f06de3c3c03483750156399c19780990a2645bc613825f04ca031c8a08af31111031e1848ca305260a5c38e406980d2020405080c680d3010c088805d00d201041ba80ab1cce0cbc1ae8099184e097c15f82e10e3b00343ba87d905e2307a063c02f0082031c38f871d0d91328e1e08ea495e7328c1d4906a91ef0dbc2b688f7050d28c66c48a60915f22bc5188d8915e521d6457887511560bf47aa4f1181023f444444f0d85fa3c4220bc8ab0a423fbc6f1841695db00bc5768f0c9e1f2b8c661869314c6014c571912f06de1a4c2b38f0f1e1a11c48a083a907b61acc33e8a6505fa326477082ff14bd3c3e79983c10612129478782c904ee22242a084331b5e4532787c36f005e2224576c0af07523c3c1ed46a599321a9417e82f105262bb27e8c36f22d13e268288702818f0ea47df80c69ef30bd456948b5916a22b2571c69300a63e24897836f1fa22b841dd837904de3a541f18ae915c60ba4180855515be09f425f91531ef13f4685d8379225e014c13783bb07c60ba4180869322ca3f445355165a176014c3498e9514c9456629091c09fa33f4452f50bba1763e263498a5d22da3e24897869322ca29826c4cd891acd3e263498a5d00a60efc1ea912f22b20db434982f7074a3e241ec516d8d260f548ac8a129f131acc35386b11bd20dd45098f890a2639940408a0b11113e2620b8974916b22ac45a88750a423e227e0c0811f8145a61d48fc0a2ab0bec8aa51598d26298c78683a9225e0dbc1ed86b30cfa014c799869314c2297413382f712ea117c145514d94d63cfc5234f738bf63dcc0065139805e0312897c69314b544ae10889d6a1771a4c5314f8f8aa63e3a828c65f03c53c461788aec9e1b1a4c4444d999896048c6284ac79c4a41441214a3d846a26d6104906093631aac12249ab85fa0f7a4d3c6e3158e1bb24b7c16b09fd1a4e4b78f110d26269c22c8980934f159c4b78f0a934b087c85d498b810239724b7c96f00a63a54788897e92df25bc4d280af1e221a4c02983a9092a1abc35886b31b2a37a46c3867d18fa075478c898712da088c8a18f3301aa01148d683471b323c344bc4971a25e0cba4b7c0531d2a3c444bf89a5015e3c4434980530752125435786b10d6636546f48d870cfa269c0ea89ab12de087c79f8e1b01ae25c41a380451e6628f44da83091b3226c24b7c9ab00a61a4c78889a5134e075424a86b30cfa1ac46c38de90d5e36541d480af12de264c79982232286263406a8045068e36644c58f0d861228f651e80ca9b330bdc76949ab80a63c444d284950d6237a41d489731e9639740408fac934f0dbc1388972934b3c44426485b84fa42ac357868d1f251c1e383824290a73ef433747079bc2366433546999f22090a349cf0d00a60eec1bc83e306020ba474a826f19861a64057869303b2330c1378e9507760de41f182e906021a6405786931d2a09bc4294693935a269c4d289ab0aaa088c25f85d30e0e1c243498621234a383a429ca7911ea29ca34cc8c310a622f442d88b71172076434c4a39811628e287cd1bb14393e461b68f90a19707544394f0d9e1a29c2850ceb71cc93e46333866f158f38b47308ac69e1b3e4402990a11e1a222c53c8a1504463be2850cf9100a63c642b3847114e625dc22d817d18c141463348de91dfd412e0ea8a1c9fb3088c86548f582fa116c47a4fb98996129418485009f5342842784fa58d56090a7c8cf9103b225da7c8ca7106da2924138888a9d2b0eec74a4f8b84122782791c23f18b938666ca8e1a9bcb116c0be84f08ce7040c08081f288671654779430580b219ca148c38d0bb5014e0698a69086637940298cc3060a034c5318309015e14741d682911acd37262c68fd885230a4435882651c310c160698a6100a6330c0698a63060a034c0298cc314b60ef41ba808f1cca0cbc1328a630a260dbc06991510d66328c22f8974994719f4353836f0ad60d14143437189520592029c0d314ba034c02983710a3a328c8e08a649947034c52d437186e2034c53040538d3a014a595c1d70de928a613e82eb05090dc60698a5d01a6014c2b38d9705d20c2c180837121be296c532849308b22cac6519179193d0dc61d883710a26147c6e4910704ca023c5148a311456124c1b784591d7b0a3c7c5405381a6298c02980d314ba39561b683a714c2147451b8a5a9c0308d46bb405380a610ce0698da914b50d2e21984310659014e069805314c60c16069836d22a21acc3538a130a3e25d420b8a5a80a7379406983cb14c60db48a883051c021acc89f8b8706ea023c51c80ab01260d7452d834b04fa1e1c3c58a5f001a0c0c0294e019bca0c1404791c89927099c17c8c929bf3124c52e43e7a3860f9c1a9838d0ed90c160698a5d06da45440698b87148e1ac46f480af0796163418290169bcb034c4444db5808a01ba6d4c56708e245046524b1196220bf41788b3896232c6417a8b10882f075c20b4c878a3a2542640c6fb1cc2)))) (q (q (ReplayFast.packedGroup 6 0x150e5328457112a24ac0578aa5092a1abc6ca85431c360354529821d1f05150e1a4836d0a86225222bc92b08ae1574552836d0aa622540768a650a87125435986a714e626040ec854288af15745528457112947be2458fcc8fc3144c3f04fcb851e3f2c34b4f3b81363cea0e3c439038d0a462ae82911b25402625383869c2308e402d85e107320e74173835d01c136960d38da496af0eb428e8eb295eb02640458e3a95973eb40408e1092bf087c52a4915a0122b2a488c91104ce24520cec3190339257615884db0505246648c895f12ca14944ae495f8a3e14844af4a35843e294a519ca35160a2bd42928a32947f03fc08081768b5716ac5ab8a3f0a4a2d1a8f6c223015e161c71291eb869237827c8cf91048947a628e8f031ad2162a8f3cd25199e0494674501584563a82250c4a1202947966b7842b21c9386605789ef1e420cec70c86129e430ebc79051e381c627b26d2c1db1b4a47728e2c68d1c5a383c1a285cca38315548e0508b83fe3fc26f9c2fb07b916ce6f985b29aff35fc84551bd8b1a07d27abc0b91ead1b5625386d49ecf0db47b3485390a609127dec3391f7944be7818081030e144c0e748f583b223d27bac0e71e63026c79883e49ec73d8c2094f57846635e279dc0e706f23cec8974df19be216747cd4f3ba37a0372356c1d32389198e1b68f572245190633386ad0d5638b419c8f748c473cec81e86ae870f166c10485c4823b087c14783b3015e0f2c34183870bda184c31186630d1e032c72e8e3f1c36078c503800f006201c4024811d0be317c432051e184463c3472850c5885215ea791c2ed21163ebc3574c7f98fe3c8c6384dcb8aba177a1f6c3ed07ea372c08650bf862e0c641c983952189370e23d90be87d30de41f44677863e370c33b852687df18f4314865107dd477e25482c8a3bb141c0c651db804a047402591d98c121902848c2311d4139de04d8c69a226018c05a80da9837306c6f38c688def124c1da85870dee39dc3474c9181e20f921aac30106a930a6648909118dd06a661481af0352345a614cc2f034630a28ebcccf186206a468c41bf837e35928eac4e309ce357a8e9c077017d473e0768254a39b14948494f4586da3d128e4cde90d620f727acc36d1eb138e60578e38a38f080412b5033851e0bb4249903307b9470e8bf8163022136066c08dfea3830db422c83d71bc7378c2b551bf8df639847f74e6d81ca026c2ae8e6ca37b00a405548c781fa231c08b51b9885e045a684c31b062a0242270d1b91a16138468451b989ca138c6aa50558136039482a51b38a160662074c09b01d1071e0e38116a35b186c06251a586760d1c1444ed586ea3b52308c1290c2146668c48e2f22453c3e2c38223015e35f412283491e1d46261b683de85b71a3471682daa0f70dd41de907b1ccd460e6b38d7f1e052b262af855b082637b4564518189923e72696cd091a5a04bc669516d86f615f28b4c54f21d21522665c1310da132ee65d8ccb025632c2886d0d509f91b6e10490688dab084488642d78daa1b6c3468e6107ba0f7c1be833705ad3ebe1e383a51f5d45961df91638b2a16fa61fcc3f1a6a06bc66c5153862a0c642a742dd847a014a16dc2dd05b60d147bb435580ae0d54075838b071e0b841ae80daa29b10a4237512f8136039c06f4e75877e14d473a4edf86163d826c7cd8f1dbd44761b389f4a1ef0ce470350dd87520f6a71fc0b3043e035a06cc22301b110ce71f84328483074c1204f3b8166164c79d83de81b338b46ca80d8a1770e9c1ee50359d563d2a373c53906e61b9a49ecfd912790d5607583549e0308bc780502b86ca40d2190c36506412c5e1b68b16857b0af48c14fc986ce40aa389c36f1f911c4638887129fab0efc7ea50a7874e44724f8c36713e13fd62ae8ff4a0d70e9c8b19150a0a306f47bec50b0a9d0d461a88f7ca07b02cc7168d950b2643da804c52515813fe611184bf1e193f4611a8ee69ef3088c54d4f5589aa3c7273cc4670afd0e161118e7881b3035c06c83850685134e26982e69e3b08d47db4f1185ea0f72787cf1d0ccd3c366ca8e2d0ba2174c1c290f285c712e417146ad8446199c33786ad1c5a398481e83429dc312a48344ecb891a3ad622e84f29c2b0e9c1b28e149d4b1abc1ee4e9d8862153a74cc26304be0b32747c5870b6136a626a82e2828f051c0164b4d95e63c3456b4af385fa3de2576c3a707462d32571c3731ccd2b26233857a934f0db44d34a3184ce3a62517c3a71ae528b614b802c94570c5c7fc48f7874e16c245ac1d9159122be28e8ac290eb0bf485347e1874e376a171c05905fe0a4c17147df895e171a3ecc58d0eeb0e9c8a8871f9afe16c238ec21f1f011a968af8a990a42288a190c3a306411a4e18d8319033d10de0ea8e9c882f0f3c76542bf846a3ab2063c4131b223a3a034c98508b62a9a029c56700a61a4c5718cc3225e3c3c03487e10fbe28bc4ce845f03ae031c15f80a1115a105c36482971946462215fccc3133a075c22f88ad057e105e57885211df63ad42b642bf9986267422f83c106ea399c197851304ca23dc13e8aeb0526328c6d440c78086275a034cf0f225e2b8c349805300d2031c04086a5082e3f4443a40c79e1e159c034912f06de014c57183c10d261a9421b8471228222bc17e80c714620afa21bcf0f0d4a) (q (ReplayFast.packedGroup 6 0x323410a8dd5043a079c71087a998de069c63e47a7815e429a22ac455152a185e077908288ab0c8c554801d154e161c1518895076a006450f89f50a4a0ce47018e0712560874110870b14a50f8676089fa870b0de41dd83e10a6a42c48b6857b0abe3c1c21682c11f69007644a82a3003a37ec54e832315520ea400c8a1f161e24ac11186410486074c4c042d39b2a3f3a142c6131bd238b435885cf06720f6a00ecaa5050a007454e42858032287c15183231552225477c86e5043a088c5298ed91255047604d80e301b900761518aa50f521eb41bc83bb01de0f8c16e8e77125500661918aa9003a294c2c988950162006454e82d305d2185c15183231552006454e82d306022a2c5398cc314fe03bc44a801d14a6164c110823d0f561e9c495823b1702047200ec8950546007449580af00322a74169832315520f2466180ef060229fc16e8a8b07660a3c5528e1f154e161c532802f13c608145bf868320d21bcc2468e8e803b00647378a9c80330c8c55482d305d20a8c44a83a907ba1abc00c804501b201544954019912a0a8c1918aa9003a294c7c1892b044602bc00c90a7154d00761918aa9054622541d482d305d20f7435787a90f5a40f48cc892b15962a9200ccf33152a0c8c55482a3112a0ea416982e907ba1abc6ca8a391f0624ac05790a901b2035400c8093012a01b400e426b8bd2181c025401d86462aa444a80af05460ea416982e907ba1abc1c2858f0b220d94359867d0f521eac3d687a705ba2a9471d800d14e602044c0801d050a0a24706842504d6115478b4fcb8aa645b27c6c21103993e0e04d82331ed90b4e44a82a307d22a741d4832315521ea43d682d31256038c5658aa50cc639c45294acb86f6363a169c89505460fa454e832315521ea43d68223015e3cfc8538a53154e28e47998207152a359c35780d91e1a011425c907315160b4c69d43e981de0fa2532c0af0446032c3098d951c5a3f3c1a48f4c8deb15ec8b6845315950a8e4f18323155229947c68a9d212a2a9c2c380f1112a0a8c7138a952202287c88e8a7285472a9437a82a315291bd65528a6514e60dbc7c68a9d1986225484a8aa706462aa486f8a1f0dea075c4c042a394ca278c7c68a9d198629fc1918aa9212a2a9c2c380f11f060f2444a911f0546287c381820b22123da27c6cf8d13c53ede10e82549f1b22541d48a651f6e37a47c68aa5211e1abc0768fcb041e38b41918a651552093410e8f690b26471c5294fcb954a03b41918aa9154e161c7669101143d3e360768f8d14a6471c4f14f8d86f603b444a83a91f063e3455380c901023eb474089cf152a021c50f4fc38a7a3b527dbc6b123ea22527c6c323155222546ff8f3f010237dc4954f83912a02bc058892b0452294a613c1f303f202ec6134edb843a473a634c49503b23b6a191c323161f026c07180b70f521eb400680b5146b015406d4a298136038c634469b833e073a322c58d061e147435186fb161d185e6618a7f06aa2a2c14783c701ce026c7849083071e2a5453980db1c1209f4022868f05b10c8e44a87ab0f4e24ac1918a9d0c2e29943228a53198603bc53f826f154e16340698aa51ec2420c1808a9514e62a2c187811c8c8b24ac30b8a6506462a74077826f01a62824552461786462a7444a892b015e42540788aa722360f941f48a95077229fc30b8a1f010e19145298dfd1f862a92322c30f112a0ed41808a7315163f2c7e4461786462a74078910113c5142626a85dc88af07fc8ae432388ae142419145fd812602aa284c7a90f5a08bc7508aa70a862a9444286af0d1a142450f90451d9a294c1c18fb709721354545911914e5142644a822f1d422a9c3d687a90a862a9444286b11c3a0ea428485e1071a16142d785130a3a3b5454a4509845e3a8455388850d6619f41b684d5151629cc28489808a8708bc1bd8fe68647115c44a892b075202bc53283230102150c10e8a351f6e135454580c91bd21ac48568a728a87020444a83a9015e1ea43d68ffb01922a943098de906f636543588fcf067645445538f831f1a3ca2191ca6508ae24ac2a18aa7145222541d480af1f06135454585fd154a439c7408a1f152a0d940438f210c2e37a434d86b106463fbc13282e905da278c53f84af22e517f626a8a8b097222541d480af06da125477c86af0d621aac50f8d950d1a37a47998fcf01ae17f454a8347008e294c7c982711cba076412280cb010a19127c1c595112a0ea405787ab0f4e3e6c2f08aa5046a0db424a8ef90d56294c35786b1143e09c46ca8de91e6607647fd824501963f3c06b8a95010a020c00f80970c9317a432481829d933e347ce4a298b2a22543d487ad043a28d477385e1154a12543588d870bfa287c77d8a9506ea0efc7648e648bfb13443d487ad198e448472489e3040e35ac08790768a87299422b892b0a8617f410e8f83146917f63d38895075202bc6b386b11bd2032404280cb0d5e365406b801f0f56020c7e780970bd2181c2fe86b30cfa0d94025803714e6099c514454394ca115c4958543152a47c444a91f31b2a1abc8fad0dd06d629ca8f9c895075202bc35582430f561e9c7e780d70676025404b91510d6237a44c080c90196074c007801f1d1a02228f8c3750f521eb410e8a351f6e12e426a8a8b1c96399c53f82ed21761abc3468a0714e5) (ReplayFast.packedGroup 6 0x640ee841107fe1a1490185470e821ed2650c58d078e0a3c82147418f2211643a091030f391d060ee86850f790c1e16d8217060e20b46508a9d0e810c1e16d83070f6932861e68cb2860f103410b840709ae0b6c2348795060e411c25f80ef153a328439d5047953a1d12183c40d042e101c26b82db08d21e5412f90470ff211646a680eb060e420c8715047897e03ac6554217a022085a816c5951749404618583e89f3f16a484042178f221e2c16d87950f4a0dac10b920b01623e7c3e287b504be404410e8e5f0f7a16344a88ecd190e144c3b991730f3940461b58e3303b21d327cfd1750d5e38b42c982210b9e0cfc79142178f2a1e9417881dd04be1e4c87783091bc2085c69d4f11847201540bc4de18612010c8ef4dd9877a43f26afc375077e0cba659c09b0deb0de48c646b78b5e387435b468587a20eec2ca8f2f1749179635791748a4f157482342db8d0a149c3ca878b05b637646af91cf0032087400580090f221b641b582f10bca024c04d91311f3e3f3a2f2c79106d6101c090874d01da095c1bd83ff222238ec3e285930dea045c2f2909d0aa640b237ac79104be481c0e281c10f3a1bd465983090f2537666ec8727076a0ebc90742db8f2a0b6c3578d5f05ea3c447f78de09e230b6c3578f110f2937861d38de09c6f097c3f690b10fe90b6e34282db0f49357e34287a485b71e54293878b05ea0b6c6af4dd9874e488216dce2d242a12fc11282db008a002c00490552261357e293878b0f8a1a8e0768d2a8b7f0e742df46858a4e1e2c3428c9107721e4a342cc91074242543ca83c7051e357c1878dd919ea404434280b10d461bec3de8f5d0031357e88d879c94a708b484b46858e5e1cb414e8795081a101c1ff84d70962357c39445a7897e1a12293c5a70a4e37ec3de45a78a4e38dc3668795043e07740058009017e1b641da85a72222024c7e7861f1c3a03d42898f028b4f16342d483cd016607741e383170b4e1f141dc8a53051e1e4a2fcc58d076a405c6ff85b1001e008401b85f92199149e29387a49c6f149c71b87a51eee0062808c5930b1a20ca71bc5270f2a1e9490e80e71c3e002c00487c50f7a1b641da908f19861e4a703c4df0b61149e703800b0012149c89847fb84424852293c7951c0e149c12f87fb0f8a157488880931c3636543578d671bc2487c1ee90b11e96485a6f0c3a924191fee10f87951c0e149c3118fe305ea1fec1d1921a8a4f16341d385270d9a087c0598e370f891b3600580092261149e88880930ace002c0049131074e163410f80b31bc2386c30f8d950cbe38743578e6303c2078c2d88e411ace0f7428381a708f6107c17685270d9a125a703d21d1c0d3ebe1768faf0d5e42ea703c795202216341e9837b0136427470390ad0d5d381e1bd83d3013642742c68d671c0e184c856ce2d2421381e1bd920b074e42b41e9809b213a154c12f8e5d01021fe41108e070a260ccc3ce5011a0221ef2910c3a90746483290fc795215a1fd2808c37b07a6026c84e855304be42c43e2879d0b2608848088d66a43b026c88847fb8f2a0bc43fd87f4a437097c40990b1105d294e1108a1f14a617b290cc377141d485e17a8812a42b164c25f85d0a427097c40e90b11065483e12f920ea423154c3e282210b9d483e41390b1101d483612f800b00121c8c858872c9cb3157472c520b8016002436c52098b364812903c53d22e548161e980b91455480e1db90fca2e70dd48b94deb810202c41d48deaa4030d9c4f74391872a0e441b0436386d60d8a87dc38f21f53a161df8e85065a097c20951ff877e0cb224dc4a309351a1613e82670d09414621c9050a3fb11ec68a51bf874e46fc7f54ebf811e3afa8fdc21d1ecd47e612f90b0a3ef454419c8f4ca3eb12fc6554ce1825e3382840c0ef13ce0de477b4f6f84fa0bcc25f90811edd27c613e89f099fb049467e51f38b261a02650c45919413ae62c98eb8a3e30c2c6cb5199891a3e128b9c08f066538a65398e28a2bb023c151510987b60cec70d50df84e6325a635c291191a08d410b4c45988a31aa847c2ef0926161c747905b897e47143795043a0863d7251ac09b14693ae675c85d09f6b410c2d84d5f897e124c6af4f7781d63b7a76cc3b919213b0618083e889230d9c13382eb04fa12426ecc0f1045e0a4266ec0af1416376406a4c4f844e09520dfc50b037d31066278133188133262af84650b0132f60e1903e996732cc67d8ce302463322659ccdd197a04a46594cdd824a04bc66e4e5181da095a71ec4c1091533961b9858099b733940988cda9bab15746f88d6e8a8715742a14cf581de3b7a027c37507a6026c82a918d009d2e96004800b017e28aa5c0c40508dd2c3e079905a95530efc2ca8e3c833f07740cf4aa786ea0cb2552c07317492a760778052952b02bc1d489b0951717fc01b4a7f9b360cca539c2231e19294e1a0833f0c71115e0788456943f1c0c30f85930686386a4fac2211c650c8e1918fc893c7088c81e8e5086fb0db42aa838306fa40b2495c21d1c6922560578d7d048a0d2433386691c5a37a477f85ce80bf0504834805f02f11eae7bb91188d2f0f04257838688ab0ea472e43238d2e1a3450342a38a7a2b8a00ec20b0499006644a832315520a8c00c8a1f003a2a9c22a8a9d0f4e24ac07187aa93031b0c67a47ab847a))) (q (q (ReplayFast.packedGroup 6 0x38c65642db85b61d9a16bc79310b61e42159ca070d1e1a1c1d9828f078e099c1918e0901820aca12cc0f31dbd00d63da8035017e1e54206800b0012101c3c18cf51eb609643e284d7097e03bc65542d5815e035a148c239052100d601a87a485070ec4847426d877203ac6c9425994121ed201ac0bf0f063b8c2348793017e1e0c3da825900320a0c2ae879505da1b346fe8fd11e3a12e43de885b0faa124c17682d709da0a3c1d283dd0d621a1c158841b2066004c357868d1f2609fc19b9065008e38746f484ef10b60f1c0be84630d8e178c33a803504da02bc70489ef1dfe16b42c4867685070064206840709ae1f143ca84bf0f2a0bb4655806d1aad0966005800922621e5405f87b508d21fac390873b0e4a1e0c3d5878b0f8a11a43da879104461e543f5825f04b209f41b590ab0d5e1ac43598e2d01b21a1c33e82d50f261c341d2873d06920d0c7a6858f0f7a42c43ce826705621724141473da1561abc6ca800b00123f3c36c47258e4a1e0a39dc7c70f561cec392873d0fd21fe43ea83a50f920f7239ec85b0ede1f743eb47218fd602fc3ca84b90f8e1c8439dc73d10b61cea390c7210fd212e43f580bf0ede1f7439287d68fbb42ac3e4ca730d5d1c863f587950e4a12e442d87c9063a1c8471b87d50f4e132c3fc472190b61c823e4c4b90f921f7434686af22ea3fbc1b587ec8fbb12e450387ed099638a43fc47c98faa1f745038f971fdd1f1e3e487c70bcb0dac503868d0bc91eae2ae8f1c8edf1f2450488068e830e9414790a5238a1734357833907b11cfe7ab876688d311a43da472b897e1eaa38ac0bf0f0511a605f87830016002436c8a090f2a103420387150f8a1ef487784d704be002c00c87bd097e42c41e08f050f3a024423487728e2b1c5450487c50f4e1e2c392c227239d1c5677186cc88d3021c61e4383877a43a20cdc41100161ef43c891190ece0e0c0a087f3071e1e3c0cd42db8b42481411b80b90822002c3c781410337066c0fe40bf8e82482c05f872505b61cfc05f88010f2a1c9438a872507521e541b6880105ea0f643588de908d11c561d4836d05ea0f64358825f0e561fc438a472b900a205c3ad87f48e2b321c3fe446986ea0ea405880c901021c5205fc8090f2a077405f872b0e4a20041d4836d05ea0f643578e2d10060f5418683c10ede11a43fc476f87a21dba234c0bf0e56200422c82db08d203b46524809817e1e54392880105ea03b464e48038b263dfa400c72b00311c963d2872b003202fc16d8795100242549018725102e02c41da9095102e03c464883b9170e32843fe4801817e200484a87bc90030c7420882db07fe02fc84a85470fff14740788cac8fe70ed412f82631bd2387406591990b611fc670e8de9075202c42c690171e4616c41578be68edf4244816472ba4161cac05f86a30ede1f1400580091e7e44c23b7c0e9017d1cae39587a48e7f1ef46ec8c870f3908c611890968e5702fc394c0f10d391c5e40e851d10651c5612f832f06660efc28989510f791c3e28e86b68d0b038c04d882e860f0a3c3ff4217876a37fc30d86fd1c8102fe16d8217060e1a1405f83bf0e1e1c5441287f306d6097c1ba872b065e0ea404089f713551c5616d878b042e0c1c34280bf0e1e0efc12f83751e660cb428987150e2e1ca422c87908e5315b4393c1d50ee51c5e00580090dda398424a86d88e2b0c1c3d2470f877e20b4411825f06ea1ca46f5832e817f0c1c10b80bf10120c343a08b1705b611a412f870f0fe2208c40988010746099c51b8d470ad2349a387c307042e02fc404830d0e820b6c234879104be11646a3879304ce1e720a5d0891f2e281a05fc2170e820b6c2348795081a101c05f87ed102611640a584d7102a20720a5c78b060e1a1410b8741078202fc4078b1110261c3c1e987ed08b2077412f8263001600242e5859514561c8c056849507521ac435a8de90dae032c0a58f848e1f203c0ee873f043e188c40e83d1205902fe3c883070f16085c3428741162e1e54401872707460bc41ec86af0d6a1b5c05f87291c5a448c3ca82f10782077412f826308b2052c16680430e29052e2068009091a12bc276814b09723c443b740bf8f160c1c34287410f2a1c9c1788b1707b21abc71691230d763a9c1e0870f03ba098c18b800b0012087c6b687170e5e02fc5c690748e4f0c1c39348038d0a0c1c401482f8472415a40ac4bf1ab5200e3d280b107821e5417890eb005e3a6425787668fdf038c82b475b85ea3fbc359867d0d621a1c1d1836b04fa0a3c133895d10b51d0616d87b48d0b0c1c16d821708d21e5434287410fde20943f98aed1062205417a90850d6237a470e8e41100611743ad480384be353418f8dff0e551fbe20883ff060e0b6c10b86850a8e11a440187ef104e440c4074803860e1e5416d82170d0a1d0417a88030fea205c22c8fef0d6619f41b148038f2a0b6c10b83070d0a1d0417a8b17074e0f643588e1d1c821da628e879c8e831fc44168823105e204c1788fef0a3a3724358468580320b6c3ca8685104a1fcc41882f5210a16341d386b11c3a3d742d88803091a1da41de80431d311a1616d86851bb202c416d84690f2a0c344048bed1aaa1fbc22c87f50fd216347d7468585b611a434283bd0e4e428c3f5830d1aa91a1616d90fc860f0b6c10b8469060e) (ReplayFast.packedGroup 6 0x2e9a084c1a102122e9a08dc18f01ef000c0088105027e077c0c3802103420c6418b831506ae0d3409787250392073c312862d0c4e36cc6c685ff0c8e42f407b80ff219a04f423a811b02de2fe421885b90a8e104c2258580823703fc5ef8bdd089a03e618c83171fbd03de01090bd219a04f41f88611175e2eb421885b9004200dc0c1829d2171000e0d08bcd00062dac03980f717160fb42f7818d07ea0fcc68a8da70c2103de001813f01fe077c5cc8137005e0e5c1c98317063605b2001c0f900062ea46004003979a03e40d08bb30252046c12d83ed0bde4774001807301ee2dd4319865323f90fb631b863f0c220fc468a425b823604a409b802f0342096c0e1816312d1096e5bc8bfb00e647f431e86510c6a06341f98610823703f40c381a106320c5c21a811b04b611fc209843d0c2218cc32786531a2a0fd40c6807316e2070c5bc425b97ae070c5ff411b8a2607340ab8bf70a260d5c1a6857f13ca15a45fa40f9979a00840d090bd0c7a194431a80f902362db438b8722823704a408d40f9897204fc0ef825b021e0fb42258bd90386055c10883ef004242f432185f50c7a11f418a80f917e62fc47cc841f09be36721f7c34d06ae15fc25c813509c60c5460284fd11f10fb607e8137005e0e5c1c98317063642fc0ab8bd102db05b4006425b804242f431e847d12d2366c09a8bf701f303e45ea8be503862fcc283825b084a1afc21e8120831f04fc0ef8bc502de2f2209fc021031e04fc5c98b6f1786070c33b8bca827f063c01081a1002204fc0398b6e827f0fb41f7813e831f00840d0818f0e4e03ea0c7c1a10042063c39086250e4a2dc45b581c30e4e2de428381a1194e43045b6816f16e51c866c68138831f1c8401081a116ee2f5c039872d173e1c943128d8d0c9a04fc1fa818e8e5b00840e18bff0cef19dc393c5ef0c7e04e2392c011025e041a391cbab1762070c5c5472196f6008485e863d0ca2068407d416d82da00b238bc50700e6063238ac5250a3e2812386c9d10a3a272a382c5b90e091c2e0ec88ee8e0b10c48a946f58f463c5a377c3671d5d1b9e1238ddd0ba11b367178f708d3314748d346418446190215fc5a1057d162617c85888c47087c3114695876a3a3a248c3ab09211a462cf8e3c886743bc219468f8aba479233bc1ad1549034e2d480d28ceb441401a45eb877a1b9a2f1cfed006916261b48a308acb0dd47ea402b817a00aa1b8c04306e113be1d68fea88d30dac4d54463845e15741bd8dcb09aa00d43b88fe68837157c2258d6e881b433c6338c7d02523142203c0b3074e26c20bfccbd14fd04ee23e817f027504ce0998407197604a40968cbe8267103466d812f0266337a206ccb1195e04d465a44078246049c67e43b998ca0ee426f84e3193d0ee663184db18c10d6e4a689450a3a252a11bc3a91c7100161ad8a9b01620ea43cb879b0772249c10f86ab048608dc35786b11b2a37a470d8e3f1cba032c04a8097003e003c002860f01120b6e0e9897c846f0ea424a83dd152e0b6c11b801887730d6c3428a9a86b70ea43cc879d0b2608843318f3f152e249c5658a1b12fa074c2f589f4860f19746f48e1d03c63d742fc42db85ea0bec5438da914f5038626a809b0472016c70880e106b63d1a16bc01f00921bba11bc7990f3a1574296897d1436074c72b824283372a5c7668a1a817f184c7904035846e1ef401a920b0f2a02fc11b82db060e1c543c587a70f8a168411a85dd0b4202bc24a86af0d1a1ac425c84cb00320bd40cd82d6860f1e9401a80bf153a0b6e05f920b046e00d43ca82db077210343de80af01da0c1c2b391910ee612543588de904be362476685871dfe101c40e43078ace46441e3882710561de41da8587223e147c4078ddb170a376437983070d0510368458714880f0dd437043b98e2a08ae11591ce85b7104411b83ff006a159c16d92030a8d0b6e12f91070f3a08dc3de87ff006908de38a823705b61e2c3b382030b36129c87d901e85b708dc38a85a905b60b7684083bb20110b6e01a80bf0e2a08dc16d87a505ba1d9c38a8237006a1e548778207094e1e4c8348f33005e1e7434a879085bb1e9412f82dd0efe1cbc6c48ffb103a02046af42dd8446101c16e82090771101e11184a707731d8c0ea869885bb088c4d3855506da166c005800905ba0efc3b981d51df23b1c39142dd8aaa171c28987270add0b6e38a8f19046f1c5416d9015017e08dc029803485b708dc05f803505ba0064206840709ae08dc3ca82db23ea1f9a16dc7950e2a08dc206840709ae080c64487c4846f02fc01a80ed046e2a743d24237803208dc07680350e2a1e543e2878b046a35dc25c836d05ea0f7c35a86d71bca1d3211bc0ed017e00d41b687950f5a0bd41ef86af1ff21e2a05fc6cd07a600d42b3809b017e1bd416d87a4817f1b3405f82db046e1c2c3d240bf8d9a026c16d83d3017e10341ff87d106f2427484c803501360f4c1bc909d0ace1044203856486871a443828f6e85b70b6c366433781361fba16dc715066e0b6c1e980350ace026c1ba918c866f0cdc902858524121ef43ce8ff700690cde16d80350e7e0cdc1dc83430e590ee61dc8343102d0ee624a86b11c3a361c77d83b9083608cc3c7876a883714744fd43b98eee27ec3bd43438b0e1da475843378822159c1ff85470e2e)) (q (ReplayFast.packedGroup 6 0x67430f86b122a20cec76d80d4873b08c42ae839d1fd200d21cec54304610c6612d85390af10c5e08d8319062d0d3608d8316863308c473682310b421ce439b85428463046c11883178b42291a118c23105331684508423182e207241da859d0b2a16841ce8585071a0a641188c91158a24dc28f80af0b5e1bec30c869f1df62af475b819a8533168418c8a5483931684443834d10e607240b882990a4e0c5a14cc5d7069a095443981c902e20a6418bc897208a224a14cc59d0b2a0e3487290ff0856153c18b83e50e320a621f2c22f069907260e4834d8236222218cc51f233d0b3e1a5825b09f90a662ce8dcb21fe1a3c24241718b2a22641ce817104620a620b8c59502e2046c5348595071a324455041718b2a05c4497425b885a10ac196417184b605c414c822f1b9616541678de90d6243741b68aaa859f372c2ce8595071a02bc5058f210102066c54c425b853216742ca839d071a0f4412d90e521fe1a3c222854f059e0c5c3dc86d2862f097c888809f21d10b3e2eb825484b7175c14c839d212e096c0b8859d0b2a0e3455083a9125e2aac057836d1d8a2a647e0819a8533046c2ca8a6884b7046c2ca8a6903930e3464841bb899600620b8c5951445046e2ca811b02e2288a0dcc08d1f4505c634281708307039c1f241718b42046c0b68595047a08542c281711a8207240ef81b9076a02bc3b88a1d0ee6060c00c8dd50375077e1c68f088393046c486418383060f743588e1d1c0e34120ddca211d621254352811d823a1ac20dcc11b10e5060e26e84e51bbe16c20b6cdc12356243a039c073001e29b48ee411d86ea067208dc5950b4208f410a811b02da047207ac55d06ee03d4215858082db15742ce85a1072a0f441bd819902da027c8b68d6f222240e42158e6b01fa39320b6c5a10b3a06642ae8595071a43946b7842b22d236c48eb411d82da04740c185950b4208f410a88971a4a16542c283b5037216bc37d86190376152c6a141bb8b3a16542d0838d033602046ff8a54837316840d981a714aa067e6ff900f2379066e1ba83ea823b08740c185950b3a0e742c2838d033e04740dc819b1dd220e4496851f1d62447c10b8929124e02041bc83ea833706e40c1811d0b0a03bc0e481bb03be066c04382168337066c54941df8a3e149454b41c98b2a16741c68375014a0faa0ddc8930d7a22420dcc1b906f615742ce85950b02390c2be41b98b2a168411e82150b3a06640cf81bb043a0dcc0e4838d065a097c0dc843b205d06ee0cf821d039206ec90e873483930cdc39841bb8a7206e610e859d1c92372a06ec09b01ce037208ec19f043a168448e839d0239067e2d0821f110e02bc3c08783043a060c2ce8595071a29249008a4f06ea067c52881b907d639947258dca837302bc1da85a1043e1e043c1821d0b0a0204064861b0dfa18ec2da895e833b0ed42c2838d1bd238740ce80c8833f0ed42c2838d06d645443588de91c3a282c0cec6710b5d063e72485de8307060c2ce85a10331060e2ca8985030615742d08595047a08540e98c711ade46e40528c2a831336c421c916883071654555816d8b2a168411e821502d905c62eb8d3682db0754692411b8b42165443e41158636067207cc23d210216a40778c6b01de03e42899081022a27a44328e0313aa39c4480411581f2046c2899081022a474476e821d04420cdc485411b998642041da83b110d1045667a8f2a81f702c465040f981f625a484085a9047a03e40778cc319ea441c04789d900323c1c10d845d190904261118107a1e63d3207dc969148203e684085a913be03bc6618cf513b2276c259801908ba124c1338c9f0de23252061c299028d030626f8694806f090c7128fbd0cdd000e5ec81a1018203e408d80fb020e18bc33285f5006e000c5db896902a2082c1028109062a30045fe842309be11dc061849717d20a743784109872a0d5c2ec831509fa2fd46008bfd083a10fc271818908ee125c36e899f1366263c7d989be81f72e8407ccbd900062edc0a6896901830304091812917260304095812900062edc5e1814d17ee2f1a060c0c11765030e26f8477055e125a060d0cf0182030c0978131178d030e0848b9a818304841fc8003176e040418b831b1772045201bcbcd00062edc0b38bb300062edc01b8bd9029a04a44b4403780062edc080802f02e200dc0e8816501f210f422681a101821c945cb40c18c4a36cc3088baa806f05c418c831b040a1a6c0018bb702e208140b5820b0422054408d8489020206840dd816d030604cc01b8b5f17162e745cd84e7003500de5db8101091205b4289816b0e4a1894316862f1b6619342ff86650182007c6df8037076625cc058897312ea261411f858d1f8a3902060c31516c62d745ad8b6116ce2d9416780fb0846139c220884d12fa26141fa84610182030c32282a71ac5060e0018167176d05c60018bb7091204040c1818f02e2073a0c7c1ed0d25060e0018bb7091204040e8817182ce04fc0b6c319062e3f9209fc13312d103de10289d680072f340018bd903722e8401081a10e4a03dc312411b8022003c5b54109826a2e4a001c003177d03de18c831b1b1a067c09c40038006004401081a101ee042485e863d0c52041c0988123174e433c5e3410981ee000c09f811b1792077c0848be102e22da2084c1090246) (ReplayFast.packedGroup 6 0x13a670e8de90b1a37fc2d784e9016218440f24647924e3cfc54d46458d5e1ac432e8de90c8738740394611826e184231fc00514c118a64488629149d051e08e8f9a817b1894099404180820a5c05e8051028d18a63148ee3124d18f60ea824889bb082426e462994f616dc05783a914c218f4314863b13e6154c54b8a9906da125435886b31bd21a9c0658437005e286c4be91b50032277c1028ee08c7b18a4504863b95361e9c54c46298d2e277a30ac4a507820c2485782c486e337846d883708c2337a470e80cb0b6200bc8b845b781da471c4ef459f8d6243722b2c9bb02bd149e0219068896b010c86d90b720d10d761ae8f6c80e702c48de83b51e0637fc80b8efd00e50fae30a8dfe879f45fc09942798e2a1c32094c2f7215504463a481d30ee1015e7288057041e03b474d812901da083c74d8110825325a405080a71a1204a40918cff177618a42938120824704a409781230262339c8678d2e8253333466081350252184466a413f9bce033e1e78d17198a06c468f4057840604fc2de85b700ae083c0768e9b019e126425284b512d20fac288820f094a126425a85b70aca09e43b089c91396271c2cf913313a104fe1f584fd041e03b474d813e82df2ea40b9413f81da044412a816f027d0fae0768e9b041e0faa31bc3fd17010fae4f5862512d10f3e1f58ccd035634d202bc03506060f3c02b8ba48a9b153466484128c6b166c0fd430384c60c0a319c38b071e00b2312c625219e18a467f812319cd18a60928ce08c4b333466081290c23433c65b42df84c2098c16f80348bf30eac377430384c20c0c01a45f5899a00d486a43c7878e46522f7cd9918cd175e4e689d310c6271479f88fe86070c0c17045b586f633246f68ac922d9167e2de85b91f5515a61ba850c8227044c8e942b585f2099c15a454786da0f62286ce73207e47fa0d4c1b3182106960d481a51841092e107850d0a8e092c84a80e513d2436448045478406083c4ea446fa07211ba293c44f207204ca288cc3f0a2206c40d98c208a2330bc0da8ccc8a1b083c432450789a2158c78e412d825a3104626412d825a31dc0928c48825b049c0968c4289d302048b544dd8b360f043ef4485988e31d40d18c6c88ef06344c24475877e35d21fbd097071e060a19fc55d023a176a196c3bd06e60cb2084c2231e9a155c2ac833f0b0e0f241da80af1c060424532861f1c3a17b434a8479083e0a9c1fb4109815e0422226cdf70102402c6ff418d831a23ba212c3a71eba0bec7d8417f86ea05fa0c6c5a901a20634426897f130625cc1da80af084a163444286af0d6219746f48e1d202e16c42268975043e445c231c1e3054e17e2226c969087b03b488041cf877a3b520c6c18d109a25fc4b98f3d130e15740e78f3d130e374c4be91830a264392216c20b22ad0e762ae81cf823a3f720bfc1cd039e082c0bf418d885a0e742b3884d12fe1d343a4897312ea0ed4057858d043e3f8c4c3834d0a5a00647318d950cba445c06a91bd03c6009c04a818c885b25b41cec1a1109a25fc4b98975076a02bc1ce80051fc6261c08e842c88733694835442d8aba3e6c26a80350e92392c8b644258ace10b4212897e885b25b44c28973109a23bc1da8d730df61a7c77d897d076e324438e8974884b260c4b6898506da147c8358972884706648d9850d22d9106e24a86b50dae0ea40ec817d236a37947c78ea8882f03ac70f43f592be24b21f9ca9f112e2a5c1f8c3a907df27dc6b343ed9836310c0d58c7a87d7068c0d38cd88497092c75043e594163fec6f48e17152d0e4642681d9112d0d36059821f1f490c661ab84871cf50b4e0438f210533360c7e4423186f6273a0c6c1db0cb23634326818d07ea04f20efc5290a2106560ca851083930ef420b41c7806a416426b418f8b3a167c755818e8313058409f41718c260cec169411d839205c4118811b0312071c08e80b10b0a3b341ce82991fea1ec40ef8a9685333fd43da411d82e20724118811b0312071c7fa80b114422544442811d22bd071e1c6811b1922071c50e41df86ea0a620e3c11b03123fd41c68c91039208c454f81c715260e3464887a506ea0e3464887a10531071e05890628313046c0e38189071a32443d087a50a8506260b881c90462046c0ef81c7071a32442ce8595063206240cd43199526021c18bd1e9153d071e0b881c90462046c0e381de834b33340d28cc4838f03b405883b50b3a168400c81c721ca144c63e8f0303321bec6378619034a03220e3c0b1073a16147668a9706ea071c17e8a7484330bec6bf8f5c83bf046c1c68c91143a046c07683170032046c23185a10b3a06640e48171046202c42ca85851852323410c8a2102a2319c7588ca922be13a40ef4317845e046a0efc375038d06261da80811bfe186c37e8188838f0ed41ee819d0d6106266b98a9e8237077c18c834d06f615742ca85a1042a07240b882310162046c2ce859f071a1e1c531878b073a298418b8413038e0e444ba8ef5083606248f341c78aba11242bc8a5b0a260dac8354189838e06221cec36513dd0d360e481710462046c50983b50b3a16541c68a671ae6447c37d86191bfe02040cd8a608633046c509431786e60c6214cc59f071a08bc26582cf20e108c614c834d071a324411881c9062e02bc0b885a1073a1f3c80387cb06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc07c8525222a0d9c08c8e03124104662928cc3126202bc7908019150a186c37e914481f3046c0ee83af09c603bc34582231c0647b47878a650032145c0be81db01f219640a08d8d0c9a04640c58c5718b2079c62a468b803203bc6618e6f075e0c74491908f124a0c0449082731925138e08d80e100322894271820501f1138e07784b518b9046e070811b03421a2c80384e315461494701468b83423b8c25e411b82361a2c352ca25143a1a4e3d384e28d17006408d83af0d16088c34983650f4e214c0be89848d272a842ee8f0e8d1727a41028d05096b05f44c3411b9dc6006448683af125224bc39a89310e62359c3588e1d1d1e27ec24985131202248c8b682050abe156c25a40e18d16046c07086a50d260c7411e8cc301de09bc2a582151916149448a8b3301620b4c59146a58d161a4c077826f1986404432380e102361a940578f210c361bf4555905d0032451454046a5863a038408d869301de09bc2a5891919591a76104904e8d271a2c349811b0d0a1a6e803892c884b0f0421282130b851a4e08d8a9e8d17046c0708a208cbf038c43e4611a0ba28847158a9e87e7163405783cb075e0c3c32f8e1d0bda46f472080230c224772070c3f301c203bc1374661842242022fbc21120cd038608d85f715560fcc07090110031038608d8a5507e603841fa8651060d03863d8823901c200d479d45f78bee0fcc08d8205169200640778c5d0ca305f44c1464f895a42da323c0e713d914c629891208c07331c8f743f3875e046c34285f7153e0d941ed86b30cfa1ac46f486af1b2a068418e864307ea214c71a87b30f5e0fcc52a892d010602148098e1b1c7e180c04b801f026a179c53a860506c5190e2d082350a0e081482681410ce6064c0fc80ad019600bc86d85090c7f04848b3460382360ebc0578a0b1f9e0b540658083010a1ecc3d781db012e1c022fbc11b13c90fce1f98a548bb7391424e8eaa838f0e2c245411b838e404408d45af83a623ba08dc1c7047a16bc08d4321875e0c841938087122d16de8b7815e8b5f439c2ae916d0a2628242f1852d0f421e048c187b88237046c7a04171815e05c20e3c0f5038d1616077887c82e33c840b886c08a13135401a8e4881eb15741bd858101ea3c241c68df508d913466be8081012638ea0e3c1c7003104b6071809b06f6363c71d8401081203fc07e808108da04b472e875084830bd449241c7875e1424120836507b61ac435d86b51c3a3a9c36b81c71cb60cfa0e3c37b0aba08c42be85810a2614ec2298245043a177c2ed84b909aa1344267858509e2071c2d782f51015090634285f7067e08742db80af143a3c846f48669048225fa2fbc55d046228244948aa10a87294410f83078b1a02c41228667060e19a2284ca0902fa157428485dd0a860d9486e86b11bd202bc1d780cb0d5e3654359867d200e0dec71a8fcf05aa076c04b801f0b021964229860312ee0d8e1b1804a8bbb05f44bf45b78d0a24a22d5c18d136d15960c688fa8a8705f4861850982fa1a1447744e39542401c51144bd925212ee486892f096f021c836429181d60a42212c4af1dd9085e3098de90c36197433486fd237a090c12284251c81067e10f80af0192085c0cf86131bd236543348e1b0486091404a842582fa369220dc2fb00310fde8de912f1bfd0cf66d08d008623006454b8311003a2a7407789270136015433a80db016a1e648894311856e19441d9801d0622409c54991b512f90c4616c85a115260bec20d897c808f35ac02342d9949e18fc54942b7803a2982134c65f0c85007600e88908407080c7f840478aca35d200ec5b701d2293c00e8729008e193c5494047803a03b434e86a30c8e2d12019c22d07ed00760748a4f124e00cc00e8f3f212a2a4a019c019149e249c00e80ed0cc229ec01980471ec20c0454c8a6f0dee2a1a023ca7b152e456c3818e1d1eba2a62019cf3f1525007634d8a99003a1a4c3308a7b00661f2c3e68abf1586150c648822f15820e342ee804709722aec2fb8ab682970e34023c22f0a1100ce33080191d8229ec7ae86fb0d161bcc34684930766052c4b0881910362cf458e828f19420bbc5038f65056e09a41888313097612f4023804900663c5a0a5c0f11a55007654c80ed0cc2052c53d8a4f07660b645a1881110262d2c2a1822f168e2544501801d0b550b6616c822f09aa372c7ae86fb1cc22a4c10c913d06da2c6a16ccb45163a32047ae414b94f6052c59b8b391576109459d414b953229ec352803501da1a4c18682d90f962af455f8ac3156e0dac24985430296317c64d917b09c6326216cca7b0d4a0ecc2c682d916862c641b58b831e450b6614784931eba3284379833d17a62fac34684b71b6a0b62352c2ed05de2d0a34dd10f15351a4e05780b112691a3e1c583990b85153e2bd855b0a9d19de22285808cc33b6414e8651952613a4448462989520c246f0804301c61942274c62909d218fa32ac38d07320b1a329c6131bd2365435891088ca3194c03790af12dd13a631486510752195488786770d1e19844ef820b152e125435884e915311a3e7308495152d19561d490e50a26443c32a83db06d643fc076840d135119de54b84950d4a1952338c11d1e0119563588e1d1e062a62328c6510c51194e6d081608ca303a4323464f9e7e249a308ca8b0ca9) (q (ReplayFast.packedGroup 6 0x154c1a2857f1242114c02fc2f71e4d013610e87350e6224bc747848d120208140a08e53032631fc0af810f21aa017a013c0db004a0384013804d243224c405782d2809b01342278aa306ca24c40578a5905a60c7411e80f9029215d42824149884a15ec1cc861481f343bc1bd831d22da35bc28985330a52185484982950efa1532013c025047a09fc0128cf501c2009406d80f9009a24f455180af075e359c35786b114b22abc3e187bf1b2a197488b8de91c3a163470d8e3f03c6009c6ff85b1012e02546e180850be103e606d80e11261013602685a905ba013455180f9015e0d94103859b06f6289436087c50f82144c2da8e870932052426181c681f30134103859b0e861d1448d85b5010e126411883c101f23bcc14a82e90a260b2c192902a8463021c4ac8fa712a9081e2cd853704623ce41038f0508ce382c2e0838f093213ec86982df1cf5113e551844f12ce12dc48d40038102000a026c931015e0134227921905a72a1453c82d31449113e5578aa3096e1a92026ccf50099103e73d9018809b2abc51c8931015e0ebc18e8aa306ca454435786b10d6636546f4867d14161f143e089870102103c54a8e3501aa04d40498e3b009a29e454882f12349103e05791510d6237a4065802f0f821f141bd821d13d208140a08e5302c605740c9905108123bbc24d44098abe156c24d43d98952149a166c223125103e61b283af07b23c7c7a986b10a2609946f482cc81b7009407c80da8803074c4c343ef92fe074c50e42638bea098c7ff803481f30b4407c40db804a3ddc0708ee301b60fbc2008d670d6237a452b80b11e42288a200c36522a21ac470e8de90d5e197425b83c5075e0c3c51285870d2a284405882212026118c34143ef95422a8c52882210312287206dc02507de036c6b343ef8136038c02a80b715ea0c0c1f5c7a10019036e3588de9075e026c071805501b63b9471d433d8b0e447214cc087053203120fbc1f71b9a07f2166c3c1094a0b3477943258d4200bc8d642cd873244e416643078d3a2782168c23d04ff1b541a7412d810e0fba012c0250031030e0588f2080bb12fc75c402580ba37ec01280c301c204b407c8d670d6237a413f8a5901623c84512427f84fe401c168412d81f20ebc5288aa304fe40f450e8613010e397207cc31d0136038c02a80db016a038c04d837b012202aa061c05d0342009407080c301f204b4168cd670d6237a43578d9506ca0ebc05782231ff2036406588531c6a3f3c00f817d012e076c02586090cb504b61d783651ace1ac46f4812d06ca0ebc49e8853056705f4477412d971a0dec04d812d066e01541308263006a427410e82e105ce154c17484b9207503e60618365075e03e47ec84b510a503e60618d670d6237a41d78931013604b40718e3b13161f4a061c23d075e030c55985371546294450f85931bd21a0472e818701023e344f040c39252026c19b80e300aa02dc10e8e3b15ea036c3ac8081015a05f4344404d80b2019c00685fb01850096771802501c20ebc026827f044603e41b2900710a605f44b640f9943a177407c427f9252359c35d8ea7121a1ab4477404d926228948038aa2804b017477180e10566077c29b8207171a07741bd83af04fe01641838141064a0d946b386af0d6236546f48025015e38a41118a0b019612e44298fcf010200bc0018a3f02ee05f404986db0e9a113c6b5402580b20b44477817d19da305c012902123b20132192c14104fe01641688207125202bc8c9897f02fa47846be8ced182e025c8ed430781c20acc1d789e106ca2404111914b10a5077e2cd855b0326077a13fc20703ba0ebc18383651ace1abc35a868d0dae0c9434b814104fe088c7fc885302fa25ea13fc9250e6623bc49182f5097e05f43a08e0f225233b4681858f04fe107c361432592023fe44ee430792522a244bf84bf02fa4782159caa31ace1ac46f48537040e0c744988987141605f40408d0303a20c7c19e4217897e0aca0f3c911122504961048c5c82331c0c6f483ea8183161c309861b018103e611180871129017607080f9024a079c077805d155e24bc08c801880bb330c1aa805d0032295c0588593151e2a0c19287fa80bb01741aa8cc3166a2d044e08b59148a0bbc593845d13e101761aa8cc30cea2b2c20480ff081e017426b8a3e83cf085c07c8401033e0064110830702fa079c4774401833e006448e8f0f02fa25ca10bc0e101f204940cf8a590032330c0708931150a12d47f9412581f2049410b819f07e7295c1e3c92f1e7e2a8210bc12501f2067c00c821704420c1c0be81e70ac9085e48e87a714a1067e071809b191a21f471d81c522da15ec2af846d07fe1004565412581c203e40cf8acf16aa2d646b381250d76259c753821f048a05f44e0419f81c203e452c8125003203841d789311c32087c0cf80850106085c8098aa306ca359c10c83f30d6104961d780e30136323443e8e3b010207040e28c7d1cba312c2bd8de9219e1ac46288d67024a26e2192c3c70e05079e1108587075e380c8f6819f0d02020c6d240fb81f62a42060ce2d0dfa03042e8418b8afa36f42c04189875e149487b8ffc80bb2b2c200840901fa0404207805d096211b40c4411ba0520c9207cc0f901c2046c5578e6f125e00640778119930a05f411180af09a2225207cc11b01c2) (ReplayFast.packedGroup 6 0x135401a80af06e60ed450e87a11512392c4bf86ad0cd237a43438e1d019202045718a7d05de012a084c81f104204245a84295840e09fa148c17d0a850a362848f1c850b282c66e8de90676167a084c3b5015e47b4701810903663a0a13fc041004608f416c8a09152618ec493426d81ce389a118c10304610976119805b06ba0b82118ce530ec9085e1b98578840f14f4903915d1e0e15ea0c4ce690a110446783857e809b36447b14041808201347bb811101d6365c2e5867506aa015481b8e768223008c020804d04da0d5420b8f7714f60ecc00c8a99211e2a1a026c04100460624771804d1d0242c4040825f022207d404d80e3011a02dc3c0800c82233ccc74090b104be020429a8ee30136038c6d880b702220fb450e41f584420ea42c982851cb90136771804d0cbd079e0718c8c83c7161c1d482210c8a0a148fb82690e05044608886c8815b0e3c05690a0831308f477182d881c3038c51a4041847a01040708f77082e0d540758291150a39bc0c4821516fe2abc07dc3b314b203ec00c41898082038414881891eee0edc1aa83770a7a37bc1fc83fb04b60d2c26b80eb077200620cfc315069636b20c4c0e100460a4454d40e180461a1407085a924262a8c54d8e8101020234096c0e3075228d4056812c81c33b8c32f8023009b3b8c070804c818b0bec1ee86b11bd21a1c70e80c481c3026c071808f1c7503168a285130097124c2d88afd1dfe0994370404184da0a7401180e1008243bc0c4804b0a6a3a041b985eb1de63bc404083990b2e328c41487f7005e0ea41b58fbf0189062614e843301a213a44064041853a3964025804101c6457443e404180aa010411983031ae200340b8c0ff020205ca070c02301c21a1414e804b0b52484c0718e81011a020451a80ad15460ea4096c0c91bd21ac41ed836b0fee444a070c0e31ce2067a068c3730a6a3ca2037c023009b08f416c404b89d22d12013c4e9152500967168f4c8047013401380ef06f23bdc012804b044601bc012802303122aaa037c0231441012e01380ef06f23bdc0258585004d017625f8322809b013401380ef1986009411180af01a20f2401180e1075e08f402e823b00de0c2c74a8c8f14aa2a045558593143e29941508e0880df008c012805d14aa036c4f1405d804e03bc51c805d06163a540128023075e1ed455587b114ca00bc837806e824b00d4837405d804e03bc012802301b63c3c555812513c90136025802706f2008c077804d00ba0c2c74a83e31e6a259202ec04d004e03bc6618379004a008c02e893912ae258c4b2859307760f8c4a982e90602085c4ad405d804e00940118355066e087400c8a5501b60174546404d804e03bc1bc802500460ebc026830b07c60e3c51a892c809b03bc0268f351e110136661895712c6423c760895a8097009c0118e6f1259009e0968027004605c40f18a54804f009c0968023009605c40268a2683c7164c1108087075e3974309865d03ea37a43348e2d0b9e090c19c81a7212504b6011804b02e203841d78b53148604b456641718096009c0b880230d3628820b8c1710046076e7ab89e482e3012c011861081f30e3c73e40db8ca2006206cc223125901366b386b11bd21abc716865d075e02c42c982212026078c0f08e5d0b9e1744010847d027a020c2ab90d08097013401380251ace1acc33e86b11bd21abc6ca83650342008c1d7831d125a1ecc3d783e5015e088c06c8fcf010a020c06588531c6a007c04b84430bce29d432c860503b6012c09a82d705da4692026c027004a359c3588de90d5e19741e48023075e0c3c771804d0162164c1108e5d2026078c0f086830f6a1ec4040802f026e061c146809d00aa3614006404d80462952013c023153d00960708aad0047009467a8023004e036c01280e1075e013407c81711fc6071e8038a1082e3013411180af047a287479086131b2a1974716823b14a23f3c16a8593069201140f185d5026e12e40bc40f9804e038401280db0046013407c8171200e009c1118e290972009401187730ee2359c3578d951f9e024c3588de906f6282c04085b501561264036850082e303e40268223143a05c428983068293129c36d40f9809a1a4c11186a503122a82026c04d127a23bc49480f91c690136026892f12520c7411e8d670d62361c1a786970d3a144c7068321010e079a07cc1d3121901362d484bc8047009467a804d004e036c012823d01f2008c13f83f28047009c01284d9004503e606d804d047a009c01280f904fe0f1c49d40f9804e036c070804d127a0dec0128587075e0c7448e89291ace0a1435786b10d66197470e867d12020fdc07c8da11bc101360128cf5004e009406d804d044602bc10384d9075e008c0a483651ace38d442987b70f761abc35886b31b2a03646f4867d1f9e282c0658097012a021400f85e9130a29dc303813506c505261038aa08047088c05783c9075e0c3c3d38e030b0e148c532879f0f46042438187091bd238742f6862101923a3c011847905aa021404182a7092e0b5c12e86ca809b0dec6648207075e052416687350e6224bc6b3804d0d6238744fd8e8f0a2612342bd916d08ce156c73d90d51b2246da0a4c207125e24a41b28e211d2e144c7e5404d875e24a46b386b30cfa1ac470e820706f6013449780f986ca27ec74b89230a26))) (q (q (ReplayFast.packedGroup 6 0x2abc165c02305960b3611e8a9c85970b2c1668cc320221a1416d42dd81c20e3c78442db804614744918019228a1be435388b511dd0b4e5a4801885a3152c10a8d42859b0b2c30b8023006e147449883790136039c6568c8d1e92152a165c617006e40441884295843a0cda148c21f080d036e06d8f3684d31bfc011426198d2008a06dc26101b5098e20e8cca847346ec01142179df2008a0fac01d1155035e24a8022806f159c01b40c99f3a13042629181006a37b2038c587076a008c1118f4f0e0638742d881f5079602bc2aa8639068217b415387090c42035c6f480c9001e007c0388f8116ae18320fcc6731ee507d61da8a6483b73fec011419b953a24ba0c8c4b90305063e285819a8307394c0a0819120de05e2096c21b1a4904460ea890c81eb15b427385ac8047008c0ed40d98ac21db2037c239018901061db8182805703bc8f840238c2e00dc54f8041006e04b41fa806f00460efc1d4802b01ea085c7f181111f720362096c03700de0dd40c7808101c628d405a802b00aa0c0c3428041025a07d452a402380de01040f1821703f2010401b83f50752008c3298aab0c8a0f6c19d8e1b04d2187a0fcc037008229520f1c0e304fe21f2037c04100dd03661ba8285010225c2020c03704c60a4406c81e300820ea44968a210c8207e4121429184c6172c0ed8375006e0f4c04d80e3016e063c8c6808d0f6200320f1c263006e076c7998ee303c62a7a131c037155a2d2401541db806e008c54b40db87fe1044131402b806e076c015811101b201041d4892d0c82036c12241e3806e24b43d38aaa83b700dc015802306220dd402081db155a29540fa8081031d076e0f1803703b5078e0f18ee30cbd078e01b802b00460c4479980411dc62ab452a81e3155509fe04d80e31d7d063e04d80e3015500ae00c80370056008c188818f1e661a1402083a914aa2884496834d03f3074c4c1418f804600dc015868507ea010452a8aab0c8a11a453a40c5831e3ab2015c023006e0c44062827f077e0dd4015832f04be08d414889bc8057023411a83bf0b420c5414881f902820824084802b08220032062c019004600dc188837504fe010406283bd13e60a542b0819a818b00dc55580c515010a5611a8d7709aa02048f18041006e0ea44968a8d14160bd48e44291806e1ec213fc041046a27cc6bb80190ac2008c01b8311011e3ccc1ba80370f622aac28480c50a8a399c5404217806e24b20fcc03713c9044601b8aac81eb00dc52a4041953e00de01b8cf5006e185c01b8dfb006e0104011892701ea2a6400c8a9b1e1e05f44be4037808200dc08882171d0202040fc827f01a20a443e0823684ff1cc411bd0b104be3eea0fcce8101023ccc06881f8842f00dc088804100460b4454983a9124e3d0c7bc8a1b042e190416d8242842f3d0c54d4147841205042db4111808200dc0118111028e085c11b8e81010209fc148c223050909fe0688e81010200645128a0b1bd219a43568986846f03447408081046e24c40fa891c846f166c8588535077e240426e82091fa6171a10bc0d11d0202040fcc92923262a8c1f780af23d62b1a0a3c111028e2a4c1d48927015e3de400c86ab14361ab44be4147847a282416c41119e66439c088892700323de41d484e9047a0bec1ee8237069e1abc0228d951f9e0b643ce879912fa2a6c04b8a3902fa3c347fc84b9150e0504839814723b6314a0a3c06b0db63b2c53741119e662a4a060c5130dd1012e1bd853d011e45749038fad022100de01b827f00960a540fc81470182088c2a98fad0102085c3d38ac7059a288a10bc08105a5030613f804b01820a5401b81f9028e0b2c5514147852203045518aaf0f821f144c382dd14f20dac8a886b11c3a085c289852b0a72051a16ec465024246e42f742d3844602bc55083b51d063d320fcc03703f20a54148c22305220ea43d386411446090c166c1d313090a461f791ed154107e613f804b052207e4165c04104fe012c0608295006e0b742ad855f059a0b4c1658a790bd612e42668a850bca2a420fcc04104fe012c14a8037052203040fc82dd927a0b320fcc1f90216144c29582dd059a08741698aaf098e29e41b590dd0d6238742d6848d09fe27a40328d7a85bb119416982cd875202bc16642d385961f043e290d4859b1aac121840114490b2e10e863f13d10a460608aa283f30dcc29c8e78806f010414a827f009603044948037008224c20a3c5ad091a443201bc147125e0ea448685870b5e00da0a3c93107520874893893d125e051c0fc82170a2627ec37d8e6107b60dac49041f98b0e0ea42a9855f12420dac1ed86af1c5a173425c863f1201051e2c38733121a0ea4232892106d60f6c35786b11c5a387474789fb083e146448081410c7e12e426684f90b9a24942ac82f1130103066e984cb028d012e0208295009607e41488019075203045118aaf130a190435640c18f4e28944c386ad018229e2148c019052a010402581f9015e0ea419f8a09043a1aac122817d08ed07e600c890d11de1ab43378e6108d22482062c3a9018904260f9905f03f10306718846880970a54020804b1252030451d8109169d03060208295009624a4057919315420ed450e8aa323da380c78781b301820322025c019008209fc14a892900960104550829108ed012e550855d1e3a) (ReplayFast.packedGroup 6 0x35c35d8ea7127a090a023c0470322067400c914b04c225a2023c0470372088c0ce80d70322087407a86b30d4e0ea401182051ca61e3c1188019032601a46bc839b028e078c3a681d903b5078e283859b028235ac0f141db98e622d42a98513051a12ac6ba414781f20b7c4c34069832206740dc80f50032011c10e878f040a088c0a389f30aa601a411f8d0480d303d40ce80d70d661a9c011836d006e15c42b780690a26147476a8310828f051c4c341b98322067406b86b30d4e008c1d480ad006e1c2c1b681db037227ca0edc70b003223bc8d789308323064401180cb033a064406b81db008e088c4f486b30d4e008c1b689f30aa615c4789896883b706ec0c8c047043a03d40ce80d70d5e38b401180ad040a0b341098191015e076c6924213894e085a0c8c21d040a19cc4978735126206447b841bb815a2402023c047033a035c35d8ea70046090c065c1d912d1011e109803701ea032c7998311040a05040ce80d70d763a9c358868700460ea41b680ad048e02bc00c81bb0e9a1d2411c85070a62413450680468473006434b897905f6261c11c837d091a302c15842478e16091c124c2b3003108e60a090770b8243ec4dd86348197084c07a819d01ae1ac46f483a900460db406580af003206ec4c290a70c86261a109c023047a032c109814900ce014a10bd0e10209084e065819d042608d41664213815e035c35d8ea70046090c0edc1d9135e429c4c340cb833a035c35d8ea7004602b43858242810b02bc06b86af1b2a088c06a8097012a008c8a186b11bd20ea40ed80cb1f22021400fc01f0c9107de3ad82d682db02bc06b86af1b2a035404b80950d6237a41d481db0196003c00f826a828f05f41304111a0fe0692082c20901f235e207ac19d015a041408880f5028e05b41094147833a035c35d8ea7004602b408c823d042e08e48d8821d127a0b643c08783137903d60ce80d70d5e04143588e1d1bd2197405680f5142205b40398a2281eb04140ce80d702221aec75386b30d4e1ac470e802306da02b40ea82170c7a087449e8c2d023a10dc07a85531f0e0062088c105033a035c35d8ea70d62361c01180ad006e0444121821d127a05b4864811d1df6051c72f8311077e2e9439889bc828f067406b86b11c3a02b4011891d145e24ba07ac51f01e90416082819d01ae1aec75386b30d4e1ac46c3802306da02b41838213044608fc477890d1fc21ab477d8b2b0a26240400c892705c224ba082c19d03ee0c1c109823f020a051c00c914b041234920a3cf19144a08e454d89e9077e051a082c19d01ae0c1c35986a700460db4082801902fa26144c3896d13e604b62a98436820b067411e8307042608fc096819d01ae07dc1838213047e08740ed8081015e1ac4011823d059a0d2c5128aaf06ea147c082421381ae1aec7538023042e090c0ec896c83ef08f40fb834f004602b4088823d025907de01180ad0222067406b86bb1d4e090c10e80370d661a9c1b6893113e60b340dcc55308e615c20cec023033a04648d1419d833a06e40118223015e155408c8e2504864524563851506fe16442c786670cd20cec04a809714e6450c6f487070196106421f800f003e1e7c37a41bb82fa0b2a0dbc3d11e96129c250835306be0d5c2379052828f129c0a38294833b06dc0dc832303763ccc08c8023006e06743d287a112fe29442cc80191e963a4c8298e890a8243b44f0419d8232008c8d180371e320c441b4897f033a006422d82490cd619b435386d70ae2154c78e84b909aa13c454482f314e106ee08c8023006e08f40dd8a1d0f4a1e844bf8a5104721664549801906ea0efc55484cb059e084c2ed9035226e414a0ddc0370046046482585071e32006450e897f08b608e41888375077e096c7c58d22836f04640dc81b706462a84011811903ee294410f83252346090a0cec507046a25fc0ce817d037506de08c81b915462a840db8a51043e0914192c6670cd219746f48e1d00e506de08c89f30aa6008c8d182490cd61a9c0db80191d2229c2039c0230be601ca0fbc1b70232177400c41b78996046411a8507033b18fc4f04105833a0ed46f486571c3a032c2d6802f091a472c0828db1036e0cbc0c3838f03ed078e3018dae8373046449480ad8372078c05683251e663b8c01183a90cc625cc527833703b224aa192cee300460ea43318a5723f60cda056cee30cbe035c0118ee30d661a9c3588de90752198c1b685550136046411e8a110f061e040ea82171ef63f8410e82d90a260dd41df80ac852b08242538d7483c7038405a80e3013602dc08c87a507d506e619286851dc6035c3588d87004627a40f181b9052a3bec512821103cd0a560028ac28373078c7998a25052a085a056c0ad037239920f1c02306ba078c1b18005190e2aba1b1c8af159d0d760118a5912a22aba1a5caaf144a12dc54d43258d0a0c8e08c8aa286433f4c0b2430781ae1aec753802304c218f44b6425b84b611aa181c3b51ae50b8610484a708e90b7e28988b485b73c6400c42cd8a0e132c31f42cb83b2187208ccf15023109a62388c8508b611644d6411982320b34011411982320b7449741198596046401186170e1609a4493411986f20b2c30b809b01ce39bc1da80230156020408d8a4f0232448a08dc3690a3a046a165c023047a2a74165892f1eea)) (q (ReplayFast.packedGroup 6 0x14865422d800a08b2130c355000a0a0c447425b84ca1a1c70e8afc81eb124c07a425580a6225a05ac0051119016e02980b5127e25144a0858700b5094e6b485f8849b161c2aa914f086d0926002883880b7016c1134247800a226a122c00510c9090e4538699114908e600288968463001444c422d844620e2113c3ad2009085e002884c84270eb428e83691d85083e1b480ca83b7076c17b82ed15a507de57f800511c5031626a8035020203120f9cb15163e2cbc1758b3e82372c2c08d41e386e614ac2bc41db95aa0bac57541bb886243120dcc4ab0bb506de1c68db6835b2bec00288de833b110420e84611ea21b42062c1690189064605480a306c1042e295810a807b063442f40398072000401e418f86ae0e542ec416f892e1b3c6e2416d9aca30c20a3c85505da215a08dcb0d16260be45944119914623540598ca0821322c428e81f481f70a0c46a40f587623a3a06ec9410926253206bc0d715d2087c55c40d78446089455840cd90da3f5c84040cb8aaa161c38740bf800a0ecc1da8ae6816b2c14029894c815b27948ad8900813f0de404d8906812f0ca42404071800a25d202ec1bf1861016e6b48698809f01e4048403386f639d429a850d0846033a012c24b1c3d008e01189e100e201740198023004a2a8c04b804f1a4a108c68c8a1d034e350c29a8a5100b60072027c04f1545025e0128023006601c4551820f009d020e0a1816f02f1013e5509185143a013c5284071806601a61008ff080bb008c4f0803300ba0074011802521f22a7a02ec0330046009402e8a1d00d2083c54f8d2503ae25fa034ca9f230a2a8c50e8069154101760198025004601c45518201015e2a7c50e8227028241e40f9805d01022a841da85871c2501761ba805c80e3166c1ba8201013d01760c78e6480b702bc0414033804600ca027c6b9207a47cc37981ad13f5008e012805d212a16a48408023000a013c5098e1f06ee0eec1e680af000a016c04b8071148e2984041d03d017d01c68fc838480b700142cd82090b8614d43c3878b14c2021c02d405d804a02b405a80f100e2389c00e80cb01e2389c00e8e7f0106288c04387291d8200645478a8300ba29da041c08301e2389c00e8d93074239fc06682591d82285c00c8a150dee2862066c587061e02bc1e580871ffa149419c89fb1c0a1bcc37d86830c321a7c0668327054a292a038c0252236007403880cb93ce27641b38ffd138501c6078854b003a02bc0388a2320c62aaa038c0af00e2288480d85551c0a322c1008a10816b0094056911b1db2007405a89e713b227fc3948267055209cc2598d4e816b020c557911b003a0c3c76c87291d8203ec54240ad800a008c0278cf514d2001400c8cc31d82297452d80738dee297a038c52507c23c82027c005153a299a012c025009e01c40398928813f0504113810907fa14bc26e827523fd01ce07289e1041e08b41264071804a013c019405b8b3608241c385c317b230c4255849d013e39ec7928dec809f4254797807080830014523402988b20d0c13e8712804b00944f0802513ce00144eb911b19220e3c4ec8a5311fe242c19e8904804b00940198041125237dc529905500b61e8401a8028808300cc4948a53016a1e84027801d15462a8450e83b5010e046c54f4033800a298a012c073008203c40198e2704aa007410e822d126224344978025123900ce019890d125e24b448e83030df61a7c77d911b00390106039807101ce0104011808504da02b410e80dd071e364a056c00514260014523802514c1025e0028786810b00145344041800a010451982d080e701cc041c227040203c412940739cde01c6002891e804b3ff42778339004a1bca034c51f006d011e57f849315c900de1da8eb280470014535401f8b2a3d2c84683530ac615847424005800a008c0ce804706da06ec0658270800b067406b86b11bd20ea40238e5d2026003c011801f01ea1abc6ca803700d23ccc10881b7000a00640418071043e38fc2cc87470e9605b40fb897680e3067405688ef04920982034c023033a011c06b86b11c3a37a4357865d06da01a4138821f00e626ba034c023033a007c1b680ad11de1c2c49782611c66092410e84cb00d2117c4904047808e25cc01181d9003e011c0ce80d70d763a9c130824302fa087400c84cb1cbe295c4708069803e011c07a819d01ae1acc353802306da046411e85710ada154c289851d0bc20b641c68ed4803f067406b86af1b2a051c023802300d207644d282d50752007c038866314e61d3c3a9898f097e05b2038c0f500e23ccc01b801f0622051c0ce80af01ae1abc6ca8047004601a40ec89a501aa02541a382d50d6619f43588d871bd20ea44c9875d0ebe26fc8098e5d02da003c17a82d71da626b200fc19d028e011c011806903b203d40388f330752136400f86630e9e1d4c042898c803f051c0ce80af01ae1abc6ca8047004601a40ec89a501aa025c04a82d50d763a9c3588de90752264c3ae875f20263974122800f003d01c6023819d0752008c0a3819103b206e43318071132106e60a38047004606440ec89a5033a035c35786b11c3a37a432e899300e627020c8c023033a051c1b68271008e06740568023127a29647b38a56828f011c0ce83a9015a008c0a381d900d1051e47e866311e101a60568047033a) (ReplayFast.packedGroup 6 0x159c34281cf001f0124124800e8093003c01883a7000a2194102888707220d32018c0050199003e08c83a7078a1a8c4eb82050342221435786b11bd2012441d893312a2321c80b8dff0b1a146c0cd800f017e250406e848f00620a9c07583130112182c3078d8d0c56192c09e810d030a2ed40a68b8e8093046435189d7040a291c44286b11c3a37a435783a7078a0684012858d1c8202fc113851311121e243c282d9202e37fc04783751daa003c733838b14ba3d7401882a7003203ac7af83410626297c7ac808900923a320e7c6a314d1066e28981cf06b5052e002810882331a8c084c02514c5039e289851d01cd03ee63e8c67081a04d465240f58102023c820801c81cf073c00e40cd804a224a05fc71f1109027e099875680b7082c014c9e1004b00a40798d2b004900a678a8028808f006452d845914cd00de5098efb14cd00a602d90110052009466180ef1e123b041f49083071a0ba402380370671011e05f800515fe2b941a5804715de2b64188828f04fa099c1b3867b08ba268202dca9d0ace4044014805b0c2e0c4202dc567202200a4002802519860c7404f80ef04de016c19e409f9eea009202dc2b3129100a6012805b221e016c014802519860e7488d801d1d82404404f888d1116006444b852118f2116424888d6813f220443c888310ee31e443f405b9e2a009401482150c8e016c54e883880b7282444b4029869e03bc04f802500520ce46c9838d006f37d42ae8377031500a604f80ef210600a41ae80251986039c0ff820b003a033401b805b02962c3a02dc3ab061e016c08c88e280b70eac187851d00b631e444f91971171016e45e88d31142099c14782eb0b1a016a01bc35d01de420c073801d0756330c04f820b019a12cc012835f11ca2304596836905f2116401b8ebd11ad00de17c8b0f06020e3401b8d491bea354a073c0ef04aa00a204fc0ef004a0c2c1f3407383fe03da01bc45905f246844b54029805220e479880248053039c41c402587aa03d401180fb006e00a40cd9083003a330c04f8025041601cc76f84b30212099c4f382a91a9d03ee07a83d5004603ec01b4109813e042207ac89b013f0f5404f802301ea00a401b8cc304160b7c039801d033641244ec40f5813e0f5401180371986082c4ed4025806e0094014409f805200dc661821303363d848418e1f003a223407a81f5013e330c01480370426066c7b08e1f111a03d4841801d04ce082c03984b3019a353a07ac2e9118222f4180858701ea416c45c409f8602027c43f85a710f5084e0148259006d07d670f8898833703c401b40eb8b1a03aa084ccc3150903ee10589d881d702c434140739f8e1bc42bd4037806e0c9401b800514d6330c01b8005005233d47608a5d000a29a40028a5b00e6006201bc0291bf6226c4448cc301de4044760908305ba08b401b8899111a222c141887f013e236201bc2dd01de03ac102803681d703bc661901109660334654409f8762094a02dc3b10b660ac201bc22d233900a601483d5004603ac04f8cc30052016c88d80f3006e082c84080fb003a099c86f40fb964a2c8416683e881d71ca402d409f998600dc540405b9e2a00a4002803719862b945838b05000a404476081f715de1bdc56c403780520f54011834f07aa00a40118cc3006e016c10580f32102027c80882a922f9027e88d801d20220b2c598405b806e00a40028cc3150a2c2430b8af920222c0c63c8adc806f00a402d80f32236007404f851d1f6e00da04fc029064e016e0148cc301d6016c077901121060c4202dc587000a0c74077809f00b503ae014800501d6185c57b40eb805200143f187e519860c7407783e91452016a014ccc3005203ac78a88cb11d20ec444088eb01f6446c45f825311b503ee47480fb11d503ae075909501d6446c07580291986007408488cf11da230c63c901111cd0426079801d03ea23341ab901111c903ae78a8cc3005203ac0cd8617064609d40848a9d109504260778053049903ae0148cc3113603ac8418f2f059e0f5444682130212090a109c0eb210609ac130821320222362167c8831166230447688cd11ba075476840298052225a07dd0111d8203ec0fb402999860b3c106820b005203cc88d887103eb08f40fa851d0646161c6ed86f31c5a3edc7b44029a0220fa4760802911c90b3e30b836305ba330c8088a9d059e211a1b1c2dd0cc2066a1afc20d11d10c9e1ea832686bb330c44642438046229c45981f5075640a4121424d800a20f441b836f04990d5e460915911050d56059889c86a70814432434f84223e7a1a5c8e9000a2c121a1cb01000a239219ec94d000a212219cc55d06ee160219bc93d17210c9e840820b00450c9600283d52256008a191c3ad0f190c1e002886a84a714941298dda8607001444d8b5711210b860459134813f089c37d869f0b16020404f42838b0e0014170828301ea21ec42b86fd03a605f476b42e1800a21e44628855097e074c0be86e6859f0b3c1688c79107d0ace159894082e308e4533408382e2020c00642df876e3f0a16bc005110d0b464a2800510850b3e49f800510790b2e16589d8859b0c044ec8a010dee27f2165cc7913fd00a617488e911da230401488d6856724fc4a58c7912890a960578932851b164c7c44275953a20ea138c005111509b6002887284d7)))) (q (q (q (ReplayFast.packedGroup 6 0x38542c688a282e7010c0078fad0bc22ea409983cf029a36c40b980630591089e1de8aa684430ea486b421b80320bf4445421581f621ca0cdc8990032221c44583a70335084e2af8676842336c48b78aa6841f075c63940e58bf203947d3420d81f62262105c54f0b010816052907a80d301a444982051071081e216867083ff07fc54f4205913608141d38898840b3f8c443403d8b5603ec01e41ff83ae28720fac225107105661cd838f058e0564162412580b204920f9c6cd0929079e044885c83c7422c07d41d180d203ea0e7c8850d6238748a38018839b0ab41508fb483970bec24990bb0d6237a470e8a0b0b5a144c040825b066503ee04483d501da03ec23b41c78112248a0cec05b1ba60e72060d06b0182063a083c16502c6043c6e7405b833a0074803805b020e03b48e389c2833b016c1018107003a022425d4107a116016e0e7805b039a19c202dc19d0396071c0ce81cf003a072c02b805b1ace1abc7168d95001e02bc0768251043a041c52c419d839e015c0e681d1033a00720e8c1cf1fea07340f181d10039078e0e7801d039a02240f18057125d078e1b28089239a24320e7c01d03e6078c0e78a111b1229520e7c1cf03c6079a0f9c1cf221e00740e781e303e606760ce901b2306288a0f9c11d0121079e19f822f039d078e0e7822f001e093a0f0c0ed21e1073e00e81cf03c2078c0f381f31b1228420f9d007144d079e0f08a590032073c0f081e314aa00746b386af0d6619f42aa800f1c5a1a34524872b0b12093c10e8a4d14960b8c78641e3839607860e7801d03c6074404489310032078404483a912424704290890c83c7073c0f18f3f00322ab4076800f04d1078e0448931039e02241d481e10b26003c127821d003215546dd892083c3022449641cf839a073c0f081c7838e00720f0c1cf039a0074044890f010e03b421187a90d51073e0e6801d039e074679f819d1449073e00e8089033a24320e6c00f1ca1072e044891c80b7016c5674037800a00da0e4c0871f4d0226771800501d2291c07480050f0e036c04441c5800a297a044c00501d202242b381c501c63c2a0e2d1a922822b5a0e1c5950bed037608180fd01b9062e1eb82fd08ba3ea2048c55d06f616046fa818a811303a4002878701d2001453381c3000a03a4044837b01c6026c0558f370016097c85880908387077407480cb03cd07068128c6e83430c540e4419d810e0fc20cdcc811ae5063602a823302f1061e6d18320830b061c07340e58a26020407240eb876a03aa093c127033905fe0128d3c8297003c84d413d823607ca08cc00f0045043601282568217007416841098ab6078a07bcf330ad103d62ad810a81cf003c0e640e5801e074206ec00f03950336007821a8197003c10a40bf801e1c1205bc3590631027e2af8f24812b00141c840858b4a3f6a007c085001e08441224085801e083489540738446021202dcf3f14ad003e02d8005001e226202dc00f14d2003c05f404b812a298a014c0ff013d003e012800f1126003c02d814a801f003c10282450051003e00782d7005301cc0078109148d003e014800f048e003c0668a6b0053012c1d380cb0051012e02580290442001408c404b8052026c0718af51c76070404d8005016e03dc5ca80bc805303344448029019a04f2014c0cd0096026c4eb802901c63afc3148a5d1caa299a025c0cd0136038c0258e3b031a066a066c00f041603344f483a71fc603941058900819b082c00780e913d2082c2c681dd074e033406e855506da03d44b4810d08be1adc107851301ce00740bf8ebf22e602648c3410d90ce3cf448140cd841600940668bf7030903366b7857b038a3eb2023c947000a2112014c047019a011c0a5820b008e00a2042c6670c823654716838106fe43d2023c047021a021444c410d808e02fe10589e6808f011c05f810c82333d9c44b410d800a0d4c44340bf808e003c123800f017e0e9c7f1800510721c6438d8aca81ef026c05b8710817f02fc1d380cb9fc6092205fc221000a225c13f8302808f011c08680bf008f011c08c80cb01ee082c10381a110c9032e00780ca8343113400e419b8102063e6c091508233003c08c8a6b027b247c79f88888233011c3c380898f162b2a023c047021a0222084c20b13a9022605f8047808e003c04480cb01ef082c4328f3f120103764848f3f10dd032e10589e8811307740078047172229ac7b38a66808f011c08680bf008f16340078019008e082c4f2836d04320db44ed80e701b9011e1d3888914d6299c1b6827f008e032c188400f801e00c40444095800a224a007c0f70112001400785e30e3214b2007c089048a02240028685001e22641028005110e092400c83a7069a0a44059821f0b1a398c0be8d950cba386c0f0833b012a10e207bc089000a003c44b40898d46022407b837b0aba45b42f1852d0eaa070c3128fa081ef042407b87870f16022409e8a6906f615742bf853d031a0464523418d86ca298209ec13d0112157422284cf1c8e45b209ec0890aba0dec34283d1004a372c10e916d040e3e6c0c7853b038639ac7928093030a2c0456d82fd02790616312818c827b22cc19e8af7015e403208cc37b0afe144c835410d841607fc4ea40dd874e27e205fc0f7148d02260078a6680930dcc6eb832c801f159c342800f0462) (ReplayFast.packedGroup 6 0x6c600481f8835b002466341a18012344a0cfc0092275058e004911282bf00242fd415b80123b2209dc0091bd904e60048eaa825f0024735412b801235aa08fc00908250036004800c822302bc801410d81320d82084c209003903360eb8a66818f00646fc8a68817f2504002883e812f2d3456a8aeb05e62bea027c097009e0dcc063404f817e013c01480cd02ae003c08840c7801202fc218809701e214ac063847f0426104a063c097062a013c01480cd02ae032c0d281ef03e2031c1c182c3179e2e8c0d78b7c818f00a405f8431009e03340ab84030962120c012846d0b020d447d6806d216604f461b40bf809e00a406681570a2102ee038884c812f013c01480cd02ae003c28881a508623df2027c0a7012e02fc01480cd02ae003c02780bb0376082a05dc00f0a96408c067404f805203340ab8097001e02fc2c0854b009d025e05f80bb06e6025c1ac8580812f002404b80bb06e602fc01480cb03ba03340ab815102b6003c078802519ca156c2af8d650c9e033c09d8d8b021a067c0dd8d2f199a07ac85a81310271025e00480bb06e602fc01480cb03ba03340ab815102b6003c078857b021206ec2c0832b06b239ec6b2847f012e04ec0f5811f027102ee01480cd02ae003c05d840b22f2031a08fc12f026a335205dc029019a055c00780bb20fa031e6b280ce8177002401480cd095a032c07882bf005203340ad8157004a127c06585a3017610141de80bf02a2123426b815f018e144c285832b027605cc163839b03fa087408f816309c204ac0d18d1c82c706b41a181f7074e07548858b02823f45dc6978ccd19e230446998131023d031e01480cd093e055c25680cb077a03c406781ef018e0af411340c78012168c20280c702c62f3a0afc4050052033424f815b02ae032c2d180bb09ae0ef405f815105760b0411380cb0b46101418a850b02e60e7c09d80cb03ba07ac0af813881770ef4065800f052606840f780bb019e160c17f82c6809f013c06740bf801202fc222847f01e210a40d8841283a322240e9884c8277330467f81a319f104e609d8ccd19e2304469480210272371c818413b83a2068c68d8d1d027633ba05fc1b1017d074665c8cd10276335a0d8c405085211b20cec55b0af902fe01480cd02ae003c6b280bf019e002401480cd01e2193c223844b0102055c0a880cb0a263c743128175043a08cc0cd800502320a14479419b804a20d4428886110be388c42c40bf8012003c6b28429005203340a880cb01e2100c6c880bf0bf607f205fc00f1aca00a406580cd02ae07ac0cd4097801e02fc04b8e9c8337003c067907d1d3a15dc194819f02e72f3c5d181a31781058e0b1839f180a06c45d04163974606c4603413b847e04ea01acc7d006a312a0afc12102650506007887282572e846608cd5073e13ac15d8cd2824b0024664849a821b0ca41e140ff894e007207dca3d003903c607880f780521e1a078c0050e3103b615c801c81d3057c00e40dd89ba007206ac6312316143c2e340ad8daa0072004c009005300a400e407382820072005c1630039002600580090f16001436c405b80e6088c6b6403380e63c6a00ec0ad13c2219400289d701d2219400289d7003a016c1b9831501aa097c07d8535077e00cc00789cf224a427c07c80dd06b2120473d403390ca00144eb805b003a067407d8089015a00cc2eb40d581da219400289d700b60352076c0d5003a42c4432800513ae03ec074cc4f10ca001407689d681ab2784056c865000a03c40128c8c803b035400e8865015a03a400289e701e2152c13c8cac815b02b44f040d590ca00144eb910f10ca02b400e8022815b2194044890110ca00144eb801d13ca02b407d89c313ce3b3c11589e8815b00144eb805b13860dd41b690dd0d6237a43578e2d1b2a02bc1d4808901ee03fc4ea80ad1cba27a40408ea1066208748d980d523ae092c2fe40ff800a080c4eb401d803a219400289d713c2016c79981e2803b21944f280ff000a275c078800f13aa115c11489e9120202bc84085870792007476c825113b608748b040ff800a0074840851d13ae3c0c37d801d13b2420434f86991db2276a079c225051a3daa078c0f113ad007600e80e9848a446c4eb401d803a0c1c4eb408d95c200144644083800a2312034c8f3000a20d202bc1d303aa2172024c555041d00d60d88cac805310f401480350092008a014c02900ae074401ac0e90052015c01a80690093081c014403581e60432014c1e101d200d40148e51007b009408c8892806b394410080fb1132394410080fb001e21cc7288029040203ec443803d006a00642c683a71ca200a410080fb1136086c44591bf06d642146dd801d04321ac43598553068a223470e867d0fc2012201ec1f5113500d6728820101f6066c44b4029805239440128aa100523944100820c80533944007839d006a03a472880250402003c07f87a5045e03b408e8471007a07fc0958081045a0074046808300a20494463802882573eb42f084d5175204f41868ceb19c604ac67d40ff9ca2080400780fb01fe228c47188cb117e0dac10c40ff8336085201acda9006a08bc07480ed1ca2003c08e8201004a11c401e8173010208b400e83bd011a0844041813301fe41ba116ce51040200941168893062e2942116ce510402003c07d82150336)) (q (ReplayFast.packedGroup 6 0x13c01a8109025e18c400b412f809e042401a8141001e04fa096c12d01620a92096c3551075013e02d8141009e033c0f68035000e01e4078819f02c1013e007842b0c6e152201ac1410a22013c215800f006a36aa092c0f1033d046600791b8822b022403181e7109e1b944304113863601d48c741078a220502080c99d000a216206acd7501a903a607e810101d103ce11a800f0ce608c40c98e010a12043c033821481b704bc34881390bb103361bd81fc80af015c0668974819726844d188f301e62622053c029014d02de27d8164814f09b450940a1874a37ca02fc36b00bd025e0788106811b470c0ae408381e20032038c1ef001101be1bc8a0e80c70224428405581122222025c071033500ee007803b22de00a406591b301e205040ad804a8077003c8b780a3001e46cc01480cb01e205040ad823b066e01548cd8029001e03c4065815b047614cc2dd853506f6044c01d8d6f06b207c405b918f028a05d202acbbd178a068c5cc403b8052032c29a800f219e044c078815b066e08ec29985bb0a520dec01d8175028a047c5f190388077111409d8be3090d00e60338160806b04248d94031837e3bac71d4017838231f2008c011084e0aac00b81810c5a00142ff8038803b20d400f8850802b004c0148015063e19e4300803b000a13a45784007800e0804105808c800f001c0078031003a05040ab8511014a00d200ec20301fe03c47be850b1b560dcc00e40318062055c027c1a50281012e19b823b188900c60188007001e13dc0a8806300da34240bb80a1014e2e248c74031809602940ab8031090a0502025c1570062307c0a04007811a001c025815701e2050401485b90212013c19b823b1a8a33440d58d1a809f081c0c481b8800f012c0ab800f01e20504014804f022a46cc0cb8de70332001c03e840b0a1e16f4037833704760152037c3d1037213540ff40559a8a33440da8c32809f0504084804e8097015402580291f06032a02dc0290195012e0ab85b90212003c0a0803d1bce144201ec0cf028100ce014804a806300c400780f1004a00a4019803d00b6020c5708209041e22b4065806f0045020e019803d00b600c40a88029003e020a01ec033004a00f4002809700320be445d4097807a007c019803102a200a407f8083804a032c0c68046807b00cc01882e902a2009401481db15aa0be400c805902ee0b94228803d229a140a01ec00f01e200940eb8023115900ce019803d003100ce0a88031005200cc065818d01060bb404b8059060a37440bd4097838a22a400f88408107082c01480bf003e2972037c1391e3900f60a0803309b2013a019c03101e200a40848201037201bc17d8096806300a4018803d010600cc084820100de025e04b800501122ac45748f3f017d025e17e88b6806700cc266808d809e0502041c03d005200c401982e9001e016c0118025019602344568293003e0974023405b804a00a4100808c807b00c401e8033099a106a019c03100b600cc01280290032012c014808305da0bc456880f1000a007c06d883e810700a404b808315bd025e04b80d1800a223a04bc0250052076a037c0ff003100ce014806f09b20bec17a8083006501be012808d02320bbc468405b841600641058029004a025c002823e8067455417a8ade8063132c26a80250062082409e4031899613540148031003200945798a628063135426580f100de009400f8019048224a200fc0f1003e016c09680d1046e00c401980051136086c311405b825a00c4019800500b604947f1405b803e0014078889b06f607a200fc05b006200cc10f81dd000a08f40a080f104720754727836d236238d4289866f1cc20f7c0658891003e086a02bc00500ad04b601981dd048500ce16b812d006616847a0812d05ae0014122889900661574012823d0096050400c8f55111e0bd485d86bb1d4e1ab44264033804a08f402580050282226c0e88032848b042416b412d825a016e002823d02820094025889b00b6225a096c2d702120b5c002823d028200940258899112e0db444286b313e61a9c0964243847a032a0f4c15b1e5105ee0bb81e902f5075e26481d7210d050601481410485078e26581e2828300140a04243801e284a11fc23f11a20bcc45d423f85fa0bd445c412587462242016c14300590076092801c830f061c00e415982b20072118d0610039070e0e1801c820b041400e422f852a00720a4c149003908b68e5801c8307060c00e41f983f200720fbc1f7003908ae1ec801c837306e400e42298b6e0072113c371003907be0f7801c844b1a5c00e4223a0d2007210ad01d0039084e4da801c833f067c00e42119af20072095c12b0039083e24f801c841b127400e415782ae00720aac1550039054e0a9801c82a3054400e414f829e00720a6c14d003905160a2801c8287050c00e420b895200720b2c165003905860b0801c841312b400e420789560072101c4a30039043e087801c82bb057400e403f807e0072100c4af0039010e021801c8013002400e41ff873e120414d410783e215fa079c0b301e50026004810683fb0024207404d80120132037c00900dd060e004818283f3002420441f78012193a0dcc009037107d6004901883e3002473d40b7801202da0f7c009093507ae0048aa883c700246ea41e180123f320ebc0091be1) (ReplayFast.packedGroup 6 0x641d4811301ea0bb475280af051e0bb47ca804500f903d6002811481bf0124026805505a602bc00883a9000a016402b821d00fb01cc0bc405d843a015e863811680a7001406f404d8092015416d80050032020c0348e9f00ba029a024c04900d20134858853501ba0492026c011009201a402a8373000a01340e58114809b03c402480690bd60ef41b9831500ae004c051815f01ea0132024c055009201f4079805280fb01240028e9f002203dc08b8f6703e6087425c8182809301f400283a9017a045c02480ba80fb0f5424a86b10d0e13641d480050b4208d41ba8127042601cc108807d01f204ec89680dd23fe12347aa81150236099475d80de824f001405e8567002227cc0e78561022a0814009411187520f5c0154055800a01540184109878208048b1405d80ba166c08c836d092a362435982b70d4e0efc11785130ad6042410e807301f104260848111022e125435780ff0b520884786858f0b92008202ec04b092a1abc08b903d00b904962a88fd30029035e041806881a315740f18d6f01fa189405d40119132001400840b781a2037a03ac449088a0b92018c839000a02da00dc01f006201d401a801d09d6006a05fc0d7017d048e0808005108100a6014812c817f00a405f40478052011a063c029018d00de014803681af00a406b411d80522ad208cc029227d045e0148a6a822300a43c4410980521e12083c02915d10406014894281bf00a452f40db80522be206cc0290fb502f60148a12816f00a448f40ad80522512054c029129d02760148a6281230c546d04083815a000203bc38b0732024201cc0ff0996391405e90530072158c1c580a9023e051406d4069805205c2029c02900a5018e07880d880ab00a402a405d8052291a020c0290081013e005809f086a12c2015c2710052296a008c02914d100060848001022e00ac05b84d9006a017403b801f01060044083809c8057045c027802b00bb048c01a402b8052001401780a7132a265c02e802b0532266a02ec02907660014080806305ee0dac0888068809f02ec02580a703a60172025c0291111000601480df0416045c26c8567202200d400e80830262040408c804b0002013c26684f7003e26640028146800310746dc86c50d8e363431390bd00023cb208cc41d02a601dc13181270c5e00c433281671b72013a08bd17f2372037e27e84d9022e037c2bd411782ce05ac01a801d0062006c03a40bb805202ea08ac02914b903a612388f5042d001e00380e881ab001c06a40b7800e02da038c00700e1044e003822a8213001c11340ed800e03b2083c007030d0026003800881f3001c6134085800e0212073c0070d1d038600380f881bf001c114408d800e0232005c0070015036600381ea8197001c0d840c9800e088a062c00721a502f600381a08153001c800409f800e057204ec0071a71026e00385c68123001c2e24083800e333a03fc00718b901ee0038d2080f3001c0fd4077800e304a03ac007183101760038d2480b7001c6414057800e2f6a020c041110d013e0038d408097001c679403f88b60db46f19188807b001c638403ba15e3c1c15184708073167406c4035800e3412018c00719d1009603d807501cd00860038d3e803f001c69d401d800e34f200bc0071909005600385c08027001c646400f82ca001e0038013014a003c0a0803f010601e400b4013801e001c0a080671839003e0aa8007800e003c00a916f182a004c00f4015800e30440a08c0f035e3024009c0a51819001e00380150026007401c8ca8802b004c00e802f091a0582009c0570042003c6d8916f005e46e40128013014a00f4018803b006a02a4027804b0666139c1578d11002a3092027c1411aba06cc61c403b80ae00f423d80130042003c08b84151b6200bc014803b006900f60178013014a003c8b78007028235840278c3a8027015c00791b9000e36c408b8415007a319c6548ca5192e11ec2738013055e05ba01ec02f0052003c01e803480af0074007916f19ee00bc0a08c5b014a308c027c1b3006900ee007916f007602940258013055e367c24b404b828235440d98c34806b00740078cff19e2001c0b08d31237234bc2738db1084234a200fc1410352302200ec01d0062053401a813302ce015a00ec01f0062013c0848029026e012c06580050039012e014804f0062007c08481150281007e025801f0136038c0b5816901bd007e03f807707f2016c02e814d0266007a03fc167009501de062804a803f00c4014814100d2007400f80af1342418c4cd405d8062053401a405b80961224027800701e204bc8b2404b8062053400380350095015e003804b89fa00640258d5b1ab2137c685404ba3aa343426d84e71a1d00f601e80310077001401d403d800a349401d80a71a4a00f46a1916d034e06cc2ad816d1a3100f601e916f199d00f60d181af00ba346201dc057142500c601e800f007645bc8d981ed000e00e4018403b8076282401d803d001e03c408e805b0192024201dc0f1009600ec070816300ee0272026c09f0099012e7718029007a144c1bd800f01e2001c084804b22de08b4092815f013201fc0a08173022602f201dc03b007b041c08c803c820f003c1bd8107033a3592083c107023304642bd413b871e16fa097c52f0a7e047a027c07300b500d601a80a50282))) (q (q (ReplayFast.packedGroup 6 0x19f47458f448013003403e40018002004a003c00d1fa50006033806d00820184000800b000e0074013812100350006020800100ce03b400481450071001e0768035013e05dc8bf8dd1000e2e340c8404180d201b405d80ef0056003400181d900f601f417b8032802b0054053403f9fa2010201ec4d908d9006626c830c8013002400c403b89b2013a000c001003100e60668018806b07e400c402f810a0102016c4d90805009e27a8018804b02e4020401d898e0062007c2330081003601b800d001e082c00c8035003a13ac00f400d801e082c2388043004a027c0a180ed001e10a410781f104160dec23686df001a1124013831b02190096021800f029e005c0ac802d06f60092016c0511459009602180ed0852083c0f8814f011a005c016865502b2003401281bd05c100b61c48393058d0096021808d171a03b4046800d032a07dc0129038801f010c1648017001d009e00c8bef1776139460140179b62368c0158039087609dc76a8513011e45747998027005e01045c6809104ca02ec008806908be010c01e803f005a0a5c00b803b04163a8a00bc017017500fe22f836f032209ec143867d0d662214019403d86de154c7d6856b01c61b8c37586ed1b2a19fc7308287110a0d1c04e8e1b008d009e21d806f003202ec015827708ba4574013403988760ef413b402d887600b401e80fd001900de0368012805f03f40af8043171a024401782c3019100be015802f00860c2405a402f887609dc05d801908ba45742388d2f012a000e001804a805b0dd413b402988ba117c06b8018804f11c40bf40038006008e0778012802b03cc020400987f20ff4038400580e60102001c02b00060044013800900d214741b3800500fe359c64386b300821a9c00a856b08be02ea00ac5530aaa27cc08b4009800a009c001801106ce445405e807f002a006417e8027063a004c004804300d609cc6a5807c8013005400c80bb08ba01fc00a801905fa009c1b38d6701e2004c5c686b30cfa0dec051806105120a2c003827b04ce0d842af855b001201f200ac07f004e0d9c0018011222a029c078801300c2019c0528b8d01a20dec0038015147201cc0af800d0c66002c24081f903e900560138d670d5e19740448367000600440028041005204743ec906b091a144c056400786360e4c1cb802d0019000e002809d0006165400380fb046a141c039810304220e6c00a8531025604ec0d6848b03c100560038003004e359c3588d871fa200da003c0271ace1ac46f480410186001405e80550006001c0e1807c800f000c8738069004e359c003801905f60014011808900521acc33e83af0176116c00a802f0bbe0874854805f005500be00380190b2a154c2b18561007e04ac289802f0296043c09c814509150056003801908b60bec6b386b50dae12e40d684ed091a0052011c00501ed001e07f80070071000e03180030292019c0094003800a000c0348063023201fc00c822500fa0bec0118513007e02ea011c07f0046018c001822500fa006400280690232166c0138d670d5e38b404480e1002a039c08280c5009a0834103821d0326047c02280a90ba612fc080805900a5011617d80271ace1abc3468d95075e001405782d52152045c02280df00a602da001c07f004614dc001807d01ba015a001c02700fe020c00c82fb0006024c04c80490082166c02a80cb015e08748064003804e01fc6b386b1075e008c0788083003214dc1bd8687171a018c0ef8079091a0834103812b012e00ac22990391f4e0ad400184f280f3008c03f80271ace1abc71686b11b0e0ebc078808300320bec02a80af03be01cc2cd85370d1a3654002813b005e084410e8fcf05aa42a41a48045022e174c06f84b9016e122c029811f0056043c072406380fe015e020804980ba009c1d78fe300a900be1c583990135008e01380050046021c05e4023804600bc0138d670d6237a422a8041044a01f40e4802a805f001405e402780fe00140138375056d009e0028063004e001415b80b1075203c402481e3010600442c680ab00ae37fc80b8081005e01e404586af0d62197470e8f0311ee144c246800b018204dc77e81e481170f148a883dd066a073203cc1c71e7e01e202bc0830022163405881dd075202241e280050c2637a430d86b10dfa45441ee88f7066a03ac14f81c7017e015a024c01900920044740808108aa37a43588110809302ac2c6804901161dd2024c5a9000a031a013c3a901120014034836d092a1abc358865d1bd23874013801100920104014906b031e16346b990170fb2144c040802f091a030605380ad801604dc0c281e4809300140244027800a009c031c0410093012415b402780d2009c044800500c60c4405680d900723cfc06d4063892a1ac46f483a9077e39740408125065d009e14e802700aa012402083c1092a1ac46f486b307523cfc02e80630212397400c851301020cbc1328875005502ae02480410182022e1b5802a80ff001404e403d81160264055401780fe005c09a803c81bf12fc7c940b5841606da004c1f7001101f605a811480f3041c00288ce80bb091c08b4009800e0022029c28109a5013603980788093012400c804d09721334029805d01ea1794015405d8092044c00c404d8092013402a82d3015e00441d4800500ba015402480df00a6) (ReplayFast.packedGroup 4 0x2c008801b00b9004602e8039016d002e00786af0d1a00147ce84b91dce087400a80b7002e00fc05990a8801300dc00040038012002c0014005800a004200fc05f001100760268008803729cc00140179f26002200ac3a50011001e0028011077e0dd479980a7002a01a485885351d02005c067800701a900560048003004e075402440018002002401580271a5a02ea000c009002a00ac00080bb0012000c01380410036341a000c42f00c201d4000401580b6009c0154005804600240028035004216a400a802d0001001600480050af6144c02886fb1cc2015c01940158012001401a81bb0041004e0718012801f015c004400d801a016a002c03300d200141b6804e800b000c034800500ae1ac470e80d3008a005402c40058062010c012801d0b52003c002802f003e004c035803a80870ec400e80690a8e1ac470e8042807b009c00440198082000a000c03d00010036000800d003100ee006803b0001018e000800d02350166074800080af0284000405583160002029ceb5000101468a28000809f0864000404d8eb60002025c469000101262b98000805b0004006802c808b451c00040439eba0002020c17d000100e625f8000806b124c000402785f2000200ec2fb0001006e22e800080170db4015812905ee02ec35981d908be)) (q (ReplayFast.packedGroup 1 0x74091800100ca02ec002804b0d6619f400a801900520154029801f0972123413d807705cd000e01180090066002c03480150005002e00786af00c6) (ReplayFast.packedGroup 0 0x18023002600ac01e800100120032000c02b008e012c35980070216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26169 : (runProg 6 (evenMask 217) (s26169,get4 s26169 0) p26169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [40, 46] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h68 h72 h76 h78 h87 h88 h91 h92 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4636,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1547,(R Z5491 u22 22),Z1547,Z1547⟩,⟨(R u113 Z2510 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3380⟩,⟨⟨Z459,(R Z5124 u78 78),Z459,Z459⟩,⟨(R u107 Z1827 107),(R (R Z5684 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2712 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3658⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u72 Z2084 72),Z5784,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7653 u30 30) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,Z3881⟩,⟨⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z5359 u27 27) u84 84) u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u45 Z2301 45),(R Z6261 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3103 u92 92) u128 128),(R (R Z4470 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4695,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1576,(R (R Z5595 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u49 Z2528 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z5144 u78 78),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1947,(R (R Z5700 u27 27) u91 91),Z1947,Z1947⟩,⟨Z2771,(R Z7389 u16 16),Z2771,Z2771⟩,Z3715⟩,⟨⟨(R (R (R Z986 u67 67) u84 84) u91 91),(R (R (R Z5249 u27 27) u91 91) u100 100),(R (R (R Z986 u67 67) u84 84) u91 91),(R (R (R Z986 u67 67) u84 84) u91 91)⟩,⟨Z2176,(R Z5811 u100 100),Z2176,Z2176⟩,⟨Z2962,(R (R Z7735 u30 30) u92 92),Z2962,Z2962⟩,(R (R Z4156 u78 78) u100 100)⟩,⟨⟨Z1307,(R Z5379 u84 84),Z1307,Z1307⟩,⟨Z2329,(R (R Z6346 u64 64) u128 128),Z2329,Z2329⟩,(R u109 Z3147 109),(R (R Z4494 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5066 u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5648,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2579 49),(R Z7293 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3524⟩,⟨⟨Z676,(R (R Z5163 u78 78) u100 100),Z676,Z676⟩,⟨Z1981,Z5740,Z1981,Z1981⟩,⟨Z2815,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2815,Z2815⟩,Z3773⟩,⟨⟨(R u87 Z1070 87),Z5269,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z2218 43),Z5852,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2990,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2990,Z2990⟩,Z4240⟩,⟨⟨Z1350,(R Z5417 u84 84),Z1350,Z1350⟩,⟨(R u109 Z2363 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3206 u128 128),(R (R Z4510 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 (R u68 Z384 68) 72),(R (R Z5087 u78 78) u84 84),(R u72 (R u68 Z384 68) 72),(R u72 (R u68 Z384 68) 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5666 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2650,(R (R Z7338 u16 16) u88 88),Z2650,Z2650⟩,Z3595⟩,⟨⟨Z776,(R Z5185 u78 78),Z776,Z776⟩,⟨Z2044,Z5763,Z2044,Z2044⟩,⟨Z2846,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2846,Z2846⟩,Z3854⟩,⟨⟨(R Z1144 u88 88),Z5302,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u107 Z2241 107),Z6114,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),(R (R Z7851 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4318 u22 22)⟩,⟨⟨(R Z1489 u30 30),(R (R (R Z5449 u22 22) u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R Z2482 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3263,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1554,(R Z5502 u22 22),Z1554,Z1554⟩,⟨(R u113 Z2514 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3388⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5128 u27 27) u78 78) u91 91),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1862 u4 4),(R (R Z5688 u27 27) u91 91),(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨(R u113 Z2720 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3674⟩,⟨⟨(R Z905 u22 22),(R Z5219 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u72 Z2091 72),Z5788,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R u49 Z2908 49),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3885⟩,⟨⟨(R Z1275 u27 27),(R Z5363 u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 Z2314 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3111 45),(R (R Z4475 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4706,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1601,(R Z5608 u100 100),Z1601,Z1601⟩,⟨(R u113 Z2549 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R Z5150 u78 78),(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨Z1955,(R (R Z5704 u27 27) u91 91),Z1955,Z1955⟩,⟨Z2776,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2776,Z2776⟩,Z3739⟩,⟨⟨Z994,(R (R Z5253 u27 27) u91 91),Z994,Z994⟩,⟨Z2200,Z5818,Z2200,Z2200⟩,⟨Z2973,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2973,Z2973⟩,(R Z4176 u78 78)⟩,⟨⟨Z1315,(R (R Z5384 u84 84) u100 100),Z1315,Z1315⟩,⟨(R u45 Z2333 45),(R Z6364 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3158,(R (R Z4498 u27 27) u91 91)⟩⟩,⟨⟨⟨Z318,(R Z5071 u78 78),Z318,Z318⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5654 u27 27) u91 91) u100 100),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7302 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3547⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5167 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1992,Z5746,Z1992,Z1992⟩,⟨Z2821,(R Z7447 u92 92),Z2821,Z2821⟩,Z3800⟩,⟨⟨(R u87 Z1083 87),Z5273,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z2224 43),Z5858,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2994,Z7819,Z2994,Z2994⟩,(R (R (R Z4266 u27 27) u84 84) u91 91)⟩,⟨⟨(R Z1354 u92 92),(R Z5435 u22 22),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6558 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3210 u128 128),Z4524⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R (R Z5094 u22 22) u78 78),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1743,(R (R Z5670 u27 27) u91 91),Z1743,Z1743⟩,⟨(R Z2675 u100 100),(R (R Z7343 u16 16) u92 92),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3615⟩,⟨⟨(R u72 Z811 72),(R Z5190 u78 78),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z2049,Z5767,Z2049,Z2049⟩,⟨Z2856,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2856,Z2856⟩,Z3861⟩,⟨⟨(R u87 Z1189 87),(R (R (R (R Z5315 u22 22) u27 27) u84 84) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2245 43),(R (R Z6166 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3067,(R Z4360 u22 22)⟩,⟨⟨Z1494,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1494,Z1494⟩,⟨(R Z2486 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3321,(R Z4592 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4678,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1563,(R (R Z5587 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u113 Z2518 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3418⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1913,(R (R Z5692 u27 27) u91 91),Z1913,Z1913⟩,⟨Z2746,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2746,Z2746⟩,Z3683⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R Z5238 u100 100),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5796 u100 100),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2942,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2942,Z2942⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z1286,(R Z5371 u84 84),Z1286,Z1286⟩,⟨(R u109 Z2320 109),(R Z6304 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3119 45),(R (R (R Z4480 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z256,Z4724,Z256,Z256⟩,⟨Z1608,Z5613,Z1608,Z1608⟩,⟨(R u113 Z2553 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩,⟨⟨(R u45 Z628 45),(R Z5154 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1964,Z5709,Z1964,Z1964⟩,⟨Z2781,(R Z7401 u92 92),Z2781,Z2781⟩,Z3759⟩,⟨⟨Z1002,(R (R Z5257 u27 27) u91 91),Z1002,Z1002⟩,⟨Z2204,Z5834,Z2204,Z2204⟩,⟨Z2979,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2979,Z2979⟩,(R (R Z4206 u27 27) u91 91)⟩,⟨⟨Z1322,(R Z5396 u84 84),Z1322,Z1322⟩,⟨(R u45 Z2337 45),Z6394,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4502 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z5078 u78 78) u84 84),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5658 u27 27) u91 91),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2617 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3557⟩,⟨⟨Z724,(R Z5173 u78 78),Z724,Z724⟩,⟨Z1996,(R Z5753 u100 100),Z1996,Z1996⟩,⟨(R u87 Z2831 87),(R (R Z7467 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3817⟩,⟨⟨Z1130,(R Z5281 u100 100),Z1130,Z1130⟩,⟨(R u107 Z2228 107),Z5865,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2998,(R (R Z7832 u64 64) u128 128),Z2998,Z2998⟩,(R Z4270 u84 84)⟩,⟨⟨(R Z1359 u92 92),(R Z5440 u22 22),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6570 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3235 u64 64),Z4536⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5101 u22 22) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1774,(R (R (R Z5675 u27 27) u91 91) u100 100),Z1774,Z1774⟩,⟨(R (R Z2679 u84 84) u100 100),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,Z3619⟩,⟨⟨(R u76 Z822 76),(R Z5197 u84 84),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z2054,Z5774,Z2054,Z2054⟩,⟨(R Z2865 u64 64),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3868⟩,⟨⟨(R u87 Z1194 87),(R Z5351 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2269 107),(R Z6198 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3077 u64 64),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨Z1499,(R Z5461 u22 22),Z1499,Z1499⟩,⟨(R u49 Z2495 49),Z6674,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3325,(R Z4608 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4689,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1570 u78 78),(R (R Z5591 u27 27) u91 91),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2524 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u109 Z1931 109),(R (R Z5696 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2762,(R Z7383 u16 16),Z2762,Z2762⟩,Z3708⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5244,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5803 u100 100),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2953,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2953,Z2953⟩,(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z1302 u91 91),(R Z5375 u84 84),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 Z2325 109),Z6318,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3139 109),(R (R Z4490 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),(R (R (R Z5061 u27 27) u78 78) u91 91),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u87 Z1618 87),Z5642,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2557 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3517⟩,⟨⟨(R u109 Z660 109),(R (R Z5158 u78 78) u100 100),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1969,Z5731,Z1969,Z1969⟩,⟨Z2787,(R (R Z7422 u64 64) u128 128),Z2787,Z2787⟩,Z3763⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z5265,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u43 Z2213 43),Z5839,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2986,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2986,Z2986⟩,Z4212⟩,⟨⟨Z1338,(R Z5411 u84 84),Z1338,Z1338⟩,⟨(R u109 Z2357 109),(R (R Z6456 u88 88) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3202,(R (R Z4506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z5083 u78 78) u84 84),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1678,(R (R Z5662 u27 27) u91 91),Z1678,Z1678⟩,⟨Z2645,(R Z7324 u16 16),Z2645,Z2645⟩,Z3581⟩,⟨⟨(R Z749 u16 16),(R Z5179 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2018,(R Z5758 u100 100),Z2018,Z2018⟩,⟨Z2840,(R (R Z7488 u64 64) u128 128),Z2840,Z2840⟩,Z3830⟩,⟨⟨Z1140,Z5291,Z1140,Z1140⟩,⟨(R u107 Z2236 107),Z5871,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3016 43),(R (R Z7845 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4296 u84 84)⟩,⟨⟨Z1431,(R (R (R (R Z5445 u22 22) u27 27) u91 91) u100 100),Z1431,Z1431⟩,⟨(R Z2457 u16 16),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3258 u128 128),Z4562⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5119 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1782 u66 66),(R (R (R Z5679 u27 27) u91 91) u100 100),(R Z1782 u66 66),(R Z1782 u66 66)⟩,⟨(R u49 Z2687 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5205 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2061,Z5778,Z2061,Z2061⟩,⟨Z2872,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2872,Z2872⟩,Z3876⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5355 u27 27) u84 84) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6226,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R Z3099 u128 128),Z4452⟩,⟨⟨Z1516,(R (R Z5478 u22 22) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2506 113),Z6690,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372,(R Z4620 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4640,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1549,(R Z5495 u22 22),Z1549,Z1549⟩,⟨(R u113 Z2511 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨Z466,(R Z5125 u78 78),Z466,Z466⟩,⟨Z1858,(R (R Z5685 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5213 u22 22) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u72 Z2085 72),Z5785,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7658 u30 30) u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,Z3882⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z5360 u27 27) u84 84) u91 91),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u45 Z2309 45),(R Z6269 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3104 u92 92) u128 128),(R (R Z4472 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4696,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1582,(R (R Z5596 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨(R u76 (R u68 Z596 68) 76),(R Z5145 u78 78),(R u76 (R u68 Z596 68) 76),(R u76 (R u68 Z596 68) 76)⟩,⟨Z1949,(R (R Z5701 u27 27) u91 91),Z1949,Z1949⟩,⟨Z2773,(R Z7390 u16 16),Z2773,Z2773⟩,Z3719⟩,⟨⟨Z990,(R (R Z5250 u27 27) u91 91),Z990,Z990⟩,⟨Z2177,(R Z5814 u100 100),Z2177,Z2177⟩,⟨Z2963,(R (R Z7736 u30 30) u92 92),Z2963,Z2963⟩,(R Z4166 u78 78)⟩,⟨⟨Z1309,(R Z5381 u84 84),Z1309,Z1309⟩,⟨(R u45 Z2330 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3150 109),(R (R Z4495 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z5067 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5651,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3525⟩,⟨⟨Z689,(R (R Z5164 u78 78) u100 100),Z689,Z689⟩,⟨Z1986,Z5742,Z1986,Z1986⟩,⟨(R u87 Z2817 87),Z7438,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3774⟩,⟨⟨(R u87 Z1071 87),Z5270,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z2221 43),Z5853,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2991,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2991,Z2991⟩,Z4250⟩,⟨⟨Z1351,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1351,Z1351⟩,⟨(R Z2381 u78 78),(R (R Z6534 u30 30) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3207 u128 128),(R (R Z4511 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z5089 u22 22) u78 78),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5667 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2652,(R (R Z7339 u16 16) u88 88),Z2652,Z2652⟩,Z3596⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R Z5187 u78 78),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z2046,Z5764,Z2046,Z2046⟩,⟨Z2847,(R Z7525 u92 92),Z2847,Z2847⟩,Z3858⟩,⟨⟨(R Z1145 u88 88),Z5307,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2242,Z6126,Z2242,Z2242⟩,(R u107 Z3042 107),(R Z4320 u22 22)⟩,⟨⟨(R Z1490 u30 30),(R (R (R Z5450 u22 22) u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2483,(R (R Z6628 u64 64) u128 128),Z2483,Z2483⟩,Z3317,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1556,(R Z5503 u22 22),Z1556,Z1556⟩,⟨(R u113 Z2515 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3412⟩,⟨⟨(R u76 Z488 76),(R (R (R (R Z5129 u27 27) u78 78) u91 91) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1863 u4 4),(R (R Z5689 u27 27) u91 91),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨Z2731,(R (R Z7368 u16 16) u30 30),Z2731,Z2731⟩,Z3677⟩,⟨⟨(R Z906 u22 22),(R Z5221 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u72 Z2095 72),(R Z5789 u100 100),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u113 Z2928 113),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3886⟩,⟨⟨(R Z1276 u27 27),(R Z5365 u84 84),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 Z2315 109),Z6294,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3113 45),(R (R Z4476 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1602,Z5610,Z1602,Z1602⟩,⟨(R u113 Z2550 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5151 u78 78),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1956,(R (R Z5705 u27 27) u91 91),Z1956,Z1956⟩,⟨Z2778,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2778,Z2778⟩,Z3741⟩,⟨⟨Z996,(R (R Z5254 u27 27) u91 91),Z996,Z996⟩,⟨Z2201,Z5819,Z2201,Z2201⟩,⟨Z2975,(R Z7754 u92 92),Z2975,Z2975⟩,(R Z4180 u78 78)⟩,⟨⟨Z1316,(R (R Z5386 u84 84) u100 100),Z1316,Z1316⟩,⟨(R u45 Z2334 45),(R Z6366 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3179 u64 64),(R (R Z4499 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),(R Z5072 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1654,(R (R Z5655 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2605 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3548⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5169 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1993,Z5750,Z1993,Z1993⟩,⟨(R u87 Z2822 87),(R Z7448 u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3810⟩,⟨⟨Z1093,Z5274,Z1093,Z1093⟩,⟨(R u43 Z2225 43),Z5859,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2995,(R (R Z7822 u64 64) u128 128),Z2995,Z2995⟩,(R (R (R Z4267 u27 27) u84 84) u91 91)⟩,⟨⟨(R Z1355 u92 92),(R Z5437 u22 22),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6562 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3211,Z4530⟩⟩,⟨⟨⟨(R u72 Z394 72),(R (R Z5096 u22 22) u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1746,(R (R Z5671 u27 27) u91 91),Z1746,Z1746⟩,⟨(R Z2676 u84 84),(R Z7345 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3616⟩,⟨⟨(R u72 Z812 72),(R Z5191 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z2050,Z5769,Z2050,Z2050⟩,⟨Z2859,Z7552,Z2859,Z2859⟩,Z3862⟩,⟨⟨(R u87 Z1190 87),(R (R Z5324 u22 22) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2247 43),Z6174,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3073 u64 64),(R Z4364 u22 22)⟩,⟨⟨Z1495,(R (R Z5455 u22 22) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2490 49),Z6657,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3322,(R Z4596 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1566 u78 78),(R (R Z5588 u27 27) u91 91),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u113 Z2521 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3451⟩,⟨⟨Z512,(R (R (R Z5133 u27 27) u78 78) u91 91),Z512,Z512⟩,⟨(R u109 Z1918 109),(R (R Z5693 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2748,(R Z7377 u16 16),Z2748,Z2748⟩,Z3684⟩,⟨⟨(R Z931 u84 84),Z5239,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5797 u100 100),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2946,(R (R Z7688 u30 30) u92 92),Z2946,Z2946⟩,(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z1287,(R Z5372 u84 84),Z1287,Z1287⟩,⟨(R u109 Z2322 109),(R Z6310 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3121 45),(R (R Z4484 u27 27) u91 91)⟩⟩,⟨⟨⟨Z265,Z4732,Z265,Z265⟩,⟨(R u87 Z1612 87),Z5614,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2554 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩,⟨⟨(R u45 Z634 45),(R Z5155 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1965,Z5712,Z1965,Z1965⟩,⟨Z2784,Z7405,Z2784,Z2784⟩,Z3760⟩,⟨⟨Z1004,Z5258,Z1004,Z1004⟩,⟨Z2205,Z5835,Z2205,Z2205⟩,⟨Z2983,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2983,Z2983⟩,(R (R Z4207 u27 27) u91 91)⟩,⟨⟨Z1323,(R Z5404 u84 84),Z1323,Z1323⟩,⟨(R u45 Z2338 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3183 u30 30),(R (R Z4503 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z330 72),(R (R (R Z5079 u78 78) u84 84) u100 100),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5659 u27 27) u91 91),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨Z2628,(R (R Z7320 u16 16) u88 88),Z2628,Z2628⟩,Z3559⟩,⟨⟨(R Z746 u16 16),(R Z5174 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2006,(R Z5754 u100 100),Z2006,Z2006⟩,⟨(R u87 Z2832 87),(R (R Z7478 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3823⟩,⟨⟨Z1131,(R Z5282 u100 100),Z1131,Z1131⟩,⟨(R u107 Z2229 107),Z5867,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,Z7833,Z2999,Z2999⟩,(R Z4271 u84 84)⟩,⟨⟨Z1424,(R Z5442 u22 22),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6577 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3236 u64 64),Z4552⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1779 u66 66) u100 100),(R (R (R Z5676 u27 27) u91 91) u100 100),(R (R Z1779 u66 66) u100 100),(R (R Z1779 u66 66) u100 100)⟩,⟨(R (R Z2680 u84 84) u100 100),(R (R Z7354 u16 16) u92 92),(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,Z3620⟩,⟨⟨(R u72 Z823 72),(R Z5198 u84 84),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z2055,Z5775,Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3873⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5352 u27 27) u84 84) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2271 107),Z6202,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3078 u64 64),(R (R Z4424 u27 27) u91 91)⟩,⟨⟨Z1513,(R Z5463 u22 22),Z1513,Z1513⟩,⟨(R u49 Z2496 49),Z6682,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3326,(R Z4612 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1571 u78 78),(R (R Z5592 u27 27) u91 91),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2525 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3458⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1939,(R (R Z5697 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2764,(R Z7384 u16 16),Z2764,Z2764⟩,Z3710⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5246,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5804 u100 100),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2957,(R (R Z7711 u64 64) u128 128),Z2957,Z2957⟩,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z1304 u91 91),(R Z5376 u84 84),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2326 109),Z6330,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3141 109),(R (R Z4491 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5063 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1621 u91 91),Z5643,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2558 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3519⟩,⟨⟨(R u109 Z663 109),(R (R Z5160 u78 78) u100 100),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1972,Z5732,Z1972,Z1972⟩,⟨Z2790,(R (R Z7424 u88 88) u92 92),Z2790,Z2790⟩,Z3764⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z5266,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u43 Z2214 43),Z5841,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2987,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2987,Z2987⟩,(R Z4220 u100 100)⟩,⟨⟨Z1340,(R Z5412 u84 84),Z1340,Z1340⟩,⟨(R u109 Z2358 109),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3203,(R (R Z4507 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R (R Z5084 u78 78) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5663 u27 27) u91 91) u100 100),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2646,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3586⟩,⟨⟨Z772,(R Z5180 u78 78),Z772,Z772⟩,⟨Z2020,(R Z5759 u100 100),Z2020,Z2020⟩,⟨Z2841,(R (R Z7502 u88 88) u92 92),Z2841,Z2841⟩,Z3831⟩,⟨⟨Z1141,Z5295,Z1141,Z1141⟩,⟨(R u107 Z2238 107),Z5883,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R (R Z7847 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4304 u84 84)⟩,⟨⟨(R (R Z1437 u12 12) u27 27),(R (R (R Z5446 u22 22) u27 27) u91 91),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3260 u128 128),Z4566⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5120 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1784,(R (R Z5681 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2688 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3653⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5206 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2063,Z5779,Z2063,Z2063⟩,⟨Z2878,(R (R Z7646 u88 88) u92 92),Z2878,Z2878⟩,Z3878⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5356 u27 27) u84 84) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6230 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R (R Z3100 u92 92) u128 128),Z4464⟩,⟨⟨Z1517,(R (R Z5480 u22 22) u100 100),Z1517,Z1517⟩,⟨(R u113 Z2507 113),Z6694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1550,(R Z5496 u22 22),Z1550,Z1550⟩,⟨(R u113 Z2512 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3384⟩,⟨⟨Z477,(R Z5126 u78 78),Z477,Z477⟩,⟨(R Z1859 u4 4),(R (R Z5686 u27 27) u91 91),(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨(R u113 Z2718 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3671⟩,⟨⟨Z883,(R Z5216 u22 22),Z883,Z883⟩,⟨Z2089,Z5786,Z2089,Z2089⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,Z3883⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z5361 u27 27) u84 84) u91 91),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u45 Z2311 45),(R Z6285 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105,(R (R Z4473 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4700,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1588,(R (R Z5597 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u49 Z2530 49),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z5148 u78 78) u100 100),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1950,(R (R Z5702 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2774,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2774,Z2774⟩,Z3733⟩,⟨⟨Z991,(R (R Z5251 u27 27) u91 91),Z991,Z991⟩,⟨Z2178,(R Z5815 u100 100),Z2178,Z2178⟩,⟨Z2965,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2965,Z2965⟩,(R Z4168 u78 78)⟩,⟨⟨Z1310,(R (R Z5382 u84 84) u100 100),Z1310,Z1310⟩,⟨(R u45 Z2331 45),(R Z6356 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3151 109),(R (R Z4496 u27 27) u91 91)⟩⟩,⟨⟨⟨Z300,(R Z5068 u78 78),Z300,Z300⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5652,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2602 113),(R Z7299 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3545⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5165 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1990,Z5744,Z1990,Z1990⟩,⟨Z2818,(R (R Z7443 u64 64) u128 128),Z2818,Z2818⟩,Z3793⟩,⟨⟨(R u87 Z1072 87),Z5271,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z2222 43),Z5856,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2992,(R (R Z7817 u64 64) u128 128),Z2992,Z2992⟩,Z4252⟩,⟨⟨Z1352,(R Z5432 u22 22),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6538 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3208 u128 128),(R (R Z4512 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z388 72),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1731,(R (R Z5668 u27 27) u91 91),Z1731,Z1731⟩,⟨Z2659,(R (R Z7340 u16 16) u88 88),Z2659,Z2659⟩,Z3613⟩,⟨⟨(R u76 Z809 76),(R Z5188 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z2047,Z5765,Z2047,Z2047⟩,⟨Z2850,(R Z7526 u92 92),Z2850,Z2850⟩,Z3859⟩,⟨⟨(R Z1147 u88 88),Z5310,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2243 43),Z6150,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3047 u91 91),(R (R (R Z4322 u22 22) u27 27) u91 91)⟩,⟨⟨(R Z1491 u30 30),(R (R (R Z5451 u22 22) u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R Z2484 u128 128),Z6634,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3318,Z4584⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4674,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1558,(R Z5505 u22 22),Z1558,Z1558⟩,⟨(R u113 Z2516 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3415⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1890,(R (R Z5690 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2734,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2734,Z2734⟩,Z3680⟩,⟨⟨(R Z908 u22 22),(R (R Z5235 u27 27) u91 91),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z2096 u100 100),(R Z5791 u100 100),(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨(R u113 Z2934 113),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z3926 u27 27) u91 91)⟩,⟨⟨(R Z1278 u27 27),(R Z5367 u84 84),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2316 109),Z6296,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3115 45),(R (R (R Z4477 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z244,Z4712,Z244,Z244⟩,⟨(R u87 Z1606 87),Z5611,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2551 113),(R Z7251 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩,⟨⟨Z618,(R Z5152 u78 78),Z618,Z618⟩,⟨Z1959,(R (R Z5706 u27 27) u91 91),Z1959,Z1959⟩,⟨Z2779,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2779,Z2779⟩,Z3756⟩,⟨⟨Z998,(R (R Z5255 u27 27) u91 91),Z998,Z998⟩,⟨Z2202,Z5827,Z2202,Z2202⟩,⟨Z2976,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2976,Z2976⟩,(R Z4184 u78 78)⟩,⟨⟨Z1317,(R (R Z5389 u84 84) u100 100),Z1317,Z1317⟩,⟨(R u45 Z2335 45),Z6386,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4500 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u23 23),(R (R (R (R Z5076 u27 27) u78 78) u84 84) u91 91),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z5656 u27 27) u91 91),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2614 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3553⟩,⟨⟨(R Z696 u30 30),(R Z5170 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1994,Z5751,Z1994,Z1994⟩,⟨(R u87 Z2823 87),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3813⟩,⟨⟨Z1126,Z5275,Z1126,Z1126⟩,⟨(R u107 Z2226 107),Z5860,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2996,(R (R Z7826 u64 64) u128 128),Z2996,Z2996⟩,(R (R (R Z4268 u27 27) u84 84) u91 91)⟩,⟨⟨(R Z1356 u92 92),(R Z5438 u22 22),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3232 u64 64),Z4532⟩⟩,⟨⟨⟨(R u72 (R u68 Z397 68) 72),(R (R Z5098 u22 22) u78 78),(R u72 (R u68 Z397 68) 72),(R u72 (R u68 Z397 68) 72)⟩,⟨Z1755,(R (R (R Z5673 u27 27) u91 91) u100 100),Z1755,Z1755⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7347 u16 16),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3617⟩,⟨⟨(R u76 (R u72 Z820 72) 76),(R Z5192 u78 78),(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z2051,Z5770,Z2051,Z2051⟩,⟨(R Z2861 u64 64),(R (R Z7569 u30 30) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3863⟩,⟨⟨(R u87 Z1191 87),(R (R (R Z5340 u27 27) u84 84) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2248 43),Z6178,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3074 u64 64),(R Z4366 u22 22)⟩,⟨⟨Z1497,(R Z5459 u22 22),Z1497,Z1497⟩,⟨(R u49 Z2491 49),(R (R Z6669 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3323,(R Z4600 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1568 u78 78),(R (R (R Z5589 u27 27) u91 91) u100 100),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨Z2522,(R (R Z7036 u64 64) u128 128),Z2522,Z2522⟩,Z3452⟩,⟨⟨(R u43 Z525 43),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u109 Z1924 109),(R (R Z5694 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2756 u22 22),(R Z7379 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3686⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z5241,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5798 u100 100),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2947,(R Z7691 u92 92),Z2947,Z2947⟩,(R (R Z4132 u22 22) u78 78)⟩,⟨⟨Z1290,(R (R Z5373 u84 84) u100 100),Z1290,Z1290⟩,⟨(R u109 Z2323 109),(R Z6312 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3134 109),(R (R Z4488 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z5057 u78 78) u84 84),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u87 Z1613 87),Z5615,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2555 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩,⟨⟨(R u109 Z657 109),(R Z5156 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1966,Z5716,Z1966,Z1966⟩,⟨Z2785,Z7406,Z2785,Z2785⟩,Z3761⟩,⟨⟨Z1007,Z5262,Z1007,Z1007⟩,⟨(R u43 Z2210 43),Z5837,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2984,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2984,Z2984⟩,(R (R Z4208 u27 27) u91 91)⟩,⟨⟨Z1327,(R Z5407 u84 84),Z1327,Z1327⟩,⟨(R u45 Z2339 45),(R Z6401 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3184 u30 30) u64 64),(R (R Z4504 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z5080 u78 78) u84 84),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5660 u27 27) u91 91),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2638,(R Z7321 u16 16),Z2638,Z2638⟩,Z3560⟩,⟨⟨(R Z747 u16 16),(R Z5175 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2012,(R Z5756 u100 100),Z2012,Z2012⟩,⟨(R u87 Z2833 87),(R (R Z7482 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3826⟩,⟨⟨Z1138,(R Z5284 u100 100),Z1138,Z1138⟩,⟨(R u107 Z2230 107),Z5868,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R Z7836 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4274 u84 84)⟩,⟨⟨Z1426,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1426,Z1426⟩,⟨Z2435,(R Z6582 u30 30),Z2435,Z2435⟩,Z3237,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5117 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1780 u66 66) u100 100),(R (R (R Z5677 u27 27) u91 91) u100 100),(R (R Z1780 u66 66) u100 100),(R (R Z1780 u66 66) u100 100)⟩,⟨Z2681,(R (R Z7356 u16 16) u92 92),Z2681,Z2681⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5199 u84 84) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2057,Z5776,Z2057,Z2057⟩,⟨Z2867,(R (R Z7622 u64 64) u128 128),Z2867,Z2867⟩,Z3874⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5353 u27 27) u84 84) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6218,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3080,Z4430⟩,⟨⟨Z1514,(R (R Z5475 u22 22) u100 100),Z1514,Z1514⟩,⟨(R u49 Z2499 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3328,(R Z4616 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z194,Z4692,Z194,Z194⟩,⟨Z1572,(R (R Z5593 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u49 Z2526 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩,⟨⟨(R u107 Z551 107),(R Z5138 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1943,(R (R Z5698 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2769,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2769,Z2769⟩,Z3712⟩,⟨⟨(R Z959 u23 23),(R (R Z5247 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2155,(R Z5806 u100 100),Z2155,Z2155⟩,⟨Z2958,(R (R Z7731 u64 64) u128 128),Z2958,Z2958⟩,(R Z4150 u78 78)⟩,⟨⟨Z1305,(R Z5377 u84 84),Z1305,Z1305⟩,⟨(R u109 Z2327 109),Z6334,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3143 109),(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z5064 u78 78) u100 100),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1625,Z5646,Z1625,Z1625⟩,⟨Z2575,(R (R Z7291 u64 64) u128 128),Z2575,Z2575⟩,Z3521⟩,⟨⟨(R u109 Z664 109),(R (R Z5161 u78 78) u100 100),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨Z2793,(R Z7428 u88 88),Z2793,Z2793⟩,Z3765⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5267,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u43 Z2216 43),Z5842,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2988,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2988,Z2988⟩,Z4224⟩,⟨⟨Z1342,(R Z5413 u84 84),Z1342,Z1342⟩,⟨(R u109 Z2360 109),Z6502,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3204,(R (R Z4508 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R (R Z5085 u78 78) u84 84),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5664 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2647,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2647,Z2647⟩,Z3589⟩,⟨⟨Z773,(R Z5181 u78 78),Z773,Z773⟩,⟨Z2021,(R Z5760 u100 100),Z2021,Z2021⟩,⟨Z2843,(R Z7506 u88 88),Z2843,Z2843⟩,Z3845⟩,⟨⟨(R Z1142 u88 88),Z5300,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u107 Z2239 107),Z6102,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R (R Z7848 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R Z4309 u84 84)⟩,⟨⟨Z1466,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1466,Z1466⟩,⟨(R (R Z2459 u16 16) u64 64),Z6614,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3261 u128 128),Z4568⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z5122 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u43 Z1789 43),(R (R Z5682 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5207 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2066,Z5782,Z2066,Z2066⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7647 u88 88) u92 92),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z3879⟩,⟨⟨Z1219,(R (R (R Z5357 u27 27) u84 84) u91 91),Z1219,Z1219⟩,⟨(R u45 Z2299 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3101 u92 92) u128 128),Z4466⟩,⟨⟨Z1518,(R Z5485 u22 22),Z1518,Z1518⟩,⟨(R u113 Z2508 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4648,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1552,(R Z5500 u22 22),Z1552,Z1552⟩,⟨(R u113 Z2513 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3385⟩,⟨⟨Z478,(R (R (R Z5127 u27 27) u78 78) u91 91),Z478,Z478⟩,⟨(R Z1861 u4 4),(R (R Z5687 u27 27) u91 91),(R Z1861 u4 4),(R Z1861 u4 4)⟩,⟨(R u113 Z2719 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3672⟩,⟨⟨(R Z904 u22 22),(R Z5218 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u72 Z2090 72),Z5787,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u49 Z2902 49),(R Z7673 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3884⟩,⟨⟨Z1254,(R (R (R Z5362 u27 27) u84 84) u91 91),Z1254,Z1254⟩,⟨(R u45 Z2312 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3108 45),(R (R Z4474 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4704,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1600 87),Z5605,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2532 49),Z7242,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z5149 u78 78),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1953,(R (R Z5703 u27 27) u91 91),Z1953,Z1953⟩,⟨Z2775,(R Z7392 u16 16),Z2775,Z2775⟩,Z3735⟩,⟨⟨Z993,(R (R Z5252 u27 27) u91 91),Z993,Z993⟩,⟨Z2180,(R Z5816 u100 100),Z2180,Z2180⟩,⟨Z2970,(R Z7748 u92 92),Z2970,Z2970⟩,(R Z4172 u78 78)⟩,⟨⟨Z1311,(R (R Z5383 u84 84) u100 100),Z1311,Z1311⟩,⟨(R u45 Z2332 45),(R Z6362 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3153,(R (R Z4497 u27 27) u91 91)⟩⟩,⟨⟨⟨Z315,(R Z5069 u78 78),Z315,Z315⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5653 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7301 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3546⟩,⟨⟨(R Z693 u16 16),(R Z5166 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1991,Z5745,Z1991,Z1991⟩,⟨(R u87 Z2820 87),(R (R Z7444 u30 30) u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3794⟩,⟨⟨(R u87 Z1082 87),Z5272,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u43 Z2223 43),Z5857,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2993,Z7818,Z2993,Z2993⟩,(R (R (R Z4265 u27 27) u84 84) u91 91)⟩,⟨⟨Z1353,(R (R Z5434 u22 22) u100 100),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6550 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3209,(R Z4520 u100 100)⟩⟩,⟨⟨⟨(R u72 (R u68 Z390 68) 72),(R (R (R Z5093 u22 22) u78 78) u100 100),(R u72 (R u68 Z390 68) 72),(R u72 (R u68 Z390 68) 72)⟩,⟨Z1742,(R (R Z5669 u27 27) u91 91),Z1742,Z1742⟩,⟨Z2665,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2665,Z2665⟩,Z3614⟩,⟨⟨(R u76 Z810 76),(R Z5189 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2048,Z5766,Z2048,Z2048⟩,⟨Z2853,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2853,Z2853⟩,Z3860⟩,⟨⟨(R u87 Z1187 87),Z5312,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2244 43),Z6154,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3052,(R (R (R Z4324 u22 22) u27 27) u91 91)⟩,⟨⟨Z1493,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1493,Z1493⟩,⟨(R Z2485 u128 128),(R (R Z6649 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3319,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1560,(R Z5507 u22 22),Z1560,Z1560⟩,⟨(R u113 Z2517 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3417⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u45 Z1892 45),(R (R Z5691 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2742,(R Z7371 u16 16),Z2742,Z2742⟩,Z3682⟩,⟨⟨Z927,Z5236,Z927,Z927⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5792 u100 100),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4124 u78 78)⟩,⟨⟨Z1279,(R Z5369 u84 84),Z1279,Z1279⟩,⟨(R u109 Z2317 109),(R Z6301 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3117 45),(R (R (R Z4479 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z247,Z4716,Z247,Z247⟩,⟨(R u87 Z1607 87),Z5612,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2552 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩,⟨⟨(R u45 Z622 45),(R Z5153 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1962,(R (R Z5707 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2780,(R Z7399 u88 88),Z2780,Z2780⟩,Z3758⟩,⟨⟨Z1000,(R (R Z5256 u27 27) u91 91),Z1000,Z1000⟩,⟨Z2203,Z5828,Z2203,Z2203⟩,⟨Z2978,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2978,Z2978⟩,(R Z4188 u78 78)⟩,⟨⟨Z1321,(R Z5393 u84 84),Z1321,Z1321⟩,⟨(R u45 Z2336 45),Z6390,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4501 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z328 72),(R (R Z5077 u78 78) u84 84),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5657 u27 27) u91 91),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2616 113),(R Z7315 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3555⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5171 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1995,Z5752,Z1995,Z1995⟩,⟨(R u87 Z2828 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3816⟩,⟨⟨Z1128,Z5276,Z1128,Z1128⟩,⟨(R u107 Z2227 107),Z5864,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2997,(R (R Z7829 u64 64) u128 128),Z2997,Z2997⟩,(R Z4269 u84 84)⟩,⟨⟨(R Z1357 u92 92),(R Z5439 u22 22),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3234 u64 64),Z4534⟩⟩,⟨⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z5099 u22 22) u78 78),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1756,(R (R (R Z5674 u27 27) u91 91) u100 100),Z1756,Z1756⟩,⟨(R (R Z2678 u84 84) u100 100),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,Z3618⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R (R (R Z5196 u27 27) u84 84) u91 91),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z2052,Z5771,Z2052,Z2052⟩,⟨(R Z2864 u64 64),(R (R Z7587 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3866⟩,⟨⟨(R u87 Z1192 87),(R Z5341 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2250 43),(R Z6194 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3075 u64 64),(R Z4368 u22 22)⟩,⟨⟨Z1498,(R Z5460 u22 22),Z1498,Z1498⟩,⟨(R u49 Z2492 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3324,(R Z4604 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1569 u78 78),(R (R Z5590 u27 27) u91 91),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2523 49),(R (R Z7109 u30 30) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3454⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u109 Z1925 109),(R (R Z5695 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2757 u22 22),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3707⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z5242,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5802 u100 100),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2952,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2952,Z2952⟩,(R Z4140 u78 78)⟩,⟨⟨(R Z1301 u91 91),(R Z5374 u84 84),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 Z2324 109),(R Z6314 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3137 109),(R (R Z4489 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z5060 u78 78),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1614,Z5639,Z1614,Z1614⟩,⟨(R u113 Z2556 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3503⟩,⟨⟨(R u109 Z659 109),(R (R Z5157 u78 78) u100 100),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1967,(R Z5719 u100 100),Z1967,Z1967⟩,⟨Z2786,(R (R Z7410 u64 64) u128 128),Z2786,Z2786⟩,Z3762⟩,⟨⟨Z1042,Z5263,Z1042,Z1042⟩,⟨(R u43 Z2212 43),Z5838,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2985,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2985,Z2985⟩,Z4210⟩,⟨⟨(R Z1329 u30 30),(R Z5410 u84 84),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2356 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3193,(R (R Z4505 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R Z5081 u78 78) u84 84),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z5661 u27 27) u91 91),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨Z2639,(R (R Z7323 u16 16) u30 30),Z2639,Z2639⟩,Z3564⟩,⟨⟨(R Z748 u16 16),(R Z5176 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2017,(R Z5757 u100 100),Z2017,Z2017⟩,⟨Z2834,(R (R Z7487 u64 64) u128 128),Z2834,Z2834⟩,Z3829⟩,⟨⟨Z1139,Z5289,Z1139,Z1139⟩,⟨(R u107 Z2233 107),Z5869,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3011 43),(R (R Z7841 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩,(R Z4294 u84 84)⟩,⟨⟨Z1428,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1428,Z1428⟩,⟨(R Z2456 u64 64),(R Z6590 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3252,Z4560⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5118 u78 78) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1781 u66 66) u100 100),(R (R (R Z5678 u27 27) u91 91) u100 100),(R (R Z1781 u66 66) u100 100),(R (R Z1781 u66 66) u100 100)⟩,⟨(R u49 Z2682 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5204 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2060,Z5777,Z2060,Z2060⟩,⟨Z2869,(R (R Z7632 u64 64) u128 128),Z2869,Z2869⟩,Z3875⟩,⟨⟨(R (R u87 Z1197 87) u88 88),(R (R (R (R Z5354 u27 27) u84 84) u91 91) u100 100),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2274 107),Z6222,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3092,Z4448⟩,⟨⟨Z1515,(R (R Z5476 u22 22) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2505 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337,(R Z4618 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4693,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1575,(R (R Z5594 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u49 Z2527 49),Z7196,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩,⟨⟨(R u76 Z592 76),(R (R Z5139 u78 78) u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1946,(R (R Z5699 u27 27) u91 91),Z1946,Z1946⟩,⟨Z2770,(R Z7388 u16 16),Z2770,Z2770⟩,Z3713⟩,⟨⟨(R Z960 u27 27),(R (R Z5248 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2175,(R Z5807 u100 100),Z2175,Z2175⟩,⟨Z2959,(R (R Z7732 u64 64) u128 128),Z2959,Z2959⟩,(R Z4152 u78 78)⟩,⟨⟨(R Z1306 u91 91),(R Z5378 u84 84),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2328 109),Z6338,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3145 109),(R (R Z4493 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5065 u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1630,Z5647,Z1630,Z1630⟩,⟨(R u49 Z2576 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3522⟩,⟨⟨(R Z665 u78 78),(R (R Z5162 u78 78) u100 100),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1976,Z5739,Z1976,Z1976⟩,⟨Z2795,(R Z7429 u88 88),Z2795,Z2795⟩,Z3769⟩,⟨⟨(R Z1068 u23 23),(R Z5268 u100 100),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z2217 43),Z5843,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2989,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2989,Z2989⟩,Z4232⟩,⟨⟨Z1343,(R Z5414 u84 84),Z1343,Z1343⟩,⟨(R u109 Z2361 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3205 u128 128),(R (R Z4509 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u72 Z381 72),(R (R Z5086 u78 78) u84 84),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5665 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R (R Z7337 u16 16) u88 88),Z2648,Z2648⟩,Z3591⟩,⟨⟨Z775,(R Z5183 u78 78),Z775,Z775⟩,⟨Z2043,Z5761,Z2043,Z2043⟩,⟨Z2844,(R Z7507 u88 88),Z2844,Z2844⟩,Z3847⟩,⟨⟨(R Z1143 u88 88),Z5301,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u107 Z2240 107),Z6110,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R (R Z7850 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R Z4311 u84 84)⟩,⟨⟨Z1477,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1477,Z1477⟩,⟨(R (R Z2460 u16 16) u64 64),Z6618,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3262 u128 128),Z4570⟩⟩,⟨⟨⟨Z455,(R Z5123 u78 78),Z455,Z455⟩,⟨(R u43 Z1801 43),(R (R Z5683 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2708 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5209 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u72 Z2079 72),Z5783,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R Z2889 u88 88),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3880⟩,⟨⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z5358 u27 27) u84 84) u91 91),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u45 Z2300 45),(R (R Z6257 u16 16) u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3102 u92 92),Z4468⟩,⟨⟨Z1546,(R Z5487 u22 22),Z1546,Z1546⟩,⟨(R u113 Z2509 113),Z6702,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3378,Z4632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26169 ok26169)
