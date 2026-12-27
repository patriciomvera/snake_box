import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s30405 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 8855193846986918133790) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874249) (lf 1098994316951322636) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 91268994875406) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 107212987285534) (lf 11476770955) (lf 11476770955)) (node (lf 4362477609) (lf 8855274917277769089064) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 116010288382000) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363537) (lf 96768432144426) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1745045) (lf 900825489529700416) (lf 1745045) (lf 1745045)) (node (lf 11511308769138242404392) (lf 7084387493895012302902) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901717) (lf 1153002877594271752) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 7674611236765148987428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999886538786652302) (lf 7379454317788934766616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 8855365002464456196160) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 6051171644292049518604) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227943) (lf 1153055656434892842) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 3288686629) (lf 7822239229252087496734) (lf 3288686629) (lf 3288686629)) (node (lf 8560262138234951729288) (lf 14161362986) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 765690006005432334) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301854223) (lf 819747502097350696) (lf 5301854223) (lf 5301854223)) (node (lf 16308953267) (lf 8265096200508301541416) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430990) (lf 116011630624828) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679219) (lf 114361021104176) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 1116999922857476160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288604825) (lf 7822320307239519846454) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 738665109706276872) (lf 14564270233) (lf 14564270233)) (node (lf 210014640652350) (lf 140748494700580) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15369314469) (lf 6863008534118911098904) (lf 15369314469) (lf 15369314469)) (node (lf 1441187619047702584) (lf 9150512912042392404040) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 114358605185036) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 8560172052492199690288) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 4093943821) (lf 900806791993557022) (lf 4093943821) (lf 4093943821)) (node (lf 100344827885064449117683724) (lf 2097375) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16108069098) (lf 140747018305550) (lf 16108069098) (lf 16108069098))) (node (node (lf 5435940873) (lf 13086851118) (lf 5435940873) (lf 5435940873)) (node (lf 134152365310100) (lf 927843783054671918) (lf 134152365310100) (lf 134152365310100)) (node (lf 9003002018649834406036) (lf 1062965523690389572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 13153894460) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822186296669536392) (lf 116561319460940) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 7822284280641524072506) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 792708305234821128) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 936839987327369254) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 7600923333064909127704) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 8855446074954330406990) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 765688906493804556) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 1153025970560024632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899282953) (lf 878288798956634136) (lf 4899282953) (lf 4899282953)) (node (lf 34637770711055) (lf 9150666011339979096094) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 116009617293350) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957436235982) (lf 93469494558756) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 1008906378532118582) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1080973869248479278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 140753327874156) (lf 1777863) (lf 1777863)) (node (lf 66528440393785) (lf 17181573200) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094669) (lf 1117024659922944112) (lf 10403094669) (lf 10403094669)) (node (lf 4362592315) (lf 9150539925943575281722) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 140746615652360) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 855777391849996330) (lf 3326229) (lf 3326229))) (node (node (lf 57728186064937) (lf 7822347312344609701912) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276495052932) (lf 140752454746120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 882782497342455820) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391829) (lf 1062963868517138492) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1153055658985029712) (lf 1335429)) (node (lf 8560118005452542083208) (lf 864777994169073694) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 1004396184921784334) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 9529950222) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476885643) (lf 878304192522305566) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607913) (lf 7600923341861002149928) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223437) (lf 1062965522348212272) (lf 6510223437) (lf 6510223437)) (node (lf 132507057856721) (lf 104465013653546) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080563219) (lf 105558217089088) (lf 2080563219) (lf 2080563219)) (node (lf 16711622839) (lf 8264979114614571089974) (lf 16711622839) (lf 16711622839)) (node (lf 6510288921) (lf 9127297032) (lf 6510288921) (lf 6510288921)) (node (lf 9445854496202495295672) (lf 6789194542823244169252) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140077751713934) (lf 8855193843688383250456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 9150539929242110165056) (lf 105015911309471) (lf 105015911309471)) (node (lf 106994141370981130044981282) (lf 7674485122781442850828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 8560118009296671146032) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 4093992997) (lf 7379535385880762466334) (lf 4093992997) (lf 4093992997)) (node (lf 5302231115) (lf 12348710968) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 7674638246268285353998) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955787) (lf 900827139132686376) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416606357) (lf 9150666016837537234984) (lf 12416606357) (lf 12416606357)) (node (lf 1745107) (lf 127558314950716) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 134152230699056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 954873077803057187) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405433495704) (lf 1008906378532192310) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 761883) (lf 6789149491433807593480) (lf 761883) (lf 761883)) (node (lf 141303956119745) (lf 1153035864822644772) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691389105) (lf 9150593976835685220424) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 6272631652368769122316) (lf 7315726437) (lf 7315726437)) (node (lf 3522875) (lf 1153035865627951152) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865974057385996) (lf 8855337962174994251806) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1695823) (lf 1004399484933111844) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 8781587005880947834894) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219405) (lf 123158389325870) (lf 5436219405) (lf 5436219405)) (node (lf 31339772796967) (lf 1116994970222805038) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1071979320820219984) (lf 729159) (lf 729159)) (node (lf 991351) (lf 15972810812) (lf 991351) (lf 991351))) (node (node (lf 2080595987) (lf 136352529055820) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078634) (lf 900822185156345914) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728667) (lf 8707655911099364409352) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 6789194546121779052586) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663433) (lf 9150449835259330035736) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 9150666041026793046100) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 8707628891700623392780) (lf 7449944167) (lf 7449944167)) (node (lf 3375437) (lf 8707908139066776682552) (lf 3375437) (lf 3375437)))) (node (node (node (lf 110511187370119) (lf 878301993096364056) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477615) (lf 900812289283047464) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092016033906830) (lf 1071979318001647654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 107763145932836) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678052057092) (lf 1116999922186387510) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515577) (lf 123151745384494) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 6051162634893771505672) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466164312) (lf 134156257230956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14765211796) (lf 6862900447727854010392) (lf 14765211796) (lf 14765211796)) (node (lf 35738356146207) (lf 7600959383852160712768) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827023) (lf 1153025967338799112) (lf 1827023) (lf 1827023)) (node (lf 3473689) (lf 1062942977796046890) (lf 3473689) (lf 3473689))) (node (node (lf 92919941079177) (lf 8855392002071987912728) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 950350790235832332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1098955282677465100) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 1071984262045827132) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1153052362329145452) (lf 1335431)) (node (lf 7181131819) (lf 954849988058660894) (lf 7181131819) (lf 7181131819)) (node (lf 114912455614601) (lf 1044957718626762766) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 134149948997646) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167489035) (lf 927848736225869854) (lf 5167489035) (lf 5167489035)) (node (lf 16107700401) (lf 9150449844055423057960) (lf 16107700401) (lf 16107700401)) (node (lf 7583965257) (lf 116010422599730) (lf 7583965257) (lf 7583965257)) (node (lf 132507057660081) (lf 129753781469226) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 136901614297257) (lf 864791189114060854) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272277) (lf 127552476479496) (lf 15101272277) (lf 15101272277)) (node (lf 7852630077) (lf 8707655926492527198244) (lf 7852630077) (lf 7852630077))) (node (node (lf 417827) (lf 864774695634190360) (lf 417827) (lf 417827)) (node (lf 105565935583390) (lf 927851479636213832) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876163) (lf 666609714691473420) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 936845484885508144) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 7315365931) (lf 8855274911780210950174) (lf 7315365931) (lf 7315365931)) (node (lf 59928820162635) (lf 1826876) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 8781451897892126474254) (lf 7584194637) (lf 7584194637))) (node (node (lf 113259295359110) (lf 1008898681950724136) (lf 113259295359110) (lf 113259295359110)) (node (lf 16443138197) (lf 100060658843694) (lf 16443138197) (lf 16443138197)) (node (lf 1744981) (lf 130856849883196) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 129754318340146) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330573028832560988168) (lf 1008916278633300040) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638710399003) (lf 8855364996966898057270) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558296054108602394) (lf 9002758780282980319240) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141303889002688) (lf 765703200144965670) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 127005875314855) (lf 7379535382582227583000) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624272048) (lf 1080977167783411788) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637)) (node (lf 3440961) (lf 9003074054247129382960) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 61027123601455) (lf 1008893184392658974) (lf 61027123601455) (lf 61027123601455)) (node (lf 12322785372643846045710) (lf 1004407181514620964) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449960495) (lf 9932603412) (lf 7449960495) (lf 7449960495))) (node (node (lf 10035389090457404407816) (lf 837769597188259894) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 93696104730989123407855654) (lf 954868679756480558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974931) (lf 1062977070374420584) (lf 974931) (lf 974931)) (node (lf 974951) (lf 129755123646526) (lf 974951) (lf 974951))) (node (node (lf 1269907) (lf 1117005970372755534) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 8855337977568157040698) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956932425629850) (lf 8560117987306438590472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440913) (lf 7674638261661448142890) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 1004396184519131144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 7231916387398939181068) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 1062953972912341052) (lf 3490125) (lf 3490125)))) (node (node (node (lf 756688309476966532) (lf 107212584878104) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288719401) (lf 819747496258879528) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434573) (lf 1004403883382341674) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 17181212708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220755) (lf 878307492936286266) (lf 1220755) (lf 1220755)) (node (lf 31339772715033) (lf 1080977167783411758) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 7231754255613330292744) (lf 1826967) (lf 1826967)) (node (lf 13872496542763149099064) (lf 17181868148) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 7600770210677578252312) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 9150485886046581620800) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401323098192) (lf 1153029265873731592) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 7674728333653995716650) (lf 3408159) (lf 3408159))) (node (node (lf 128104984289447) (lf 9150666008041444212760) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 950360685840629772) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 1153029266142167052) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359067) (lf 140753326932028) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3211631) (lf 1597579) (lf 1597579)) (node (lf 128655344099490) (lf 6863008537417445982238) (lf 128655344099490) (lf 128655344099490)) (node (lf 128107132035209) (lf 116008409333780) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8707601871202370748430) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 11289920815357227327522) (lf 8265042157312772997160) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353743) (lf 1044957721445335096) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 101166881374256) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 8855301946572114755638) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 6125057697579801018376) (lf 15101272265) (lf 15101272265)) (node (lf 1711431637323710524) (lf 8707691955289546227748) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1466531) (lf 954846689523777560) (lf 1466531) (lf 1466531)) (node (lf 35738356260921) (lf 1117002666804346952) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892547) (lf 96766418878476) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 1098975073886765104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 7315267621) (lf 7822284265248361283614) (lf 7315267621) (lf 7315267621)) (node (lf 59928820162573) (lf 15839518828) (lf 59928820162573) (lf 59928820162573)) (node (lf 893005) (lf 1044913185855340558) (lf 893005) (lf 893005))) (node (node (lf 1006739465) (lf 105564055535662) (lf 1006739465) (lf 1006739465)) (node (lf 16443023509) (lf 1116992771199516718) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 17181696060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114419) (lf 127555697705016) (lf 16712114419) (lf 16712114419))) (node (node (lf 119309428007049) (lf 1080973869248479299) (lf 119309428007049) (lf 119309428007049)) (node (lf 11584834534455804051482) (lf 9150666024534118629430) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 2056413) (lf 7674611221371986198536) (lf 2056413) (lf 2056413)) (node (lf 3252619) (lf 828753594928267302) (lf 3252619) (lf 3252619))) (node (node (lf 8486322021408760414342) (lf 8855274908481676066840) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441873584) (lf 1080987063388209228) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241477) (lf 747674507984289804) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 1153025970157371442) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899020807) (lf 3539327) (lf 4899020807) (lf 4899020807)) (node (lf 61026049810471) (lf 9150512888952648220702) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 1062972118612672548) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 1153022669609173012) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 107214598144054) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 109956263641134) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 1071986467847127148) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 17181474884) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 1117009268907638868) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1080966172667117626) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 936823494652952584) (lf 794717) (lf 794717)) (node (lf 3178773) (lf 8560090984400371990570) (lf 3178773) (lf 3178773))) (node (node (lf 31338833158153) (lf 954846689524023320) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276696404162) (lf 950373879711924232) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 9002803818478277361676) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 1062957271447273532) (lf 3457359) (lf 3457359)))) (node (node (node (lf 900812294652502148) (lf 1080953530968047640) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 401449) (lf 9150404808059149271080) (lf 401449) (lf 401449)) (node (lf 5436465225) (lf 1044957720505810986) (lf 5436465225) (lf 5436465225)) (node (lf 141303419363565) (lf 11140562982) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108257235077) (lf 954870335869190202) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023593) (lf 1117009263874179118) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 639585917903945736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303956283625) (lf 8560036937906308562980) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1288063580368977934) (lf 756688303369289752) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228341791) (lf 1080969471202000960) (lf 4228341791) (lf 4228341791)) (node (lf 141302345441489) (lf 1153051256106614792) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522847) (lf 8707800044979138199594) (lf 3522847) (lf 3522847))) (node (node (lf 101716168319113) (lf 7084306415907579953182) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 950373879980359692) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 8707908114877520871436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375457) (lf 8560172060188781084734) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1153055658179723332) (lf 1106053)) (node (lf 128105521160329) (lf 9150341752166807830558) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 140751649472524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803273) (lf 93468018163726) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 9150422822457658785832) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 122607358148656) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363505) (lf 97867943788586) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 7379535399074901999670) (lf 12953526455) (lf 12953526455)) (node (lf 5973385241) (lf 93467615510536) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 8560054952304818077732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581552459926) (lf 756688305382555672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405495) (lf 9150512907644345892928) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564909264) (lf 6272532573176966791180) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260711) (lf 828759092486406192) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 4094042155) (lf 8264961087021922041886) (lf 4094042155) (lf 4094042155)) (node (lf 8560262142083443769480) (lf 14966669354) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 8707628892800135020558) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 819747495654899752) (lf 5301985295) (lf 5301985295)) (node (lf 16308986035) (lf 8855392010868080934952) (lf 16308986035) (lf 16308986035)) (node (lf 1080987069898670280) (lf 116012436029500) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577896691) (lf 127555160834096) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 109964249628744) (lf 1253401) (lf 1253401)) (node (lf 136902151184553) (lf 8265042165009354391606) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711884953) (lf 8560027915313891016712) (lf 16711884953) (lf 16711884953)) (node (lf 210014640652350) (lf 8707718976887310499876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1026913085091496068) (lf 7084369463003828371480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702576) (lf 8265096218100487585864) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 8707746005082144538672) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 7315365925) (lf 7600959365160463040542) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939109294114947084) (lf 1004393987374891044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906717924) (lf 8781505941087655018510) (lf 15906717924) (lf 15906717924))) (node (node (lf 5436219407) (lf 113262784528430) (lf 5436219407) (lf 5436219407)) (node (lf 134152767963284) (lf 954865381221548078) (lf 134152767963284) (lf 134152767963284)) (node (lf 9002984002601856041108) (lf 140751649931332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117027414004498644) (lf 13959299132) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 972878684850667656) (lf 123158389325900) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 102816351084699) (lf 8265006138411358617658) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 7231916385199915925512) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 1044926379994873894) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 7822284261949826400280) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 9150666037728258162766) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 7231889365801174908940) (lf 16443547845) (lf 16443547845)) (node (lf 3408201) (lf 1153029269094957112) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40134926082057) (lf 878294296514854936) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 819747494782418984) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 122606687060006) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407344877774) (lf 96768029491236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46730922074131) (lf 1008913531129298998) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 1117002666804314158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 140753864646772) (lf 2023641) (lf 2023641)) (node (lf 66528440295481) (lf 129757942218856) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832279693) (lf 1117024662070427760) (lf 14832279693) (lf 14832279693)) (node (lf 35738356211759) (lf 8855446063959214129210) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 7231979435594699227144) (lf 1843421) (lf 1843421)) (node (lf 3375385) (lf 882798990016872490) (lf 3375385) (lf 3375385))) (node (node (lf 57727649128457) (lf 8855364980474223640600) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 14966423564) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 936825693676208140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 1071971067906097212) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 9003074085033454960744) (lf 1597573)) (node (lf 8560118009301034123400) (lf 900806791724908574) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 1004403881503293454) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 114358739402766) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624500363) (lf 878307491057238046) (lf 13624500363) (lf 13624500363)) (node (lf 12886352040) (lf 7822284270745919422504) (lf 12886352040) (lf 12886352040)) (node (lf 7583965261) (lf 1062972119417978928) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856689) (lf 107763548586026) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080563207) (lf 107215269232704) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719513) (lf 8855274924974350483510) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901705) (lf 104462731952136) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 792723698397610020) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 9150341748868272947224) (lf 303139) (lf 303139)) (node (lf 864796144299327646) (lf 8855446067257749012544) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892581) (lf 8707502790911056789516) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 8707691961886615994416) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 2885984269) (lf 837756397210255390) (lf 2885984269) (lf 2885984269)) (node (lf 15772278987) (lf 14161477688) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 8560081961807954444302) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 107213658619944) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443187379) (lf 837769590141796398) (lf 16443187379) (lf 16443187379)) (node (lf 1728707) (lf 129756532932668) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 17181311024) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 954873077803057219) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 1080963973643862070) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 747672308961034248) (lf 680011) (lf 680011)) (node (lf 141303419248833) (lf 8707908128071660404772) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88859811120682653817520134) (lf 8855256894083166552088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 9150666034429723279432) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 6493992581253686394892) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8707908134668730171440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 9150485867354883948574) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 1004403882979688484) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584210991) (lf 1153052356020912142) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219401) (lf 131952334995502) (lf 5436219401) (lf 5436219401)) (node (lf 34638441930791) (lf 900825483422728238) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 1098994321514725456) (lf 974937) (lf 974937)) (node (lf 8121147495) (lf 16375513148) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595979) (lf 954876383787122766) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998078618) (lf 7600959380553625829434) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056395) (lf 9002803816279254106120) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 792726996932493354) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128487) (lf 900803493458673688) (lf 57727649128487) (lf 57727649128487)) (node (lf 55531042086981) (lf 9150666047623862812768) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 1153014972490792972) (lf 7047274535) (lf 7047274535)) (node (lf 3391821) (lf 8781713129760258621496) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110512261111943) (lf 878304192119652376) (lf 110512261111943) (lf 110512261111943)) (node (lf 401455) (lf 954855485616799784) (lf 401455) (lf 401455)) (node (lf 1712209) (lf 140751649685542) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 114360215797796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243039678253408260) (lf 864793387331960867) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35737953558569) (lf 131948912148526) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 6272523563778688778248) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164280) (lf 17181802604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14765211788) (lf 7084261376612771282968) (lf 14765211788) (lf 14765211788)) (node (lf 4362592303) (lf 7822320312737077985344) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 7674728314962298044424) (lf 1826975) (lf 1826975)) (node (lf 3490073) (lf 140748897353770) (lf 3490073) (lf 3490073))) (node (node (lf 128104447402149) (lf 9150539907251877609496) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 950356287794053132) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487820872) (lf 140746884087820) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424599) (lf 140753058463804) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 1153055660864077932) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1008893184392413214) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035269) (lf 1062965520066510862) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 17181032462) (lf 1925227) (lf 1925227))) (node (node (lf 5167489029) (lf 954870333990141982) (lf 5167489029) (lf 5167489029)) (node (lf 131954281685160) (lf 900812289551695912) (lf 131954281685160) (lf 131954281685160)) (node (lf 7584096337) (lf 1062965522482430002) (lf 7584096337) (lf 7584096337)) (node (lf 141303419314385) (lf 134151828045866) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893319) (lf 1008911876090232867) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 7600923349557583544374) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368585) (lf 129751499767816) (lf 14564368585) (lf 14564368585)) (node (lf 208914994790492) (lf 1153018272636338212) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1351843) (lf 900803493190025240) (lf 1351843) (lf 1351843)) (node (lf 105565935550622) (lf 954873077803089992) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 1044931877553012784) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 7315218445) (lf 7379562407478526738462) (lf 7315218445) (lf 7315218445)) (node (lf 59928551710789) (lf 14161526846) (lf 59928551710789) (lf 59928551710789)) (node (lf 925805) (lf 7010591488410552565774) (lf 925805) (lf 925805))) (node (node (lf 113260302033034) (lf 1008913530189774888) (lf 113260302033034) (lf 113260302033034)) (node (lf 12416491669) (lf 954863182198259758) (lf 12416491669) (lf 12416491669)) (node (lf 64327135043605) (lf 134154579509308) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 12348522552) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330573028832560971784) (lf 1008916274136809539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064487979) (lf 8265096208204882935862) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 6494019600652427411464) (lf 1827037) (lf 1827037)) (node (lf 141303352131776) (lf 6789194543922755797030) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 819747502366670982) (lf 837753098675372056) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1153027620231119024) (lf 1008922871206674508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 8560027917512914272268) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 1153051258790969392) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 1080950779504328734) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920481182758551566) (lf 1044951123033391140) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 129752305074196) (lf 7449731119) (lf 7449731119))) (node (node (lf 1225023082331226124) (lf 878304194132918326) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 93696104730989123407855638) (lf 1008911876090232878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679959) (lf 1099005866588143720) (lf 679959) (lf 679959)) (node (lf 974903) (lf 130854635290686) (lf 974903) (lf 974903))) (node (node (lf 1269899) (lf 1008922877850550356) (lf 1269899) (lf 1269899)) (node (lf 4362575931) (lf 9150485882748046737466) (lf 4362575931) (lf 4362575931)) (node (lf 1810525) (lf 8707691939896383438856) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 8560081977201117233194) (lf 3457297) (lf 3457297))) (node (node (lf 31339370061861) (lf 8855337958876459368472) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 1004403881100640264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 7674638245168773726220) (lf 15638257863) (lf 15638257863)) (node (lf 3359055) (lf 140750239547452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 900803497552822404) (lf 927848735823216664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477615) (lf 7822239234749645635624) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 122606955495466) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510795824) (lf 93469628776486) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 900827140340645946) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136297) (lf 1117005965339246638) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 8707493781512778776584) (lf 2023623) (lf 2023623)) (node (lf 141303956300021) (lf 6494001601647080685604) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1288046537603203086) (lf 7822131139562495524888) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4228341815) (lf 927847081589702720) (lf 4228341815) (lf 4228341815)) (node (lf 193520556802136) (lf 8560226073697495678984) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440927) (lf 8560172049193664806954) (lf 3440927) (lf 3440927))) (node (node (lf 101716705222821) (lf 756691601904173086) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893165191) (lf 116007872462860) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487591464) (lf 8707800028486463782924) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391835) (lf 140753461166140) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 7084369466302363254814) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560262142083443769540) (lf 1062965520469164052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 747675607495917582) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080497675) (lf 1116999920575774750) (lf 2080497675) (lf 2080497675)) (node (lf 11289920813158002606098) (lf 954855485617045544) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353737) (lf 1062965522885083192) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014896) (lf 11811651632) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671546503) (lf 1080969474624847936) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 9150449851752004452406) (lf 12416524441) (lf 12416524441)) (node (lf 16711950553) (lf 6272631650169745866760) (lf 16711950553) (lf 16711950553)) (node (lf 25636552814) (lf 936838887815741476) (lf 25636552814) (lf 25636552814))) (node (node (lf 1351717) (lf 1008889885857529880) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 7822347338732888768584) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990891) (lf 101164465455116) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 140749300006960) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 4094042125) (lf 8265006123018195828766) (lf 4094042125) (lf 4094042125)) (node (lf 59928551661581) (lf 15973638254) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957302051044) (lf 1062927584633257998) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3288457229) (lf 107215269134382) (lf 3288457229) (lf 3288457229)) (node (lf 101167016476820) (lf 864793387331960878) (lf 101167016476820) (lf 101167016476820)) (node (lf 134704470204565) (lf 1062972120357503038) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 129754720993336) (lf 16443662549) (lf 16443662549))) (node (node (lf 828746454143238280) (lf 1117002671837872200) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11584834534455803985946) (lf 7379562422871689527354) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1810587) (lf 8560054936911655288840) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 8560118003799113007142) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981061849222) (lf 9150422813661565763608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1597507) (lf 1117015860944044108) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 1153012773467504652) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 936849882932019256) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666164743) (lf 13086605347) (lf 22541666164743) (lf 22541666164743)) (node (lf 34637770743823) (lf 8265096195010743402526) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 1071979317867429924) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317913796814) (lf 1062930883168141332) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 927851479636181038) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557378146326) (lf 1071986468652433516) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16577781943) (lf 127557308317776) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 1080987066810892384) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 1116994970222952506) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1044909887320457224) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 1153019372550635562) (lf 3195157) (lf 3195157))) (node (node (lf 57728185999397) (lf 1008889885857775640) (lf 57728185999397) (lf 57728185999397)) (node (lf 954873085387358340) (lf 1044957718224109576) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 1153018271025725452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490127) (lf 1071964470836232252) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 1080971123154092056) (lf 1138699) (lf 1138699)) (node (lf 532529) (lf 7084387486198430908456) (lf 532529) (lf 532529)) (node (lf 62128917192783) (lf 1062972119015325738) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107185) (lf 127554489745446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295441557) (lf 1008913531397734458) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023577) (lf 1080987063388209198) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 7674485120582419595272) (lf 1777753) (lf 1777753)) (node (lf 141303956283577) (lf 8707610890496253411364) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10551816850382935736334) (lf 6715371531134182948888) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638307647519) (lf 1116998268757835840) (lf 34638307647519) (lf 34638307647519)) (node (lf 9445746397716005191888) (lf 1153052355618258952) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195173) (lf 8707908131370195288106) (lf 3195173) (lf 3195173))) (node (node (lf 128104447385737) (lf 7379454321087469649950) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 1062965519932293132) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 9003074034455920082956) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408225) (lf 8560226103384309628990) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1138821) (lf 3539297) (lf 1153049061915164752) (lf 1138821)) (node (lf 8560118009301034123428) (lf 819741997224280094) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 14966439950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803241) (lf 96766553096206) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 878301993499017246) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 7379562412976084877352) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 1044957720908464176) (lf 5436448841) (lf 5436448841)) (node (lf 132507191877809) (lf 101166478721066) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080579607) (lf 105558217064483) (lf 2080579607) (lf 2080579607)) (node (lf 12416639145) (lf 837769591349788726) (lf 12416639145) (lf 12416639145)) (node (lf 6510288969) (lf 96766150443016) (lf 6510288969) (lf 6510288969)) (node (lf 9187586568371679461560) (lf 8707628904894762926116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 999903581552459918) (lf 7600815246673852039192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405471) (lf 8265096213702441074752) (lf 106115691405471) (lf 106115691405471)) (node (lf 843877) (lf 6493893502061884063756) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 7231952435987167510576) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 3288686605) (lf 8855256897381701435422) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443753096) (lf 14161412144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 6789194530728616263694) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750407) (lf 878301994170105896) (lf 25840603750407) (lf 25840603750407)) (node (lf 8929061901273685835922) (lf 9150539916047970631720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131956429430984) (lf 122609505796156) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443662515) (lf 129754184122416) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301641) (lf 927851479636181059) (lf 31337759301641) (lf 31337759301641)) (node (lf 136902151184537) (lf 8855337975369133785142) (lf 136902151184537) (lf 136902151184537)) (node (lf 9150593986187708924056) (lf 8707601867903835865096) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141303956250849) (lf 1153025969217847332) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1368103) (lf 7379517368183718068248) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 8855392028460266979400) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 17181016076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 8560226095687728234544) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 7315169293) (lf 7822320294045380313118) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939107644646129676) (lf 1004396186398179364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16108069092) (lf 1153025967741452302) (lf 16108069092) (lf 16108069092))) (node (node (lf 3288440841) (lf 116559171977262) (lf 3288440841) (lf 3288440841)) (node (lf 1499191) (lf 1008908577555300398) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1062965524495695952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 15570108476) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850651272) (lf 131952334995532) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 138001260109995) (lf 8855301948771138011194) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 7674638242969750470664) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 140748628918310) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 8265006119719660945432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 8855446078252865290324) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 7674611223571009454092) (lf 16443547813) (lf 16443547813)) (node (lf 3424585) (lf 8560226100085774745656) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605869319544422404) (lf 89620398587928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585039) (lf 837761893560336424) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297806) (lf 1044957720237375526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 101166076067876) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074117) (lf 1080963977066709046) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076626847213796245654) (lf 113254932774958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 5239505895649074839560) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 17181769832) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10335977612) (lf 6198817661073102192664) (lf 10335977612) (lf 10335977612)) (node (lf 35738356211743) (lf 9150666026733141884986) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 7674701293364533772296) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 936842186350624810) (lf 3408153) (lf 3408153))) (node (node (lf 57728185999369) (lf 9150512885654113337368) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 950349690724188172) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 1044912086343712780) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473749) (lf 140751447654460) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1153051262549065832) (lf 1138823)) (node (lf 8560118009301034107016) (lf 86866519244830) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 110514274869385) (lf 122605076447246) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 129751902421006) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7453250302387237781643) (lf 900827138461597726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685160) (lf 8265006128515753967656) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192777) (lf 140751649767472) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347153) (lf 114360618450986) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3691241495) (lf 927848738507571264) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184567) (lf 9150422830154240180278) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973286937) (lf 107761266884616) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 7674638258362913259556) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 819738698689396760) (lf 319523) (lf 319523)) (node (lf 105565935583414) (lf 9150593972437638709312) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925349) (lf 8781289767206029213708) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 855780690384879664) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 7315218469) (lf 7822257243650597011486) (lf 7315218469) (lf 7315218469)) (node (lf 13893197963) (lf 14966784056) (lf 13893197963) (lf 13893197963)) (node (lf 7584194667) (lf 8707655914397899292686) (lf 7584194667) (lf 7584194667))) (node (node (lf 86871016292486) (lf 927848736896958504) (lf 86871016292486) (lf 86871016292486)) (node (lf 12013838485) (lf 864791188308672558) (lf 12013838485) (lf 12013838485)) (node (lf 1990867) (lf 129757338239036) (lf 1990867) (lf 1990867)) (node (lf 8121131123) (lf 11945869362) (lf 8121131123) (lf 8121131123))) (node (node (lf 10330573028832560988180) (lf 954873085252239432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 7822347328837284118582) (lf 34638710399027) (lf 34638710399027)) (node (lf 679963) (lf 8560036922513145774088) (lf 679963) (lf 679963)) (node (lf 141303889133792) (lf 1153051257985663012) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 88859811120685952352403462) (lf 9150404799263056248856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744817) (lf 954876376337989708) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 1153049059767681072) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 927828389892030494) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556295) (lf 116009483075620) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 93468420816916) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1225005487863463944) (lf 131954482479150) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 34638307680295) (lf 105558217064494) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 140751650029648) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 2097212) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 1008919579315667022) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998013082) (lf 7822320309438543102010) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1663131) (lf 1153018270757289992) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 7010555475006696325162) (lf 3375377) (lf 3375377))) (node (node (lf 31338833174537) (lf 7600959361861928157208) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 1004380791356112904) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 6789194529629104635916) (lf 7449927719) (lf 7449927719)) (node (lf 3440973) (lf 1153051259327840312) (lf 3440973) (lf 3440973)))) (node (node (node (lf 110511187370117) (lf 878307490654584856) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703087) (lf 1008898681950552104) (lf 7583703087) (lf 7583703087)) (node (lf 44535523156041) (lf 140752454991910) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 127554355527716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 864793393975787578) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 136347495530542) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 6493884492663606050824) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466033208) (lf 134156391448686) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120956615032972) (lf 7379409281792660979736) (lf 120956615032972) (lf 120956615032972)) (node (lf 4362592287) (lf 8265042170506912530496) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 8707718980185845383210) (lf 3522841) (lf 3522841))) (node (node (lf 101716705222823) (lf 8855446045267516456984) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503794375) (lf 1004399483322499084) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 8707718963693170966540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490135) (lf 1071986461069115452) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1153055660998295662) (lf 1204363)) (node (lf 129205167022219) (lf 1080950779504082974) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912455598217) (lf 1071979316391034894) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 6272631653468280750094) (lf 7449976939) (lf 7449976939))) (node (node (lf 630797) (lf 1008913529518686238) (lf 630797) (lf 630797)) (node (lf 131954281685160) (lf 7600959370658021179432) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573321) (lf 116010825252920) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314353) (lf 17181261866) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282175639) (lf 1008911880586788928) (lf 12282175639) (lf 12282175639)) (node (lf 12953526441) (lf 7822284278442500816950) (lf 12953526441) (lf 12953526441)) (node (lf 16711885013) (lf 134149546344456) (lf 16711885013) (lf 16711885013)) (node (lf 208914994659388) (lf 828752495416639524) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1368227) (lf 83567984361496) (lf 1368227) (lf 1368227)) (node (lf 105015844192414) (lf 1008916274136842312) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351)) (node (lf 3277107) (lf 1062946276330930224) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 4094042149) (lf 864777994974527518) (lf 4094042149) (lf 4094042149)) (node (lf 59928820162629) (lf 14966833214) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 8781478919489890746382) (lf 7584194637) (lf 7584194637))) (node (node (lf 113260302033030) (lf 107214597963822) (lf 113260302033030) (lf 113260302033030)) (node (lf 16443187365) (lf 1008906378532012078) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632900) (lf 134155384815676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 104465953177656) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094462601) (lf 1008916280780783688) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115755) (lf 8855392018564662329398) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 765686707470549000) (lf 1810643) (lf 1810643)) (node (lf 1157561459784024256) (lf 792724797909237798) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1035927981128999074) (lf 7822257240352062128152) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140750441922744) (lf 1080980466318344268) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 1153052358302613552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770743847) (lf 1116979577060163614) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920481182758518798) (lf 1044957720103157796) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 110620845065368920025317422) (lf 792714902304587796) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1225023082331226120) (lf 878307492667850806) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93696104703966975552176150) (lf 1080969471201902638) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 140753059340392) (lf 974919) (lf 974919)) (node (lf 16712130791) (lf 114362363281476) (lf 16712130791) (lf 16712130791))) (node (node (lf 1532059) (lf 1080980469741125716) (lf 1532059) (lf 1532059)) (node (lf 499771) (lf 954865381221695546) (lf 499771) (lf 499771)) (node (lf 6510321749) (lf 1153022668803866632) (lf 6510321749) (lf 6510321749)) (node (lf 3490065) (lf 8707655929791062081578) (lf 3490065) (lf 3490065))) (node (node (lf 26940786647049) (lf 9150485864056349065240) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 116007604027400) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 8560081960708442816524) (lf 15638257831) (lf 15638257831)) (node (lf 3408207) (lf 936856480001851452) (lf 3408207) (lf 3408207)))) (node (node (node (lf 900812293645844612) (lf 954870333587488792) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446959) (lf 8264961092519480180776) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 1004407181917274154) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 96768163708966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253525) (lf 107214866579514) (lf 1253525) (lf 1253525)) (node (lf 66524279136281) (lf 1008922871206674478) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 78074452492296) (lf 1630359) (lf 1630359)) (node (lf 141303956300009) (lf 6789149506826970382372) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1288063580369010710) (lf 8264852997332330070040) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 34638576082975) (lf 954868679756578880) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556802128) (lf 1153035862943596552) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473695) (lf 8781532978078582079530) (lf 3473695) (lf 3473695))) (node (node (lf 97318121808009) (lf 6715371534432717832222) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 122604942229516) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 8781587004781436207116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440987) (lf 140753863868476) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 7379517371482252951582) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 140751649538068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 7010510423617259749390) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497671) (lf 107213658374184) (lf 2080497671) (lf 2080497671)) (node (lf 12550856883) (lf 1008898681950797864) (lf 12550856883) (lf 12550856883)) (node (lf 123159329751240) (lf 140751649833016) (lf 123159329751240) (lf 123159329751240)) (node (lf 8892402629997261095088) (lf 104465416306736) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282224791) (lf 1080971125838446656) (lf 12282224791) (lf 12282224791)) (node (lf 16711622825) (lf 900819986133090358) (lf 16711622825) (lf 16711622825)) (node (lf 15101272217) (lf 6493992579054663139336) (lf 15101272217) (lf 15101272217)) (node (lf 25636552766) (lf 1044925280483246116) (lf 25636552766) (lf 25636552766))) (node (node (lf 10773348921001831055364) (lf 1080947480969199640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356228145) (lf 8265069196502723313736) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 9395732492) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 8707718983484380266544) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 7315365937) (lf 8855301933377975222302) (lf 7315365937) (lf 7315365937)) (node (lf 100344827939109294114947140) (lf 15973736558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957302051044) (lf 1071934784022216718) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5435940877) (lf 109955994992675) (lf 5435940877) (lf 5435940877)) (node (lf 134152768077988) (lf 900822184887795758) (lf 134152768077988) (lf 134152768077988)) (node (lf 9003002018649834406084) (lf 1071979319612260414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114405) (lf 17181376568) (lf 16712114405) (lf 16712114405))) (node (node (lf 972861642219094152) (lf 113262784528460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 864793388137316410) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827027) (lf 8707628889501600137224) (lf 1827027) (lf 1827027)) (node (lf 3285391) (lf 8707691956389057855526) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 7379562404179991855128) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1117024657037197388) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 6494019602851450667020) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 1062950674377441336) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2751668233) (lf 107214597963811) (lf 2751668233) (lf 2751668233)) (node (lf 61027123585067) (lf 8855392005370522796062) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 140752454975524) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957436268774) (lf 140747420958740) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 954873077803057198) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 1099008065611399276) (lf 1777875) (lf 1777875)) (node (lf 1117028513516142774) (lf 129756331606096) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12550627475) (lf 1080987068958376032) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244527) (lf 8265096210403906191418) (lf 35738356244527) (lf 35738356244527)) (node (lf 761941) (lf 1062924286098374664) (lf 761941) (lf 761941)) (node (lf 3227925) (lf 828755793951522858) (lf 3227925) (lf 3227925))) (node (node (lf 57727112224777) (lf 1080947480969445400) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026930679425286276) (lf 1062965519663857672) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 828739301277106188) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 140750642249788) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597722763) (lf 1116999920173121560) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 7822257249148155150376) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 1071979318270083114) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363561) (lf 129753513033766) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220741) (lf 1080971125435793466) (lf 1220741) (lf 1220741)) (node (lf 66524279021593) (lf 1117015860944044078) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 8559928836122088685576) (lf 6510288981) (lf 6510288981)) (node (lf 141303956185273) (lf 6494019616045590200356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014032031887) (lf 6862945483724127797272) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 7822347334334842257472) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 1153055654153191432) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 9003074050948594499626) (lf 3162407) (lf 3162407))) (node (node (lf 101716705222793) (lf 7822176178857304195102) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 1062972117002059788) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 1153051256375050252) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440993) (lf 1153049060707205182) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1204357) (lf 3162467) (lf 1153051260938453072) (lf 1204357)) (node (lf 8560081976655523119240) (lf 837756396002197534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 1004392886386851854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 101164599672846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624270987) (lf 837759151492251678) (lf 13624270987) (lf 13624270987)) (node (lf 7583834161) (lf 864783492532666408) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 1062946276331118640) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 11408998442) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691192343) (lf 105564055633984) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 7822257256844736544822) (lf 12416639129) (lf 12416639129)) (node (lf 8120967257) (lf 101164197019656) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302006923448) (lf 1153014974101405732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581552427150) (lf 7822176175558769311768) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691372703) (lf 8855392024062220468288) (lf 106115691372703) (lf 106115691372703)) (node (lf 942183) (lf 639588116927201292) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 7674674293757002055728) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 7315267627) (lf 7084387480700872769566) (lf 7315267627) (lf 7315267627)) (node (lf 1663051) (lf 14966718512) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 792711603769704462) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 900812289282998307) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416606373) (lf 8855446054063609479208) (lf 12416606373) (lf 12416606373)) (node (lf 696403) (lf 127557509644348) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 130853695766576) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 927851487487967304) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614182553) (lf 954863182198439990) (lf 136901614182553) (lf 136901614182553)) (node (lf 761931) (lf 6494001586253917896712) (lf 761931) (lf 761931)) (node (lf 141303956250817) (lf 8707800041680603316260) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 30239724216359) (lf 7822239225953552613400) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187618913452080) (lf 8855446071655795523656) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 8707800048277673082928) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 7315365901) (lf 8265042151815214858270) (lf 7315365901) (lf 7315365901)) (node (lf 100344827939109294114897932) (lf 950356289404665892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1153029266276384782) (lf 1957999) (lf 1957999))) (node (node (lf 5435924489) (lf 116561319460910) (lf 5435924489) (lf 5435924489)) (node (lf 34638441930803) (lf 1080966172666970158) (lf 34638441930803) (lf 34638441930803)) (node (lf 729171) (lf 1062972121565462608) (lf 729171) (lf 729171)) (node (lf 8121147507) (lf 15838576700) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 131954482479180) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 9150449853951027707962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 1153051258119880742) (lf 3178761) (lf 3178761))) (node (node (lf 31339370061863) (lf 8855301930079440338968) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8560054939110678544396) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 1153035866164822072) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92919001325703) (lf 107212584632344) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450033) (lf 864783491727212584) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1062965521677123622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 11006345252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243006692703223812) (lf 1080971125167358006) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 116553870311470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 76974940848136) (lf 1728711) (lf 1728711)) (node (lf 66528305946681) (lf 130857722298476) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 120956615032972) (lf 711652307095502872) (lf 120956615032972) (lf 120956615032972)) (node (lf 4362592311) (lf 900825483691229248) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 8560145008904202862600) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 1044928579018129450) (lf 3424537) (lf 3424537))) (node (node (lf 97318121824421) (lf 8265096191712208519192) (lf 97318121824421) (lf 97318121824421)) (node (lf 6912794631) (lf 1004392886252634124) (lf 6912794631) (lf 6912794631)) (node (lf 62129453998121) (lf 1062926485121630220) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490133) (lf 1062977062656868412) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1153052362060709992) (lf 1204359)) (node (lf 3959808043) (lf 927828389891784734) (lf 3959808043) (lf 3959808043)) (node (lf 128107132035271) (lf 1004417075643023374) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 130851414065166) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 107212987531294) (lf 1155085) (lf 1155085)) (node (lf 16107577512) (lf 8855301938875533361192) (lf 16107577512) (lf 16107577512)) (node (lf 6510223433) (lf 140752455073840) (lf 6510223433) (lf 6510223433)) (node (lf 141303419347121) (lf 127554758180906) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893331) (lf 954868685058244672) (lf 10268893331) (lf 10268893331)) (node (lf 101717107875993) (lf 7379562420672666271798) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901657) (lf 114358336749576) (lf 8120901657) (lf 8120901657)) (node (lf 138004951548090) (lf 8560081973902582349860) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 352291) (lf 837753097467314200) (lf 352291) (lf 352291)) (node (lf 864796144299327646) (lf 9150666030031676768320) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 6493920523659648335884) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 882802288551755824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 4093992973) (lf 8264979101420431556638) (lf 4093992973) (lf 4093992973)) (node (lf 1053955576127045770) (lf 1728572) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194661) (lf 1153018271159943182) (lf 7584194661) (lf 7584194661))) (node (node (lf 927828394254614662) (lf 1008898681950502947) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443138213) (lf 900819985864507438) (lf 16443138213) (lf 16443138213)) (node (lf 1728659) (lf 130856044576828) (lf 1728659) (lf 1728659)) (node (lf 7852679253) (lf 104465550524466) (lf 7852679253) (lf 7852679253))) (node (node (lf 84628054252196339615170568) (lf 1008916274136809507) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638710399019) (lf 8265069186607118663734) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 8707610875103090622472) (lf 614427) (lf 614427)) (node (lf 141303889133760) (lf 1153055656032239652) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 100616656707719) (lf 7084387477402337886232) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197695665) (lf 1008919572671742028) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 738667308729532428) (lf 7852630117) (lf 7852630117)) (node (lf 3408193) (lf 8781713125362212110384) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 954849988058906654) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920481182758551622) (lf 122606552842276) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449960527) (lf 96766955749396) (lf 7449960527) (lf 7449960527))) (node (node (lf 1225023080049508360) (lf 136352529055790) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93694038668630720082395158) (lf 927847081589604398) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680007) (lf 1062977069569114216) (lf 680007) (lf 680007)) (node (lf 974963) (lf 127556100358206) (lf 974963) (lf 974963))) (node (node (lf 1302683) (lf 1080977173353726030) (lf 1302683) (lf 1302683)) (node (lf 1126002723126591642) (lf 8265042167208377647162) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 828737102253850632) (lf 2056347) (lf 2056347)) (node (lf 3408145) (lf 7231916403891613597738) (lf 3408145) (lf 3408145))) (node (node (lf 57728185999399) (lf 7822320290746845429784) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 1004392885984198664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 792710504258076684) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 1153055657374416952) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110512261243017) (lf 900827138058944536) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 7084369471799921393704) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 1004399485335765034) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 129753378816036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 864793387533336634) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023607) (lf 954876376337989678) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 630578718649188360) (lf 2023647) (lf 2023647)) (node (lf 13872496543862660726840) (lf 17181818990) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14765162636) (lf 711652309108768792) (lf 14765162636) (lf 14765162636)) (node (lf 34638576148527) (lf 8855337980866691924032) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401323098192) (lf 9002893888271801679880) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359007) (lf 1153025969620500522) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824393) (lf 9150593950447406153752) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 950357387305697292) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 8707745985290935238668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539287) (lf 1099008059235991612) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 102266058326154) (lf 1116979577059917854) (lf 102266058326154) (lf 102266058326154)) (node (lf 119311039013001) (lf 140751649488910) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742763) (lf 738668408241160206) (lf 7315742763) (lf 7315742763))) (node (node (lf 9463480452) (lf 1080953531370700830) (lf 9463480452) (lf 9463480452)) (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 122607895019576) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 97868346441776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546515) (lf 1008911876090257472) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 8265006136212335362102) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 17180983304) (lf 14564368537) (lf 14564368537)) (node (lf 208914457788476) (lf 8560118002699601379364) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1400995) (lf 927825091356901400) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1080973869248512072) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 93467883945996) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 1071953475719888944) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 3288637453) (lf 7600923336363444011038) (lf 3288637453) (lf 3288637453)) (node (lf 44535388872717) (lf 14161576004) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 936826793187835918) (lf 7315693645) (lf 7315693645))) (node (node (lf 927828394254614662) (lf 107214866432046) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443187349) (lf 1080963973643681838) (lf 16443187349) (lf 16443187349)) (node (lf 102762089264516544363790356) (lf 17181597756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724918087124272316500) (lf 107764488110136) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101715094446217) (lf 1080973869248479267) (lf 101715094446217) (lf 101715094446217)) (node (lf 11584834534455804051498) (lf 8855446061760190873654) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1810635) (lf 7231889363602151653384) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371))) (node (node (lf 1035920284480454790) (lf 8264979098121896673304) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 140750441922736) (lf 1117009263874179148) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443580645) (lf 1153011673955860492) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 140749434224690) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 8855364983772758523934) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920480632667160590) (lf 1062965521542905892) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192090831) (lf 8707655917696434176020) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023082331209736) (lf 900827140072210486) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 93696104730989123407757334) (lf 1116998268757737518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 140753059438696) (lf 581655) (lf 581655)) (node (lf 16712130743) (lf 129755526299716) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 1080980471888609364) (lf 10671579283) (lf 10671579283)) (node (lf 532541) (lf 1008908577555447866) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 882780298319200264) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 1153018273038991402) (lf 3522833) (lf 3522833))) (node (node (lf 57727649128485) (lf 927825091357147160) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 122604673794056) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 8707655913298387664908) (lf 16577781927) (lf 16577781927)) (node (lf 3440975) (lf 1044942872669356092) (lf 3440975) (lf 3440975)))) (node (node (node (lf 900812294652502150) (lf 1008913529116033048) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703087) (lf 8855256902879259574312) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 1004417077522071594) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 101166210285606) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295441557) (lf 927848738104918074) (lf 14295441557) (lf 14295441557)) (node (lf 35737953443865) (lf 1080980466318344238) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 6493893499862860808200) (lf 2023575) (lf 2023575)) (node (lf 141303956299961) (lf 747687702123823140) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1288063580369010702) (lf 8855148807692109463576) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4228341807) (lf 1008911876090331200) (lf 4228341807) (lf 4228341807)) (node (lf 193520556769360) (lf 8707908112678497615880) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490079) (lf 8560226092389193351210) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289445) (lf 6862945487022662680606) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 950367282910494732) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 1153035863212032012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 7674728344649111994430) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 819741998700740638) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 14966620196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 8781397854696597929998) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154370575) (lf 819747494782369827) (lf 3154370575) (lf 3154370575)) (node (lf 12282388627) (lf 1116985074618302504) (lf 12282388627) (lf 12282388627)) (node (lf 131955422773448) (lf 122608297689148) (lf 131955422773448) (lf 131955422773448)) (node (lf 9445818464107209818288) (lf 107763951239216) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282159239) (lf 1116998271643877440) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 7600959378354602573878) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 6789140484234552836104) (lf 16711885001) (lf 16711885001)) (node (lf 25636487230) (lf 1062939679261163556) (lf 25636487230) (lf 25636487230))) (node (node (lf 11342749829) (lf 1116976278525034520) (lf 11342749829) (lf 11342749829)) (node (lf 35738222010417) (lf 8855365006862502707272) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 104463000387596) (lf 1925283) (lf 1925283)) (node (lf 3211577) (lf 7674728336952530599984) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 7315267597) (lf 9150449838557864919070) (lf 7315267597) (lf 7315267597)) (node (lf 100344237589254090412032012) (lf 16376291444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957302051044) (lf 1098956382189092878) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3288457225) (lf 109964249595950) (lf 3288457225) (lf 3288457225)) (node (lf 134152768077972) (lf 102259682132014) (lf 134152768077972) (lf 134152768077972)) (node (lf 8117540287063797563540) (lf 950373883738456132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114389) (lf 12751192124) (lf 16712114389) (lf 16712114389))) (node (node (lf 972878684850667668) (lf 116559171977292) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911211163) (lf 7600923351756606799930) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827019) (lf 6789194527430081380360) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 882796790993616934) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 864774696439644184) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 8265096221399022469198) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 6789167508031340363788) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 140749836877880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899151881) (lf 113262784528419) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810447) (lf 8855446048566051340318) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 1004399485067329574) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957436268750) (lf 91270471270436) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 7748434236364146507923) (lf 1008906378532012067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1008916274136809518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 140753327775852) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 130855843250256) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1117015865977405536) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 8855392020763685584954) (lf 35738356244511) (lf 35738356244511)) (node (lf 761933) (lf 1071931485487333384) (lf 761933) (lf 761933)) (node (lf 3277077) (lf 8707691958588081111082) (lf 3277077) (lf 3277077))) (node (node (lf 31339370061833) (lf 1116976278525280280) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 140746615840776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 8707691942095406694412) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375445) (lf 1044949469739221052) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10403029131) (lf 878294296917508126) (lf 10403029131) (lf 10403029131)) (node (lf 925745) (lf 8264979106917989695528) (lf 925745) (lf 925745)) (node (lf 7583965263) (lf 140752455024682) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074417) (lf 130853024677926) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 1116994973108994106) (lf 14295408773) (lf 14295408773)) (node (lf 11511056563710617518104) (lf 1117024657037197358) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385289) (lf 1152999579059339272) (lf 5973385289) (lf 5973385289)) (node (lf 141303956054201) (lf 765702100633337892) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 105014031999119) (lf 7084306412609045069848) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 8265069192104676802624) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 78074720927756) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 1153051258388316202) (lf 3211559) (lf 3211559))) (node (node (lf 128105521225897) (lf 8264898036627138740254) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 1071979316256817164) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 1153055654421626892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473761) (lf 1153035866970128452) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p30405 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc4288849230f1ba438d86670e2546162f98832a3071b2486951818a0e41062ac9040a0f312a483c47a590861e928bfc4a7079212d28bec027012d1e66427879881db158c0a7856b0222147481190550afe0eac0b580ed02d143ce2b290f2a25f440441847e9909e1fa426d50e786ca439c897517ba21a0e9283bc4a920ed45e6254917781ee145c26051758ace126c28c857aa1cf1dbc1a990e6a28b451487c47b58f6e1ed287cc76321f204b28b9c273074945c642a87d9904a1f628b7c05f026144d61bf9134a2db0c5c09d516b8e3a45a68818572a2cf142c2f186eea2cb0e0488d516387060ec28b0c14f222d15be282848d0add457e2568550a2bb1754307515b810600728acc4d5080d455e07e81a2a2ab148c38184f722a703d409f51518dae1c0a8a7c4d70255453602f812aa2970f2476a51478ad6451a89ad135203d4526282848f0ae1451e1c2902ca28b213c42690faa28743b40829141900a05d43bcc7b70ef144fe169879b906e1e6a89ec12d22771ff43b3c8370ecd44e63189012a26f158c8985135869243c285dd0bb02e944ce42188410e2d20063d687b3109e200c3b7880102ea44662948572a1d30d9c87490faa16f42dc426510ba2321dba3bbc77722160e8a898c4a9098144be08690dea25b1ecc8618176a2573ad41cf8e9c897b12a425e51299006200203cc10521bd01de03b800300f1449e2ee82e90e0d449602f84048d731ae435e85a4a2470a741a3512186a61c5288fc29d06954476291813ea237192c38f40ed828601f402180eca233213c3fc51178ad60e1c08e8182a22b15cc3fc884f0ede213486550c78a46431a889c56302d1433628184a7219917660b685d905751e763db879ca2234094887c3a1221b2004885c8030f65442628f86030e0d433e86787e0a1bb159c28d90dca20f4094882d0f122071fe4880c84f109943fe36b811d21fb0a7418482e2a1f71b4c1b3871ca1f303840b450f781ea05a287ac3b70df60ec2879c0f702d143c6369837f0e3943be1c4811d205943b62848572a1d71c74874c84d21cf213c3d683a0a1cb156438a90d31082132c42180f38ff615ca076c0f301da0072871c3eb084543864218840a1bf0d7c0a68174a1bb158c394857ea1b71f9c40188490e2943663f088430f851f8e41b87e2a1af129c27e84b921ab17d481250d38e2a1c74868c841219f210c42850cd897204b43b2c7e110861d92865d03b02e94326088813ea0831c542b990411081431e08a813ea18b0a7417150c390061dda860c05701a942fe37690bd9002200c41c50bb874242e63b790b7909e1eb285ac36505de3ad2322c5670c8942ce2898565097d42c617d850f026142be04090708bb300c40d145d78bb2175c27c50ad8b3e165402381b6a15720e43b5c8030ed518fe2da863ea153065c040821ca14f02242a850a58006025a851c51f09f1428630f8218a13f012c27c428d8d060a3284ec6d72137147c3048704a133021410d47bd8fee1ef284bc5cb0be1087e040821ea0970fbc00e43d1877a12cc1e8482d8a2613e23a0c03720951c263a0882c8e031c042718708902720bc409415d82be057400e47378e6e000284ac04d043616540dd5093831a0b2414c50918b8218f2847c6270aa10f4e1de85b309660f4a3c9c83b0f251db609887458e8a1db21f0c3c107c120ae3dd881b10551e0602681b68efb20ec3be47398e721e02406c5890e822032846c63b2117186c30e8550a0ff079c0c9908b0346162c2c6907ea117000c00281b70b2a086a3cac61f04351cf639e8794a11305541a5428d875a0a32843c3c10072171c1ee43df878200e42e383dea10b0f0401c85c707c1420e1cb828aa103187c31e507f836e003410d507d89ca0b9a83dd04502d941e628990778aca130283ac1930072171c0d150738c52022c10e50718c4a086a322c5610a2215f2320c6410b1a1912837c18f007e095c0d4506d909e1dba05ac4db0ee620dc3f540b38166003405a506794c202845e14b9fa0ce41b45cb8473173d41b6245847f172141ae17c82ef05f625ea834c2f305fa268a833c491090a11e45d85065807a172c0d44aa995521acc55150638d4a16dc3615061810a087e30f821ea0bf20d441b87b09407280c4fd8a4b0bca29223e3c8250f8d4176154816e9407417450185e3140141762f385e914c1416e34c8292a0b3072c0df8d22a0af159c28d87250afd41560a78180a06f15a481b5053867a0a942cd821ea0a3189c10d504f869e4136386870b0b4910960ac801c883f1094270841ea0970f0425d85c307c1411e1e085c702020f82311c09f208d188631186210aa141262908140a08f259c0518970a08b05440a9801ca08714840a145f58ff617ce42187e08b0b17d42c285f2811b0564046504190861fea81fc631166d40f6214843e8fb7064c0ca82088e871d0c3ed503b89b21c7281cc567092a40de1f58466a06b0fac2b3849508c51986312821e8cbf19842ca865ea067148c0a15031829a05dc817c71d06931ddc4018856828b085c10d81550c4e18a42a8413b828a139409d43478692153c1a3502d82b6060a815c06f084140a628782f50dd9409e18d8140a04b13f42aa8572a047053c0c150218aae12242ba501f821a05d280ec493203714242bb50198aae122480bc5090add020e03f80830aa1) (ReplayFast.packedGroup 6 0x46608c829ea4c70214838520b8ee61f5c905526186fe497e92690f0a3c7135c37281308c43009c04b800d00e5117e35591e2885f188422f842ea3a70bd48e9525d87d6118a92dc0a31c91496608382f50261495e364916aa4ab0f9422852538bda1fbc4085251805a0f6a927c5e322b120de28d87250b05047e08f8836a49b215c925d0c302f1492628d87250af5491e83687f90ae517d62fa819c81e717cc07952458f9e1f92921c45522e21c7a920c4b70be61fec2b847438e86209a91fc1010d8548f608b801ca4771b2438e52398c6219ca91bc4e520a948d62ee8704853f0a7c06f52338b860f72918c51b245f158c2be522d86e246821fbc6cd0a06129c359855d205220c441987e90be60fdc0ce522b88521142914c5550d6615c42fa84b4a44f131484382c2a44b1cfc3f852238c02083290ed21d0dd147563fa91d524360f1c35584c4a4431cdc3ac521f8d6640a290cc1310ece486290ec4d50805486e2f186f0a4331ff42bb5217a0da481e3fc8576a3ab1f143fa85e30806135437751b58852113a8d8c2ad03d60b9286bc29d05bd42862798704806f00dc1ee5095811e10fa834c64b06fa1c82832c5b907b141660d0819f07c1414e36b8704a08f0fac20d503185e2481a427c029005a12fa421c04909f120f635580e1098520ee2b0857a906f046400e4145832e051241ac14d236120be0a691d4904b1b4c8da481d8aaa435a40dc031208d205e0cc905290170de48184809832a4282403c1972129200e0cb90a08fef0be483447b78392416225cc1d120c90a6e0c8829a8533064414c41a9831a06a20d6c18d0359084e0c78212879f0ef41e744b5894e12e20cec4a70969062e0c5819c8f531edc3d4473b90061cea3aac8030ea91d76417875c8fdf20f43f747b9907a1ee23adc83d0eb51dee41e877a8f9f20943e7478f904a1e3a3a9c8250ea51f0641b87c08feb20dc41a47eb90861faa3e5c8430f951e36421878c8fdb213c3f647a3909e1e8a3d5c7ab10391fce3d588168f7f1eac3df47498fee1d223d0c81b0f411d7e40d875e8b1320ec2c4473790761cda2c4c8070b111fc640585888fdf20242c445318fea14c23f6c7f10a611fae3f9853089b71fbc26d47c18fd6136a39dc7ed09b50fa63e083e880031cec00052158d9246b60a691aca427172c0d5c18d035548460a7920f8222060a814c6cd2051431e18990c6a16712a485943d3804a0f4a84cc19721314276188909c8f0306543c050af832e42ba82ac56b20a941860cb9060a0a3065c8284661832e19821ecc3c107b11aa625686a881bf12bc06f41a38326068a0dcc195037106ee0ca81ba842f065c10b45818ace16022bfc5670afd15f62b3857c8af7159c2bd41b7832a06da0dac195036906ce0ca81b2898b12a426244bf895212fa261c4a9098510be1e2842e87b70f041ed43dd87820f72231c56908c5160e2b385828433065c10c421d832e087210dc197043511962b4846488c315a423044678ad2119a234c56908d10a960cc82a4830f15ac0c350238ad6408a0c0c56b030140b62b5902c830715ac0c141858ad606128d4c3892351087e0cb821ea0e7065c83941898ad60622260c5150aca12a408084c0a41b0f24202520b82e64826297845089831afc2605207820e481628481312276405a3b6c509204a1db44025203a25e1bb2900c02700e147fe2db86c30b2e18328fec7330e2a180c3558704a3f71e943b851f980ae0f1c20e51f78712047417151f585e2041c86651f38bba106a33ac2850ce947c642487d190061f423f3c7e7109147be08a8140a3db0bcc36686eca36304148d851eb8a1e0bf403185e9026242ac37751e9860e467a8f3c10502e9473e23a91cea3cb42dc1d251e381c244c28f0c0e1027d1dbe266876ea3bf17a437751dd8f5a0e8a3e2c8370f892136427884ca3b742f437751d986e6475e369871ca22b445426684cb2341475628383792229474e36686ee896f129c25b51d18852110a3b7c3a50f5a1ec442788370ede20d40ba84d90ddd473e1f28406a39b1f4c3a6428385d60a0c1d251cb83260af28e4c3c90805455e15e9157057d46de1b686c905f2041428791b710991cfe00087f70e7d41c60cb9070a38f041409651c580ba04c28e1c4a701c212e23f3c8030fcd470606b87578f6e1d5a3a8c1290ece1d423e9c84f0fa51e5636491c08267065c3ca41298266133409451b586fa46d28e0c64b0cea1c848dfd101103d46f63b387b09047209441151bb89ca13dc381426f84de0dac1d251b98f5a0e928dbc84f0f5a20c43b183a50dde078c09851b5834e0b5a8d9c497206d46c636491ac90831bb4170c2e1108142e61af8105074242e486f51af84e6027c896d12d074546b61bc91a0a34b143c8d25185a30a1bb28d5c381013e40be8178178a35315ac08e815b0311469e27a84f305c545de254856522ed45ae2ac916a909b213438e45d98bb20afc2e282ba8fc315743f051a5825a42ac37651a38106025a170c84310650b7e16f84f705c11f8636484a70a021acc3f05159a2b21ba28d0d02f02e9467e07b8115233b145c09f519b8a7214ec1a55199894e1acc25c50ef8ad643ba8cbc3530741465628e9193822a0c1c8a951918d920d84875518f82ea463685c83a4a31742dc1d15189853a0c1c15f47e189721f843f388431006)) (q (ReplayFast.packedGroup 6 0x3c829e3d3c71e3608ac6f153c7845e08a46d853c59eca37141208f00a7870b0c06e82a4a78336941208e70a7634f049d88dc1045a36ba9d8c23327614f066f38f1f04563da29dfd3bf045e090478253bf9b9208a46da53bd84663f829ddc5c103453dbe1998f6e88ef257449a847712994ee63ab8804a76f37ac1158f6aa76b365c1148d94a7673c6c6f182371f214ec61228efea75f189410c53ad83a23bca8edc5070bca476c2b953ab8ac214442bf53538d924d4a9d4c489092627729d3c5070ae5114e22993a58a4e15c2993c607264d4e8e2ab8570a743155c2438570a73f02ac054801ca73b1424247805f0aee44ec92c539b8c723baa9ccc10d0d9a141c1bf9333a66644168828572a44300848f381790a5a052c0a4803b0f8203a41df922088bf1fd43b3845ea6974d2c3fd53978a264c9a9cac56526c94e4e1a3834b02be086a9c8c75f01d114ae3ba87d90ee602841f287c10a5611429c7c50f025942ae28790aaa54305540b5445f8a1e117c814527d8abe49f222fc45f025949f631885110ac21914235842924fa21443e590e1087a4a8438952cd8852192422192cd0e354e3629c853b06994e2e376912f0e354e26216801ca70f144c2114e7f849a39fa9c2c02f006612fa9bbc14f02d510969bb8187030a046c212416f8aca408c9bb814f09ca046c0c28167097e01f4019801c82cb059429d816ea70701f4058538189164c4a9aac48f26a94dfe0ad8184a6fb139427a8420a6f71b4c8b540f38aaa03ca9bcc38503091c6637682e10e314dde08b9022a6eb053c0b450bfa17e15ca9b9c42908a54dc61358dcea47b046c91e536f8a02142c4e7536d8ca6383a8c2c6b323094dae3188716a6d3146424d8582a6cf0f248c2d18503394d960aa8168a48b156c1e49244a19b1574866529787ca4a5a9b1c55d0d66436c25a5361842e4d629afc6390e2d4d669ac936126be3d2c1208dbca6c3088411b82351b814d7e114822b1b9d4d669ac8f0b1b5608bc77e5359a6b236a411d8efea6bb088411c82351ed14d6e114822d1f294d6611282231b5d4d5e9ab935907020ddc50c5359940a0de4555535786fa0dcc1bf8a06a69f141c9a7535580be48129a9c6d313594a5e02f9296a6a3440c2b8534f8a02143c4f3534d8ab612d25e3c9eb0a122f1a9a5c7cb08854d2611482351ead4d1e3699345a63e15c289ed13d20314d0e083812ca6831b24998533f879212da99ec37f07022aca901d2030e394cee37690bd0ae14ce61a59051068d4cde002821aa66b12642c053338a5246823cec79d10b14cc6280932f8d66157494f532d8a3215fa995d12f23b14ca61ff8ed8a27f44fc4294cf59afe33d40628e04a64f0fac24b8422a64b124c2ba52e786ca043440083a0a1674b9c2b940ff87ae03fc859532389c215ea990c60306324bfc38084f30d7a108c984d30908350c3618686d725fd4c7e42687f8a63b1acc376531b8a3e180c20d5319800a01ca98bc30d22a14c56042801c900f021440353138c62110a988c3832621424630f9090a6231b5c18690c5053a1c1416f82bf057a00d42dd81eb03454c3e348857aa61b0ddc38e51c585fa4712985c081043548060239200a61300b41f05307878a1542982c5c50d854c0e90f90bd20494c0603080d4a5ff1c9c88452fd87024bc297dc5550ae14be636486e8a5ef09dc04f80d4a157017c2f190aa8bb30e0c14e919b0bb14bd61bb911a8bb30c340aa8383053a0d2c16f82bf0bb21c340d886b8a5e70dec978c09f02f1022e314808b0435431627284e307064312977c37502ed4bb63cd92eb90a643c2974c14d06f24452973d0bd20514b9602e82fd24094b8e16f82bd25c341fc1a347f18fe21ef41e751878d92461a96fc0a1019d4b76050817285ab1ff43b387f90f32041c096813101c2015c15f820b052e069416a529d829a4a72818c05d20614b6e3028700a5b316fc1ee52d782b202a40c052d580de0f72943c10d250d4b4e0139292a5a320fc38952cf81424952922c19d248a111a81ec55b207a49140ce52cd8fa2215a39dc73b10714a9e95381728f531ea442552cba25215ca964c31b02754b1e0898074a58b1fd437652c3a53605b2960c3eb08c14afe8948574a57b00cc1ed52bb89ee04fa95cc0a102ed4ade1f291b4a56b148c30283270e0d4ace2aa84fd09020f2492040f381e612d2958c6e51d75456603085e922b14abe2e383e0a55b0aec83182c2a5571f643ff52a98222050a953c4d708a14a8e07a92a2a03f0dc40a6901ea54b0fac25052a3863e04ea950c3c70d5612f2944c3e325114a7e8c284b4a53b0de48f3529b80660f7294cc19d0fcf1f9c389526da4da215294bc105014204ac94ac76724154a4e03e8096a523158c0b5525d892e4972947c49b0ac614642be514f87ca028490587c5080d102620484070966453a946c2b702d1478e28686ab098a0f1c20491e308094a2e26b8130a513015c2105287829a48b2942c04300e549f6364927ca507214c08387c0a5031f643ba51c38d56470a93fc4d90dd949f6324871aa4f713cc38352798eca04a28f9c3c723e549de3b19275a20243c241dc511107549ce2d292718856195c230526f81020d1a936c7d908a549ae364871aa4d343c48979028a157496485591d2a4cf00a403952658e8a216286cc5970d850a7e20490d90339) (ReplayFast.packedGroup 6 0x301a37ec5690cbe15ac57893f1065e0de4a108cb08a6715a432f825d0ad6302463e8af127e219241bc8a0e84b72ff42a185410b560d641a68c0b27e60c0c9f793e9032a13bc27882e3054230542998bcd04b631c462281d90dfa076c5e88c79215a50a212dc5430a820d641a68c1504b630445e78047036e17545eb832f27e12f5e64b8ca903b6313a5e7cbcf17fe08a45eb81d9192d2ffe2b48c4f18b608c41978c5915821a2c3248ac68a672ff42a185410b560d641a68c0b27e60c0c27784f105c614cc156816897fb30142d58c2d17fa2ffc12f8c2297fb30b45fe85ab27ee31fa5ffcc7d1962095c1178229046231a45ff8c5b19b6079c9dd4bfd8b5630d463a8bfd0ad21a0c32f4c358b560eb49f54c2d8b56304461e8c41185a112c3248af10d1e1a646638c7704623292616c21f0ad22b3c1d68c34982315a432f93f70d0631fa5fec25f197916ae61685ab27ee187c10c854127260a8c10d800500322ff42e08c1103ee068a616c5ab0a66150c0b4854102d6020410b834b055a307a608c61f032e13b4277907f0b82176c2d24bf5842e086400293f88b572fd42d5907f0c3e086c5fec08128612fd62d5907f183d16ae2d58c4097cf312c5fa8be704862ff22d5c56b075a0e44a0b8c5d0ad60e4c1849408843f15ac1cb9413043e16ac63d8c8f195a30b41c993eb053a30440d7808104360aec2ce802f01e20072616cc2d186132b62d58c4128160e5ca0e8c8f0b56502c0f3821f072e0abca044c8f872e16ac145940a983f30c461c8243183d31ee2a1854118db06640cb834e9887020409946fd8dfa31cc1168cac8dfb08a41218c7a8973063425c45ab843e16ac18283970a8615042b5853307260d2c15481688b57420c2d5821f072e1bf415485430a6605a25f0c59504351bf62a185410ad650bc1a545ab98da16ac5f08c6d0b560c2410f83970a8615042b586fd18860a9ca1545ab991e1bf437d85aa996b0e9485b87208b570e5c2b387330cca16ac1ab8c8298c720041d245ab8dbe09a41ab8c63195232d42e585ab0bda203c3be81a9007e4fa46064c6d98da323e1ab8cb898db0e5c62ec5670e612f866368c8f037e07240e58c5d17c2508c66b421f872e15ac1c8821e99c3065c10e859d003932ee1108c4e993f32b46418239189d31fe65c8c7f04623382628c5c50345087e6188c9f037a504c9fa94391976087c63a822918a24eee01893baa87308c41218c7518a2020410e803127f316340d153f5872e302a64fc39727ea302c64f53f5a7ea30b66168c34a7eb0e5c61a93f5060a4fe2a1bc081042d50d62dd94338062068a602d3e9180950c65f18c1f048230c2a17c2d9072550b62ea81b4a8570e4c1a54beda8562fb45fa823517cd50aea158c490476313aa15c2370482320aa14c5d50b6a501aa13c14d23cd50962b387310c0a1ccaa11c5bb03f6326601581a29897508c122824119592f4e14e8392979f2f3c6258bd303ba3262a11cc4f048e3162a0ec4ef0ace137c39887330d2a1c12a07c429089d50162b588f106f2222a9fac56b281e5014a07856b143631961bc8b0098ab011c0dc4c1189de13c417382e5282e4faa605cc55283a0ddc9fa4bcd837a302c60381db03b230446328bcca7df13bc27893eea83b507462ac36b18a950762b593f50702289a9fac56b27ea2f6ca0e54218c92283a578c5690ad628540508af0a83f0284567541da83628241b38a04a8370db41bf8aac98ab15ac1b0836d140d2f6e2a18541223d2f3e5e781e503b231525e7cbdb03b62f3aa0cc5d5280d321602381b698cb011c62fc5d5036d310e62f8c851886075c6324c85839606fc62a4c5f989232140e28c5ea7fb0e041be89f4982b4ff41c0856b06ee27da12ec25d1812099463e425d84ba096c60a52878da64a1aa0bc56b067a0e42616c399185950562828b6aa827150c299816aa8231564974540f8ad650361b6836706c22862a05cc31184e0e7c61654098a86150427784f10ad60d2c1728392a80f06dc00985a4a7f315ac9fc856b06c20de44fc540586fe0dcc51353f58ad62aec1bc8a08858f00f49fa4299866a0b1c14c5403807a06aaa00c5c90bdd4ffe01f826327e94fae2b593eb07254ff62b593fb94ca0de44f953f994f60db44fb53f78ad219ec32f53f58b9a06a29f5d3eb07214fce2b59356a7e315a42b58a0701422b029f7c30305cd4fb6340865e8cc3021433053eb8a8615049f552fb89fa4bea9f5c29d069d4fa62b4856b01654f9e2f793e58fe61e1a9f1c6650cbd0b4628e857e859f0b4426c82ce89770af425d82baa7c3170432153df8c3e42629eec0a108fa485c0bb53db8ca61c7a9ecc65907e21182046c0a901194f5e3238468a7ab11cc96f524589fe49129e9c50508ea15c2955c5050aed450626484d7228215c2227c47b0c924f4438d84cb09aa15c4955844ea7a3215442b87d92252113c2648570a79f373c78582451f29424e3509092a7171b249c553ad81ee12fa6a8cd51038207646964d519aa2070c79d4d2790461ffa68ccd2703ae072c0f18d189a4f4eb40ee81c51a4d4f369e693cf1f354eb69d68d1ca79f3c4c1208ddaa79b4f3479082371bd54f3611a823b1b6d4f2e9e58f671e3a08847c953cba796088c11a8f02a7973c3c1148f52a7934f247838dcb04823daa9e4d3b7045e08a46db53b7a76e))) (q (q (ReplayFast.packedGroup 6 0xc0c39686c90a1e157c2b9916b0ff220141ac91010eae0ecc38d82670912285404a826501a5280e2b2947488bf297c4bb855f020e0bd428786df0ae64c0c3fe8a5d0fea1594080902923a6117c355851328ea0c545015459a8b227b408294818d9246ac57d547f88ca11a41f584a4a8fb03840809331178951ce1aa8ec6a8b35164283855f0ae61fe43fd91010be651cc0708101233248ec1c08af6a8e70c0ca39856528ea51ee35594798abe141ca3bc57328d61feaa3ad475226151ce2af86df28e21cb4970882f16bd4b861818383053a0ecc16f92e10575519e2198712a8b3157c28385730ffa1d9c244945901c2040460389e9166a0bd48e354598abe141c2b987fd0ece1fe48809459062a43c44d58a77020a4712a2cc55f28e651642b285070ae61ff43fa810528ce0bd4814845f0d5651d62899226a8cf141c2449466a8e7157c28385730ff241b4a388b3524b22bdaa38c55f0a0e15cc3fd946f8d6651aaa36c047037551ae870855f28d318e438954678d92515c55b5465a10e1312a31c489274551860c982baa297155c9748b5f16a212048a5545f813e2b1aa2ec20f0675516e2598c5ca8b327b49cc89aaa8af0e049a25455820a46b282cd2bd20b20f6a8d7c14d06a646baa29c353217151461b5944fa3ca48eaa26c6ab0d664fbc4d34743812a034a326c64d289a1d0c339544d8c9a4dca8c7c6ab0d664fbc56150e38a321254871518d813e0da48c681788edf05341af876f231d20663f78818a89710a4050817325021142a24c6ab0d664fbc53e5447820a0bec1b694432476214c42b8767218642c405f8178a4ef041c93b812ca31f05341af918ea88b213440f54438d920db41d2884d0f5951061b091e5271150fe069874d287b440491d52298ac6144491448278fa2209a170c2e10e2550ee78892f31ea950e607a9412a5771fb440f505981fa0592711ce3b1c3208a47114ffd814228e27e7c3c3095613e27e1d0590419376663785172466502a6c7cdd90966363a792c4e3257535a66b48ffd03ba3c927ccc199032a0b927c3c54f02d539567c78f99096639527c2cf8b1f0a10d47c34e599f9e39642598fc2a863108c20e942f8b720f82a15c0f518de159428b940b0b860f749c28164a853054c07a831b22fa04eaa10c15103320a942d09044a83b15fc2be849b0e5d1bc6253855b0fd51bae37584cb0de1506e32488858e4245c49b947e78a021f9a352c2c305761a9415248839106221400e5419822601a409e541782aa43daa09c06f2591502e07b9076a7ef0d841a993f6a1a71b241b690d2a81315940aa9407820205a29fbc6c90ab61acc86953f58a3212542be53f38abe0f248c253f18d564fbe2b18511020244c29f5c55b267d036e08d80db00394fa61e384bca7bb0654a0353c7832a50629b5c55f26d5471628791c4810f14dc0435261821a498290dc505243546be1b491aea78b0e04a0d50698da641a29adc61f27c14bce110935a978f4d3c5e35259821a4bca8e9c50f23a50fa62879258877f0efc1f4520183de4802046c42d01194dbe287936ea75b021410b50c586064312920c4fd0aaa49029c9c111228d30362888c0ca7130d8491d4c8b8c921c7a3d3c36d22291e9619c87a70f4a430c4288c8aa697119c23283f3271115be2b7848d26571ffc416c8230ced06be14e81a1033e06ba217c4a91059021e043842e90831b244208714a6370b0c15d86a50d853176244844718ba4bea966c15b03014ae61e092458aca48a608084bea42f0d4c9b5512ba25622ec1b788d4a2570d741ad88b4873744ac1cc839b1d31432e1b890ad86ea22d2841d28711c5411e284850312a5402e2f2900aa05713f49b14d51811e0592696c6390c66251a691c0f5218d346642890e10e25336e23892cc98df159463744bd8a22158425e4cd7879218e46f74cc7878231ba65ec70f0aa132ee27f850b12b11f9e35987e6997303d40b24cb18d924d12656c65d08d132a60fa81a2994b153c0b44c5b8c92194c46647b78aaa4d120eacd1918b61edc77c81d51a59327e1e083c30a42108264bd37d2085323e9e393c499170534641c379219531fe02e920498fb0c5463dc2890771066e0cd93b104864efa19fc33f0aa131e6242924498eb14841e083c30c0e40aa639c379257131c6638846f0902249a638c93d08ea248a637c517275931a62ab846f08524d2c97d4c5d8f9e1ffa62dcd191a8e3c3c0e18f3698b30f041e1931a989f07dc8ab4c4b83ee50d2624c5150aca12fa622c515097d310629184ab07861b5c08a84f8987b0444192911c9873242c1e48910986b0bec9c741af85be06bc0d8815d185b41341a54c23885a118a3f3c55d0fce12d260ac48b2471304624b904683bf34646a88c111e2e077c6914c119aa23c3a606c561097d302e13f86330ce530262b182d0980f141c9144c05a42e05e25ffc0a102f12ff628393dc97c71de442c871e97af143c99591d284b7096c5e88bed010204cc37e4bd197a22f5c639823518892f5e1118cba97a3320c624822918dd2f3e0018bcd801a025a37ecc9f0dfa08d41218c8a8dfb312411e8c588b5700cc299c5bf07c1097612d8c2718620974111823d1846310c61c425d984e30c411d8be284b715a42a185410b562ff41ac834d18164fcc9f793e904b60a240f3865f04ba14cc37e8c0d0452) (ReplayFast.packedGroup 6 0xc0c911829d068e065c283889320321fec3fe87f50ece40ac17e89fd035e526415e502b91260a741a381970dda04a4355805d057a06bc4fe4a218a264c9a218c10114410cc607081010662488c51643318a0e155c070833102021b24283855709124d141bb8a108663466481584310fbe0cc4a1e4a21a4462882a41c0e10202452c52d547188de4e8a911c489180d477e8e9812f03a20b5a8d2d34f2332279a535c2f5021a4692218c5070aae10c2501c40905aa280c53591dea3d70b8437651df82021b24283947122d60e044cc45318102025a218c4a7180e46643f384310fc614c2535d1df0a0e038480c87fb0be6155c8cc8a6b02021b2499e916a94d740643fd85f30a0e155c070919902aa04143fe87670256015c8e382fd05d20e0c080829d06961b248b5838114d60a2414e8347032e0b7c0d888c7209a06bc91151dfa0321fec2f985070aae03848cc81050ff24404364871d242a0e040808ac294070b5450180e102024d3c4f3855b23321f7c88091df2475280e16a810101c21b24501914b8c721f9a501c10523562bd24ffd46710a10fa61bc838115890b5616a83e9290625d408386cd22961aac3598a0314b60c5483c89ff23d6291a8a5c55f2052452c41954a586de284aa51c3551d99520e1f482d52906043436691ab1335520e17a810d0d9a0dfc878885324d21d9c3cd94830d561acc1698315052e0b04a4f94a18aca519683c9464a93f4714550549d906241b492c549b8b7a1b0aa41c2f50d9a1fd43cd902905a651ee3558297057d4e767b58f57046a3c1a1f4c2d507d2288ca41939c94071aac3598a0314b54e763648a2f0abe523441f9101261a284a913c5650aa10fa616a83e91352520c902c9b70d92202c04f899aa3bf0e044cd442f8ad20fac2174d1986f24342240d23b0c7234621f4c2d507d21202882c55f2919120608288350d9246ac56243e9820a0b54a4186c923562ad216ad20508120b54882850707d225b42ab84810ae21b344b687fd0fea477c3fd946b0d561acc4b98565244d477e174831523bd4b962c782a487d340643fe87f520521aac8e985dd0ece0bd4366850707d251ec9ce805d13f542ce3e5843e8fd3159426242d5a40a102488282d50a0e155c24485710ff651ac35586b320f225ca16ac5070aae42cc08382f50d9a141c2ab86ab0d6641e4244901925ca27f414483150c0e0b523add48d13690efe253934d033a1fa406c83cd0082173c073875b077d44162838557220951ee144831505a9477e8ef8964a84f0dd4a134b0380be2c0a3d4d48d06aa083c3d4545786ee4d12902d20528ae526c2b2830328f6489a83ec4e320f9526e2838557091215c43fc91010d924e549ab871ca9331aaca35526fa4de025a08cc1510231515e902947b20f14816a2b9204a1a348ec868948c8f531ea419d549786b248eaa4ac379247552461ac871ca8af51c424494830aae141c2b987f92202515c51686c9261a2842a46c35526bd515e2ab85070d924ba4a2b8ac2a9070c0c1c19302a8ef43849695469813e09ac069530382aa0a748cd8347057605b4978c08128f14b4e3599468a40b1b242ab85070ae61fe4880947114424cf438e4cb18c720254221445f820a4bc2204c45f081240c45c592110aae1224658503181ea044482a916d25a60592204c45f20622e2c4e3930316de017c2048b870202155c5b78507090215c43fe87670f8a1fec02f8409170e15948f1946a8813141c2ab84810ae21ff43b387c50bea0f2420484050dca135c902530388be40c45c585570a0e15cc3fd85f3260603840809199170d4c0e22f90311716141ca3b8b8720f21aac981547d858651e601880969963141c1ac8cb0a8ef117c81886b328f22e2a981c55728ed40c68b09031260627b459b8ba70a1e0bd4a419161166e1b34a3e5483a2c22cdc366814f27e6520c5e25303a91a5244981810129295236a489303291952469819491029e05a42b2949593d24e745d25491a2c2053c59a94838aca05a2981c5070aae4c0c35985f4a6074584a41930313a5520e25885070aae1acca415031a06227b4a488bc5292704042b29374a923458459b86b3205220c4880923b06fa2bea818d471206252340708507020227a4a47c2f5020e44f2a46d16102022cd2818d47128f21aac8b0907913d22cd417a86ab20f2155c36f848920622aa418a872d1d79522e8ec89b8a90f053c811818500fa036a952c8e511ce0072500c421254a107a22fc45f171628f43648507140245aa8a5d0e128d128061c08ad488bf157c22f914b14be141ca438a01144a0c2c8cf8a5d0d6617d452494898a42464aa43c507107244a4a31516d81ea45b2500c5071132225c2af80f5062e059409d802728b2297435985f523da2924a1c8a00a90b1484a425483966a17d4592514b8dbe03d40b2948323d2464c29090c5257a1cb4252914b178a2e9c24283c91ffd521601383b105ce07bc0238074a90703d40b283170276009c2af86df0e5a0ee4133948312ba256c59b945921e22f1442888530a021acc2f987f5033a47b41e48aa728262e9aa41c0f50276015c047855f0a0e15cc8e0c80509124702a2cc0f528b1519e87085f30abe1404359819d28ce1bc22fac481079217d42b854598a2e50ac87994192089117ea2c897708be520c51250bf8d9242faa41ca5f0dbe)) (q (ReplayFast.packedGroup 6 0x19da416c50f238d1d6e364923b10a61fd48b386ef0bca2a5a370c18b13020c5435986310abe27841338ebb0dca1b843ad848b105a211a370c1050dc251cc8d5918e93c318c44d0c27f1d491fb60ee81e30d66007c0c5863113ce26843f681e303ba1acc4f386ab003e062c31886650c820c544be89e11665268655085e5020a527c3b4848b050a20b23f6c1e30d6607744f38105242a2d720f1c01f03ba1fb40c5863103c62604774479f8a0246620f1c18b0cca1b7c5ef82ff01fa0ac415c879f0ac61b7c0aa816b0cca2f7c31889a10a62078c1a349a18ac61b7c0aa816b0cca2f7c318853104fe50ea3cfc63104321e7a4c0c18b1083199432047ed803e062c31886650fda52d436f86650e591fb60ee801f031618c433292228f3f3b1c737845984523a4216ac4590aa109b62df861d0c750776080801e8317038436f810104da0ba418a82d5031607743598aa9060627a459a86cd020a43c41bf88530f3e1fd43cd91de83bb09b408082d505d2038418181dc8f03017c02e8a9685ab0e5c0b882d50ac61cac947810104da0c5499a82e90f02038477880fd05520c0c3f6815502d614c41a383a91d9a3a541118eaa8fdb1acc36480770fce51344c089b506fe05344d047e7820a4e3c3b3921525d62c1a136c0e10f020404136818b0fce1fb44ff86b312fa2cd4420927693ff0384080826d0fda1e043f3897d108207724bec38322c60a7497147e78abe1f9c3598d1916bd09b63c0839702e20b542b1872b0b020ee4348869704da25f43728feb0e2240324bec63920251e0608082b101fa1aac070878112f9210617a884083bb1b2499881dc9313138c27282e292fb0e5c0b882d50ac61f9c0aa816b0a620d1c1c186c90fda29ac42047e78abe18e43f38b5f06f248b2420d14b16691fb68a589e88f3f50f43b14781856e1aac1cb817105aa157c39583b50b4f0d64240426d8c723f320efc0a108a1007ea538a03003e077c420826d0abe18c43208303062a0ba42b1816902a605440a3816526ca1b7c04b80030062009c16082a50b1e165c30681b91dd6169c1d786b303aa2c0c53945a7a016169a19cc04300e109b642086410ac64d9415f82970586158c0b481470c62157c3bd86b31d761b94136875b136a20fc1aa83790f460ce2136c26d28463b8a3bdc6311dd1077e00f8a03294e18e40ef46a384da3aea0efc8410c82158c9b28ee90d6627a441a8b5e803f280c2b194a71082157c36f86ab17be05a40a3801f05d20c5418191ff03be18c42d385e51dc5169e36491eb0a02143c4c342ff8b1a166c36141df85d2062c36486ed1066519c0eecb3524d227a20c5c5010a1e27a200fca030ac61b7ca53816902a605440b2884117be4d940ef801f23fe10cc98d818b0b1a18c40ee81e3875a3baa0eec1650ac64d94854863102d2054c0ee8097004e09b40f185e51e5607646bb41e392fa0d541bc8fd083bb3ef47af82291e31062e36f81650ac64d9442091ff02d2054c0a38bdf1312025c31c802703162a8c17e83791371062e7e48f1903ba354a00fc39702e21b7c0de80972962000c00f8031004e02b498d82bb0b1e169c15282c503c618c475d826d05fe1e7c3bd818b1cdd09b672981271a25078e31c8e2328e6517a0efc5630dbe05a40b2884117be4d941d881df0c62078c8ff826d08671714a19426d8dbe4c6c2c5858d043219747e5826d0bca3cac0e98faa84db50ec136902b14c9078e0a981512559077e36f83b106b2158c0b4815302a215342a4814702ca52a44208bdf26ca4ab48ff898903be064c15785c500621b0c2cb859b0b421a8c82281e305fa48ec4ff89e883c70ee44c4855f03c63aec21989e9135627fca454433820a471475b8c290ec610cc3f641e38326159c08f865d05ca1e04029804709f211a428c8579173e343c7c281e31f89077e98d82bb0b1e0a9416e917d03bd4ab6a3c931b255a0aec102858f05ba0a92551c55f2476214487094670eb60bf455154b58c82404a7e5cf8b1f9219b47e554b3840a51b410654b1810214c410e80310b1a4c6aa57d38d26c9488e36f8bdf24463baaa56c20f049152ae0138530a953170c01983e097bf2f7ca4d54a7940614442b2816502d24e140a980969503157c22391f10e2526264c488351501523e11a8f2ca8cb159415a9464a9070d64916d43d25a1280e916839702e2280c318884127371904775522d9082488e36f872ca0570d549ae8f1e9ad316f42df84c497bf163c2cd863a93c30bd475d49a18abe268435989e1139e43c4214806110a22f7c3f549a1821a1b349b7855f0dda20c4419906d0be605ec050902a90830e5c0b8866505aa4a3c39593ab0ac61604911831510824dbc03b89a093034dbc4c393f3130126860b2856302d2054c04b803100061cac18a830305d205440a39365251e1b7c4d086ab05820a942c785970c2206e458181d507520dfc6b44b03821a1b34916944893431b34376946b106521061cb81710cca0b54395856326ca1604911839702e2199416a928f0e564eac18a807706060ba49b7855f160626841aa944d10812c0e7668d1706aa2c0a911c3b90d224e6a815c9e122fe2732198c5010a162e8a16ac2d514060cc4a41443187de108a198c33101c210c428380e1291d0cc6070833108631224603810112e50cc6070833108621b2407083830202) (q (ReplayFast.packedGroup 6 0x169c4c885a7137a121436483810e3a21448c7c7cb012a18e4a35946f08821aac9f489c2a31b1b2440551638bba474a89fc511226d436e26a91b4a0f314641f584950839169ea2385a6a0970f0c825476b890a035a39dc27b01ad169e89f85a70cca14642b186df0e5e15ec24a873b0ed5279e3a680d48ed719940b88acf0cbe02cc325809f1c1d193624582770c991cee24580a120f1169e89f89e70e760bd4082916305fa0ba417a876b21b60a7408286df0d66452c07082bf0576171436185a10b4d1dae28c810527de040495c86ab0ed6458e36491ab15591dae14e82bb0b4f1b240c9855f2356299c2d381ae8e7744fc8b1851921b6156c08286c90e76126c8d58ad48e771b2408286b3094e143c3b586ed07c61cea8b1d3ef0d56143c2af86c90c7247aa89fc105227e279c0aa90bb21b60f242ad850f0d6606743f1884525a544fe36491ab1595436e08286c923562b4285dc1012175434654b86b0a177158c0b687e78a224e143f350b184f6510a83cc64920df4dcc3ec885524d520e624a83eb0a324c24871476b8a1e1bb441988390be61dac0ce91f90261279ea2389e6a0570bec28786c906da480a7e5c48b012a4c4a4f3c105106a279a0b9c429014211cca258173099e1fac3b849e78d9246ac55d49a9878e1aac25e475f84423c82000c0010ebe039a108c55f1f96007c10889c506ae18e44f389a905de1b061b286c093cf0a74364836d245a43ac4f386ab05d20afa805c6cd05de1bb24f3c0e10202279c8d286b321b53f2e10892049f93040419d4fc58a723f12614c2fb17a704147e549178d661c52360c55f06ae1b02108c211122e1e1417d810506ae0e8485d87af0a5240aa48bc21105f6007c36f87311d7a0c148db88af2015244e89987ae8d8342c41d04481a5024dca108c01f04220bd458b86c1053a3f2489f84808e3330a491d46c1803e2d0c0a68fc30f522b4a358c34f17a60d32356c54d02d9084600f90d1162e08445a18ad328122e14359949d20510cee360907684231b342af801f122e244c082850f029a0dc41aa8639291a1c6441f88450d561acc35886ad20da1e643d187f5170a05ec16b833b23a604042e5821120f220345b687870bd241ba868c01f0a1e434414e86c9227e1bb441891011f9248ea89fc6ab0d662e1408094a10581434600f883516851ea62af87a8a1631ebc815c63922651e161b4836515691cfe39f8784a0170bec082850f0d920db438e943d10a6215c418876321861bb4858812d0d6648827e5c27323193f261c08ad298530d7c6144fc58a9e05b27e1cfc306d20d7c5624fc3968630a61ba8ad2803f1b7c00f8c290ac614742be919501ea0c5c8b69417027e444c0b28027022650a403a9421082a0afc15d8c6f0326171482285a10d8535de2cc85a10dba3f3a65ec5a10b3a0f1465e4d198b2216643054cad8b320f0c2ce83c5195930a600f831701ea34641dc816522da0e5c61484090c8218c46bb8fcd0d561b94161900d03ea50d26bbc6310abe0c5ca4183b49853007c07a81651a320c5c1dc916d004e14c41da835918521b7c1448097001a054c03a81690a4214e48c98d77069e0a5c7e186b309013e16280929e9d6f01f485280ac9c5711a434084629ad301f46b44d19803e0c5c36f8d190e5935de0138e2b1aee07d471281a325ca0afa715c027002a025a712c1f5086535de98d92e50575346600f80f502ca45b46148d771a320d641d68eb70586009ca11809700fa12043598af5013e09ac71586e51c493ade35580f51d6e3462240c55f090135de00f916d01ea05940138f250abe30a46bb82bf05863e141ac8fc50d6643445ae4fc5803e03d4792816522da009c6bb82bf05863adc7c24fc38d922a84599923b05e6043489f4f8587620a2404b81a3001a00542c5858f036e0a9408a82e69aef007c61486df0d5635dc75b83b09e470534a334eb78c720d642af922c9aef45b407a8165004e0a24219809726360aec00680150b1e01d4a4482a49ad3010c0564d1982760594a5594ae9853007c07b93950aca331c28b8c6f185250ac00f4c2981fe5064879831723d25164a10819309750c8607b8c6f064204ec037802d1bb12f7e0308986973f10542098fc296070f6c1ec9087005a16e41064aa980be345a551c02f0a612a5e045855094d74f0c15e4a038b1a163c38749ff806605b24f0c565098a41e46b492c29303027c562482d820251d23f6c10523551f9e2889137246630323cac10102c91d6e20a884f07b91b860b08550888f0e041bf8ab488831104293844683c70de41bf8b0883bb138c27282e483170eb475e401f803e078c0ee87ed0f2a158c370815502d600bc359818b055249bc18a82e906b20eac2bf932d09f61d6a3cac5630dc205540b5802f0d661aac0c58631130225f42988ebb0dca1e541a382ad267a3f4479182291ed91e561ac87e705ea1e544cc47e795661e5624582770f291b860c580e10dc226043f386310d6620b41338ebb140627fc4f089a7869248ea3f3c2e906061acc31887e7130e269c24582850bca43c48df86768fcf1acc3f34a03930e26d44cc848b0bca0de43ca49ff86f20e048c7482d8d6618c41d88359105a1b9491d885510ae208c86189e1130e122c142867693c30bf494e9448905b1acc318923b10a621543b38823105a261c24582850bca) (ReplayFast.packedGroup 6 0x344000851d0ac615f407a809118de44dca1580ff082a04ec9468153012e0592048c0d10002158ca0b919500da14742be8c09003e024407382ef160e18c48c740e7803e03440008c090a3a158c2be806d232a505c07380910d822c840858b0681230c6c1778b350932024218dc31b166a439c5af431b82e2126434c838f01220d9485a8e9d06360a049438a7c81cf03440008563282e465403693f501220bbc036800101a246542b1941727ea1b04048cb2d02e62c1a036c0d1000214742b1857d1812048c00f86df00da4654a0b83310e5e1b2424c80e7067623bc59d8b3f11d6024219dc40d0e39039e1bf8c6480db00040689195003e05c42b19417071e14742be8c090dbe01b4397855b0d261a64174836d1d9e0e6c37290d280db00040689195003e05c42b19417071e14742be8c090dbe1cbc091869901ce1acc03640e786da14040918eb51d3a0c6c140889f1146039a198c0d10002158c28e801f0dbe507204dc3c9013506be3a980d28213156c1e485e30f8d02762b1941680db0d9417786cd0a02156c9b3806c813714042ad819c80db043436685010ab61bb4418883320da1e642f981af02f10006221833b00da034400083bf0d5645dc198809b090a22c417786e516122ccc1e483cc81372d3c9438b2280031b24221833b01a2045445882e90136027408484851162034419d811505d2026c00086e5066201b400f84431f860f241e6809504f62604a1f43cd8d924e248d6885309ae100a084c0d10676045445882e901360004355806d003e110c7e18b4f029a03d415f82970f09026e07b87e2800301b4364801f08863f0c19d80d102460cc4000809b013b2d74405809f15e9026e364855b07921b9c0ce400186621b244978b4f12662e8c9c4880b235a156c428809d013604242f9819d269a0f34000444382aa0cec03680d102461c6445782ef11be2384591850b088626a2373c84d0fbd110e6378dd90aca03dc4ff433b80da0344221833b0dce22c6858806c867703441df86ab003e110c7e1806d06760ba417c80f5240a0afc53f8297029a1e161a887a48677034429083bf0d56502c221806d06760a04a2086b316b91b9e17482f905de29d4584806f242a03d4081904888870344290806d02461c64364878511621aaca05844305de1b9c46f88e11353039c59944438abe47a435990eb10a2216459987110f961ed489a9261074a14bc05d80c3088522c603687190f0a034429088af05f20bbc53a855f245a4664037903f264e2cba457c06d0e321e1436f801f0e6203440b891f328860a04536831b07263f023b9c6c924051c6606883bf0d5612ee07a9188877f46dc036433b80da034409180f5240a2a8445788b123bd0b4e0508429135106be16b82d301420efa036c01f00da2c5c87888572186407a036c0d1035e007c07a8115060e412403692050d920cec5c284bb16860a7415d8c51057d12ee38c840d9e46214219dc0f5022a0c1c824806d0232246448a8069003a14849028c6f0aca0cec3ad840d0ee6202c5a1829d20ea12ea3b9c0990142308c5bf41af803e157c0688b6d0a1606bc58b8773170a0f24359819d0fbe41b480fd25915a51dce58b86cd01ea2db42858c6f0aca145ca058dd9210e1aac35d8007270a10fc5a1901f24421dcc17492c4a4430cac15284ba835f034400f80f516da12142af8115060e06bc54685e90fc62e141e486b30f8d1f8e2b285171bb20c3e4278140835f007c068830701ea2db4285855f123224541878b8507921acc0ce87df0fc64404422910516860a7415d923b06b206ba187c5650a2e03dc6ec884f061d48762df83d88f8f142c3e3430f822a0c3c0a05205822a01bc1879048932f157c1ab935e8edf157c890443f82aa05b2108c0f7022a0c1c0a040d1803e03441084093813e024a085c2870bc61dba049c0a1132d02462ad8501094e11cc21483e5079246943ea87d70f9617cc3e0843f267e04240858093012200028ffc483239147e628c84950af547ce1b68273289d26a60bc928113511f1e0ce87e50be61f1c419921ca3d7179437551df8a02039a8ccc0a108520db48f4885510ae1f6486189a909ae05e2222c273131d034606885a723be1112073c6b30abe1b241b6919921a647a442888530be6519c3fa879f033a05240a586ed004a039c21d8435073e1d64a1f809d0e6d47a61b6923a888b46dc359836d247621643da84450e220e8c1398998a36f18e48db44038f8a100a0b9c0a10852157c0a6835f02ee05cc3b884d30fd5477e068863927e246da8e3c27328a146de2af919986da48b28c7c35306be157c38b884b207b1ed4410c27b074519361e39228888b157c1b6923b10a243841ab871681a3169c22289c7233219344e186b30a021464245809504fe463c8db87d50e9e20842ee8c0b0c8e471c8ef89c1014240f422880d1078e4a22326c5a7088a271c31891e9138202843268990a3d311148cc86df092a1cbc41d51dfa072438c860c0992181471e21384291382125496051b78c62122c13f918f104219da222c5a71322169c8cc86c9093614642af809f070246ac91d84cd09ae2144429885510ae17cc3fa87d9218605dc29789a913820fac22289c30d6606748f986e8935311cc2284445a47621443e5855f012a18e491689a9088946962428429259d42ee0aa90baa333))))) (q (q (q (ReplayFast.packedGroup 6 0x39fe19683331d1138067008ea71cfe383a700ce0104a6098c73a4e019c0a093c70053f1801a001403a53eb817a36629dfceab1c2602ec6d253b1801a00140384da9a7624efc12382311b510a6e164829aa5df0bb4977534385da4d0a9f4c5190af545be286916e82af055c0c0505989620f2482c8d0ca4f349e496252c7827e4b1c09d47c786da491c3e353d988e2506a9c7d38f140212929e7cd6107fe3f729e1c0190016025a9d2c0170012025a9cac5c325354e3e28f851b094940460078015016119b6336866f20214dce244809520424d9e9dc80d285371df43c994030b0e0a6a0bdc14d021a0dc40bd477f8b5a12e41e787b90efd4d7e73382211d0d36d623e92809b5736d46d5534d80c2121468741258a1a135c0928406a67f158c9ba533d8c4e08728a1c56b029e450a99dd33522064e2299ac5070aed4cce3e991012611479e1b6871f0692479a996c6b320551bb628782fb0dd9467e185919e82a3153c0a88c22a64f053c9bb92930301436e88087d30ca6436c38d532188c211941f980ac9e2f00fc12681a89e133c2478b81cb1de948e60a781849b6b36d491c8235046e379a91ccdb51bae09049e74db58486091411c8dce9b5736d491c8dab048e4f3a91cc23d247136d67888db504763c7a98ec6d305ad4c4e31382189d9f123c767444d899e11343f5530988aa45c626a871a996b194c1b582731969115e0bc817709ae1364297845722e21c8a229d26f08a6321e3fc8c86a60f158c2bf4c7b87fe0f3a191c32318f54c061b3918b21f54bbe1ad91969dcf19247735137a26e0afa973d12f21f54a361b6928ca5cb0d7c971c805259f1ed4410528da20241b49464c8782f205dc2668c8689930a0498044538eea114c3ec84c908a94a062ac8574a3e747cc3fc9280a597004400b80ac810f153404350b589fa42d2962c4ff27d54b0e2909418a3ab142c8ea52178a3e4c828acc50b22b10fde08383f68f4f15643d3452b88f214aa14fc4ff053d45062af92169d7b0c6497f4c7386f20534050847d18e6450475e52ad8a0a4ab295fc4d50e454ab624780a125594aee3fd90e10ab2237a6a5c7111a954a2602b8609084149ee270927a99070534880906d19054a06050847d251215dc2948527099205dc94081dea56f49d491552ad87ca3af2953c805253f1ed4206528da07605e2944c47d0aea47cc3fc527f8f5a1032937c47d23e549a628284fd1735493e3028706a497440438f480186da1eb44009101207515be2f3856ea48f4404836838120764bf291cc23f1b5d48ae3fc85749c5344ec095420d8c0a08326c4cd89018a38a2911c38124451d6e1ab875aa2bb0c248ae5223a7b6486442b84cd2252042290cd21927b5488628482ed25cd486642b80a7249520961788824a40b017490251fda252430c876852923cd46c6284810506fe1b4c9995109a212147c8fe515d8dae0af438087030b76139428f82e523624572904d2bf10ad48161788130a4070e049ed51f38fa641b405091df82f205dc26b9208a3b704140bc51b78a1204228d6c72706320eca86dc46f21b5466626e91988677041428386c9287a0cea8ccc4df152d17fea1388ba8bf317fc2fc518f8a424df40a0518986ea2c028afc557248e31922fcc5f90b49456e1a88268a28712ac9834f57845e3d5a134c269074544de98282baa2630c1c15d512d8ab21c5288cc19928c1439e2498576a1a7041461a50b58aaa0672858c1090ff6438446fc63311bd2cc6249847d166120861a88820a13f181c20d5049891e017c90c503f8f722042628c56518a140d617e91daa03f09fc91c411981e204627fec05f249d3f0e4118c0a9f8318cc13f86769e471acc3744c65829a3192767c05f01a93af63ba906d0fb21fe49d284509d6b15a49ec8eb498db11f42ab85710ff241b43e98c6c9d6b1694826915e990f14a42b84c6d8852028495344538eea41b43ec87f908a5319604f92ee98a3040421f4c2389d6044c8ad4b5d87e213e2599c30701ea04ea597c15518d92cb61168e8695432a8475e4b1580ae082a584c48d0aed2a86755839f1d991eae3d58786897f12fc919913095034b2c3d94a7f8002272a4ffc1c9058d26a61cc839d1d3526061cd8ebe926706640cb8346925f0f94236840491df0e0456548eb90a61fd437448e1a476433c18d48df86aa1c5a458c04f213d22be2ac9142914711bc59f489f8a024c72048c6b30121213628593f29053162441448318a6e40d23f1c03101024fe410d47c78f5a45ca3cfc27301a91e662b294068f0b0d5c13d83a68eef4a1c5aa475b850e0e8a38cc14d18e51b068f488590f6a110e1b6840d86ae2082201c56326c90f36070933082eb1ddc0ba43bf88da4ada19dc7f922324682198c50702110c6e2ae879e852b0a1c050912c8217123c95541098ab215ca073c50726750346266927e8123120c084406d88de48aa00fc50705de4b9a000c0d1000201b4048801f2856147407b8c6f0ac615f489b85c30eb604f4089813b0d560f1c1e0846b251e03fc946904502ca246c0478631150101b600f806d012203440008563282e2d040a69195162a0dc408686cd0a3a15f460486df01ce2dac285872f08d605c424c8b7d1ffa14ac0bd40e78ac6157c28e857d08d64a3ca1c93f5170e2a2c5be86310bca0a142148641052a321c95d86768123) (ReplayFast.packedGroup 6 0x12142ef840722661f0a925d24b26123a441118ec6a61308f41138e86a4973a0475282311d35468683a84c289a70db492544d189a613448d051df8ef221643ba87d90142192498450df90a21dc481d90de8fab1f543b891dea8cf39d473181c31a09516e2658130a893144c03b526785f651020b3d26700e6009c0b35447a47a13e28eec36d19060d4c8ee52f7a48e1d3497b43278a460c9aa14c0950c721102921c653248532c62148cb0a77311f49364327864e050a264d3b909914dd628386c90a4e4d12967c56523f703dc9ba51e3a0aa46f60098019016145e628087738d661dca61ac64b1d4d03ce35980f281a30bec0688c34a27b46f4094509b8ac24fd281ec51b0e52160a729c28101a92ce6394851b0afd04968f180e1025204ac3728124966f148c18f8140966b0fd41e484851b424af476a4b2b813e2caa598c6bf22f12cae1c08176964b4d9c2ba4b19879224ba585c36127124b3c42c4ab7820241da53bc7f5113d0c861908b1914ee0dac55b4a7786ae09ec1d187af21c2265c5954a258ff628068708996935715cc81e88049043320c3d6882091cf1cbc60447558eaa1eca472c4cd02111d068fd943e864312fc5128321166e437459c800116550c8625f8a25064226ac28481090ff2491c55b44bf91ce23945008a77166a0c844d584bf166e408c284855902121fec8708741247a03f40b286411656023c31c8e5328b61c4a3a0c8e711ca280453b8b35204613dc0819239097e2cdc19089ab00fa02a40b28b3101c2301c3a08b3894ef1594a23816e94030c844d584bf166e0e145858b2b0aae40643fd90e129191d0659b8b2b20321ff43b3850901c244f409582e900ae017c02e8b2514ee147c84d86090e8228028a5c55708de50a225fc4bf1655325e0a78385289112fe2b1814f02d2437459c80e12296524c59a432191ca239c5958321166e519c0768a2486430c8459a8b2b097e2c941e4856d094a122476a92bd012a368225fc56d16560e5c29084bf144a03d4864832528e912fe07a8321166a2cac24492fb100a1d5c0b2808f28d22ada190cb2b11ca239c07b85650642145c53b9375144a519c2b68489097e4b0c64b44bf964a129425f80611a1d520e7a583ad1ed551d62048b38a8cf2cdc86e8001167151861bb86530e45197e22e865ea8bf0ddc1c089f6a6574e3495041958332065416f4c7b8b5a31ea0d4c1a927ca17b27b8c36d020a0b4a69ccf7107fe34e2992ce811d3608a47315183850e4c94249932aa23b15743599182a087462c91d410f80de410a077c10f01de44728adc35d22b519d62f28674a5ff0c7496d52f3802e02c2968cb79147a00045c752c984f609e413f8a8ea58f03d496451f59b3202e468250ff8abe32c2851c41528560f6a1b8cabb14120dc455642cd866a09541668aaa9847043c61142d58d320a420bec17d05a93c960aa8341152d3c7e1c490fe9e171c94604460f8c1e183436b90a29dff3bfc9ae92f31e953bfe7858f1f044e3bfa100c115062e464c8b68cb909c652120c5d461158a0e0c55a818b15fa080435583ad07524b4497f86bf15ea15745368f25133647d402e80e11a0e05949d8917c9e4b148c07a92c71e4a1c1a97fc3a90402062c57e9461158a0e0c9688a6d156a1aac1ac82f1133603d49fc916d1972517c7928113004e2bec97f8074a5a351845628383156a0e14509820105124b4457d545fa3ae18cc42890e10e26154ca0b52d18d5618cc89a92750a524b42179cfbf1e4207047a2415189e205420c5c2f30315454e07a8cb922da389415d4c9781fe411487942f385e6266c17a8ab5070e0e0c509883515890bcea2f82010752325c57d828914da0bcc2f48ab515be04542909152992f17742f285e314da2b7c0378c970e8204eaa2fc2010d56517ca33899aa8bf143c17a8ab5070e0e0c509945f1589519ea339031142505660ac8180a8cf00045745461875a528aa2fc6c911d652528aac5bb286a455c15681648403062c1009154a8bb3fd43728feaa2ab0eb47664ef783b2073477b418b8752062a100c3ad0752517457e870106aa2b141c18ab522aa266c1788a6d0c1208045548adea8bb0ea4a2e8ab505e60bd4536899b01ea45b40fa82c2a8bb0e0c1aa8ac4853f12141e4829ea8b3195c9605451849e1952a27c111259949b632980a324da1c6a8dac64908fe305440f91718fa644048b891b4a893158ca2450c58a1245aa06dc15b030648e407e948701b605ac042938c985b0e0c18c90d70dae0a7486293170e0e1af40aa85d5185951361c283b4a58f148c18c80f5197245b41dc8f250402009c96392ff051d07c60f88c5ea2cf0bd48b3544982d2511e9bb944381fa521a3d2c14d06f21e92a1fc35528b950a6329842927a24f6a92bc50724ad2a0654083a2905320a435b405b80b6489287ec6d721f950863929306a83b014c0db541b8a364c1aa0cc5590a122a04977540b8a3a48baa03c11127f303d488ec31f223945a62839169271120063d6880122024fce265871ca1d70e2490850e9871a4842813c11d20452f7e08382f5025926a617690e893031b2417d90ea909f3fc4790822d1ed51fc627584dd204d12fe42784be8f030ef43f8439b93020e6c4d48eb288271e045ef89ce87b3104c1ec482b89660f4441586b69d1339fc75f832d066a3a1a22cc4591d8d)) (q (ReplayFast.packedGroup 6 0xc5c864852115d21acc56f86e7013503ee07d919c95fb48ec88193a68317062c1c3835905e62bf44cf93530ab2141c9a2848913292bf61c3835910ca34fc55c486586b2495a179c38706b22ad457e8e031335062e0c58385070e0d641798aab0da64314a03898e85e71c9c191838706b2501c72686d323ae4314428886512f243841aa912d0d561c9c19183190e0250b48aa82f29c9b1c9c191898d14c6431402e86c51a2e3af403b4c87a7e604220c5c7270316321a701c50f05ea1dcc6cbd49315e9354686e8afe95bb524c56e4d3f8a124dea694d1cb22ad347e18b8584995306342e6880c990f0c641dc427584ea1d821dfc8550fb20efa3f9c28706ce1fcc8dc497d820a49d4176897c98f707047c4481b8dae0c4440d4c4f8dae181418887069863047482a4c278cbe3bba612c0e121a52cb61c18200954b1474395930692fb1d8c8b7482b821a4bb498e48258792449240dc51b0e4a493a3dfc47f0f7d204e35f913e8fe7440464547bf86da1eea238c4710c621c5c3249171107d1ef608890548f7719248ef80a108ad1e4e1a991908f13041c8a2477f86a60d843b0d18b0e3d1d7636486310abe336c04793768eb30c0c4be452b8a561f0429692dc8e9714348a647478a1a4a5a39cc0a108f20f94082929522dd1cde286805f229d136e25384da8e13045415882e48dab39ec0ed8e5e8d6f0284956926f190d18fe14492b525b6181436a82b92965185e08388248bd734fc69481bf1a3d177e0708d508b93313c15e45b7804631ea2d8c013003604847e7458980be0f94051847901aa473422a41d79e76075c79945879dee34aa2c2c0f522310f46284810724090f3e24b92c085ff16dc36185970c210a9e0a79377264e00bc0b4429f8ab60a7a14dc0e126850a6602f9278851b4c8405940d988c6198a032c5df00ca18ac2f8406581b20a6c118862b01d601fc7604021824e0084032407f80624abc04b881b0aca01fc0b442578b9217bc407877d04b212e20c7c1d1031d036614d82270462177c31585f101d63a6c01880d9037a07d40fb81e71a123b1473c818f04ae4a4c704418f8b960ffc01185b10efe12e431a93e681b318ac2ef85f101d600c414d8231044e3a6ca1a84331d8a3b2c0c78e51051a3acc1538ead01b23acc01284b30b623b341d7829905fe4e443dd429987f6416c761428d9d9612cc372829907ea0ffc1468d08853300942d882ff10561ef43198587102a17aa146cecb0dca01d403b8045008e4fe48bb8e79039e2a920c7c23108663b2c01881a30b1650d476282b3055a3acc756818f07ea0ffc68480f500ed063e3728231044e3a6c1e78d09031e18cc2c281cf190a39e20c7c6a10b620ef430b818f101e1e4c2c482990b923afc764828d1d990f3e37285b1004607941e88639079d0f463de88150c66161214dc5df0c56398414d8e8501d63a1c11e8e8103e61c2214dc62b0bbe398439b829b1d1618fc1fa85df1cc206f4743823d1d0207d40f38d031ce6008c01e874685ff00941e8429b8bbe39842e3829b1a060f9c35b429b8e723a142ef8e6120ea06f431f83f505fe3a4c15c82af1c9a3a1c7418021024e08f406c8e8103ce39cc01e829a8e73177c730907503e61ada17fc5df1cc241d417f8e7303ce1ada17fc5af0bbe398483a81bd0c7e0fd401e82ff1c9a008409380650e961fcc743823d1d0207dc74786e5212d0bfe2d785df1cc241d40de863f07ea0ab47438e83047a0b2474081f71d1e1b942e582ff242518fe2ef8e610c7e421c745463f8d6e177c730873903ee3a3c0f38e730c7e340c01e81f31d0a06f401183ff0e8f3a1c3888e9305720abc7268e83024e036414dc06505361d1a39cc5df1cc218ac39bc0eb0e1310cc74987111d0d18fe31f86b79d0208f4743463f8bbe3984015862b03ea03ac9f8809681d703ac6ce8d970462368a2f8ce611cde08c4733445988b2177e1218b2c8b371a2c31f43e7805632a21e9c3d31cc2090474343d3845e08ac73342ffa7ca17c2109cee925623b8a075c0eb1d2208bc76340eb848e08cc743403b807603a607480eb0476089474340eb9b3a088c6cb40e980763a046cc822f1d35020e81f858480b3166c321403b80760164992822326bd01ee1fa807280b300ec7408e61046a3a1a01dd24b0c8200ec018809700fa380c740924b01863a343468e94807700c404b924b0b8200ec0b1807b0446309c612805880f717046178c3100b3020c30d86428077063c018809700fa054c03d924b277606f42e086410c861994309861900b20abc0b4856529520bfc36f860501d20ef40758e511c123b247568ec5004a03642d685c90bda203c3be873727fe00ec73c81e91a1103ae1118e051d4e3a5c751825f066616b42e482130bda204c3c44059a496170401880970c86186430d86130c825284957805901d33a7c1118ec080b301f403d93bb0c56016407482231ca2382475682a71d663b2c259827b017e030c6848ec328461a34a2e83b90e022e22074ce051c9e3a9c7548e97004a097c25982a71d363a64074878906aa084a074c1bd0e721d749ff80eb1cea049c0f48d0480b3054c14b80591c9e3aa4259834f1d360afc1ab8355062a2d0202cc07b0446394476586a10b66088c1de818f004a036425980e90eb21d8439b85890f7e1c241f383d307a21adc2af850b00b2) (ReplayFast.packedGroup 6 0x21fc038805d1ac111461b090df09a21faa1ddc4ab0656159c0d38563197a051c1258451111e514c8f382f70c920eec26089568243002c00d80190026048444185538d8a5152228c55d111e514c3f782f7128e0eee40d88aa8497069c2d0832b0b3a1c3c8a185650ac60d4c1dd8953128626a44718ab30a3e24d41f283c908da23241b0832b034e0f042ce80190b32194c9218663043a1dfc1258f7487770d842d0832b0b3a1c3c8a185650ac6411c2a98353072e1b7c1dd8109283245ac3fc87fb0ffa201436284d909aa1b4436787d3220243843e287670f6a1c7c9ed8c8b07420e8c32782e910b621742f888d9221211bc21488d708a202fc439485b900a1ed41d087fd0ece1f1436f83bb1566147c42d88bf118221cc09392b3118d22463fc910127b62202439c3e508ea232c09884050b5a0bdc9294789a6523b922f8d1d919160c822f6c4a324b50486091800b00360064009812115b217b44419419112917b61a9835f029a42e445782ed11c5094e36b8ad8834f17b42f88873034e24344568ae312961e2441f8845109641b488087f50f6a43ec57c88db12a21b5c28d8ad911be040c448836d09a605e41d2825311851e260d3890d0be221cc456878911222f4c461478995c6252c2ae893d124e1c4c3598951034e24342f888730bda0d4c47b81550ac6140c4568f1f0f12236a493c1a7121a17c44398ae31296140c4568711124e25443b9902b06b20d9c448902711b524f6571894b0aba1c5438b86b312a2249e2f685f110e60f0400580130ac618cc4a7872522ea249c039893d00be0f246b84ae3878248a42f648ad8be221cc0d3890d0bda0bec4a8851b05da236c36b88df11222b6408182f7115a206c4a788c322ca253642b885fa1864bf23f7c353190647740a6883f23ce19a438b45ed8be221cc0d3890d10be0eec4a685090ab204243fc87fb0ffa201488090e10fea1f143da90fb11b62b8c4a58af311222be44a886d71e3e237c47b851f06c20d4c890892722d61c7c1d083a30e2e1ad435784d50da20bdc30a86690fde20442f6893d18e2472257cc2fb0d92227a579c8c30be221cc4a6850902122bbe92387f895c717c443981a7121a2534571889106da0cec260895095c7069c486821f0be221cc4a6850902121fe488090fb11b60474570895124760dac4614ae18a2a1b5c7e7443d8e2210f22f8c5f1129a158c57088db10ca2244943941711ed2b862f891951299219608891e28be317c44a881a7121a1b044488865242117c60d3890d0be2236c560c21f188117c61e08c6f129613f456041a7834e50242f880e1278605922f8c5f112a2252c570894d01e7141c0794ae1834e17c44a883c10b4216442b1936501c248fc36484bd12964cc447087e105d20d644a788358e560ed21e6c561198d069e2f88951106a236c366801b0b420a94571887305ea2b84448949312960f342f8895112961acc2d085910d8620d446d801b054a2b8c439800b0b32004c89b8315115a06e4038805d034e34c2571c3c10b420c5c63780f5226d2b8641a88db021a23dc2f8921512a12b769bb938320a920d641a894d11ee15648b092e9112120d68ca88f70be225444399161106a22420d3c1a711852b662b3851b1f9d2b1e05890548be313044a590dd129a155456388f70be2224488388db07062f6c620887321da1fe492388c28be32b1c47b90dd129a3c7c9c988db10e61b4c862837d1185116622c85f0958f13044a590dd129a155427e8ac71122458446d86d306e64d1449e846b18e2121c62c894e958f4374a08894c9583230c55cc37d26f52ace36b88df8ad604747e745418a8e150427c48cb8a0a473a39bd3670ae11b9e0828736870f00d40d1418b83160e141c386e72926232c1908aab1566124c95d92fa91970d64373949305e6062c8eb86d310ae44a455c88df280e2bfc4658af895731b9c1ac90c491bf26744cc88cb89264bea373c31b0dce15746cb46e786b20c6c0c58afb070e2ad4369871d10a243841c288df15890bce18d86df11961b9c17948cb91960e141c383590a0e156455c8aab09264d1a55cc5590a0e42c4465c31b03160d6457d86c9218a40c44ce48c5a206407218dd4931572062c1c3835906360c8446588cd15ee14043b982f51ce50c6e55c88c506b248ec42885f315820c6c070933e95832b9c2b1875d27ea2bba462cab9118a062c1ac8ae115b218c42af922d0d662b7255ccab921ba524c57c4ab9831615746a88ab921ba2bb255cc8c5070e18c40a790dd0ac62b8c55c93f50da62bcc0b5808f19b52316462818b070e0d645608321158e437455c4ac7a4761b248978e509583062c56388cd11962b048ec88530fea231486e8aff0d6640a4739c0ed13392b1e5608ac723b1394627f85e31e452b1e56088c510a243842ae88de918b524c560818b070e2bdc55988c7118a2b1c0768998958f1b4c8ec88530fea459c86e8af89583062c1c2838706b22aac56386d31ca20eac3948ac90e3a214c3fa8ac1157a178c28591d30dd2263c359811101f62b0a560cabf0c62157c91686b31586191493e8495158139461c283871556062c56393070a3a146c28c898f159242ac55e4ce78176339a727c5630b01062e0c58e4d8e56380e2b1930709ca0a9a69fc07d214a4e0a0c5d03103151b9e1c38ab50da64b3c57a835901ea))) (q (q (ReplayFast.packedGroup 6 0x2c1e180130a3211dc24d84d08bdb043c26386b712be069c0b985ed12b240943fc910106c24f6c46746b7821e069c26381730d6e21f4947896310ca1efc44d46b7898e043c0b986b7107e212c83687b500f2226c1dd92ef11d11ade1a9928f12c64dac4a4469b8002250a1aed38910ae430c38c4173898e05cc1ae464f8d6635f20b9c563034e043c195859d0b4212fc38791430c9e25240b9889a8c9f158c2d0832b0b3a1c3c8a186c1111e4fdc449425f87ca252444d846d04bd17d62728ac686bb131c087835d161624ea23ac3c10bea23721aec35d034e11d428284c7021e15dc40287b522b64cec467463f8d560f044a486b3128217d608087e886bb043c4af81a7098e17d41ae87ad0bff44049c4435d821e257c00c8013119202c41ae919705de238c08a91af20aa22522fac47912be21dc17d805f11920d7413980a30f3e1d541d244d180e21072263c10f1242069c268891908fa4cd43fc9101098d13462fa856b065613422fac10f1242069c44580a1231917b628992b889b71acc48844c791761b24329871a897f144495c447787820f0c28c849b213d097e0a68105289505ee02f805d1151048600980190729043e0d3825f0ab24ba4090810f08fa223c8b081df11b1048608781211215043e12f81a708fa155c087812102f621b480b87f9089f436c45d417b84be069c08785570852113c23e817b10f6142480b8c730ff2226488091d908ab458425f417b834e097c393817b08aa127423e8ee088e313f42fa4455821e0d6c2ce87270782002c1e185990026147c301842100e20a24331869a86b716742c8864284bf05ec22a85a10656048448c8319034e006c12f814f22c20a9447189430da60dcc12d8185076a026439393d912b90c9675f8e7f1d5d096e0d3859d00321664009818b0146194c33180b10376096a12fc10f02f621dc0908919034e002c00c8013015e22540508719064a1de4471885904be0a544ae830d00e60d6c49a429581420a5222ac55d0982254a228c105089b48644644395816248e2192c6d3020a0de40a6929d0ee21de442c8723089a130482384db12a5097e1bc872725d2322c4ae425b9c6238d41648e1e8337066c6d4410f84b6043c12f80f5064a0cac00d85a1058a0a9409d94230575097e12d83250656006c2d0810f058a0a9429193f909ee04443829153072a43d212dc10f02f604840d383c1123211f4369837318de244427e87b683bf48248ec410f8a4605ec090832b034e043c48c88d518822acca02888b08aa242a087c52302f60cac0d3859d0032166400981df08a2043c62086d71566096c057821d0cc611c4251825f08fa11da238c06f0c12327a12fccc9181e31dc324825f15e1043e1ac8325034e002c2ce801b0032166400988e308fa11c419091f3110604440c5865b021e02c432485ec88e3069c23e8359064a002c00d801900261c9c63a88d70d6e220c31f8c3c88a3077c0bd81a70016006c00c80130402238c23e845118ea131c46b888306f21ada228c1a702f6077c10088e308fa0c94005859d003600642cc80130642114444181110cb6043c32484a31dbd096e39392b483bf0c94291800b0026077c393825b098e11c408a86d7061a4c5c171807505620502238c599002622940dc8470898f006400981110162061a238c17b11c6069c005801b0032004c05788832196028423e8e331c3a49bc0e681c713cd096e0ef825b02f6238c1ac81a70016006c00c801311b21154432888288ab155c214847d029a02843ea8c6d098e1faa12dc727064a148c00585990026045436b830d262e01d40db87090281077e291817b034e077c4ae88e308fe2acc12d889506b21eea0efc3250a46069c005801b0032004c0ef825b0642229423f828508a2220c08892a9030e015c04c86492666279a228d0ad23e5096e192859d0b4216642c881150dae4f7417341df86b2069c005859d003600642cc801303be0c8423f91f31106062c32d80b10c92028c70741df864a1664009811518821b5c86381b705ca0ab412d417b8242069c22890dd065611542b38c4111aa02840bd87750fb21dc40a6890b085211cc2af81de852b11fc14a44518242114486e832b08ab17c444544518242069c22890dd029a10a443684550ee217fa22ac3c10de248a4488445182424374485435b80be33fa14ac77910b21dd43ec864906f24afc22a412188a20d6c09081a7052a05cc438429588e211441ad81a70c9e0d4c0a6835f0ace31046048725052a0c82327c451250e0d6a238c471024221dc228835b1582420a228c47102420cac22888770be315ac268c4ab0ac6133e0a78cbc86b7069c238889502422184785889900260064005801b0ace3104441835b072e0cac2ce85990cb60e3c3248ed288e3069c23884cf0ab213441af814d22291346005801b0032004c6da87f9220247645608882899f11c409081a710c2156426893d3099e15d2268c14d06be1fe48368177014e219a267c86f08d611ec62c887a88e304840d3940706c221c48a5886688a315ac1cb832b188243a21ddc11d23c5092e24d8c5883bf1fac26781de8243069c125836106a626a409083bb08a204140a69219115e2322228c361112a14244488108877712ac1958567034e158c65e814704960d4c091800b00260eec214855f08e2114444c87251036) (ReplayFast.packedGroup 6 0x383a169c29b043e096c28d857b08d60d740d382530142004c0bb8019015e087c12d83c105a6092c4818c391c8d0d76129825b043e05dc0d383c10032004c60680e1181221b405780a105a6092c3a3890285a7069c2ce8599123a196c3248e4a8537096c86e821e84a70db410f825b0536094c08181a7014248640bc877910b21c7426a82d311810a6e12d821f034e002c00d801900260a6c1ae87bf25490ee623f87ba86bb236412588d70e4a0f947b88c0910d10a6e1b2810d034e43ec42b90c317fd087e1ae829b043e246405b88fb02ee22540d383b906b20e0c46488e3014e0434369924d0e450ee614d835d02ee22540d3859d0032166400980af0142232433183811c850d7614d81a70ca6232210fc29b02ee225412d81a706ba0db410f8c4108a221da1aec89511c604341b6844c82ef0a6c05b83b911f60d740bb887686bb0d7414d83b9016e23ec12d81a71e3e238c36982ed0d6d114e04a8df287730d7412d85f10a362acc0d3815b02ee0ee414391b510e2236417687f287730e5c2b19057064221ec2f682ed020e440487c84c10a06255a1aec25b06ba4374229851b1566069c46a891d08fe0ee432484d19f862152229c51b28410d7614d8919053602dc26888fa861b4ccc915429b84b6069c14d85f506ba11f438c91f325024984229836d0ff21f4c3aa91a5117622d418688be8eab11f422988c08e3311f4447863f0ddf194c440463f8aae10a49e891710e361fe426585708bff20143ab80ce8beb15b42508013003202bc0d3859d0b32196c2fa80a1111e17fc44c45f588fa316c724429b8536096a2d6c5ad24a5113e00c80130be90a6e09081a70ab211f42ba87f90536113c485429b834e02dc090829b0ab211f42ba87f902e64404377863e8de3147c21046ef88fa15642ba87f92202436c87d88b48c7f43ec46c429b8ad623d44788db50ff21ff488087c50ece0a6c47c84fd21f6234c5598c410a3e21ac479805f16310a6e1e0851518de1594559886b188a234c284829a8243134405b916110ca234c43586d3218a0d6409044d18032004c2684453814e194c1c084528bff155ca07435d81420d722fac0b1259917b619090fb123913461c280b126fd11ee1ac921087731924369871a872b36d43fc80a125190a563478ee084bf056c9bc425b834e167400c85990026233c058866301464db20efc05d1ca505de00c80130162513a0b9c0190026043e05891a8816f02dc0b9810f034e05dc4af855904b6226c8b088e908fa077a12dc0b7021e05dc4af8173034e053412d887d115e0dd4467425b878231bc23e895925f6201465c916d0eae023c02b92de82ef02dc0b9810f0656069c2ce85a10956159c2b1825b154a258c3878cbd2286051c44d80a1052a0de40bb425b816e043c43e825b021e02dc4b181a70b3a16642c889490c7618c432d8ee684b705cc2b180b7021e069c395839522ea097c49d41d58d66254a0dcc50728ad02de0b9810f0656069c05b825b08f613449e185630e56160423585a10b2212fc361847726de166400985ed0772059418a82b30c220c0c82e81b903a917b62b1872b0b02002c2ce80190b220a24348821d0346066a0eac00b002601cc16081d501c222a494b886289a3096c2688877016e13440d386c9253a1de442c94611191134605b8559105d133e05780a11c25131e359887489471acc4ab425b84b611ee05b8171034e167400c8599002602bc32d80a118b6383a179c0a11c21096e0b980b7029a05c408781a70032004c1bc80af17fa028455283c118de16842c889530d861acc1aa8e3e816f05cc0d3825b05e602dc552889508fa0f046378893154a22542aa85010d924d141bb8880816f0bcc430888105e61b2412d8173034e167400c859900260ddc05b86630ca6028c8628e4b0e562252179c25b02e6043c0d380190026458443283950162415491c84e505e64ae4364946106ee214c42b87f5225211ec471914b11b111ee9a7847b28e221dc90f895288f721c431f902887773d947a882351e010e560b980130ac61cac1dd930684b70cac255825b0ace158c26783948777139456e4395821e1c6412d435d8146220212dc1a704b6225444c847b06ba21fc1ca8861266a0bf42f285070ffa1fd436486ee872b11ec1e08c6f11264bec3ff88230c9219d21aec25b072a0d744304395834e096c44a889908f6043ca1c888d1a32128c2f18eda86bb069c12d889511321924462926a84b7006400983950b3a15ac0b991610776043c12d8599002606e41ae8d770cb60bcc0bf83a91c01096e12d8172877705cc18a825ba2c20cac00d85a1054a006400980b122c2069c91c835905e6096c23e83ba84b7096c47143bb8d924dd49dc435d8032004c2fa41738bda131c0d3835d0bfe13442f68173098e1bc428c83bb11320a1ca2082fb2326218238cc88f113216742d08591097e1b0c31d88930d661dea378c5ff0de20eec44a45ff8bda131c0d3835d09a217b4263800b0036006400985ff0642220c4328869050e499a2ffc6f109a217b426382ef0e3222644ae814f0ac6219443d850f020e17fc87c4719898e17b417787f3034d1c2617783a489a31344378c4c70bda069c23e933a89a317b426384d102e611dc43b82fb034e1b2435bccb5119113462f68173098e4a3c63a88b305f20a04a2044778782)) (q (ReplayFast.packedGroup 6 0x2304466920f0a762ce466388cf0122231a141c01b03c20f0c1e2859d0b3219742308495117e23040098019099e02b41e0800b0b421644141874d22020fdc433807300be343468b83c90af243ec46388b5097a3034559923e87ef0a0c3a6910103c2004c00c84cf015a006c2b481110a3a3f3c362949124210a0e466828700360f0c1e2859d0b32197423088c108d6133c04c874283c307842f888cd11920a0c45f83f7100a1d5c26780990be91a6e00d856918824e4c45a91d9116d17d60c5921110ce09fc76745f18032004c05684ce8507233413f81e1119a00640098283119e133c056851f1192124c1e083c30316458491c9211116a0264433901d0ffa20143b3875707a20354944889c8bdb062c908428383c223244668493266a1ff440287f50eae133c1e080190026026405680d5031645840a780572422060c45a937d22c6219a125c1550a0e0f041c2920f22c240b443388b509ca487c12588c683c323244668493050622dc0f085ed119d07860f088c7119a23242f888bf07ee20143ab85eb078231bc267886701323b3a0f0c8cd119222ec2f888bf07ee20143ab85eb092607822f8c8c9117617ac466851f0982231c8128555100a1ffc3ab882311922304249801b07820f141e18631182a460c32385dd08d2430421042839192233424983c10be2233c2fa8283203a4bec4338c6f118d0a0e28f85eb117623341e083c30032004c40287b50eae133c04c80ad01aa2acc02b88b5225610841418609113917d646488bb119a22fc1fb87fb21c217d20f0c555099e00640098099015a03540f08ecf00ae2274433866382220c9a32dc099030d17d68a088c08be323344648493267622ea2f6c8c911764cd440287570bd6133c04c80d30536023c62888c68bd717ac48e8277117517ae1438273119916c61b6880086e350341b845618a1a412223ac55d08e9087e2af821e8243143409043238e4e0c8a238c55708e110ae2159458899f32b400d40878a8a021a264c50b1ff9123624691d4897f157c96944778aae317223ac501230911463939216889f122c80f444d973e2c0a1fbc50516110e562b087e686eb0404a32435d86ea1d020f0c4c92291076e2b283e083a700cc2d5938725b1071ea3381c703a6397a0e3c1c9038e17aa0e9c1d31ced075e0eb835d1e12071c0e78f0e83af07840eb81d303b63cda0f0cef51de6078477c435d837e071463d42f3a75227b424589da859b065c0028019010a109212dcedd08763b5210fc4731961069e36b872c82ef3b447588e91059a39f2087ca390d6628fa05bc36b223502be1c092188037043c05b94090b4205dc36f85910d86006c0b881a70032004c05782f302ee006c10f80b70b421b7c2c886c30eb21acc9cc8474843f087c00d869b02ed087e05b809d003605dc2b68001003605c40bb86df016e16842cc8591097e1b0c2b187590dba159c2d8851909f64d9407081a710e2248c090c479252d043e00d8177021e0484000890a8243006c3608176821f05dc36f856d003605c40d38019002602bc05087311c2502de05b81a70036043c090821f0e5623ec91188b6843f167405b810f02ee1b7c0d3859911fa1cb432d8649097e1b7c2d0859111f21b0c3598eec824302dc478801b02ee069c090839511f504862b6800111e9043e00d8171034e006400984ce8037006c05b8121021e17c447d4173895632f2087c121021e05dc00d8173228e139495c895322c2238c12d887712860bd42ae86cd113e51dc4194173821e04840bb825b10ee143c48c82fb02e6238c366821f06ba254c973889e86bb0f042b284c50d564b9c805421f90ee238c366891905f60384998810112a505ce0b9801a821f006c00c8013021e006c12d8177034e087c272835d0ac64ae49b280e107ee113c22687e110e9113e3f088dc889b158c36682f526621d744a043f78d920c84251895710f60bd42ae8f8486bb0d740bb801b04b6087c272815b0dbe0f042d085910026158c983847725721cac48186c3122221b446a8c3902ce1acc1fb8d6e86bb05dc00d825b043e13942cc801306ba1134983856308ee4ae42be936f0d321a048de81bb247238041ac8773118d11360bb8397034e1b7c2ce85990cb61cbc62d8eee86bb0bec1778868843f113c00d41218036048410f42d385d2478210fc21f0035096e432801a843f087c0bb92b909ca141c0d38019002611f40588577030e1fe41ac943c843f096c0bb86c90a0e069c2ac82d3118e0dac10f425b82ee168436f85910d8615b439889110d66096c45d42d382ee0a6e35985590d92141c2b9925723021ff41cc8a7684b7069c2ce85990ca6198c80a42538d6624b2125d029107a2f7a10fc47d2689006e0bb801b112a141c0d3855908fa15c43fc91010dde49aa00dc4bf02ee087c44580b71112069c44986b30a02168436f85910d86006c377938a8037002c00d801900260bbc17d88830976218210fc0b7111205dc25f856311264d9428080e111c21b243f08359265e2264174883482ef096c10f90dd04a605dc05b8889043e069c12d859d0496166432d8899111619241ab88990b3a164431e86331fd9092e125888d111e1c941e0800b00263024430807300be35c41e490bb1125094e10f856304a6087c0bb825b034e167400c859900260a6c1698725123a196c32480af0142) (q (ReplayFast.packedGroup 6 0x26042ac850921ca04248b587f90ff61b3c368910121c21c7c38b85af0c2a20a21cec27306d60e7442d83a30ec22edc5d9864b0ca62ed41418bac873b0e744ec836b06a62d5404e8bb324ae2edca038a4f099b491c3fc8c870212215c266885e873b09cc1b588c5164e0e7417d82f7176e2a6c206836b0f5a1ecc8809129016e321c5da881b17650e76139836b073a0e948e3864b0ca61eb43d98bb7176a2eb48809129190e0a0c5d948c5a1f60bb48f248c3843e47c44cb48bb9176230c78e82471b65230e12182451bc922ee6fc8f2b04823f9a45bc53b069d0eee1dd88bb045222da45dc8bb1e3523066a082291a651c8e3918f9b1eae376a45fcf8f1ba208bc7a747238e463dac11d8dca91770eec1118f0c916f3d941108f90916b22d445b8229046a3a0245bce630446398245ace671d0e088474d475fa73a22d43af8f9a916b4d241118f1291670f0c1e28461003522b677f88ad1166088c11e8f0491673c441188efc915b3bfc9ae8243287522ae45588ad1b9a08f46ef48ad848e08ec7c548ab9f06377411f8fbc83c7078c51194a5145d22a623088a5a4c6022c231489da66e068a2fac55b0be9226e082876c8e4708941118dea8e331c6444d889d044a1c8a44ec89b1ed208ec6e4489b847a08fc1138dc091330204670489580ca3aea220c48307921102448c0651d21223e283857091131b5c8dd82e691071b5c173488184ce032c05f8d8890ff3b8c76b83fb1db91b562c590d88c1b16ec306434d82aa0d320e2c1c50daa39da0e2c1c51d72070473641c5838a073c732487b80be27ea43ac4930ced21ce07a8521219121be325886e866b491c325881f0ce50c961928e89066a0cbc7414871a8be4fea437d1bf182916e69fe85b914c51aa6154816485470a8c354486b8146490a434c57d0b02146c3974867a422263a432c367268d04f6088813c90c71fe481045ff8bfe4bea1d1c3a310c31eb43d9885da20244a4643485b84e60dac821415f8436022c10c815f0aa10dc6a06837110b60dbc1bd8a2690b7462450d42eb905e41ac17b82eb135920f628687c50ece4a2c2024835810a02c2417c82f12fe41ac4c5482f905e29bc17a8a90905f0bb48358a78900319fc34284228fe70dac1b68a0a88bb117424f425b84b636823f7cbc7269e13f428189ee8ddf099476743359d123ab2126cfd31f6e0cd47b5406380c61db20d4c03f0b9609340d44437886e1bbc66245b986fe27ca1ecc5b907b1105620a925081cf155407347598a92023c3ac47eb847e32aa3ddc7bb199d1fa660d8cdd096633023ddccdd0dca326a20cc41900ed1e863888cd28957065c25684ab0c3e17042d241bf837e1eea21cc7a10f0510de21b84388fcf33143888cca8fc311749f647bf83d232123ddc1cb18a5050e27584dd02851ede346863a8eff00b4299477b87ea01da127c24f13fd1dce29a84dd0d1e4c3a3aec5490eb314d40b647558d2e1c1a3a3cc19024e2f523a1c5cd27fe1d063d586548e47088c6f347198e321c8c6de82311b9d1c8e12382331e951c666eb8f55045e3e52377c43b197d10e621c8cc08dbb123c2498b968d6f12a4913469b8026006405645f589fe45fa26bd28d0ff112f6245849317290fde1fb8df11ffe10e480043f787ee401c21b8dfc87ef10d421d8df6879b0214056439d874a42dc38f4341890a2dba19fc1e10cc1092e36b839283c30d0419f41739b1e3742068c0d111920e744678507079a11ac2ac85710ff643844608173132e22ea0b9c1e100360f3424b88bf11820e7446780d11192141c23585590ae21fec2f9809b118e1ff43b387f507ee15a4125814f0aca05ca1fbc39d119e0344464801b03c20f344608557092e22fc1e283c30032004c05684692292191c1fb439d81a2232400d81e1079a23042ab8497117e141423583c50786006400993a30ff20e7445d84bd110202b493a92e908d222d445b8685070646b225ec1e10e4e0344464801b079a125c45f850508d623049d187f92202002c009869b10ce01cc554439d81a223240f0801b079a125c45f850508d623049d187fd0f8a1fe488085570ad20f04005801321f622d4620886700e6017c25e8881023a2b8446383c9080a35c426b84d50d324d549a2839d1a8512f600d83c507860064009817109a602b49eb43cd81a223240f083cd097a233c62c848f117d12f606888c90a0e006c1e183c508c2191c25e43cd83c2034446483cd1176006c1e183c508c2191c23180990be2233c62c88bf25561fe4880928d21f61c7c44088b506b20d8408e90fd116d17c62ac850726a249aa1e6c1e100360f0c1e284610c8e034446483cd117e316446784cf8a0e12f608483f7a20649aa1e6c0d11192078400d83c3078a1184323848f02163b843fc8727220249ac46740d183c2034418dc01b0507126441b40d18036078446786c907860f1424c84610c8e1644935885110a617cc3fa80d1118e1acc28086e91182177404d8839117d034600d81e1119e0f0c1e2849908c2191c93588530ece1fd41e0883b097a30341e6872b0d56038443380d11175026e359809a83c3078414188bb21ba006c0f083c3078a16742cc865d08c2125445f831b10ce017c009800b00e623342c888cf0c16178c688431b83c2004c00c84cf015a0a0c45d831b00360f0c1e2859d0b3219742308495117e) (ReplayFast.packedGroup 6 0x210a611c2271a69183e6848d9d018e3b0a028c0510c1d306628f8076981f34d46ae823319dd2ffe8cd92a08e8f1d1c64a44bd892212f22c3cbff0b0e3ce25ffcbff03863bdc78a4bff9a4207046a74a939526017c4c14bfd97fa3f5c2008d5697fb0fec1fe8d5a953312142448a9897a72f4c7f34be19a4235741168d34976b2ed47f04bdf9c76361c1228e1697af06cc0da800d17c12f4e78e822d1ecd2ede70b822d1c41012e04593ad010a2edc025804f08c2451c0594bc79fc23c6c1228de2976f20d4056846109ea451a5dacf65045a3c6a5d9c48f08f22eba5d6c63901d92e7e0608e2686ff0dcc1bf8a3094cf09ec135827914cd2e4e2b5944696eb48f482a4b5d819603146f146618ba216ec30840d98cc2189483980d88e831d046ac80c319f12cb65968e088d4f0d1435382a48eb31d645f9446989c211a2225c61508952d560658ec2967332cc65084b318312cd64ae897e965b02fc6844b2787ea127a40ac2391d8d0f761fa83dc8e83032c05f8e36858f17343a082c68e93065c826933c8043203c40a877d0e92500c01082c91cba0ab47db4b198c4a227258acdeb048a3fc2585c40104ad254e02688348f57349c9d046dd89121b72127c24f0f56254a584c0c11c812c0e333940095fb02140a24ae395c637aa57cc5c107cd2bce0fb828e95e31a443204ae78c3e190a571c0c71ac12b862df929a95bb03146f548ef91de28ca4b2c96512d92b661fa849c94ff009c19c49d5a79e3faa4b2ca7f13a921ee43d896d00c2259243dc05d10f52b26564809f283d2b2651b80a314112b1e1948fbe958b2144870910486bf05341af4ac1937e00044e44ab5932a00044cf47178abe1c5a553c63114692a965528a3d06c228c2552c36d06f22d1254dd073211d27be4ed8975000227ba0bbc06502ed29de5a086b3168d29b60328ec6949f08dc73348e39d8e238c7334a2f9bba3c541228fbc943718cc31c8bb880b3163c02c4a1386fa475a502c6330c7227724ffc6330c722de24f3cb6f07922de24ecc6391bf926065368277154d257602f805d1509255e3258649159d1d0e24b8743085d2216329847301462212236c0a308d924fe1d583ad1f051e1e1b5836714c51dd665487868ddb24fc3ba463f8742417c376446f88de18fa415c37f1055254e2e694508a7f22cc9a542eb872e0baa151c70b054510ae24b842a810f14fc04341258a1604924a8c4b11669036e49980da929f0fd482c44c98922132212bc1d104ad252e01690a289e313c4611417d8ad205f2373c4790dcd251e67a91f5017e339a4a0d04b084506c60d882de8e8713cc36c92728897112c1318742927f1f64236493d853a47da36dc5690db62d72236c42908d906e61e183c503710d7e1af8174925b0174683446d88da495242dc36710b523161b388c491a70dac469492780ba0bdc098490da21e408247ec36b077f194c1df93da91f71b5c1848704905318c441448f986d60d8456448cb91960af247bc36b06c2281a2ebc5d705cd23d61b5836d1425233e1b588ce91d30dac1b38ab491c709146ce48df86d609a246ec2f704dd236e301851f182123661b58ab090e70dac43948d384e60e8a467c39706ce4f1450248cd8bae0b92418c83123f1232e8e182ba8baf13e42eb941c91930dac4ce48c7a46a19da457d1010e3521ce1b08ac490bf0dac1b3898c90b70dac50242758c960dac13a4829890e19ca338c6310ce1209e96b80ab0039202e329847320dd1d463a880ce889f113c4138fca8f371b641714777a88a305219ac27706691d86a3f84a08ebf495c128926a8bdb152c2a6834a89a3031474c445186ee2bf21ced2592216439a19dd0bd20150b5e2dd85c50e09097e9e68c430ebd06e6234801a834b471426c9034825f13dc272831d0c0a1c12076c4d104be293c0978b5501da2ecc16b89d922c217b459386d30ab206945db81b9091e2e4c18b8872834b097c52781a505af04bc5aa825f149e458459383730da603b48628bb284bf097c16b8b27025e2d546918bb70d92202c04f8ae685af04bc3bb425f825e2d541bc814d01da2ecc45789d8825f13440768bb3025e2edc12f8a4f21de2c9c42d925684bf04bc5db80ed1766097c9cc8b2d164d097e0768bb3025e2edc4ec8829067504be09784d0834b501c4ec412f81da2ecc09787f902124a04282846b172611442498bb4825f06944ec9393149e440493a812f164d069618c80ed1766142412f87f9220206945278f1f289a2c9c3938bb520d22b9a12fc0ed02122eca0d2c0ed1766440409791b1164d04be18c8383076a2b9c3939165176903b612f8761149e250449f839d16ea1ca43958bb7176a1b240a7856301da458464b89d9164e2d5428782f5020e47641b98bd710a617742f287670f362a6c16b831526ee05a40d280e1288604bc1d68b1490b70df4573425f84be13461ce8b7484bf30244ec885b176a1d84527825f207a160c2c08bb709ca146429d91471726445c5aa85e317ae2c9a12fcae708d6216c5da8761149e192c42f825f16aa134497a485f90b62ed43258c2690b71d8452793691726053c2b18c09260e2764272805f20aa345c02181668ec30e745ba876113b232e407a916d004e025c0a9911290530e045734761873a2dd43b081050d9246ac5734761a1ba2eda19bc20f066d0e761ce8ae68b5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235c65888f28d371cfc28481090ff2440487d88050eae173c436801b078a0f0c71580990d36034413988d31d9e0d4c46b8f1f11e521b600d83c111b5135e284836d23fa215c38f8647116606e4235809909ae15da2d8c36d0b62103239fcc050036173c1418877180a0c8c43680d106ae234a2f5c3fb1acd173e2ce85910c7a0c8c2f582911a5a3a922c7d2630e310d6e1218f1286470d6c86e83230b1e1a5c14786090949163e459867f0b1d0c8e1ad90dd0782002c2ce80190b22025c321873f03460f9c191938f0b1d0d6e005859d00320d6c04b85ce980b4f0c65c473f8b3a006410d819a8b9f086c38c457586ae4c021d0cd9b0ae90cee19d8a0706da2aea19dc38106d6289a185c50706760cc2167c6bd05ae0b0a0d3d39502c9063605f80cb180905460c68191059d04fe84294a9058503962d8836d074101d608085650a2e31bc18b8cb91a3e4e141e0813f02a21e62031c2f700c5019e089806700e9038e08a830b034e0b9a020c503094e0bb44158cb524ee44d493080410b9e038c072814b0e7e3c5a1afc35306bd36d62f986ab096936cea3d8714918f1aac38888c69b5315649a24457a4060d2422b4d9588fa142499992068a4f11f41b5830d0a4e21ac26a926c984b47a481588530d561d9c612913e872b04041ca81649b23366c2b9484f909e364479682311e0d364611482431efd362e1188e1499c7338c6c082471c31338e12182411b15332e66582430482368a665cd95048e39ba5d3cba7046a090c7524ba79cc608f473748af848e3eca3a0cd991b3a08d46ca40f98a2e03e21a1c3432331130e15784c287a70f4c9da874089973cbc80982451bfd0c3e26588ae81f303e418749819996267236ecd91130112f636e84bd174e12145dc486f90de4bd23bbc9b925d225da2efc37d04ee192c3698776888311042ef92c48b5b09dc3258828880b101c2d6840490df09dc43740ff81fe43ca54dca9b043930766718cc309663072218c06b08611a6e1e183c500361a6c71540dd8586037415e47658eca1d2a6cfd1bf0e3523ae36486b311d648ea6cdc5570aaa03b207fc0f701fe4b0c822493f891224fa6cbcf6f1f71069680e913b03493646138828515f5363e9cc83209a2b1464a184d018d921fb2431cd7d1ae212cc68044b58a0612d23ced24710c50b8636486b305c2227a30bc61706fa1e748eb430385860c0c15f4bdb9a1234543888d128f2314240828e2921d9130e156908709850c0e15691a080a30c0c1c1829d05be2f6c25486bf0f22014415e4d8d847e3e426c2c6cb0d8e1e0249fc49314a51a9649f8fbe8b33192c38d458f8b32167432e88b2861b028c18642a584a21cda07dc199239501d607d813b00ea003c3528c990b1e0a9489b4075827e148403a800700561a926bbc1990b26064c2d186c305791e6e68b8eab018a3692186c47d0ca60c32150c2a10f352c2ea2e8fbe96071aac07082c28cd719ac585480b89fe47fa3fbc2f70fed0ede2d48b028397028c40541a9839606a21d8c3b1076e0c643964d6f80ca3b422c4c6530b11357608a90fc9ab7234c4c7498d88fa2dca42ec83f10ba21223adc3610eb50dce1b983771319355e26089ba9aa30d7457d4d3189fa15544d54d199cae3e8c2598fb09a2313f4a0a47918d7e145447d478b841e18e404a82490f161e443d187d1287e14bc87f4a25944a40821aec14d06ba509a264c0651dd50496248805f0fea1f143b3812509912cd631c8dfa92bb00044f24061966a25740304d0b9986337c21d8c029a0f0d9c190429f8bba1aac14f49d9812a276267fc7cb28511dae02f876a8dc7143402f8485241914ae36b811506260b92287c739224e1b9a23cc3e508f2143c08280a10e721b9c90586e30a5532c6182893c963748ec8eb8b1a8c931574658444f885219242274cf58c6618e45294ce7812e468c03e84eb20a923de1b688f682cf053c673801302cd339e0a7816718b2000c008804316e90bc658882f1150d3396245849116cd1fde09187f705e22c6a65fc9af23b2268a489ce9d1b3e031468544d19a0e13446cd475b86f232fa13ec9af06f225aa0bac63304fa1d6c0ba8529122524b617b892c99c30c4c8f74cdb8d6603b2664c11d1f32209c0c04c0b999227c2387c64908fe302a2cbc5950b2e1c3a669c28723b9332e32989e2999325dc00089dc8c6b122c31a845286bf04141af474387aa1d0a663d10523e2087a65fc377141132f63e5821e996b1b4c94190fa9097265c94f884a9963157c07645018a024d8a48bc2fb0f0a1ebc8708916995b030c0648ce49953031c6c2406180c226f264fc7f7105d322e3f68acc95832b044b549178aba245a643c563246e15f2642d2470f5a237a63acc7508cd31ee5b8848516f531de0328d1298eb119427085370af931b66368d8d018e3922636c0c1017237d25fecbfd18d931ce2c585950c8508ae710822b1c2d317e62f8cee98e311cc2448b7e98db3f7c6ac83ff1fa9317e69a822b1a4131761128de298b702549b84157822e055a62cc00d2631314e1c18218988b3134640823717e531066c88de1096637a25cfcdcf018e3e420a0c4eb02811d061e98d9c80a307ac2dd80512859014e3a08b9f1a8101462ea8c5f00a601425cfcb9f1f212cb65968e9a81070ffc04185b6987b3d949de8de2984f0fd42524843808a) (ReplayFast.packedGroup 6 0x2bdc3ce80ec82271bcc2a0407580ea501c077c07520621cba03ac93b112e28f403a8a5f00cf465486e80f5013a0c5c8b68cb900ce444c01388b280eb15b449d8a3d112e01d407a916d1972297401384fd0e5a4fe469180ef02260c84459801d0da605a4040893f0a7236a41ac834d06fd1c2610794831ec10e9e13d8351074d069e1b18708801745dc63780f70016069a49dc93b112e0e5c65c80f50e66239c2b1911327f24a8c2a7802709e124ee1cb921112760e3404e873292770e5c691872e90d711cc44284d510d505660ac801c8443308449d82230442313249dcc810452311a1b8d33f06e124d611e8df88c1b0a7415e45d58baa1832491cd99047a368a100c2010476088c675420199da08bc69941e5a15222544488a6d00ca35bc7718213065e2a0c0f281cf18ee39f462a8201240124861188f4c92332464490823b047a37bc6fd84b31b25248668c824702e524769d8809692333954620823f1cb63f642598fee8dc3058c3704911974e3b1c73382391d35242e31285a481ff1b5c08f82e68017002c07f490380164e7a47fc00b19911d0e00587428e93002c3a448f380162e4a478c00b16e9209e005882691df002c64b48e5801648f2278c00b09e1036e00580da91c7002c61645f9801617e246dc00b1d69235e0059442823f002c08f415d801605720b7c00b02dd109600584248bb3002c2ec46b980161ae246ac00b20f522ce00590449127002c826488d8016413a2d2c00b0b490076005801c88831f2c2f9844091172eac0008b96910f0bf4170487d958a47620ecc2ad068d070e1238f191df6073469241c18486070c6a981c11a5d070e0ec81c31e7921de16b838690db21b41218cf303b2377a436cce91b4e07346d6482990523cac1148f7a9053090c1188f028b432f1c2d08243048e36c23f9c2231a351ede1138f308f673eac7c982471ba91eae12182471b591e46005923d204513be274870289bf137c27787028c7b1fcc477463b83ce50ca2e7c5cf1e4236dc1238f2c8b9f2c5412185ce8c6b3b3473882291d29173e1208dfc8b433c9c1208df28b3b332c47145919d86091c6d044db8c7218cc5ac447f88fe136c239847d177111fe23f848b09262eba26dcbc109122ec226bcf531b8e08ec7b344c780ca3b721e2c6d707190f0e44386c111fd094e348819a83ab1bec398417b8b3e164c2be87b70afd05e60cb819326b1034604c81de80e71eb43d9906d225223940bc40198016065c98a401385f6471a005c0130016006404b879480370d548204013878a004c0ea801b01a2158c8fc817b04a624ea009c3c500e6017c009407383aa0344604817b098e21f2009c3c5003603440ea8c090016004c2b191f900e60f0c2ce85911ac21c4431d8d78878b07542c8817b0b421b0c77843c38036034424c8e4f03ab03442c8801b00160f142ce83c30032190c0ea8499115222cc34180970e3107560ea8d2d0b22167432184a386ae3b1a0eac1d509b603442ce85910c7a1eac251817b00364f0c2e784d70c6a125449d45cf81a215b435980010636224a26dc4db01a21cac2e744db83aa05ec26d89208b9f034400d83c18932393a0eac1d5078203442d0817b0b221b0c2ce801912161cac10d86431fea3e04118901283ab07541e0c5910b3a18ec2d0817b0d86002c00c8d2d04363fbc7be822f012e37ea0eac0d102f6006c24c88b30c8e07541e0872b12422444481926b0997433c04d43c18036034424c85a102f6164436183c10b3a400c80484350c86404a0ead28f01a305ec00d83c50996075406889211222242c35984711206173c3c883ce8b9f132c068817b12422444359890b0b421644361859d0c761cd489c891c81a3173c06847ab82f6336c4a445cf8b9e075428381090ff244043cfc36b24751e4632381d50be212240ea469b8f5620a22e7c17b129228940ea44cb899607562e7817b12be07542d085910d86002c2ce80191286025c32180951bf5173e31c8942899716742c884cb0c7a05ec00580190e5a025c69685ce894705ec25189628b9f167400c8dfd1fe208bc10d8f7e899716840bd85910d86006c00583c50b3a006434d83cf092e086c04b86430b9e1c644a480ed0d060a2435981a309951cfe27e8ab88d371a6c005859d0032164404b86430e7e135e0bd83c112b2135c4a4473f8032002c04b817b1976156424785710ff61cfc0768c0701c2059239fc7cb0b22167432180190016025c00d83c50786025431c85cf13b250a47158693197237e494283ff19e51a6e2d0817b0b221b0c005859d003224ec12980970c86248c04a8b348b9f006c1e083c5078622cc45483f70d061c6226bc09519ad0c8e0478cb88637053c94841b99a920ffc7d1417b82f606e44a181b90e7e05ec19185cf10da24d4602800b002601cc554891900be121418d869901a209cc682431b916635d434180d104e635120dcc31b0b9d05ee191873f0a12173c43681090ff21ff488087c502f6240c24781b901a22ae446a8ab30a2a244478f88f1261a242c26a88248373173c436832302f6240c39f805f0ab23014005801300e60f044458d0d0f2203846248c3882f7301400580130b9e21b4039873f09ae1a6c0bd8aa9111905ee28481090ff2440487d88050eae034413988d306d60d4c8b5871f0d8a191c45981b908d602643cf8ecf02f6)) (q (ReplayFast.packedGroup 6 0x546082836d163a2c7c7b880a109aa40ba020c36d24c20bb497680a102a224940208b9a90570a0402e8d4c8fcb292c1df8b988f9f1c945cc816714960efe1b6884a82cf158c99f831b251e00bc72683bf1c0603d40b387cf012d1406470850107324d023e7c31b00fa0d5c643869916591d4602f82fb0ea10efe18d933f0ac6415c415891f11ae0d649478b7116f61f3c5c4864509322e0c1df8ad68f9f158c82b882b16f64a3c5b88c7b267e038496283c90fca1f3ca14482ba67e03842b19057063620ac25888e126820d641748d7711ad20ae99f831b292603b448788d706b248ec42887cb043e2df424c8c87104f01f40558708904349948eb47a191823472175cc9f05d61e8441747f798421fdc111823119111fde640822719551e863fb89c88eef4d64347819a8c4741b493f401392e2004c50740938c46024c4b3474180aa007239fc35706aa2cfc5a38a27167611e44d742398472311c62b823d189908e611c82350486322211cccab047232022ecc5470a8a17643d08ca68e5b35846be87111af11746076848516d5102620485d11afe032470245d181864faa25ac08b20e24c82065c0cb1a1e174425a44cb899648ea151c6b905450fce1f980850932159c2b186258116051427388a887e712642b381970116118c23284e109ea13cc27383f30c4a41c49d790af000a0224a05856305063c9446a857b152e236c3418679068a36ac15981a105c60bac45544b5896a33da38ac36b22e50e5655a896685a745e416988e081970e54065470981fa03c400e46f3950a121454346bf8d7e1d0411d8a4e8d7f1d0474d82411cc5006607880fd00311a965718fe48cef37cc11e8dd28ba317444408d0e8bb333446678550828313740a045d1910232b22bbc5d11215145614e91308a233b0c6d082411cd5130e076848908e62efa25ac0c3017a33b21cac0c10729032e6c480cb1951115629190c888133a846d080bb1c150f16244848b00a10ec684585bf0c850eae06f801c866f13dc1e29022852f0a5c19b43959102362405c8dd2870b0e141ca8f9d04463db21cac23d12410e167e88f61044e3e321c1c6771a4e15da1bfc68b0d1e1c02181c7310e4509a686a90b482df055446d407386d2027c039826880cf019c4e3835702dd0b5e16b86bd057905be0b7897700ce0c0c4e3435d90ba265a0b7c35d00ce271c0b789b900a24cfc4ce90ef06420d9c36980e10ac6284c43488510be650244f489dd110a4b144f1849513a50d7603389c7133a0dac0b789b924ae27c478f84c106421cfc4f4416f80ce271c0b789dd06c24b8c810416f93ba019c4e3832b10f2014499f831b11ae0e34168816f27ee27c20b7c0510636053c43c933f11ae0cac033838d023a060403e802f0ac615ac4e386d70a3621a42bf83530fc205bc00e8827009e260465784f882df12bc808845b11e5019e033816f08aa0d744bb416f93ba05bc43e89b882df019c2ac93a906fe019c9d489dd012a190450285590da621e41c2899d06fa4d146f684fd11ae05bc4f4437fa56e25da1bdc35719090dbe1b6882086bb27743ce899c862f0d5c88e42d185a20144033919513d2144418b872f260d0c5e1688051232a13044f44303990a2672168c2d113d20c5c52e916121d62e1c5af8af706a6234a168c56505a2467c07b91770d562cc418391fb0ab20c0c42e92570e2a0d5c5c7430386b24c0c55242d18ab215b408084c10e5a27c416889c71192495a168d16125c21dda153d02501d907265bc8409171d04c628a86bf06060afc1618609098503be4d38b2a81b706640c980f5063e0aea020c1050a060bb493a882b118a01043b1813080cf01442b190dd00ce036c077897710f2458447781c881df03bc16841c98ac60a9c27281110afa27744dc899d06e611ac0c5c3550391036e86e80db12c229845de88ef08aa21f45b240db8c82158c0c58cf514a60d7417a832101b651cc51840dba6ca4a8455180da86bb157c1708a5d06ba5024518435d998e295c84d83948317158c22a933f06360a9c17a93a5179e00bc272811711de235c44c930703160eb41d5826b1e921a941188f8a80cf01442b180670afa146486e888b00a2019c1ae864521ba0dbc5e48bbd012a25421aec05100ce502c0b890dd1815019e0b8805106ba00041bd805121ba302c4a2806686f701441ae836f820a000436491ab15d50d760b8856321ba0d745b29365254200bc04e89f106de2eac02f8bbd0c42190431c8d1286df12545de86412526419c31c8e0c86bb43741ae89f121ba0dbc8ca832086df43c442890e1220a2ef21aec35d15fd0c560fa8634839309ac3c540db8706448a028c1c913da0dfc06d845514be04140289481179501461bf80db08aa072452f89ed062a0dfc06d832100a2256c471405186fe036c22a81c914be27b4190895b0e5a0dbc5b18afb248e1f7c02893110bb22f1435580e10aba12d21b7c1c91aa227b218acd5116c5036e1bf8afb04d607244f6837b14be1bcc06d8b63286e0d541b7870881b70e149bf80db07624a4c3208a1b051e009c18a86a28de70dfc1bd8a5f02ca2ee43208a1b012a379c1aa8b63070a036a1bdcafb06f6027c0e489ed020e497a0e4c37f15f609ac8b68cb9206235a452f809f0c82286ca558e231c5a07d41474131839204c21bfcb8b06ae0d363998ecc862f) (ReplayFast.packedGroup 6 0x139c26e8387007607dc57c842080774bc401d43f1846208bc5fd43b58a9214d40b443a9898633321cbcbf30e22300212ac22f180507160e28bf304462faa0e2c22f044a320202cc3970c3e0fc40e283a900b2190c2de82548753109402583b5038b0e5c4018425038a0ea43548bfe851f0a3c622425598a60952212c1c50d7e0fc69ad8396875f186432143ad89ae08bc1128f92872f00ec1cb85c111020a243204397838a0f4a18bc8bf044a08ec7b14301917e088c6e142f39b8e1d0c6f242cb8b3e190a147cbeb046a2f92130cf9104823c3212ac2bd067a29aa109c005026507967b28c5d1f2107663d082350fe634720e2c641188604fc621863518fa4eea09fc03b0097012c071813f05121ec209fc04b01c6079414740eb88c611941f886830cb9012e0e2856903b203ac07183ad075e065c0458081215e50dc985905102aa163435b82132472235c02594ab027e0b0c98d86990df24e3a109c0eb0102071404590af03b212d434c8eb728fd07963478458838b03ac07183ad075e079410986950e4e0a2469f923908b24c2c2c6943702aa020499c90510116307c35b829d26362f5c0b181c5028a16e4619421383ca076407184a108fe21320f2c68f0c81076639580eb01c607620f1c53108b107662b186410f9d03ae0ec80eb0c810766071859c81d7038c347859c81c70eb41d780e305121a3c34a872703b203aca19843304c2162c2c681e483b30a243b041779f7a08cc6ee40e38c820a3c0f381f503ee06f42c883ad075e038c0bb82b9072e019475d8d6f18ee39f44488ee304260b2c01e85cb04aa0c0421c81ac82ef019435140e3851e067c0ec81f5075e05dc09d80e30b22064c1d6826702ca2f3c94988b3084a05a42b1938d136e0bcc4ed899b03c60c5a0ecc28f03ea0ebc0bb813b01c6079c0fb8193075a0b7c83e819f055e414c8b0816513de2f3c2b185f882ef0a3c0f383ad075e225c2c883ad03b20eb42c8828f03ce0ab40bb40e38b220eb40718261a71a21da071c28f10da1f8c949856d03ce16441d683af00ca3aec5368d6f1c1a39f4448832f059609844c780e315551f8e2c880ea8ec31f8c5fa8165055a2ffa2c8d35b075a4bc4445816501160ab45ff93af275a1d84443859111164eb404593af110e1d8476e488b8ac6222c9484897855a0b7a166d02d059a2392445d2a102a6085a443c46b08fe40dc25e48858b82220643681a290fb210c03848799936073c633487783b24d92436c03500620592426ce6b1dba090c761474189d6139c25787409033388c5db8243103120be5da882f0462090c780482f9ef208a479348299a3608c469248199b16388a3c5cdf3045e3de2115c22b0f150e1e2e083868fcb1f946e382471ef51f96118822f1bf11bb63768a2e8fbf190448847cf88b250dc0aa85888f8f32ac5fd824118ad1ec632084588f57235c99f47938b9e50dc427478b9b0636041148d8683c3022c0f085868eeb20a45e9475580b2526a129c25326b11d0e1118dd48ddb1eac6ef82411e31161e0459313214e085a0e0c1c10b0d1b6e146849901651b666718bde8d13005400380968cab009c017813a83873e6c4578dda838321b40e081c28c7f1a5c3448daa8c6f194c6ca40ef870203ba2fcc8b302d103be92387f9274e14a407745c99d9a3bac1218e708b1305a4551816a885f18c430a8637103219520d3c331221a069a215c42b0952144c21786db0db21d0c2fc8c108aef44f41d2452d8eea06b222bc10506da0e943d687b122021d9ca2d871c8547168c1514041821a010207fc19501fd10f62ae8886868b0acc43b4343868a0d0a170c55d05c10e560cb8576871f00c4949431786aa1e2a0bac35702e9092e07d85c882a30f243e487df087a17d2053c0a70ca6115a04dc6ed23b50106020852d2269010636987c125d5004e2b18013013a45d436f80412492146c1418e03181202cc04d8151141a2654572897d0a1e1b5c558415184e605444b7858914990546139836b072e027c3e38e451c5e0ba412587548137004c04e82831c06212c1b6836b1186283a009c09d1c06004c0a8809d1c0630241b6884b105d004e04e856322ea380c604856d0026000431f831701d9004e04e856322ea380c604856d071e25941ca896f0f3e072c42880130be6126404d883b12e50e3e36482fb0f26471c50387e5141642ec4268a10813b0e3c1df887d07e61c940b3838f013a29643e788fd142d027643e83f310f2059c1c788c3013a004a43ec87902ce21f41ac9123119d21f6425838e90f72804428487982ce0e3c47b884a905714e445b438f872e20aca0583718d1a1a640b380f5232a02741b8838f1d3a3b4411e8ebe9057059c415485d8b26064c2cf8643115920ae41580ed0e4a217452a896f05f645e41b587e4862f0db418b485d8e4a20be1bd87e490574a3c3929493285618fe3f290bb27de1aac31f8a55235e2d6a31fc36b0d9218fc81591af136518fe4b78a2b05f60d4c31f47e58ada0e545768a0d265a309407646bb8d7616923e7c0410ac6126c924816702a3295450b80af86d6212a020c1670ac61f3c60487e50506146c92480411482290c0578a1d06ce1b4c4428a0a815f25b4627830900ee27ec43d82f71aa901061b680411096272a020c105098201040a88c4f0dae0c2403b87070d2e20ac53480af1529))) (q (q (ReplayFast.packedGroup 6 0x2a4c54c825a8263180c2fb85fd0c0a0b8c1e68727076646ec34b81b5094a508c0d19075006a04c41cb84bd0e5a0fdc54944bd894a41d401a872707ee1a940768e5910c607346dd82471e8d129639385ce85c717f430286d7082636ac0cd86952376222417181f1053a003410b4413834600d415f829d039d0f361e68dab07bf1a542e743cd8bfa180c30294230346000c01a813107be114c1e6869303850f3683a8919019603b41e6940714ce02542098cec88a7181414543df83361c640fb828a839f073c2dd8880839f181430481f70262070c1ef804b03ee073c38c94250b0d0f7e1ef891908a6158c39944538e5212f42528bad08a603b2071c02700fa038a296c52d201e40343348fac8a5b19b47d986670cde3ed2215c641094506be0d78854838710ac0e1452b987a1e2c12382311b8913c62788d0f1fee0ffc7fd44f189e2358c2008ff889e30ff42f544e9832e2172273c97f13f22a348d88a6e89af08ec67944ab847a091c67643ad844634f2179cf51045e374a09fc3ad05e5012e255813f00960164261d2f1122112b602183cc8957012c250c05908ff11fc7638ea50476368a23fc47f048e248a23fce9b047e367221fc155111908ce69b823319e110e66388b768147028c31b443781da122421a437790e62b4c1bb8b42886b4adc29491348867240c47841eb83d61752215c42b047e08ec7f8442b9bfa08f46f543f193220ddc4d74397863e2cdca1182c286771d6c19d4371872e3024a05837111cd0ea60c9819711590e5e2b1831f01ea43dc65c93f92232153c32a84f0862f07a462a426184c2374a053c381014d0b8628d915081cf1b4c17a86b305c211d421a80e686030c5c18043958ac610fa10ec58d043901860098060869f0c24441422997c220a412182291a790d1634c868f0b410cce5b3847316d1090679482411bed0b5636b851b0e0d063e7f88feb1fba3d140c78d60859f3c6c34c8f20851f1a5c34c870084ab1cc42e7424b8912035c3a987ff2041039e36480e682ef092c0bb8233048e3d720bbcdbf046205da125cf5f1bbe08bc7de41c590221ee404a85b6835b08bc74a41ab851e311411d8241188d064603b80b31592018467c41438f560c6a09dc30700fa195409d80e380860072032c2ef22f1015629183130dae0b3c08a8b37053a145429581e9193100fe08a842b1bb100ee2a485470a6a21b40b4816b05720ab401d8143110900ee01d82b901c632dc02a8333098608c4610403b807606441da82b9055a015419984c300c900ee0c884a900760f7c01f8291095203b40d586991a1506ae21b8bf717f610d45fc419185221a3c27385450d2219ec2308773007e12a41d4403f8a6a00fc2a48168807f00fc2a48547006a0e1c15c82ad0322050e0a1834f0c3e11fa0a1c4a115f2050c27484dd03ee1c142e0803b00b2151c29e84e70a6a1904321868f0d2249c465b8ce70e7d064601f8387032206ac61086410d1e095465b41ab83ce07dc27384e909564ebc2ed419189d20ab41c381e703ee15242a384e7069e12ac2ed867b2121050602582d4807f00fc15685490a6a05b4254803b07be00fc1578b39028208c49788c20828300fc254803b07be0ab415787e8807f071464985350282152465583f1184205b483f8c670356128464d82c9032212a401d83df19820ef415c84390b661a84125832b21261e5c39e8783101a00fc3099099182506ae25685cd0b96336466785bb072900fe633803f007613a426e81ad0356098c0de887919b20d143308cce84971a8416493af275a336460985cd04c600fc2968613043107160a081c520fe0fc461041c5838a164427484eb09420b9429a84a900760f7c0a085490866135c2c482b905920e5c1238ca117aa10ec58e83ff049617620e2c591094212a401d83df028207d415c9423038a1c4421c459182821d722c4cbf1048e325226bcc91048e2fba219cc61048e2fa20a0c14100ab00c40c985490a8e12bc27384eb069e11fc83f80810b1a00741f3929300a905062618c2102820ae41998231185d0cce27484dd0942312c38284c3184212a46498cab19ba0ccc1ab8a7701c6337a0a0c4c31842312c25084a900760f7c26b81410b12330464d8c1b1926333c5ee83ff024e10cc19989b08b1308c421944d79c4a0afa261c031032641fc04090a9275a16341f387408867312c25084a900760f7c27484eb192a2ce46508c91194e17142198e250c761fc45ea874705ca31841ff82c91349128629a8549056605a223fc5490a8e4c2c1a743f187e232ac1198bf2887330041238cdc884b152429a816a839f109421c8758807712a4842803a838b13a426e8705194232cc64a8ca717e6318421d86e5039e2a7a01dc3b5055a0ae415984e709ba0714125842115f2071426e84e7076a0acc15c82ad049610840fa84e90e0a11fc01d8247046632846598c95194e308421d86e520fe2a7c0e78c6080770ed415982b9055a0714125803b195612841f8907f1841092e2dd824a89430ed41598c9b055a324c63382c909d213ac17282b909ce137421087050f76333c0fa887914f111fe1da82b9007630045f9871117f510e65fd823d17d5109621287eb1901109611d82471911071601d81c51842152429a8588807700ec21292f10fed10961da803509ce1374625842103ea03d448e403b876a) (ReplayFast.packedGroup 6 0x43bc587402388b2019426084d31e3e137c011896d139e0db427e902522d61fe426c906d25fa264a011cf1f00462914495892906da0d5c2d74023809646dc3fe87670ff617cc3fc91010ab21424184829d1e3e199405286ab0d6a1abc15f863d01c245ac81d871f096e04ac09686d1077a008c17b805b0c0a0d5c1ae80831d89016e4fd8a690f4e19440a4805a814b46dc3fd90e106ae44b202dd1b7100a1ed43fc87a7251a052c02d8a69114e0294912405b85ee23743b688bd00b5137e07a805489a70194269836710c21032269c06509a62abc4d291b7100a1ed41b5840c89a7501c26084d3204a1fe488090fb143a491c55744d3948a10dc59044598dbe0dba0d3c273034d0dbe1ab820f80961cc4766406580960dbc5d48b6d00ca274417d91c715bd0196025836f1752083c5a78b6d08b2291c87592cf24222c8c5d1835900c9116602584d316d90dbe0258b6d09a6291c1b7940713a10dbe025836f09be2c8a1b7c04b16da083c5a784d31e3e291a107c04b041e11645d48b6d280e0dbc52344598096083c5b6938910ae430c22c8a4718ca2b7a22cc04b16da0d8419592cf08b1083e4e884ef1646083c56f44ef8096137e5b6824984f62312107c04b16da0d8408c820f02ca134c07e8a47023a415426f8b94841f012c0478b6d04e6456c10783510f5e1e3412486391729137e498890315be21ac151413b82321ef465c80f50275134e1bd8ade897b012c2b18868894b012c14844a186a63b32239d2570733141c2ac9181073242fa22ccba3169e0d4c88e445380961cd4766430b8c723b1a151c04b06162e841518b9d06e227345b4845314864cb46128b9a88a7012c1858b6905462e74009872f17424cfc07093ab0a022e6a185c04b05462e745b48013093e48c2151c2a3098249a4084804b054611645a5845314862da43fc91011e3e43ec58f42a380962e8422c8b4b16d2114c521847317361acc1858b1f21d60a8c4e6447380962e842838b69021220143da845314864b3c4e682fb0f0911660258b6908e62e842838459021111ce0258b6908a6290ca0389cd236e116640287b522b62b6a229cb910f3a2b6a1ddcd4b1a8100ae013802b1b550b66346864085470d5c48b41d987764f2c20081d917f9070615182dd05b2070221ccadd1f350eae45983aa8827012c21c848913190f9e17b876c84c30f9c1908a7104c2192c53142618096098453a8a6f07ce0c8414388a1182a207c88084d30e3e27d41fbc35902850f9e025826114ea004c5374261809629bc13089f50d8229e41fb83e684c3012c537878708a609844bd91b70ff244042098321009629bc05b8a6288a7098423d83e684c3012c5378357009615b43988a792302098435992cf14e5104e0b383e714e90fde0258a6f06d2298a1f3c04b098229cc27e8109100a1ed42068a6e8717049c1d242eb8a561a6438c42cb8b260b2a15ec04b071508be29c8f868383070415e405984be0baa025c04b045e01642e442eb87ce0bac40a8f2085d70baca4743e79f360bac7d943cd838236aa144d3bb249508be025822f0062016429884c8845f12840258ecd1b4a091c1178eeb05123a52146c08505190a262e090910c3e0a2444e43b380ae0e5a1d6c23b047e3b1a118c231075a3522118c231047a34ca1cbd019012a47021adc4ab1a910d0e0cf81a103b6421408088d486330c641a18d8d1bc50d0e123867686333b1c7d3823b1be504c62a18130862f379411f87b285d708f41ad422b98be030411542e383320b02151c2d905ba0aea147c24519dd09861758ac684b7316403b81f50c4205140cd425586e2019a121c1f305150886019929283c700ac18b81e90b16068a0e7c1cf276507062de82b903822b9c9ac41cf84c208d411d8db083830ae42de8c4317a20884321861b0c3a1b820dacb4311462cf20b1c46102c313842be409d909e42bc2e7403580fa1c22003c007006a027439885c8813b05842b1809d22ea4eac95e856702c603b442780810a6205140178c1c82c705842b1809d0ace18e4427808119be051204ec167006a0dc42b68161000e027456081b502c618e40e08699122107062b18567105e33140408144836b00d40038b7b146a1b246454163806a001c2b68167013a0dc4560856308e612140b185a717064fd463d4163a51e28ca0b0c035033636ac04581610b9e1a0c34c831b02c61b64232809d1591058e045808524c61b6a0b0c035000e095201bc7c70486091c5f2403580961722003c037006a16744568007215e1a7201ac59d006a0b0c01781e2826314ec2a481550b0d00de488828f006b0c6418e828a800f001c302803506320a2a01ac605286a2442003c5f70bfa181407d8007286a0b0c01a86f50d2a1bf4456823901021d240b081630dc22a6c31482a30b4900d63028007286a0b0c26f80dd006a0af422c808b286e1a9c0b186e1068613ba01ac4df05861b5c38184dd02c618342c38458800f17f4302800708261672003c1b5006e114c09885fd0c0a1c646d581a3006a00140038817057d06d609885fd0c0a1a5c31f8719034600d415f833d039d00de3938131036a180c2fe8605006e1a7c1f3819b01ba4fc440b8d28836b17f4302867f0e322c646d540378e4e46ec30185f70bfa18140da88372066070401b872c838322040e0403784b641d401b82c284b7)) (q (ReplayFast.packedGroup 6 0x18fe025875a8c7b012c58d42f180960bc231bc04b18f509f6025827c8c53012c65f46258096255a310c04b1581186e0258a768c27012c533461180962a92306c04b154d043e025810e8c17012c4f345fd809627fa1a0c04b0681169e02585a68bf3012c48d45f780962a322f5c04b117117a6025891e8bbf012c48a429380960a4a2ecc04b150d17560258b728ba7012c51a45cd80962dea2e2c04b162116ee0258b788b73012c48445b5809624122d9c04b16ed16be02589068b4b012c5c145a380962df22cfc04b1701165e0258ace8b27012c4e0459180962a222c5c04b167d16260258a368b0f012c589458380962dfa2c0c04b168115ee02589c28a9f012c5c2454d80962e222a5c04b151d15260258a8a8a8f012c5484543809626fa29ec04b139114ee02589c48a5b012c4d1451d809625fa280c04b168d13be0258a7a89c3012c58044dd80962cf2269c04b135d13260258b42893f012c476448180961cba230c04b0e650e46025839088bf012c55d445d80962b3222cc04b15a110be0258ad2877b012c56a439380962ab21c6c04b13210e260258a3e86f3012c51d436f809628f21afc04b14710ca60258a268603012c50442ff809625aa146c04b0651097e025839284b7012c5c7420380962e320fdc04b170d04fe0258b448187012c58b40618096008c07581630932492409f80c300c217a49a6801316f50186025849906e2018468780130de5030e025849906e201846a38cfd018635ca09fc04b06e201da075c04b09320364075803b0ace321c0aa90d081d7152c386846301d64c8a06cc0d902c2421c01d81630096005424c856702c2008c1b88c8704b604fa0b0d1750d0640e206cc1630932005434e865903f61c640b080d883f7005424c94370096321c19d8391070905be0c983eb0a32106c84285c70d762ada0b1c4992492159c9fa816302de15142a5820303f607dc06580312345080e2dd86110cc2174c233416f89321194231867d2645058e0b180850932159c3124163871e4fd424c80150e321a540fb857b0a3a01dc24c924910764fd400a82ff0af61474030872c802b126400a85b506dd057e0fd82030586181410181fb20c60aea00ac1630a96153424c825f21c6008c00a883b243a380c09f85630af6138493884dd0ace057c02586b082c7126400a85630af613849388e0304be438c41d921d00461184231867b2596498c0ec85c102de04fe0258391067613c200ac4990d1e19e40b18179027e00549ac4201851a119209fc1630932097c871868f27c2008c30f9359027e421c5fe820107fe0c020b1c6790d1e097c871849915c2310c0ec93e10c3a158c0b1425f84be0d7c33c8499004e0d3494991b286bf097c1af84990b261a2407188310699097e24c83790b061604270853724e2118432185c104bd0de624c868f0cf231d41bc85c127be4d621bcc49906df190c93884e1245d005630f821b27be001400a853e84bf19ec12f435f893220ec41c834da81618820d6c1ad1b49047e36b829d0612047c466430b8d0e097a171c229105e10043ba42d980961cc426442a380961cc2148c6ab0517427401140618096018213ac253191d09565ed868d1a1d07660ec817d883e008a06dc0db02f9060e025828a82fb164c0c985a30d860b8a037c06f0045056e0ad8389223d052e960802281a7012c56b40a58c8201961ab830a80b70da422f402380b609ec025802300b60d5c1488e9a8047019402d801300460dba032c04b04ea0294032872f2756158c2bf84e50296053c0c1835920aa21a42b384dd0636117424f817d0b2e280c305908d04aa099c04c808f08d6034c766874d287a0d3212ac04b0e5e016c550852d05d22eac8bc8ba48297012c03280a504ea1cbc9d5805b0296292c5148a4127ee29120a5c05b0d820d3476640a5809609d4032856310d2016c12a82a3093e11240a5893712722d445248b9719060d4c0529455235e20fc36886cf085e1c5a0a5c2a300b60b640a58a2885b3016c082828702920d7c55e42a380960dc402d812d1362334c4b6425584ea019402d825516a22d24318842a84ab012c02d856310d24cfc18d802f0a3615fc1a982d90a6229b2032c05b08b20a8c1a6827500ca0d4c5a884c1169a40943fc910104a90d3602d835316a50a8e025834d04eb0de4260805b002601941518267071a2d3455e855509fa0dac13a8a80871b016c1b0801300ca0a8c133835307450de6025805b0026116439884a116a50cce025838c8547016c15183571d350a8e13d805a84eb0d5c02d4255816e2af20a5ca0b06a609d20a4c94d016d04b6025801304a9016e025805b00ca05242b28b6b16ce40943fd90e1025a12fc5b8412d8096016c03281490aca2dac81287fb21c22d9c0969105167504b6025812d00b601940a485651a223c7c5878ab915950526025812d029e24040b58169005e235c1ac804b00b6019492b8b71025a053c26080f116d63444812937b22d61fe458786c522020c2447f871f1596194c15140bb81763052096c04b1466016c0328acb0c7a133202dc04b16ce04b41518371137a016c519810506662b2c05092fd0ca61202096c04b16ce016c5198371137a04b40258b6700b628cc1418b6f0c62339419a8aca825b169c5b840a5a53a0de45f1405b8096059c5b78b671596012c43785df1676) (q (ReplayFast.packedGroup 6 0x1a4434581d2813b2b8405f83ef07d6102c320868f27060272064c421004502fe05f8d0916aa3a6a05fc1a3019202fc32081a2817f1a3405f41a3a496130c064c47f0c82068c064868d0871068e6a08cef036608dc1128ec71a424d6c69a413386e2019a05fcf9b1ac2016405f838f1c8103160a084a5179e1a4434289d51e8a3fcc427802304c6020424b80b11c81014e0298699018a1a3448840c580a6031424d8023210e342476283ff1d810316062803100a61a3476386810d321994978813307ea068c0e387b71e69071e0e38f931e963e5c2d48256838f089c05f92931c4104ce0119087093a0b8c19f84490c2a04cc0d1cc231a8104ce163824f04b23d2a062c0530d1a1a6476381a3004606cc34c868d1d8e0c5c1ff81c7018a04cc6f041c782663e3a0d1cec7062e16a433283f50266068c2e585ef101e20443be87b9036612e41358c5b0b6e3e3a0d9cd41047e33ba0d1cd2b1e6a03146dc41339b56421483a8375041503ce5f6855080a703cc0ac8053019200cc03e81330326421c84293970a2640444a0413381e6014c064807d040e0a2434e9071115903260648b5d173d03266a08d59019233ba08fcfeb1ac207447a240f3830600f60ac803d0046421c0038005006603cc3478133276d03ce76385a1117610040794007a10e4b649198006807b056401e82210c1d02f634786a4807b056401e9085017a16aca548006817b421408f81790b421b6406080bd19dd05e61098532823f08ac13a403d87ea28842898431034600f4347809d9ac22c247f2403d80423b1c01e86831f7e07cc04e403d82b2199408f803d02f231b20d1c513084613b4218815907ae0f5425493a50a62076c45983b1251e130416c40218cca0ba4042802102b23b34341868f1d8e060c10487db210a421c510851307ea10c401e83431a7e047c0bc80c11c7900f66ac8f411fc63f7c1db85a9101e095c3be8f6527fe20d471b4021810a0ba434c86910d0a3fac6b08f451d8e3fcc01e85cb030608240c88021076d06461fa908713a903fe07f928f004505e606080c71c3638e46c385a90cd600cc2988e20823f34ac6af8d59089633e207fc0ff010a1a640ac82e907ea421c104818281ff005404282e906e2158c7019175004603fc84382090026064207fc08513a903ce1478d20810b1a54766404f9b5616f4121403b82ca00ec01480f50672068c9df8409023e11fa01dc0ff01e6053c0b58535128e08bc0bc816501ea0acc07e8dab26b241840428019059a056c027828d0f3600ec37f88f281e703cc26881b30346097c18482a30f3506ce4a3816505660aa46d5935917fe418208fc68d08c103fe26880f38c263414174816501fa109412e80f3128e068c0bc80ff036639d40e681c7010a0cf474b82c904c2077408f82a31d55071e0b29359055a071a0d9c165009a06cc00c82dd038d03fe0b28947275a03fa0e3c82b254103ce0b280f301ff1c641c3935881e7059407e80f502020e6c4a381a301c205e404280190f22013410e82ad038e17dc2a480f30a8e03fc273421d928e01345ff821c8347068c948421d92260b7c9ab40778a3201da0d1c15502a605949b0886d070e068c10e87188513060c74d82891a122d5434686548513060ca55828911690e06006807d02ad0d36318854286973b0c76083fb1d890cfe6af8fdb07fe3fa2171cd2b1e7e0ffc7a142c18a723292141c5930a8615ec29d863918d1056620f8bfd0045055e0ab8158848736ac840935880d701ac011423381fa086e0138164841b12bc479420188c23b320d8c375058105be1848f9882c70d2c0d8889282c30c74106415da2f6406a075c3eb0045036631984a28197146401140b5a7d2008a030c4c92482160201dc2db0dee0a3200ac0610076005405a80230ac6059c06588ad033635a40b040cb816a008c0b38061095a022c92e40b587ea02d4030849906e2059c62c84b4816b018401d801509320d340cd40878ba6340422e40618932159c2b680cb07e60364075815d06e2158c141816700c2021c31080230a16017c68785d1090a0fe425385d308ba1b2408280b525f9021e01186370a7a034c1c4805f013e0e045ec8cfb1aca021c19f406181960a0c1b8815d004603641f9849900c2173431b853d0a9a017c1e48d7320ca35aa030c16305060dc40ae80d901960fcc24c856d02ce008c285862100be35cc2e884850ba6018422e416381d6032c01d80150cfe42bc6d5415d81d6036401d801509320fac28c9079286220040198daa81d7032c24c81670116080206cc4990c89032e24c8645007600540cd849901964af401983eb1a29032e01d8015115a126483c802307821a54171403b8ac600ea030c38111d500ee0308163002a12641c780cb030607d48718499002a058c030838f0196060c0fa803b0ace008c8438afd17fa14ac3f283fb080208cc6b640cb8b1e1a72030c1630932064c00a80d901d61a7432b8061019600c45e7809702ba10b40d088da8197058c00a849901d61a7432b87190196229410d83eb06e23162030c163002a1264075869d0cb2195c0b780608097012c12141b5809606d21bbc04b06ed139e02584e68677012c19d4191809606421f8c04b07e10dc602583708cbb012c96841d5809607522e8c04b0ba1072602581c8866f012c19b430380960c0a32ac04b2591) (ReplayFast.packedGroup 6 0x41c36985f908c215740a1933f06b20ef407091d70c2e2144429854b0be61d9c3e084b70e9604ac1f183c703b2015c064405186420724260941b00a207ec27e822e839301e42dd81c906e24c1c99f93ab00ce074406580e1053207ea117cab9077908b6075846282a3157c0a841bf837e3b120ddc1bb1d8506b60d68ecc845700141c0422982ce12f2113c231000d05be36b816e844b0fd4292422187ea0f6a011c4230045087620d8022843310740114217892e008a109c4110045082e3038022840f180c01141f38bf6008a0f8c40f004507b620b802280d301a401141db8a26008a0dbc3ef004502261f6802280c7147c01140378432165410b800d036e07bc003880920fe50dc5f3803701124c4c54b879303e2163400281db0282018a0f5c3690c46016a0f3c357000d01e60f3807906da0d5c4258c8515d5079e03c80a514a501e60f3856306de16ec03c81f30f92087c9fa859e83cb0c2416a829f05c101e60f3802306e201e4033836f0c1616ec1a0850303ca13544128cff0f85051e89a9275028e14bc3e4909502d901e603c81fb03ce15b4260865c83cb1fb41de407983d601e41bd8af680f3079c1b88067020a15b410384c127de1aac0f680790ee243840f2876f1779081e0f3837106da019c2b184c124524fbc62890bb09020f1c355808f107647e4815846b1786419c5de87d50852157c85941eb94ba13040f3837100ce298417d91c71429079e028820703ce142408487f92202082c0f58a610f3e28520f5c20b03d601440f3850902121fe483682070d8201e45e4940916c9082e0f5805103ce142408487f9040e096c0fd943d281218420f5c207039201440f38509021220143da8443040e082c02841e780ce081c02881eb0426079c53082d11a0e495a0f3c0510d820b4419081e70869084e03381eb040e01441b7825b05a2363a0f5c2070392081c02881eb04170a6c53041eb80a213f425885590d820db48b5937b25d21b141908b65022a12ec07a8307053a1aac36a851505ca2ef484281eb08e21efc8c78022840f118402882070416084c2508a308427130452e90250ff2440487d832106121fec2f984fd0ab20a744658213057e1aac1ab904084270ae48ae420b80a216c4103c4c100a20dbc0fd84fd02121fe40f9d247077907b68158b6483cf0f145de41e5800248545ac41b3836635d20eed4130045076630480228357126c01140f3835603ca0e9c1e505e608ec1118dc483a30c8403382ed05ea096a0e6cc4303b1071e69c83fb080234da0e2cf771ee60ff469d4021883e008c0e281c7004235120e3c3fb0802350a0e2c41f00463e946a383fd1f4106560ca8006838708d473441bf9cda08d475141bb9cd608d475041b984823f920d9d00507fe3ffa0c8c351000d058e0b18191075a3e3a0d1c7b3075a24d46f2419586b612ac26b419182c60eb41238fa2831f07d40c1417787fe0e0a0b1cdd11bde08f46f04145892a008a08fc50d0eca12da07fc1bf18d5031e02c935b0385031615c83cc817f0d5c05f40c18912155c39b404d8a42008a01ac18102d2013401a40bf86aa132205ec7891a2d027612e88ad1b56020411c85630289018e45d85a1000e107c011840107f6018a042c4f102f9018e67882471ad9014e9e08ecc807b23dc1848359032a130436b829d1aba055489190fd21ae42248d3898911ea040c313870b05ae058c9e388fb0d560db41b58a1112ce27cc01e826900c60f1c025c6f1004500f602b836d06d600f447a885b13e6285c87e84df02060f9c4b3403d853623d201cc1b91f5500867cf83ff1f49001e05f84a5017e001c0108182800f001c05f80390306012c0f6930b286e16542988bcf005e06ec14e82ba800f02fc01c8007010a056406284a5017e001c0c181bd007a014c0c74085817e0214252404b8096027405f8ec7045a3dac0a08ec7045a02fc0038f6b02b21a54252409d817e012c04e84a50d2a213a04ec007017e056423582cf0949012e01e8640807302f401c80bf007a012c34c85ce809700e401e80bf000e0f7c0ac403d800e00f405f4039800e02fc01c80bd007b1a443458158807302fc25280070096056405f86850d323b1c01e8039023e06447ee8feb1bd63fcc0e283b6809702fc0fb8182807b02fc0f38182807300e462f8c0f000e02fc0c181f7007900e605f80390c3e166c0038039017e00f65788158807333bc00380bf1d8e358401c814102b100e605f82451a421a545794007817e02747638183007a03040038cef048a34840f381f30072353a003c0c1007a02fc0c1809d000e066c0f381f3007205da003c007007a02fc0c181bd094a022c0254007818200f405f8183013a031c2ce81e703e6001c01cc0ff0949001e3768fbb0072129424d8006818300f405f8183013a03040cd80210401030601e80bf030606f404e8ec7017a022c01085cf068a0304122804b051d03066d780c71a4100860de81e703e607dc0298020809737ac34a86990d06014c6f28de30802012c01183cf12a5012e06080c71b0d00f605f8183037a027476381a31896012c2e3863b210a040426081b3007a1a64010c0211f7d06ce2298371140a12047598d61024e39720d1c033252614c404e82291032030441780bf013a0504427409d813a02f625280be813b027405f86910179027605f809d0c82))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7458286d70612175a085c50905020bdc80d815d0ffa20141ac87670eae249c0ef81030cb5034614082f709ca018c247810b02ba20141ac875701a2061a09fc0e7098201cc03082f7002e048c09f830901763064496413f803e01cc583889b143102ee12e82f702461b5c184892d185602ea030c01709de01cc02e84dd00c204cc22f8271072d02ee42180b5846601c2052c77b014a03ac01480270eba13e2030c0e700c248c2052c77b01d60ce403884630a8a210a030c073002e13bc02e8123014a00540a280350ef60a142f380610526351a030c0e700c213041ec4061814a051407384dd016a0f2403040b580e6005c277805d014a048c0a2877b1a19029626e801709de162c05281ab006a0a148da40a58b16039c28d801f09c21b5c0398b270e4a059c2878328814314dc3564017802e039c05080a5103604cc26e835711a62afa052c01709ba00d41ab86330c823b1a050c01f160a005e00f801709c2289405280130265005e07384c1002e160451280a5103604ca00bc0e70982005c84280a1016a00d426d84a5134102d607380730a06206c099848928c61fec3e5942928d60f2414840a18ab601cc281809501ce18ac05a8640802f156c039850301ce130404a801707a6028431586410b5602d6302881b0266518c23b87fb07921f2c031813f144a06d2050c01701ce2444252881b0266213c2448699105d005e073831100e6200c4888267094a00dc302881b04120ecc0994009802e00240c981970596025c0cd409b81d60742030c4c10b01007e0398061003e026c0b381330a122ae422f409b803e0ca4162807326ae026c8d881328137007c03080e700e6158c3928015016a13742c580a10135007e0308013003d0186030803500e60a1c4624061817600d4162849f06520184099833302850186039849320361ff43b387fb020e039c260858100c21d2c0a884dc80c301cc249901b0ffa1d9c1e884ef01ce076403184c10b020c743fd8509020e137403081510256207402b86ab214203220a8c7cb092651ac066c4b32851018607384c10b0215b41e3908500c22c0c13440bb806a01cc05d8133003e14241ce845e817700d40398171058a4d5c066927507721f2440f858b02a20514075913524c214a4297809908ce137432380bb2701054603980cd02e20b14073935724ea1d8c15e810709221d2c75f80e11026160489a852f02a213720dac58b036a474205ac1ab0169039e03980e703f604cc8db88050f6a1e1420682fb11f107ee07381fb0457004c01a40e783f600d428080e70ada059c194800109b9039e28086c9026601cc86283590456053c813879909c213740738580845701cc09986c906764312108c1db156d07ee33284810c6619949cd41d180ae008a07bc55d253101ce0e8807306e204ca039c1d1042208aca0381d100e628940fd407383f615b40398a2a81e303dc078422b8456015c0fd919319720134047810b091e2014118c7570e7508be18385848457015c2b681fb003e2c343608b05143212243de92cf01322c1c19185fe842307440f381fb8422127c00584dd0b02408427e87fd0fea2ccc96392a303f5084626e849f0016160407a8210843300d4103813e84230594047805704220ca424485ff013e117a108c7bd259e02642c09025100a1d5c26e84890422015c19180ce84234b3c2c090250ffa1fd427e849f0276501c96381fb89c2140430d91ed09dd07460e8813309a60d5c6ad41d183a204b426941d189a6199405289b2834f130453e4177a04a1ffc41184fd024e490440e88c70e2205dc031417b8a2e08420b6c52319c101ce0998357144a01cc55f401f86ae007a072c06f064d007e072801f259e05b40728d57026605b40d3898e82db04cc284810705da03942b081db156e1aac820401f82f6007c4d48968803f05ec0b681332442007c4dd417b82da03941e1800a82eb159428b938518de4b5464c416d8982039607282ed02da05d41ac836310cd05d607282ef02ea04cc6988b6082eb04cc0b680e505da501c4da84fd0aaa1114540416d826605b45168073158505b609984fd058a4d5c9bd40e5858a04cc0b6817501c905b6099816d02f626a44da417b82660d9c88840e581ca28b20bad357222105b6908835922222434076413f842e03ac10e4133899221cc4258b5681e315940b640cd86ca041c0ba407980c603ac011405180ba0bdc06683a501320d640c34035806a1184028827b094a3aaa03ac023285e086201ac13300a201e401a814f267e0c6c9838e4f28364eac070808f09ca032c235818100be026406787510e9e2f242f992c5177900d62408079267e03c401a8075063600bc028851b00ce04fc0a18333023a08ac0e48c2f187e1c44215413f80f20c6c01a80670a364cfc0788075005e0144877832105da04fc61581c90102190444a413f80f24cfc159831d05261f7a033c51b0ac605ec07d83a9063a0a4a01ac6ab00ea01e499f831b005e03842b1814f00ce03c415b82b90562120428d813f064204740b7803505c904fe0288079020e0bb4615813f039243344aa41c98ad6007445888f0827f02043d8407580f20c6c0a784f7030201f499f802f012d019ea49807880a3014409f86410bfa51ca028c07921de01442408051064213040fd80670a361182033c07902e201d40338503094e) (ReplayFast.packedGroup 6 0x17c371892f0c9a0d7a090c7dd0fb221541b89203071a1d5c3bc805f253a04849ea80e1011e085a110c099034d073e019822107ba170c89f41a18206079a063c0c70e4503a623f80e926b61afa0b5c1cf06f100661b6836b12cd004e2748155031a31cc9ad816b0b8206840098019055e2784842421986060a8c06341ff846e24420e7c1cf0b65074e0318218839f000410141b783a6073c9ad8318824f1dec03881b7043902b609380ac82e307fc0c1402183b206dc06440138042004a033c66500cd00d60b88034848b199461342438cca2c9a01bc32b006d04fe09f8034848324f4009404f8cca013a05fc32b017d05860b08034847f095401a423b89be004a11cc2eb0069057e0af803482b7056c0094237861600d211ac32b06ed08a61a2803484470cac1f84217872a004a10ad089002500fe01f8034841b1454009416782ce00d2105c32b066d081e1bf803484030cac13e41fb865618a20fbc6650db907ce33285fc83e34bfc01a41df8bda004a097c12f006907469508012839b199432f41c79e3e004a0e2cb2f0025070e2018012837f38ac01a41bb8976004a0dac32b07d106ce332826c835b502400941aba49200d20d3d1a90025068644680128337085400941998e4a00d20cbc6910069064e3478034831b1a3401a41858d0600d20bbc681006905d6302803482d71a1c01a415582aa004a0aec29d00250566332848082a30cac19940db81ea036a010c193055a223200cc0070042088c00c4149908601ea022c045022201c200fc347003d04ce877801282631994230412986560e42078c6d7054502c610b8034811b064c03488b302ea03c2042c3bb1a9101d634c8034803300640be4051887e004a01dc1ab006900660e381c4800b0014811811b003248e2002c00500a2050a002c151204603f4002808d11ca064c01d877708c100ee0029023023604c446b808d0e11007e00f8012800b053c0028184803f007c1264005807605740ac831b0266408c08d84f709ea1394908814f016205ac99585650026001434c8253055a05241264005800a0214038860f00ea08840a4877703361a2c0944149855a0ae41598149003d02160b882ad03ea07dc04241718eee4f220aec4a500750566099815191ae01460cc80508077408c08d814f0076235c9798184807704cc38c864102664d6418d902300760ae409783028267408c08d8835247104a609480c8803f04cc00f41498d2a1c141514085a10a05f40428159065e0cb40e38f58827f081c10b8078826704cc6cb41318332065c4998013049a04c4099c32f065a3d6a098c199032e24cc0098d97049904a656c81b3090a2eca093c20d0039022604481f30191005600a8034805300a403d410b8afa02e424880ca80ab01540094103804e2f3403d40e7a63e4a02068c355000d02ee33284a480c3139427a821c80a7014c030407f890a123c2d940539c9e02e402980350926190450d8eea80a7393c76680b900a6121424783570b65014e0c1807f01a202ec0be81f52956014a05dc1310f3242140bc85c880ff03440d6863500fe02ea068c0610d16060c0fb85c880c3018475540bb862a05f205cc0b90176131c14a8640817303446d080e71c16102405c8d0f031e034428840e781a2368476193df048e3b72068c081188651e442640bb80c23a8205bc31d054501ce105803480c301843098073016e11fc978924a816f184c030807301764d6c2e080e90c8600c430c861d04f6025c03e805b08ca104a039c8b50d7e2444040861f0c82190c10585bf22fa0732030c613017601cc45a89110c3e1904321860100c101ce05d8613016e11fc039803103420f7205bc0bb26b61704074803107ba034411180b681a33a2c1fd83fd1d1e508c68140bb9d8606ec11e82231dba4d6c746407380e608f405bc34b2846001a039c87f1dae508c1fe8d1280c316fc0df834b07f6070a02dc563019615f2028c325003f0d1c0094017840e00d2009c013026601cc028805d002e039c0d3801f04c20c2403080b7006a0a1c249805b023a15ac36b805f006a018c23082010e0e05dc7e38c9d03e213e205bc073002604cc28480e7002e007c028805d04c2017c0318061040e042440281a711f61ed43558a65103a09cc1b5838a80b701cc00981330a12039c028805f00c6005c00f805d04c201844fb810500b600d410388710ab204240c68c630ff6069c47d81271b69016e00b807300a201744fb80130266018480e87f920da016a009c07300a2005c02e8061002600d405b80bb13ed02de030801700e6014402e80e7002600d4143801f04c2506c618822905261f8461a8a6480a301cc0308017003e048c0288261016e004c01a828701a20c6c618829314fe3412068c01700a2018405b8013006a27dc03980bb820a0524532405b80b6299205bc13300a2005c030835711a62992028c0510266039c28d8061050201cc17b8017003e02dc99f80bb01c223441fb8576816f0184140807300a204cc068803505ee115c0818859016e281a081c0510266039c2608061050201cc17b87b50e8a04a4070933f0206140c493810504de281a081c07308ae28b2068c01300c1014606888050eae0142068d1b700e501460398061027e042c24480e701a2142412e828105ee005c00f87b50e8a0e94493812906b2040c0708051011e)) (q (ReplayFast.packedGroup 6 0xde01d85270ca611bc2a140358a3a25e429389848057122423e89d6804720143da87f922020054a0382e90612008c1c68a130a59008e133885f0749002600a8175001200ac33184c1004600fc0be4023805600543318061063a1304004802302ea00ec84280350412022c0bc80370b9e16840e38185091211f4403846513ad01860158009004600ec0ba84c102c206dc842848f02f900ae0118009007600ac0db8489091e01bc2a1835711a62652015c1f5006a022c0158051845206e2015c03b0912123c23e806f13ae03ac45440098046014401080c700120634015402180ea063c030400980a200840588023002a031c0c68dab03f2002422a80a100f6012402181be8013014400480210162005407a807b001a003c2194051804202c40118cb9098200fe0f3803e804300840008ad909ee018c0118175063a04bc3838075018a0592010c00115b2018c235802302ea00540a7856b01ca130418e802100ae084c02886c509f2150438387050a6a15143ae8075057203ca010c02309820c74035800115b20394004806308d605d40de86df0112032401084f324f61c1403a818d04721ae40b08163034606540cf82af0572020c1d5809503360644141406ba10a113403a8061832e173a028c03b002a053c0288359031202641d088050eae0354067827b012a150a028c0e70075008e043806302ea0054a0384c1063a008c0358027011a1af4a54809309ea13dc08b811d00c21c1c0c6817700ea0ea400e80811222078c15785db00a20dcc0a883848127021c260808d2952074c0118027002a501c047803b002a000404b828300fa09ec0c3835906ae0e8a046c087004601ac02b831d09820054a038063011e05d4000803b025e1c14279808d03a6087423583a1100a08c4141408d81f6009c260908501ba038c0ab4023863a1304043806302ea02340f8870509e6008c0648141089902360438007027e0c740ba87db09820054a038063011e000435e94a9011205f4064927b031a01d4488819f055e025c040805106a20a0a043c015280e13040d0803f807614142478d9b0ae21fec2f987cb0a8615ec2fa80cd256500ee000803b13b614ec057899a805b03ac031813f03a600b4056403b802a006407a803b007e079a020c0f5002a04f401fc165004e4a4c3de403b8002080c96780010a9e16cc90883590076132c026403ba59e00042a7921106b204441694019a80e00560008015003200ec01f80410476021c5288a2310f643ea043c03f008208ec00c8001088e09ec1ab930110962ca2020c4c10c920c7c07a8019008200640008a5100ab0d84425404186a6320c3d2883f1b6500fe000803f177629443608018807f00fc00c800111e900fe42580188077005401f8019007628941b686c1099a2bb201dc015007600fc00c84c1008203b481287f900aa08ec9238ab080ab4b948124041802a289400c403b803200fc51286c100761304930809f15d900fe01f801904f628942ba8a1e807f00fc00c80f5022a05b402a863f02520d3c13d83511f1a07bc0c1403f81ea010401f8c6f0aca145c7e48087022a0c1c0bd80f907ba023431f820c810f233c00c403f80820d6401f85070032366c2b987fb100a43843da8093074e0ba417c80b7010e00641a8819104f603d408a82a1014e44da05bc0f500320b0c3559120814f0004157908528462c2c07882e703d2060c72a89fc812701041ac80f501260454183820d03760a8498240938032233c02040878f0a28941778a1e808300fc00c92a7066100fe00c8a2514a900ee88384368033000400c83790076111c06191d710ae430c086800125fa10ba01dc001003210bc000801906f205ac11d81b5029a1ea42d94019803200ec01f80d308ba155c24492e9086a08ec1c9403f8032027c01f879d24c2171201fc03b003208bc08a80410aca021c2e6831301f2029c01f85d480831e740768aef204900ee00c803b01de117201dc0190a0e00ec6cd85730ff2021c974804124ea0e4a020c04108b1021e3ce8018808306ec3558471009a464a01dc507001643cc2f585af22be055200cc03b0ff6174ca3586ab22ee0064087403ba042174a00cc5d3091213041af92fb0ff61f2ca14821f078e0f240e98588802b000400a853b05fe150c3ce838c802b000400a897500020efc4ed4015800200ec05c80190166024c00a8e091c260a04139839f12f202dc7034019807602e405892ab0ff200641ae896f248e265201dc48912de0db42668994802b02cc0498e0500ea384a000c3710ac600ec0d581670ada00040968620800308ac2b1803b035615b40208015010e000405380d2810f158c01d81ab02ce08ac04385cc8083059c020822b0ba5010611581670ac600ec0d58389002a072c180401582ce0054020822b0b1101062b1803b03560054020822b0b49010609080150ada000402085d48243158c01d81ab06e2059c00a856d12e225744eb403b845600ea020cc2915c900ee01d837102ce005409085d30baa150c1f2850d0e7211e437382e90b9a17740cc82d500821712090c03b08d60dc42b18167002a15b409085890b26000402f81050b4a066410b85a30ab60f2408f80e103ca051c2c34217802a04842b681670b12000426085a4824300ec0b38121234a11b418041218fae1f1401d83e506e2059c09082ff0a1a) (q (ReplayFast.packedGroup 6 0x662b282e9105900460808565001a000400485b30006131483b83c703b601fc41e87cd2851002600880090002003403f8003024600643bd8021820603a40fa802100a10066001805f0a12003400c8267072e008e22e8ab90b890066001805f0002003403f80070172345c682818d047a344a004c0030022017c0918019072e099c07481030006004402f8001001a01fc0044019801a16e42da80030022017c000807f0a1215642b988050eae1ff43b387c50ff2440422e8023248e174c0a7811d005617340168ecf01ae02640478189034e0d64986871f09b2135436786d10c8e19443a58407080a03842ee8019014211a2016c00d04d61172015c00324d6495c3af86ee802300b400884270006142400685590ae61fec3e5803100561172018c4270006142400685590ae61fec3e58ab900561712016c011084e000c284800d0ab215cc3fd87cb002e00b401585cc805b00440018509001a15642b987fb21c2495c1ac802d08a2441422e402d82ba077a015c48921fd005e031801711f5004601680b1005600d400685590046000c28480110062165c3ce8ab908a216240d38586806b1564058802300c6005c23580030a1200342ac85730ff2440401885970f3a2ae42c4858720a6069c188930d00321642015c0b1005600d436280b10166156401b80228057026400685590046000c28485730ff2440400886c924761c6c015859704a24dca015c0030a1215642b9802b004500d603180170e0a005c03180b101321564011846b006a02c40598037800614242b987fb0f961fe4880821f00061424006859715724c340e38586806b000c284800d0ab215cc3fc87d309aa1b4c00c806d0b0e0c442c8402d8006142400685590ae61fe488080350b5e11740119247045a052c2e980a90156191c267871b0b9a1b140164035891202e2018c0030a1215642b9802b997a1fea011c00d0baa0c3422e40198ab2000c36284d90e0a0ba463f4015801a000421785b310d6160a008c00d0006034c05185a4801f003400180010bee0bf4101400d801a1e540d687990322054c8be400d801a0924001400d801a19240f3805706ae00040078b2911d2212a007c27b000614241cb88d9135500361ab8001041e192400180010dae0c240068503001e26ac01e83610481003e1848003001e0bdc759400f801e000454e827b0306019404a8f9b0512373a007c1e7001e07bc008806503263b32008c3090dae000c0008ae903d6237c1b58a510f5a047412087a3052e0b92007c27b1d350036000800d001e296c6428af4801f2894076400d86121b5c120805501d9002611f8d1680070054006921106b200ec9678d9b001213ec026848f0ae21fe4880923b0076005400692cf1b36002427d804d091e15c43fc910124220d64001800f0bd204ec31e400f80760024006804d091e00549678d9b0f7a026407a8165011e09ec592400d801a1b2400484fb09ca00ec00a814f001e150c24493a31b521fe41ac9101000a062404c838d04461d7c55c80c10a5a023c7e2815a801f00ec2ac800d0012138c00a93a722d2495c3fc910107321aac1ac800510be00640ae81b10481003600484fb09c6000c01d80150a7a277c2ac84892746219440289ad0f6a00341a98241133e0ba438a400d800600ec29e88d3133d002600a8035006e010400480e1000a00343fe87f50ff2440400080030fde177401d8023292e27ac4ef92b300e60042004c037008200340078008804715ec29e86b325f1004600688050f6a1fe4880800100061fbc01d80150046262c4cf88d306a62ae41b5826f0e3a26b417486c50481003e01b803502be00d401880410672106400a8031008a061c1ac804100e200440078037001a1fe4880800100061fbc01d8d9b0ad60a8c38f86470a7e00ac66688430d8a4d12018c01501fa00c4119813c806300dc01a800d01fa00c40af80088063000c0008183043200c40ff4037a926005201ac0030076010401a85650f2a3f2455b9245011e4e1435583dd007e00dc239899e806f000c01d803704e60dac92b89df13ca092c058809a807f000c01d85590a8614f424485f124ae141c1c68265054900d6020800d0ff24404001803b002a00d402b8043003200fa021c00d100a1d5c3fc9101000600ec2a1853d071a1224935923b04ca094406a403f900a1d5c3da87f92202267c4ef90fb22b609cc24489ad0442035201ac04100120032011c00d0ff2440401d80198f3e0a6c4cc400d8002000c3f78d910075002600187fb21c2079c2a1857b097e14f2001c03f0012006405a84c1001200fc00c877b00c600ec00a856b0006003c008811b0086061c1ac800d016214fc05286470d8a1c8442b912920420a9a006c015023600fc021818706b2130400c803b00560e843fc9101001a1b1438e400d80760064015803f0092005408d8003098200243bd801700c615ac27c800d024e328c3bf83e10d7a1f9a006c0150236002401f80190ef6018c024856b09f200ec02184c100560e8402380170dbe105401a8023001a018464680ff1986305c6358cd51306261c1e581a880c30634488400d801a000c15980970eb900d6004803f00321dec0318047002e00ec38287070d7a01d464c81d7006900fe00a940703ce00fc09f8593006e0e3201fc03b0a8640843fd87cb091213042bd83c92851) (ReplayFast.packedGroup 6 0x26400781af00910046003800b0ba616bc0a183590ac601c41b88543020e475c42988550ece208c8b7814501121752005c00706e2150c082845d25fa0d2402040078b6600542ac800b098203b497d87fb21c2001c355802b0e25001e00880090bb200e42d980150016130407692fb0ffa1d9c2ac8045004a150c00383d10c56171404683090dae00f2008c5b300160c740048701098203b400a92fb0ffe208c010400b8b66156400a85cd111e1ff43fa87fb21c21fe488085070016150c00880ed0d66011a008c7f50b9a159404581db156e1aac023400b8b5e002c1518011014a001a008c5b30ab200542e6888f01da1ffc41182a3004a00b4008806c805b03d40ee40258b66005497d87ff10461ff43e287f50ff617cc27e85590b6a176401c80430a8601142e68c070d6600ec02a819d22b202443748615004a00b46c24045802a4bec3fc906d09fa501c2e980450b8a029c22e4045a80e174c11d8c6508b9010e2ec85b3002a0ba42ac81230136017417885cd0dae00f43bd80b31ae900f600a92fb0ffe208c03187070043177403640078b66005400385cd098203b497d87fd0ece014c18f8309063a150c2e283d10bb1001e2d980150ab2223c3fe802101da1594080804503b62adc00380528043156444787fd0fea1fec2f985070b6a301c359889f0086067437580950d9a1b1c3658025007a17642e28781060a00847e64053814a00ac7e6404f8546008c0528eea806313fc01183c901ed007e2bd835f08b2017c030401d90860524014821a800f001c0b882b5014a2442003c2b7012e001c15182b5014a1722003c007056a029404e81fd01a2070a003c097001a007415b80070ac605942bf93ab019652a405e401d856a025c1518058800f025c15b82ab001a001c00e84f7056a025c00f828d00a60dc40b282330166252c03492450eaa036c1d58081109d007e15a8007003a0b6c00f94ab009d001e04b8139016a512403b8755044a07b40039005200e00c40c18fa8816b04e403b81d4803b09740c184e9017604d409b80b5004e0ad415580b7108622cc06f801d010222d205dc0b5004e21f405bc2b7076902d615a804e812f0ad418e86fb00b3060c02c404f8306013a019c033012d019e8df804c80a316fc02883af0295000603380008167091400040b184860002057c0bb0001013e0278000815b0d3400040a9889e0002053c39d00010296420800081471a6c00040a18882000204fc5990001026e0d28000812b47ac00040938b5a0002048c875000102362b780008117049400040898e1e0002043c60d000102160fb8000810707cc000407f9016000203dc625000101d619a800080e719c4000407182160002036cfc1000101ae048800080cb07340004061a5ee000202ac675000101460d98000809b30540004049a5ea0002023d1870001011624680008087486c0004041a2ca000201fd3e3000100f62f08000807717940004039850a000201bc27f000100d63258000806319bc000402d8c5e0002015c6330001008e3188000804318b4000401b8906000200cc4870001005e2458000802b124c00040138ce60002008c5e30001003e13b8000801b0564000400982620002003c0030002122c249849108d6016c2d940038002210406c40018006001c35580010a12006c0d6800f001a004400485d2802300040018509000e1aac00d80010006142408487f920da0034008835923b6027c004845c80230004006801101da1e7422c40118002001c355800d103a0384160821502ba002488385c4801f003400080030a12003c0048022801f000c0008509000e1aac00d81328013000481087fb2932001a000c00d000216cc31c855f000e1aac3898001001a10bc135800902d6080c2d98639012a001c3558003108a211c3fa878f2052030c09980bf2959002600680010982153c00680010b6618e400386ab012a31e400185030abe1c4c07b8849078e1f440e9821f0b05001e00a8019023a053c004800d0002001c2fb80110a9e16cc001812300261dec00b8203001e0a8c359843d0d9245e423a83590876062453f8dfe8027000c004800d0002001c2fb805d0022153c00982030546193a009c0150026005a00cc015000600240068001000e17dc02e80110a9e16cc091816b002e1dec4a740158002002400680c3000e17dc0018617085d004e004800d0002001c2fb82790306000c02e812300fe1dec6a28085031a3532003c00d00020024001800706f2004c06186d30fda10ba009c003001a0004004800702d6048c008854f0b660a2c03f805f0042253a003c00d00020024008854f000e080c3598013026602fc1518ff48027003400080090b6600442a786b30006030c814946f1065001e0068001001216cc31c831d000e081c2178ec7017e04cc061837d00320052003c00d000200240ba81f10b6618e4008802b210a00c4061802d000e02fc0098001001a10bc1be826b002a00e40e94031801a000400485b302660a2c217823500fe062a016c057001a000400485b3012a00442a78003024600b4217837d04d600540b9810303a500b60018107001a000400480110a9e140c070800502560d64410402b82ea0c744888161058608146398005038251b200cc12f20aa0c7400680010012177c05580a90e1251f40b2401180060064008805f0421)))) (q (q (ReplayFast.packedGroup 4 0x48c02f800120aa13ac27b801d014a02bc0f082268003158c03880b1260e003499f8005063605fc22d80290002044c0e24029904e02c2012c0150022158c038814f09ca15e40128180804f004400a831b267e00bc002856300e2054408e8c3100ca01f4012800d0af2082c0b781190866072403d8c3a804b001c00a856300e2004418d807d0066019499f8123260e4eac06580b100be02ac0148d7b1ae200d41e484588043001c061842f001e284c01a80668023001c00886df001a013c00385630b4e4eac2bf835f00d6032a008c0070022005c011801f0b1201d42cb401f800e157c054401180220e2400380150016021c260835f01421f0c42886e309aa027c18040118022002c00ac009003d00460088014803f02940418eea802b001c00d80b30171004600381050ad2158c0388011002a03843a587630ed2320c3a981d1011e00dc3b54015800e006c0918165039e303400f4011800e017c2b18105024612c42ad83c9129e047c20a80e1186e3b640b481650af2055401385530291002e0a2805a800f000c00385630016174c038846b267e03842d7814306b2053c1b88543002a171408386d323ae0044428885305e20bd42f987670f3217343a580ed0c9207642538503096e1f0409583c707c6015c02540158636023c0998c3108ba) (ReplayFast.packedGroup 3 0x1c004801b002100260038009001a002c0274009801a002c004846b003208ec00ac0190042001c2ab8023002a0e4c012885110ae4384894871325f61aac8bb8458804b1b4c878871d08f60c0200ec0071b3e013200ac015000d00660038001071a14ec00ac035001e024c051830f103d0026003800b001203ac0318001002a01e410e8051002e401c00e806f0159005600381d90bba002400a8019003b060c3098fa8802b001c000853b085e021401a8073103e4404020871f08f60de2008c0b3014a020c004900680030054000800b001b01ec01f80a5010600dc0578fae8003004400a8027004a4cfc00285630ad6)) (q (ReplayFast.packedGroup 2 0x146c056800d0062028435587c310a207ec38e830920a613542ee807e802304042b2800f001200040b4816502a6053c17f94110a7600cc606400f800e0dc400b801501ea431c027400d8002002c00f85928013001c004801b000200341b8838d015a00d40078013003a207c36991010a5a010409982fe801b) (q (ReplayFast.packedGroup 1 0x160078001071a001c006933f000a0d64070800f000200442bd8009009221ac42885930be64b14005400d800e15b40078001002215ec00482010c42) (ReplayFast.packedGroup 0 0x180070012000400b800f002215ec002853b25f61fe488080490719)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30405 : (runProg 6 (evenMask 217) (s30405,get4 s30405 0) p30405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h63 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s30405 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7829 u64 64),(R u1 Z18 1)⟩,⟨Z1034,Z5204,Z1034,Z1034⟩,⟨Z1856,Z6094,Z1856,Z1856⟩,⟨Z2667,(R (R Z7054 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),(R Z4200 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1218 8),Z5369,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2060,(R Z6458 u94 94),Z2060,Z2060⟩,⟨Z2874,(R (R Z7320 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4554,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1435 u26 26),Z5653,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2245 43),(R Z6763 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3100,Z7417,Z3100,Z3100⟩⟩,⟨⟨(R Z772 u80 80),Z4943,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 Z1592 63),Z5770,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R Z2485 u80 80),Z6886,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3501,(R Z7632 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1096 22),Z5252,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1887,(R (R Z6242 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z7098 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4266,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1284 90),Z5403,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6574 u94 94),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R u49 Z2902 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,Z4580,Z559,Z559⟩,⟨Z1456,Z5674,Z1456,Z1456⟩,⟨(R u107 Z2277 107),(R Z6784 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7460 u64 64) u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4991,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5799,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3585,Z7668,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1112 22),(R Z5277 u102 102),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1966,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1966,Z1966⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R Z7144 u64 64) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4392 u87 87) u102 102),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5535 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2204,Z6638,Z2204,Z2204⟩,⟨(R u90 Z2992 90),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z615,(R Z4628 u102 102),Z615,Z615⟩,⟨Z1507,Z5711,Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R Z6820 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z7533 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z991,Z5014,Z991,Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5843,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6962 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,(R Z7747 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4056,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1165,Z5307,Z1165,Z1165⟩,⟨Z2043,(R Z6366 u94 94),Z2043,Z2043⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7294 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z459,Z4495,Z459,Z459⟩,⟨Z1408,(R Z5555 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R Z6700 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3056,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3056,Z3056⟩⟩,⟨⟨(R u78 Z702 78),Z4710,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u63 Z1576 63),Z5740,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2356 109),(R (R Z6855 u64 64) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3420,(R Z7597 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z1007,Z5036,Z1007,Z1007⟩,⟨(R Z1782 u102 102),(R Z6028 u64 64),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2639,(R Z7002 u94 94),Z2639,Z2639⟩,⟨Z3708,(R Z7783 u94 94),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z7842 u64 64),(R u65 Z22 65)⟩,⟨Z1039,(R Z5225 u87 87),Z1039,Z1039⟩,⟨Z1863,Z6120,Z1863,Z1863⟩,⟨Z2674,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z237 65),Z4212,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1245,Z5375,Z1245,Z1245⟩,⟨(R u8 Z2064 8),Z6478,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2878,(R (R Z7324 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z525 43),(R Z4559 u102 102),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1443 90),Z5658,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2249 43),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3104,Z7424,Z3104,Z3104⟩⟩,⟨⟨Z776,Z4948,Z776,Z776⟩,⟨Z1610,Z5776,Z1610,Z1610⟩,⟨(R u49 Z2505 49),Z6895,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,Z7647,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1100 22),Z5259,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u45 Z1892 45),(R (R Z6253 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z7112,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z341,Z4280,Z341,Z341⟩,⟨(R u90 Z1336 90),Z5412,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6584 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R (R Z7341 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z586 u16 16),Z4597,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1464,(R Z5682 u102 102),Z1464,Z1464⟩,⟨(R u45 Z2301 45),Z6796,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3309,(R Z7478 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z959,Z4997,Z959,Z959⟩,⟨Z1656,Z5808,Z1656,Z1656⟩,⟨(R u49 Z2523 49),Z6933,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3596,(R Z7677 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1119 22),Z5281,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1996,Z6304,Z1996,Z1996⟩,⟨(R u63 Z2795 63),Z7160,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4404 u87 87),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1362,(R Z5539 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z6664,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4640 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1514 u94 94),(R Z5717 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2324 109),Z6825,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z7568,Z3357,Z3357⟩⟩,⟨⟨Z995,Z5018,Z995,Z995⟩,⟨Z1742,Z5857,Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z6967,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3671,Z7759,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z176,Z4076,Z176,Z176⟩,⟨(R u22 Z1203 22),(R Z5331 u87 87),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2048,Z6392,Z2048,Z2048⟩,⟨Z2844,(R (R Z7300 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4504,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1413,(R (R Z5561 u87 87) u102 102),Z1413,Z1413⟩,⟨(R u107 Z2233 107),Z6716,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3073 u64 64),(R (R Z7393 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4926,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1580,Z5754,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6862 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3436,(R Z7601 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z1018,Z5043,Z1018,Z1018⟩,⟨Z1807,Z6046,Z1807,Z1807⟩,⟨Z2648,(R Z7007 u94 94),Z2648,Z2648⟩,⟨Z3716,(R Z7788 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7850 u64 64),(R u65 Z26 65)⟩,⟨(R u22 Z1051 22),(R Z5229 u87 87),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1870,Z6152,Z1870,Z1870⟩,⟨Z2678,(R (R Z7066 u16 16) u80 80),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z251 8),Z4228,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5379,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2068 8),(R Z6498 u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2882,(R (R Z7328 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z545 107),Z4568,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1448,(R Z5664 u102 102),Z1448,Z1448⟩,⟨(R u107 Z2269 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 Z3176 62),Z7430,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4969 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5789 u102 102),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2509 113),(R Z6908 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3533,(R Z7654 u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1104 22),Z5264,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1946,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1946,Z1946⟩,⟨(R u62 Z2748 62),Z7125,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4295,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1343 90),(R (R Z5524 u87 87) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2155,(R Z6592 u94 94),Z2155,Z2155⟩,⟨(R u62 Z2957 62),(R (R Z7349 u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4602,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1469,Z5689,Z1469,Z1469⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6804,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R Z3313 u126 126) u127 127),(R Z7492 u94 94),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z971,Z5003,Z971,Z971⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5819 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2528 49),Z6940,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3616,Z7683,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1157,(R Z5287 u102 102),Z1157,Z1157⟩,⟨(R Z2018 u47 47),Z6320,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2802 63),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u8 Z376 8),Z4470,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1382,(R Z5545 u87 87),Z1382,Z1382⟩,⟨(R u43 Z2217 43),Z6676,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7373 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4664,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1521 22),Z5721,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2328 109),Z6843,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3394,Z7572,Z3394,Z3394⟩⟩,⟨⟨Z999,Z5024,Z999,Z999⟩,⟨Z1755,Z5980,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6975,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3677,(R Z7772 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4092 u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1207 8),(R Z5355 u102 102),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2052,Z6412,Z2052,Z2052⟩,⟨(R Z2862 u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4516,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1421,(R Z5568 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2237 107),Z6724,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3078 u64 64),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z724,Z4930,Z724,Z724⟩,⟨Z1584,Z5758,Z1584,Z1584⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6868 u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3462,Z7612,Z3462,Z3462⟩⟩,⟨⟨Z1022,Z5051,Z1022,Z1022⟩,⟨(R u107 Z1827 107),Z6062,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z7021 u64 64),Z2652,Z2652⟩,⟨Z3733,(R (R Z7793 u64 64) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5247,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1882,(R Z6198 u94 94),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7078,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨(R Z1276 u26 26),Z5385,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨Z2886,(R (R Z7333 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1452 90),Z5668,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2273 107),Z6779,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7449,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4973 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1626,(R Z5793 u102 102),Z1626,Z1626⟩,⟨(R u113 Z2513 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,(R Z7658 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),Z5271,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1959,(R (R Z6280 u16 16) u80 80),Z1959,Z1959⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7140 u94 94),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4382 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1353 90),(R Z5529 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R (R Z6600 u64 64) u94 94),Z2178,Z2178⟩,⟨(R u90 Z2976 90),(R (R Z7357 u16 16) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z611,Z4607,Z611,Z611⟩,⟨(R Z1489 u61 61),Z5702,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3322,(R Z7522 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z986,Z5008,Z986,Z986⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5828 u102 102),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),(R Z6950 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R Z7711 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3886,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1161,Z5295,Z1161,Z1161⟩,⟨Z2026,Z6336,Z2026,Z2026⟩,⟨Z2819,(R Z7256 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),(R Z4484 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,(R (R Z5551 u87 87) u102 102),Z1391,Z1391⟩,⟨(R u43 Z2224 43),Z6690,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4684,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5728 u102 102),Z1572,Z1572⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6850 u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3412,Z7583,Z3412,Z3412⟩⟩,⟨⟨Z1003,(R Z5030 u102 102),Z1003,Z1003⟩,⟨(R Z1778 u102 102),Z6006,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2617 113),Z6980,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3684,(R Z7778 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4106,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5360,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2056 8),Z6432,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2868,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z500,Z4532,Z500,Z500⟩,⟨Z1431,(R Z5574 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R Z6739 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3089,Z7406,Z3089,Z3089⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4938 u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1588 63),(R Z5764 u102 102),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨Z2478,(R Z6880 u64 64),Z2478,Z2478⟩,⟨Z3467,Z7619,Z3467,Z3467⟩⟩,⟨⟨Z1029,Z5198,Z1029,Z1029⟩,⟨Z1843,Z6078,Z1843,Z1843⟩,⟨Z2660,Z7027,Z2660,Z2660⟩,⟨Z3758,Z7798,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7832 u64 64),(R u65 Z19 65)⟩,⟨Z1035,Z5205,Z1035,Z1035⟩,⟨Z1858,(R Z6098 u64 64),Z1858,Z1858⟩,⟨Z2671,(R (R Z7055 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1219,Z5370,Z1219,Z1219⟩,⟨Z2061,(R Z6460 u94 94),Z2061,Z2061⟩,⟨Z2875,(R (R Z7321 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨(R u90 Z1440 90),Z5654,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2246 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3101,Z7418,Z3101,Z3101⟩⟩,⟨⟨(R Z773 u80 80),(R Z4944 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1599,Z5771,Z1599,Z1599⟩,⟨(R Z2486 u80 80),Z6888,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3503,(R Z7643 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1097 22),Z5253,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1888,(R (R Z6244 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z7103,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4267,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1287 90),Z5404,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2100 u72 72),(R Z6578 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2921 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R Z4592 u102 102),Z565,Z565⟩,⟨Z1457,Z5675,Z1457,Z1457⟩,⟨(R u107 Z2278 107),Z6788,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7464,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z932 u86 86),Z4992,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5802,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,Z7669,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1113 22),Z5278,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1967,Z6296,Z1967,Z1967⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7149,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4396 u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5536 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2205,(R Z6650 u64 64),Z2205,Z2205⟩,⟨(R Z2993 u126 126),(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4632 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1509,Z5712,Z1509,Z1509⟩,⟨(R u109 Z2321 109),Z6822,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R Z7534 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z992,Z5015,Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5847,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z6964,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3653,(R Z7753 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z161,Z4060,Z161,Z161⟩,⟨Z1167,(R Z5328 u87 87),Z1167,Z1167⟩,⟨Z2044,(R Z6368 u94 94),Z2044,Z2044⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7295 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z463,Z4496,Z463,Z463⟩,⟨Z1409,(R Z5556 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z6710 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3061,(R (R Z7388 u16 16) u80 80),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z715 78),Z4712,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1577,Z5743,Z1577,Z1577⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6856,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3432,(R Z7598 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z1008,Z5038,Z1008,Z1008⟩,⟨Z1784,(R (R Z6040 u16 16) u80 80),Z1784,Z1784⟩,⟨Z2645,(R Z7003 u94 94),Z2645,Z2645⟩,⟨Z3710,(R Z7784 u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,Z7844,(R u65 Z23 65)⟩,⟨Z1040,(R Z5226 u87 87),Z1040,Z1040⟩,⟨Z1864,Z6132,Z1864,Z1864⟩,⟨Z2675,(R (R Z7062 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z239 65),Z4216,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5376,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2065 8),Z6480,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2879,(R (R Z7325 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z530 43),(R Z4560 u102 102),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1445,Z5659,Z1445,Z1445⟩,⟨(R u43 Z2250 43),(R (R Z6771 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3150 109),(R Z7425 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4949,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1619 u87 87),Z5779,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2506 113),Z6897,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,Z7648,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1101 22),(R Z5260 u102 102),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1930 109),(R (R Z6254 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7113,Z2734,Z2734⟩⟩,⟨⟨Z344,(R Z4284 u102 102),Z344,Z344⟩,⟨(R u90 Z1337 90),(R Z5521 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),Z4599,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R Z5683 u102 102),Z1466,Z1466⟩,⟨(R u45 Z2306 45),(R Z6797 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3310,Z7479,Z3310,Z3310⟩⟩,⟨⟨Z960,Z4998,Z960,Z960⟩,⟨Z1658,Z5811,Z1658,Z1658⟩,⟨(R u49 Z2524 49),Z6934,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,Z7678,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,Z5282,Z1151,Z1151⟩,⟨Z2006,Z6312,Z2006,Z2006⟩,⟨(R u63 Z2796 63),(R Z7171 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4406 u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1365,(R Z5542 u87 87),Z1365,Z1365⟩,⟨(R u43 Z2213 43),Z6666,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3007 43),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z633 45),Z4652,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1515 u94 94),Z5718,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2325 109),Z6827,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R Z7569 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z996,(R Z5021 u102 102),Z996,Z996⟩,⟨Z1748,Z5863,Z1748,Z1748⟩,⟨(R u49 Z2579 49),(R Z6970 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3672,Z7763,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z177,Z4080,Z177,Z177⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5334 u87 87),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2049,(R Z6398 u64 64),Z2049,Z2049⟩,⟨Z2846,(R (R Z7301 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4513,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1418,(R (R Z5562 u87 87) u102 102),Z1418,Z1418⟩,⟨(R u107 Z2234 107),Z6718,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3074 u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4927,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u63 Z1581 63),Z5755,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6863,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3437,(R (R Z7604 u64 64) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z1019,Z5044,Z1019,Z1019⟩,⟨(R u107 Z1815 107),Z6054,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2649,(R (R Z7008 u64 64) u94 94),Z2649,Z2649⟩,⟨Z3719,(R (R Z7790 u64 64) u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R Z7851 u64 64),(R u65 Z27 65)⟩,⟨Z1068,(R Z5230 u87 87),Z1068,Z1068⟩,⟨Z1875,Z6154,Z1875,Z1875⟩,⟨Z2681,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z260 8),Z4232,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5382 u102 102),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),Z6518,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2883,(R (R Z7330 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z547 107),Z4569,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1449,Z5665,Z1449,Z1449⟩,⟨(R u107 Z2270 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7433 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4970 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5790 u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),Z6913,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3553,(R Z7655 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1105 22),Z5268,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1949,(R (R Z6262 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u62 (R u22 Z2749 22) 62),Z7129,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4296,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1347 90),(R Z5526 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,(R Z6594 u94 94),Z2175,Z2175⟩,⟨(R u62 Z2958 62),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4603,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1471,Z5693,Z1471,Z1471⟩,⟨(R u109 Z2313 109),Z6806,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7502,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z983 u87 87),(R Z5004 u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1673 u94 94),(R Z5823 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2530 49),Z6941,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3618,(R Z7684 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R Z5288 u102 102),Z1158,Z1158⟩,⟨(R Z2020 u47 47),Z6330,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 Z2807 63),(R (R Z7184 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4472,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1383,(R Z5546 u87 87),Z1383,Z1383⟩,⟨(R u43 Z2218 43),Z6682,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7374 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4676,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 Z1523 62),Z5722,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2329,Z6844,Z2329,Z2329⟩,⟨Z3395,Z7573,Z3395,Z3395⟩⟩,⟨⟨Z1000,Z5025,Z1000,Z1000⟩,⟨Z1756,Z5992,Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z6976,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3680,(R (R Z7775 u64 64) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4096,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1209 8),Z5357,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2053 8),(R Z6416 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2864 u64 64),(R (R Z7307 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4520,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1422,(R Z5569 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2238 107),Z6727,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3079,Z7399,Z3079,Z3079⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4931,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1585 63),(R Z5761 u102 102),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6869,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3463,Z7613,Z3463,Z3463⟩⟩,⟨⟨Z1026,(R Z5194 u87 87),Z1026,Z1026⟩,⟨(R u107 Z1828 107),(R Z6066 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2653,Z7023,Z2653,Z2653⟩,⟨Z3735,(R (R Z7795 u64 64) u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5248,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1884,Z6218,Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7086 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4244,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1278 u26 26),(R Z5391 u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2092,Z6554,Z2092,Z2092⟩,⟨Z2888,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u107 Z556 107),Z4574,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1453 90),Z5669,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2274 107),Z6780,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7455 u94 94),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,(R Z4974 u87 87),Z883,Z883⟩,⟨Z1627,Z5796,Z1627,Z1627⟩,⟨(R u113 Z2515 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,(R (R Z7659 u64 64) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1109 22),Z5272,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1962,(R (R Z6282 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7141 u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4384 u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5532 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2201,Z6616,Z2201,Z2201⟩,⟨(R u90 Z2982 90),(R (R Z7358 u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z612 u80 80),Z4612,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1490 u61 61),Z5708,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u109 Z2317 109),Z6813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,Z7526,Z3323,Z3323⟩⟩,⟨⟨(R Z988 u87 87),Z5009,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1678,(R Z5829 u102 102),Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R Z6958 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3637,(R Z7735 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z149,(R Z3918 u87 87),Z149,Z149⟩,⟨Z1162,Z5298,Z1162,Z1162⟩,⟨Z2029,Z6340,Z2029,Z2029⟩,⟨(R Z2834 u127 127),(R Z7261 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z5552 u87 87),Z1393,Z1393⟩,⟨(R (R u43 Z2225 43) u47 47),Z6692,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u107 Z3045 107),(R (R Z7383 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4694,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,(R Z5729 u102 102),Z1573,Z1573⟩,⟨(R u45 Z2334 45),(R Z6851 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,(R Z7587 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z1004,(R Z5031 u102 102),Z1004,Z1004⟩,⟨(R Z1779 u102 102),Z6012,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2626,(R Z6981 u64 64),Z2626,Z2626⟩,⟨Z3686,(R Z7779 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5363,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2057,Z6436,Z2057,Z2057⟩,⟨Z2870,(R (R Z7315 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z501 90),Z4536,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1432,(R Z5577 u87 87),Z1432,Z1432⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,⟨Z3091,Z7407,Z3091,Z3091⟩⟩,⟨⟨(R Z750 u47 47),Z4940,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1589,(R Z5765 u102 102),Z1589,Z1589⟩,⟨Z2482,(R Z6882 u64 64),Z2482,Z2482⟩,⟨Z3489,Z7623,Z3489,Z3489⟩⟩,⟨⟨Z1031,Z5199,Z1031,Z1031⟩,⟨Z1849,Z6086,Z1849,Z1849⟩,⟨Z2664,Z7032,Z2664,Z2664⟩,⟨Z3759,Z7803,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7836 u64 64),(R u65 Z20 65)⟩,⟨Z1037,(R Z5223 u87 87),Z1037,Z1037⟩,⟨Z1859,(R (R Z6108 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2672,(R (R Z7056 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z232 65),Z4208,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1220 8),Z5373,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2062 8),Z6476,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2876,(R (R Z7322 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z519 43),(R Z4557 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1441 90),(R Z5655 u102 102),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2247 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3102,Z7419,Z3102,Z3102⟩⟩,⟨⟨(R Z774 u80 80),Z4945,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1601,Z5774,Z1601,Z1601⟩,⟨(R u49 Z2490 49),Z6889,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,Z7645,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1098 22),Z5254,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1889,(R (R Z6246 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7108,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z317,Z4268,Z317,Z317⟩,⟨Z1306,Z5405,Z1306,Z1306⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6580 u94 94),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R u113 Z2928 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z573,Z4595,Z573,Z573⟩,⟨Z1458,Z5676,Z1458,Z1458⟩,⟨Z2294,Z6789,Z2294,Z2294⟩,⟨Z3307,(R Z7467 u64 64),Z3307,Z3307⟩⟩,⟨⟨Z936,Z4993,Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),Z5803,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,Z7673,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1114 22),Z5279,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1968,Z6300,Z1968,Z1968⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z7151 u64 64),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4398 u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1360,(R Z5537 u87 87),Z1360,Z1360⟩,⟨Z2206,Z6658,Z2206,Z2206⟩,⟨Z2999,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u80 80),(R Z4634 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1510,Z5713,Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z6823,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R Z7538 u64 64) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z993,Z5016,Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5853,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),Z6965,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3654,Z7754,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z165,(R Z4066 u87 87),Z165,Z165⟩,⟨Z1168,(R Z5329 u87 87),Z1168,Z1168⟩,⟨Z2046,Z6384,Z2046,Z2046⟩,⟨Z2840,(R (R Z7297 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z474,Z4498,Z474,Z474⟩,⟨Z1410,(R (R Z5559 u87 87) u102 102),Z1410,Z1410⟩,⟨(R u107 Z2230 107),Z6713,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3067,Z3067⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4921,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1578,Z5747,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6857,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3433,(R Z7599 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z1009,Z5039,Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z6042,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,(R Z7004 u94 94),Z2646,Z2646⟩,⟨Z3712,(R (R Z7786 u64 64) u94 94),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R Z7845 u64 64),(R u65 Z24 65)⟩,⟨Z1041,(R (R Z5227 u87 87) u102 102),Z1041,Z1041⟩,⟨Z1867,(R Z6136 u94 94),Z1867,Z1867⟩,⟨Z2676,(R (R Z7064 u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨Z244,Z4220,Z244,Z244⟩,⟨(R (R Z1249 u86 86) u87 87),Z5377,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2066,(R Z6490 u64 64),Z2066,Z2066⟩,⟨Z2880,(R (R Z7326 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z531 43),Z4564,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1446,Z5660,Z1446,Z1446⟩,⟨(R u43 Z2251 43),(R (R Z6772 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3151 109),Z7428,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4967 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5780,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2507 113),Z6898,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R Z7652 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1102 22),Z5262,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1931 109),(R (R Z6256 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2736 62),Z7114,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4288,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1341 90),(R Z5522 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u62 Z2947 62),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4600,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1467,Z5687,Z1467,Z1467⟩,⟨(R u45 Z2308 45),Z6801,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3311 u126 126) u127 127),(R Z7485 u64 64),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z962,Z4999,Z962,Z962⟩,⟨Z1660,(R Z5817 u102 102),Z1660,Z1660⟩,⟨(R u49 Z2525 49),Z6936,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3614,(R Z7681 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R Z5285 u102 102),Z1154,Z1154⟩,⟨Z2008,(R Z6314 u94 94),Z2008,Z2008⟩,⟨Z2797,(R (R Z7175 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4408 u87 87),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1371,(R (R Z5543 u87 87) u102 102),Z1371,Z1371⟩,⟨(R u43 Z2214 43),(R Z6670 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4656,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1516 u94 94),Z5719,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6828 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,Z7570,Z3392,Z3392⟩⟩,⟨⟨Z997,Z5022,Z997,Z997⟩,⟨Z1749,Z5960,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z6972,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3674,(R Z7765 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z182,Z4084,Z182,Z182⟩,⟨(R u22 Z1205 22),(R Z5335 u87 87),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2050,(R Z6400 u64 64),Z2050,Z2050⟩,⟨Z2847,(R (R Z7302 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z486 78),Z4514,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1419,(R (R Z5563 u87 87) u102 102),Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z6719,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3075 u64 64),(R (R Z7395 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4928,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u63 Z1582 63),Z5756,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨Z2435,Z6865,Z2435,Z2435⟩,⟨Z3439,Z7608,Z3439,Z3439⟩⟩,⟨⟨Z1020,Z5047,Z1020,Z1020⟩,⟨(R u107 Z1818 107),Z6056,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2650,Z7012,Z2650,Z2650⟩,⟨Z3722,(R Z7791 u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R Z7852 u64 64),(R u65 Z28 65)⟩,⟨Z1088,(R Z5231 u87 87),Z1088,Z1088⟩,⟨Z1876,Z6160,Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z7069,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4236,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5383,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2080,(R Z6534 u94 94),Z2080,Z2080⟩,⟨Z2884,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z548 107),Z4570,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1450 90),Z5666,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2271 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7444 u94 94),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4971 u87 87) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5791 u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2511 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3559,(R Z7656 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1106 22),(R Z5269 u102 102),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1955,(R (R Z6264 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u22 Z2750 22),Z7134,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4376 u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1348 90),(R Z5527 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,(R Z6596 u94 94),Z2176,Z2176⟩,⟨(R u62 Z2963 62),(R (R Z7354 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨Z1477,Z5694,Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z6809 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3316 u126 126),(R Z7503 u94 94),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R Z984 u87 87),Z5006,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5824 u102 102),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,(R Z7686 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1159,(R Z5289 u102 102),Z1159,Z1159⟩,⟨(R Z2021 u47 47),Z6332,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2810,(R Z7229 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4476,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1384,(R Z5547 u87 87),Z1384,Z1384⟩,⟨(R u43 Z2222 43),(R Z6686 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3033 107),(R (R Z7377 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4678,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R Z5726 u102 102),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u45 Z2330 45),(R Z6847 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3397,Z7574,Z3397,Z3397⟩⟩,⟨⟨Z1001,Z5026,Z1001,Z1001⟩,⟨Z1771,(R Z5994 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2605 113),Z6977,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3682,(R Z7776 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4100,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1210,Z5358,Z1210,Z1210⟩,⟨Z2054,Z6420,Z2054,Z2054⟩,⟨(R Z2865 u64 64),(R (R Z7308 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4524 u102 102),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1423,(R Z5572 u87 87),Z1423,Z1423⟩,⟨(R u107 Z2239 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3083,Z7401,Z3083,Z3083⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4932,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1586,(R Z5762 u102 102),Z1586,Z1586⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6873 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3464,Z7615,Z3464,Z3464⟩⟩,⟨⟨Z1027,Z5196,Z1027,Z1027⟩,⟨Z1837,(R Z6068 u94 94),Z1837,Z1837⟩,⟨Z2654,Z7024,Z2654,Z2654⟩,⟨Z3737,(R (R Z7796 u64 64) u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1093 u86 86),Z5249,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1885,(R Z6230 u64 64),Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z7087,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4260 u87 87),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1281 90),(R Z5392 u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6566 u64 64),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2889,(R (R Z7335 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z557 107),Z4576,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1454 90),(R Z5672 u102 102),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2275 107),Z6781,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7456 u94 94),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4975 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1630,Z5797,Z1630,Z1630⟩,⟨(R u113 Z2516 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3579,Z7663,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1110 22),Z5273,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1964,(R (R Z6284 u16 16) u80 80),Z1964,Z1964⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7142 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4385 u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5533 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2202,Z6620,Z2202,Z2202⟩,⟨(R u90 Z2987 90),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4624 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1503,(R Z5709 u102 102),Z1503,Z1503⟩,⟨(R u109 Z2318 109),Z6814,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3324,Z7527,Z3324,Z3324⟩⟩,⟨⟨Z989,Z5012,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5832 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z6959,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R Z7737 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3926,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1163,Z5299,Z1163,Z1163⟩,⟨Z2032,(R Z6348 u64 64),Z2032,Z2032⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7264 u64 64) u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R Z5553 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2226 107),Z6694,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3047 u127 127),(R (R Z7384 u16 16) u80 80),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u109 Z663 109),Z4696,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1574,Z5738,Z1574,Z1574⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6852 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3415,(R Z7588 u94 94),Z3415,Z3415⟩⟩,⟨⟨Z1005,(R Z5032 u102 102),Z1005,Z1005⟩,⟨(R Z1780 u102 102),Z6014,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2628,(R Z6992 u94 94),Z2628,Z2628⟩,⟨Z3688,(R (R Z7781 u64 64) u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1216 22),Z5367,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2058 8),Z6440,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2871,(R (R Z7316 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4540,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1433,(R Z5578 u87 87),Z1433,Z1433⟩,⟨(R u43 Z2243 43),Z6743,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3096,Z7411,Z3096,Z3096⟩⟩,⟨⟨Z764,Z4941,Z764,Z764⟩,⟨(R u63 Z1590 63),Z5768,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R Z2483 u80 80),(R Z6883 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3498,Z7628,Z3498,Z3498⟩⟩,⟨⟨Z1032,Z5202,Z1032,Z1032⟩,⟨Z1850,Z6088,Z1850,Z1850⟩,⟨Z2665,(R Z7033 u64 64),Z2665,Z2665⟩,⟨Z3760,(R Z7811 u64 64),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7839 u64 64),(R u65 Z21 65)⟩,⟨Z1038,(R Z5224 u87 87),Z1038,Z1038⟩,⟨Z1862,Z6112,Z1862,Z1862⟩,⟨Z2673,(R (R Z7058 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1221 8),(R Z5374 u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2063,Z6477,Z2063,Z2063⟩,⟨Z2877,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z522 43),(R Z4558 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1442 90),Z5657,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2248 43),(R (R Z6769 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3103,(R Z7422 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z775 u80 80),Z4946,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1604,Z5775,Z1604,Z1604⟩,⟨(R u49 Z2496 49),(R Z6892 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,Z7646,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1099 22),Z5258,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1890,(R (R Z6248 u16 16) u80 80),Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z7109 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,Z4277,Z320,Z320⟩,⟨(R u90 Z1335 90),Z5408,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6582 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z579,Z4596,Z579,Z579⟩,⟨Z1459,(R Z5681 u102 102),Z1459,Z1459⟩,⟨(R u45 Z2299 45),Z6794,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3308,Z7475,Z3308,Z3308⟩⟩,⟨⟨Z941,Z4996,Z941,Z941⟩,⟨(R (R Z1651 u16 16) u64 64),Z5807,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2522,Z6932,Z2522,Z2522⟩,⟨Z3595,Z7674,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1115 22),Z5280,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1969,Z6302,Z1969,Z1969⟩,⟨Z2787,(R Z7157 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z366 8),(R Z4400 u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1361,(R Z5538 u87 87),Z1361,Z1361⟩,⟨(R u43 Z2210 43),Z6660,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3002 43),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z618,(R Z4636 u102 102),Z618,Z618⟩,⟨(R Z1513 u94 94),Z5714,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2323 109),Z6824,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7563 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z994,Z5017,Z994,Z994⟩,⟨Z1731,Z5854,Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z6966,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3656,(R Z7758 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z175,(R Z4068 u87 87),Z175,Z175⟩,⟨Z1201,(R Z5330 u87 87),Z1201,Z1201⟩,⟨Z2047,Z6386,Z2047,Z2047⟩,⟨Z2841,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4500,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1411,(R (R Z5560 u87 87) u102 102),Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3068,(R (R Z7392 u16 16) u80 80),Z3068,Z3068⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4923 u87 87),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u63 Z1579 63),(R Z5753 u102 102),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6858,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3434,(R Z7600 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z1016,Z5042,Z1016,Z1016⟩,⟨(R u43 Z1804 43),Z6044,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2647,(R Z7005 u94 94),Z2647,Z2647⟩,⟨Z3713,(R Z7787 u94 94),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7847 u64 64),(R u65 Z25 65)⟩,⟨(R u22 Z1044 22),(R Z5228 u87 87),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1869,Z6148,Z1869,Z1869⟩,⟨Z2677,(R (R Z7065 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z247,(R Z4224 u102 102),Z247,Z247⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5378,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2067 8),(R Z6492 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2881,(R (R Z7327 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z542 107),Z4566,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1447,Z5663,Z1447,Z1447⟩,⟨(R u43 Z2252 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7429,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4968 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1621 u127 127),Z5783,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2508 113),Z6905,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R Z7653 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1103 22),Z5263,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z1939 u102 102),(R (R (R Z6258 u16 16) u80 80) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u62 Z2745 62),(R Z7117 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z348 u72 72),Z4293,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1342 90),(R Z5523 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6590 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u62 Z2952 62),(R (R Z7345 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z589,Z4601,Z589,Z589⟩,⟨Z1468,Z5688,Z1468,Z1468⟩,⟨(R u45 Z2310 45),Z6802,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3312 u126 126) u127 127),(R Z7488 u64 64),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z970,Z5002,Z970,Z970⟩,⟨Z1669,(R Z5818 u102 102),Z1669,Z1669⟩,⟨(R u49 Z2527 49),(R Z6937 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3615,Z7682,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R Z5286 u102 102),Z1155,Z1155⟩,⟨(R Z2017 u47 47),(R Z6316 u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2801 63),(R (R Z7176 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4412 u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1381,(R Z5544 u87 87),Z1381,Z1381⟩,⟨(R u43 Z2216 43),Z6674,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7372 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4660,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1517 u94 94),Z5720,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),(R Z6839 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3393,Z7571,Z3393,Z3393⟩⟩,⟨⟨Z998,Z5023,Z998,Z998⟩,⟨Z1754,Z5972,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z6973 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,(R Z7768 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,⟨Z1206,Z5353,Z1206,Z1206⟩,⟨Z2051,Z6404,Z2051,Z2051⟩,⟨Z2853,(R (R Z7303 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z488 90),Z4515,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1420,(R Z5566 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2236 107),(R Z6722 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4929 u102 102),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1583,Z5757,Z1583,Z1583⟩,⟨(R (R Z2456 u47 47) u64 64),Z6867,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3460,(R Z7611 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1021,Z5048,Z1021,Z1021⟩,⟨(R u107 Z1819 107),Z6058,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z7018,Z2651,Z2651⟩,⟨Z3724,(R Z7792 u94 94),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z5232 u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1881,(R Z6166 u64 64),Z1881,Z1881⟩,⟨(R u49 Z2688 49),(R Z7073 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4238,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1254,Z5384,Z1254,Z1254⟩,⟨Z2081,(R Z6536 u94 94),Z2081,Z2081⟩,⟨Z2885,(R (R Z7332 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z551 107),Z4571,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1451 90),Z5667,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2272 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7448,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4972 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R Z5792 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3561,(R Z7657 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),Z5270,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1956,(R (R Z6266 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u62 Z2751 62),(R Z7139 u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4380 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1349 90),(R Z5528 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,(R (R Z6598 u64 64) u94 94),Z2177,Z2177⟩,⟨(R Z2970 u26 26),(R (R Z7355 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z605,Z4605,Z605,Z605⟩,⟨(R Z1488 u61 61),Z5698,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u109 Z2315 109),Z6811,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z7507,Z3317,Z3317⟩⟩,⟨⟨(R Z985 u87 87),Z5007,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5825 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),(R Z6945 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,(R (R Z7704 u64 64) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1160,Z5294,Z1160,Z1160⟩,⟨(R Z2022 u47 47),Z6334,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2816,Z7234,Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4480,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1385,(R Z5548 u87 87),Z1385,Z1385⟩,⟨(R u43 Z2223 43),(R Z6688 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3035 107),(R (R Z7379 u16 16) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4680,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R Z5727 u102 102),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u45 Z2331 45),(R Z6849 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,(R Z7577 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z1002,(R Z5029 u102 102),Z1002,Z1002⟩,⟨Z1772,(R Z5996 u94 94),Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z6978,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3683,(R Z7777 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4104,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1211 8),Z5359,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2055,Z6428,Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R (R Z7310 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4528,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1430,(R Z5573 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z6736,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3085,(R Z7402 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4933,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 Z1587 63),(R Z5763 u102 102),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6874,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3465,Z7618,Z3465,Z3465⟩⟩,⟨⟨Z1028,Z5197,Z1028,Z1028⟩,⟨Z1841,Z6074,Z1841,Z1841⟩,⟨Z2659,(R Z7026 u64 64),Z2659,Z2659⟩,⟨Z3756,Z7797,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R Z1094 u87 87),(R Z5250 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1886,(R (R Z6236 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z7092,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4265,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1283 90),(R Z5394 u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6572 u94 94),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2890,(R (R Z7336 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z558 107),Z4578,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1455 90),Z5673,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2276 107),Z6783,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7457 u94 94),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4976 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1636,Z5798,Z1636,Z1636⟩,⟨(R u113 Z2517 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3582,Z7667,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1111 22),Z5274,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1965,(R (R Z6286 u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7143 u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4388 u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5534 u87 87) u102 102),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2203,Z6630,Z2203,Z2203⟩,⟨(R u90 Z2988 90),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4626 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1506,Z5710,Z1506,Z1506⟩,⟨(R u109 Z2319 109),Z6819,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R Z7532 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z990,(R Z5013 u102 102),Z990,Z990⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5838,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),Z6961,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R (R Z7740 u64 64) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3946,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1164,Z5303,Z1164,Z1164⟩,⟨Z2038,Z6356,Z2038,Z2038⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7293 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z455,Z4493,Z455,Z455⟩,⟨Z1407,(R Z5554 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2227 107),(R Z6698 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,(R (R Z7385 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z664 109),Z4700,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,Z5739,Z1575,Z1575⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6853 u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3417,Z7593,Z3417,Z3417⟩⟩,⟨⟨Z1006,(R Z5033 u102 102),Z1006,Z1006⟩,⟨Z1781,(R Z6025 u64 64),Z1781,Z1781⟩,⟨Z2636,Z6997,Z2636,Z2636⟩,⟨Z3707,(R Z7782 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4192,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5368,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2059 8),(R Z6448 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2873,(R (R Z7317 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z503 78),Z4542,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1434 u26 26),(R Z5581 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2244 43),(R Z6747 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3097,(R Z7414 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z767,Z4942,Z767,Z767⟩,⟨(R u63 Z1591 63),Z5769,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R Z2484 u80 80),(R (R Z6885 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3500,(R Z7629 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1033,Z5203,Z1033,Z1033⟩,⟨Z1853,Z6092,Z1853,Z1853⟩,⟨Z2666,(R Z7036 u64 64),Z2666,Z2666⟩,⟨Z3761,(R Z7822 u64 64),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30405 ok30405)
