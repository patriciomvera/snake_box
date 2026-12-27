import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s39266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 8560145011103226118156) (lf 57349)) (node (lf 2080595979) (lf 819754092724666420) (lf 936856486981271620) (lf 2080595979)) (node (lf 1423169371576303644) (lf 7822257243650597011486) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 6241820749) (lf 17181696160) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 140749837598740) (lf 79791760533807327459983364)) (node (lf 15503515783) (lf 900799095143366672) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 7822257251347178405932) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 950363986925699122) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671497359) (lf 3416479) (lf 104464342941758) (lf 10671497359)) (node (lf 12819243151) (lf 954846689523728408) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 8265096210403906191418) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 7674512142180183867400) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 112163272884252) (lf 101166210711590) (lf 46731190542357)) (node (lf 134702322573477) (lf 837768490630152220) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 1004392886386851854) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056379) (lf 8781505937789120135176) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3326245) (lf 855771899660582926) (lf 1204363)) (node (lf 88521357615247) (lf 900819985864613942) (lf 140750642577476) (lf 88521357615247)) (node (lf 17114325179) (lf 900814488306286632) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 116009483468836) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3473749) (lf 765703206855852070) (lf 1138699)) (node (lf 10994736881380184383522) (lf 1008885487810969616) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 9371954890327439704108) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 14966784108) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398543) (lf 878301992559493136) (lf 140753864228980) (lf 44533509398543)) (node (lf 1071961176731369614) (lf 7379517368183718068248) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388905489) (lf 950340894362599432) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753059315888) (lf 6125057697579801018376) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 954846693886673028) (lf 878300893987373086) (lf 882806693443436586) (lf 954846693886673028)) (node (lf 11437512780695877238806) (lf 927843783054671900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 1071979316391034894) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 6493893502061884063756) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 1153029266276384782) (lf 4630814725)) (node (lf 1008894837821472912) (lf 954870335869190202) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412161093) (lf 1144014369366392872) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 116009617686566) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3228003) (lf 882798996190953514) (lf 42334217707533)) (node (lf 24741897609229) (lf 7822239221555506102288) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 9371864822732938641460) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 116011630952516) (lf 15638257865) (lf 15638257865))) (node (node (lf 114909770817679) (lf 837753098071392280) (lf 7010555471708161441828) (lf 114909770817679)) (node (lf 92484965266054652776169490) (lf 9371954879332323426328) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14027432081) (lf 936823495659749384) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 747672312182259720) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 801737497943359536) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 1008922871206674460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 1044951121959649300) (lf 14564270233) (lf 14564270233)) (node (lf 2105569) (lf 87970326347788) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764852231) (lf 3326269) (lf 6567779561946705330196) (lf 4764852231)) (node (lf 99517413499013) (lf 1008922877850550356) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 6862999537914772619308) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1071972721200316458) (lf 1892515) (lf 1892515))) (node (node (lf 918813498284261508) (lf 3482023) (lf 855781796473192498) (lf 918813498284261508)) (node (lf 97318390292621) (lf 918817891967795224) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9371864823832450269238) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639370194458083372) (lf 6124949611188743929864) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1204243) (lf 94560953065500) (lf 1153029267752779812) (lf 1204243)) (node (lf 8929061900174174208146) (lf 109955994943516) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510330671253) (lf 1004399483322499084) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 1153018270757289992) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 123156241842216) (lf 8560226095687728234544) (lf 101715094446217)) (node (lf 105015911211163) (lf 7822194193255813709854) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 122607493185586) (lf 2056413) (lf 2056413)) (node (lf 3326221) (lf 765688909715030028) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 936825695555420172) (lf 90119)) (node (lf 12550660251) (lf 918841538447507508) (lf 114361558204496) (lf 12550660251)) (node (lf 8523341883) (lf 7600959365160463040542) (lf 8523341883) (lf 8523341883)) (node (lf 15101305037) (lf 1004396186398179364) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3375437) (lf 765702107344224292) (lf 110510650499207)) (node (lf 57727112241189) (lf 1008885487810871312) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 7600959372857044434988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 1071972721737187378) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 3441023) (lf 1044942876427747396) (lf 113810124955787)) (node (lf 11476983951) (lf 6862963498122637312024) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 8265096218100487585864) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248936145) (lf 747685508200841224) (lf 17248936145) (lf 17248936145))) (node (node (lf 83417800140907063963435012) (lf 123151745048604) (lf 1044926380263669798) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 954862082686615580) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 1004396184921784334) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 882780301003620360) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3260711) (lf 140748226936846) (lf 1597587)) (node (lf 8191210140627843104918) (lf 954870335600754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 1144008871808172072) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 140751649669156) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9597722763) (lf 3391835) (lf 855775199403425830) (lf 9597722763)) (node (lf 12550774955) (lf 7379472327789397770256) (lf 12550774955) (lf 12550774955)) (node (lf 128107668906121) (lf 8264961099116549947444) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 134155385372788) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398537) (lf 900827137522073616) (lf 7674593222366639472676) (lf 44533509398537)) (node (lf 3288703017) (lf 7379535382582227583000) (lf 3288703017) (lf 3288703017)) (node (lf 114912858317001) (lf 950350789967396872) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986896947) (lf 7010501413119470108680) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 878301993499017246) (lf 7674728333653995716650) (lf 1237015)) (node (lf 101717107957911) (lf 918844280247222300) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 122606285127700) (lf 5973385241) (lf 5973385241)) (node (lf 115457101795695841518534718) (lf 6493920523659648335884) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 747685509006147604) (lf 13221568645)) (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 954865381221548072) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 140752454991910) (lf 942183) (lf 942183))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 140748898172970) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 9371783738148436525072) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 9371954894725486215220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 116012436258896) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773261) (lf 918841536568459288) (lf 792723701618835492) (lf 97317584773261)) (node (lf 102816619602099) (lf 819741997224149020) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101206673) (lf 116007604420616) (lf 15101206673) (lf 15101206673)) (node (lf 16443547861) (lf 828755799051681800) (lf 16443547861) (lf 16443547861))) (node (node (lf 13745439023113) (lf 94562496643112) (lf 1044936280431722544) (lf 13745439023113)) (node (lf 101717040857240) (lf 810734797835272222) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007709) (lf 1098994317488193556) (lf 1007709) (lf 1007709)) (node (lf 3252619) (lf 828752500785184780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 6494001592850987663380) (lf 11208302727)) (node (lf 1026919682631049378) (lf 684626310076760080) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893181639) (lf 8264952087519248678956) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 116010826203184) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 3277173) (lf 1098976176351641650) (lf 918828891648401540)) (node (lf 96768634470564) (lf 1143997876691763224) (lf 96768634470564) (lf 96768634470564)) (node (lf 121509793800333) (lf 9371900852629469298742) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648386740300103782) (lf 7674476113383164837896) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 3422740499) (lf 98966985670684) (lf 1044925280752042020) (lf 3422740499)) (node (lf 3557187605) (lf 123151745089564) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406036) (lf 1004407179904008204) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825560) (lf 801715507710803976) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119309428072601) (lf 878301994438541356) (lf 8781695110963702595632) (lf 119309428072601)) (node (lf 855786745484361882) (lf 6862999530218191224862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826971) (lf 116011228725310) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 7231916387398939181068) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 1098955282677858316) (lf 1138821)) (node (lf 1946329101) (lf 1008913530995081268) (lf 7674728344649111994430) (lf 1946329101)) (node (lf 34638576148511) (lf 9371864810638310735902) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810637) (lf 116010826104868) (lf 1810637) (lf 1810637))) (node (node (lf 110511187370117) (lf 3359055) (lf 855774099891798052) (lf 110511187370117)) (node (lf 26940786647049) (lf 7822131135164449013776) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 7600977387255553949740) (lf 128106595147973) (lf 128106595147973)) (node (lf 1099005867796758692) (lf 107764488233028) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13892837519) (lf 107212987195422) (lf 114359947591760) (lf 13892837519)) (node (lf 16040419471) (lf 9371720692151699734552) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 8265096220299510841420) (lf 1712209) (lf 1712209)) (node (lf 17248886961) (lf 101165808287752) (lf 17248886961) (lf 17248886961))) (node (node (lf 99516071190675) (lf 139648916504604) (lf 828759099868315690) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 900819985864507420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728663) (lf 116010825924622) (lf 1728663) (lf 1728663)) (node (lf 140754267570396) (lf 8781587002582412951560) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 8560036925811680657422) (lf 1409359877)) (node (lf 88521357598865) (lf 1008913531129298998) (lf 88521357598865) (lf 88521357598865)) (node (lf 21475344432) (lf 954862082686615592) (lf 21475344432) (lf 21475344432)) (node (lf 123709622460577) (lf 950357389050527782) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476787339) (lf 3408225) (lf 91270203408422) (lf 11476787339)) (node (lf 15772115115) (lf 8264916043329066860560) (lf 15772115115) (lf 15772115115)) (node (lf 8560262138234951729288) (lf 7600896326860307644468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1044951124778221630) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605750792) (lf 107212584484888) (lf 6494019616045590200356) (lf 10035389090457605750792)) (node (lf 1369121227708629008) (lf 8264979098121896673304) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858284177) (lf 950357387037261832) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 1153011673687425032) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563207) (lf 878304192522305566) (lf 8560226092389193351210) (lf 2080563207)) (node (lf 101717107859607) (lf 1144024264971190300) (lf 101717107859607) (lf 101717107859607)) (node (lf 729161) (lf 1004399483859370004) (lf 729161) (lf 729161)) (node (lf 9445881521099734106334) (lf 747685508469276684) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 101165808386068) (lf 11074183301)) (node (lf 1400995) (lf 927851487487967304) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 1008916274136809512) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 116010826154026) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 3244397) (lf 882802294725836848) (lf 95117487743115)) (node (lf 3288702989) (lf 9371900831738748370960) (lf 3288702989) (lf 3288702989)) (node (lf 44535388872717) (lf 7822257256844736544822) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 140753059438696) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817673) (lf 1144003925751349272) (lf 1153019372147982372) (lf 114909770817673)) (node (lf 133603213615283) (lf 927828389891653660) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 1004384090159480844) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 765686710691774472) (lf 2023543) (lf 2023543))) (node (node (lf 1261056275853262856) (lf 102258474024995) (lf 7231979457584931782704) (lf 1261056275853262856)) (node (lf 1531963) (lf 1008893184392364062) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 122606553661476) (lf 679963) (lf 679963)) (node (lf 3350935) (lf 1153011673955860492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 792714905525813268) (lf 11208417415)) (node (lf 1368103) (lf 6862873421732043227152) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 7527091331768779194412) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 1004417077924724784) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789794827) (lf 3408249) (lf 114361558630480) (lf 43432789794827)) (node (lf 96768634421388) (lf 6862900447727854010392) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989769868) (lf 8265042167208377647162) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1958123) (lf 720654014831771656) (lf 1958123) (lf 1958123))) (node (node (lf 12013723795) (lf 102258473984028) (lf 828759099599880230) (lf 12013723795)) (node (lf 3557072917) (lf 837764092583575580) (lf 3557072917) (lf 3557072917)) (node (lf 974937) (lf 1071979316256817164) (lf 974937) (lf 974937)) (node (lf 206715971502168) (lf 1044936277747367944) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 7969822190145161576596) (lf 918841537910636588) (lf 1098979476094484530) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 6863008537417445982238) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 116012436684880) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 9002803818478277361676) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 765699907113009166) (lf 1138823)) (node (lf 10551960982613777399830) (lf 837769597188259894) (lf 1153035866567475262) (lf 10551960982613777399830)) (node (lf 12819325111) (lf 9371954882630858309662) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 950367284521107492) (lf 778271) (lf 778271))) (node (node (lf 900799099506311300) (lf 3539279) (lf 90170691780644) (lf 900799099506311300)) (node (lf 10920940892388331929636) (lf 900799095143464976) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107132035269) (lf 8265069181109560524844) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 122609506648144) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854093) (lf 89619861569552) (lf 1099005863165591656) (lf 26939175854093)) (node (lf 16040583311) (lf 7822230218754297856024) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412361) (lf 9371954909019137376334) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753462165680) (lf 87970057912328) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 117108257235077) (lf 774706001822973982) (lf 792727000153718826) (lf 117108257235077)) (node (lf 34638307680295) (lf 1008906378532012060) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 1004417075643023374) (lf 2023623) (lf 2023623)) (node (lf 16779215068) (lf 9003056017858387312648) (lf 16779215068) (lf 16779215068)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 855785093800116238) (lf 2483134469)) (node (lf 88521290481808) (lf 900827140340645946) (lf 88521290481808) (lf 88521290481808)) (node (lf 1614019) (lf 900819985864507432) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 1004407181648838694) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1155085) (lf 3514795) (lf 792727003643379754) (lf 1155085)) (node (lf 3288703019) (lf 7527082309176361648144) (lf 3288703019) (lf 3288703019)) (node (lf 5302231115) (lf 7822320306140008218676) (lf 5302231115) (lf 5302231115)) (node (lf 7047258185) (lf 1071979319612260414) (lf 7047258185) (lf 7047258185))) (node (node (lf 97316511015053) (lf 878296495538143256) (lf 765702103854563364) (lf 97316511015053)) (node (lf 11879686289) (lf 9371846792941266337816) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 1004407179635572744) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 828753600028393480) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 1071950177185398826) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 1144026463994478620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 950363984912433172) (lf 14564368585) (lf 14564368585)) (node (lf 9408965512754617893054) (lf 101165808320524) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3178813) (lf 87970863218708) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 954876383787122766) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 1008922871206674472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 950373881993625642) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3162479) (lf 1071953479075741744) (lf 112709673787525)) (node (lf 7315234853) (lf 810731499300290584) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 8265042165009354391606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639370194860933164) (lf 1099009165123027054) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7674638247921714299016) (lf 2684641308) (lf 101166076493860) (lf 7674638247921714299016)) (node (lf 133602945163411) (lf 94560953106460) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 1004393985764278284) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 7674638242969750470664) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462601) (lf 112163272884264) (lf 8560172052492199690288) (lf 101715094462601)) (node (lf 3959840795) (lf 6862963501421172195358) (lf 3959840795) (lf 3959840795)) (node (lf 104576584825608356753915930) (lf 122606956314666) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 6494019602851450667020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 882806691967041556) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 774698303697944592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 9371765739143089799212) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1071979318672736304) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3506553) (lf 134152767930484) (lf 87420906365067)) (node (lf 16040468651) (lf 774702701744554008) (lf 16040468651) (lf 16040468651)) (node (lf 61028331806735) (lf 9371864826031473524794) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718415) (lf 7674485120582419595272) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944596496403) (lf 109955994902556) (lf 1153018272770555942) (lf 15944596496403)) (node (lf 101716973740197) (lf 954857684640038940) (lf 101716973740197) (lf 101716973740197)) (node (lf 778263) (lf 950340894765252622) (lf 778263) (lf 778263)) (node (lf 8523833403) (lf 7231979435594699227144) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 1008913530458210348) (lf 936853188446388286) (lf 1269787)) (node (lf 483357) (lf 9371765731446508404766) (lf 483357) (lf 483357)) (node (lf 1810525) (lf 14966587500) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 936849886958714892) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 855760902262603788) (lf 90117)) (node (lf 3959676955) (lf 878301994975412276) (lf 1044942878038360132) (lf 3959676955)) (node (lf 1564735) (lf 8264979101420431556638) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 950350791846445092) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 1153029266679037972) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 918813493921284112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 8264979109117012951084) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 950367285460631602) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124972175) (lf 3359103) (lf 1071961175657136190) (lf 113810124972175)) (node (lf 16040583345) (lf 1008889885857480728) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 9371900854828492554298) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248936169) (lf 8559955857719852957704) (lf 17248936169) (lf 17248936169))) (node (node (lf 46732801155093) (lf 113262784528412) (lf 8560172046994641551398) (lf 46732801155093)) (node (lf 134702322573461) (lf 900818886352863260) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 950350790370050062) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 1153025967338799112) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335435) (lf 3162407) (lf 936836692953399310) (lf 1335435)) (node (lf 105014166282395) (lf 900827140072210486) (lf 140751447883856) (lf 105014166282395)) (node (lf 140200551866527) (lf 918828887084204072) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 122606553235492) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3539285) (lf 792724804620124198) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 6641602564839673528336) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 6863008549512073887796) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 130856045183086) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175837705) (lf 837748699420712976) (lf 6272640672762163413028) (lf 26939175837705)) (node (lf 1071961176731336846) (lf 7822239225953552613400) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395921) (lf 122606285029384) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 6272631650169745866760) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813074) (lf 819741997224189982) (lf 101166479147050) (lf 954862087250813074)) (node (lf 11437512784544503480342) (lf 954865381221548060) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 1099000914155307022) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 828740406157099020) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 1153049057485979662) (lf 9463472261)) (node (lf 123156108083344) (lf 1008908577555300387) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 900822184887795752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1071972720931880998) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3260771) (lf 1044928582776586282) (lf 42334217805837)) (node (lf 59926403964965) (lf 8264961079325340647440) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 7822347327737772490804) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 122608700719172) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520417976457) (lf 878304192119652376) (lf 7231916400593078714404) (lf 88520417976457)) (node (lf 92487031319406406334308386) (lf 86864103194652) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15101206729) (lf 1004417075240370184) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 9002758780282980319240) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282224791) (lf 1144021518340046878) (lf 855785096081817648) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 1144030862041055260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627771322520) (lf 116008409726996) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3187075) (lf 140748226920460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 828752501322055700) (lf 4765048839)) (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 7379508371979579588652) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1098994318964588586) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 936846589766008882) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 927825091356753944) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 7822347328837284118582) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 94568939094044) (lf 8560226089090658467876) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 112155286634524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 116010825908236) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 828760197098258440) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007061) (lf 123158389325864) (lf 936845486764720176) (lf 119309428007061)) (node (lf 138001528610987) (lf 8264916051025648255006) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 14161477792) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 6567833600744187363340) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 1153035863212032012) (lf 155655)) (node (lf 12550627475) (lf 927848737702264884) (lf 1071971072872398928) (lf 12550627475)) (node (lf 4228309023) (lf 8265042151815214858270) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 950356289404665892) (lf 1843421) (lf 1843421))) (node (node (lf 110511187370119) (lf 3391821) (lf 792723705108496420) (lf 110511187370119)) (node (lf 26940786663433) (lf 1143993478645252112) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 7822320301741961707564) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 1071979318806954034) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892706443) (lf 3473791) (lf 107762877825092) (lf 13892706443)) (node (lf 16040419495) (lf 7379472332187444281368) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 9371900862525073948744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248936113) (lf 765699906710355976) (lf 17248936113) (lf 17248936113))) (node (node (lf 83418980840614172431630340) (lf 123156241842204) (lf 9003056034351061729318) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1008905279020367900) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 1004399483456716814) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 1153029265873731592) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 6272631653468280750094) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 1008906378532012067) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 819754091852234792) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 140752454975524) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10403029131) (lf 3539291) (lf 882796797167697958) (lf 10403029131)) (node (lf 11611234443) (lf 7527046280379342618640) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 9371765743541136310324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 17181597880) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035244958226898321416) (lf 927848735286345744) (lf 8560036937906308562980) (lf 10035244958226898321416)) (node (lf 26941055115281) (lf 7527109335172172431384) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448525) (lf 1004393985495842824) (lf 14027448525) (lf 14027448525)) (node (lf 8255332403) (lf 7674584199774221926408) (lf 8255332403) (lf 8255332403))) (node (node (lf 2080579607) (lf 837756396002107422) (lf 8560172049193664806954) (lf 2080579607)) (node (lf 135802102669491) (lf 927851479636181020) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 950349691261059092) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953199) (lf 666609717912698892) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 765699907515662356) (lf 10000375941)) (node (lf 417827) (lf 1144016570873266234) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 1008908577555300392) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 950356289807319082) (lf 942187) (lf 942187))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 801737501433020464) (lf 81000834017453136398098442)) (node (lf 3288703013) (lf 7527172381168909221904) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 7379535399074901999670) (lf 1679437) (lf 1679437)) (node (lf 8255299691) (lf 1071972723750453328) (lf 8255299691) (lf 8255299691))) (node (node (lf 114909770817677) (lf 927848735823216664) (lf 1153018272636338212) (lf 114909770817677)) (node (lf 100617462112403) (lf 837756396002066460) (lf 100617462112403) (lf 100617462112403)) (node (lf 8265082710607389065360) (lf 122604674187272) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443547829) (lf 7231889363602151653384) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261021641035644936) (lf 107213926793256) (lf 101166881800240) (lf 1261021641035644936)) (node (lf 101717040857240) (lf 819741997224230942) (lf 101717040857240) (lf 101717040857240)) (node (lf 761883) (lf 140751649538068) (lf 761883) (lf 761883)) (node (lf 3285391) (lf 7010501415318493364236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 8560036929110215540756) (lf 13355786375)) (node (lf 1026915284114751620) (lf 5829855753602429288464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 9371756731943835041836) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 122607895969840) (lf 1597603) (lf 1597603))) (node (node (lf 1171471) (lf 3309941) (lf 140749435043890) (lf 1171471)) (node (lf 792728653582860428) (lf 711652306692849688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 9371954895824997842998) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648378493627318350) (lf 8559919828922833928200) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10134659219) (lf 107214463729692) (lf 1153049058962374692) (lf 10134659219)) (node (lf 7852171315) (lf 139646432772124) (lf 7852171315) (lf 7852171315)) (node (lf 9002984002601856041108) (lf 1004410478438940684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716105818216) (lf 855785093397463048) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 119309428007049) (lf 837764092583575587) (lf 1153049059767681072) (lf 119309428007049)) (node (lf 1126004372998078634) (lf 7822230222052832739358) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 122608298491966) (lf 1728715) (lf 1728715)) (node (lf 3440913) (lf 7674638245168773726220) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 140746884481036) (lf 1204357)) (node (lf 10478164980977407000588) (lf 1144013272338382900) (lf 8560172060188781084734) (lf 10478164980977407000588)) (node (lf 69823216705591) (lf 8265069173412979130398) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 122607895871524) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3408207) (lf 882795697656070180) (lf 110511187435657)) (node (lf 57727649128485) (lf 8264852992934283558928) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 7822338316140471222316) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 116011631575108) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 107214866432035) (lf 140751448309840) (lf 7600770206283894702214)) (node (lf 12819161231) (lf 6715425574329711493144) (lf 12819161231) (lf 12819161231)) (node (lf 44535523156041) (lf 9371900864724097204300) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638077617) (lf 855771899257929736) (lf 15638077617) (lf 15638077617))) (node (node (lf 117108257235091) (lf 139651063988252) (lf 7231916403891613597738) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 918834384642424860) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 122607895691278) (lf 1827015) (lf 1827015)) (node (lf 17181917428) (lf 9002947931467330224136) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 765690009226657806) (lf 2483101701)) (node (lf 123705863954585) (lf 1144021519950659638) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 1008905279020367912) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 116010826121254) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476885643) (lf 3440993) (lf 1071947981517602854) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 9371720687753653223440) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 7822257255745224917044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1044957721847988286) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605734408) (lf 711652306357305368) (lf 828755800930730020) (lf 10035389090457605734408)) (node (lf 11879686289) (lf 9371783742546483036184) (lf 11879686289) (lf 11879686289)) (node (lf 15101206735) (lf 116010825875464) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 6272640657369000624136) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 936842188229836842) (lf 3691241495)) (node (lf 135802102669479) (lf 927853678659469340) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 950357387842568212) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 765699906978791436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 855771900063236116) (lf 13221666949)) (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 954875276826345512) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 122607895920682) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787531) (lf 3260781) (lf 936845490254381104) (lf 112709673787531)) (node (lf 7315267629) (lf 9371954874934276915216) (lf 7315267629) (lf 7315267629)) (node (lf 59928820162573) (lf 8264979114614571089974) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 134155384815724) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844690577) (lf 1144021517937393688) (lf 855785095276511268) (lf 114910844690577)) (node (lf 133602810945683) (lf 954849988058529820) (lf 133602810945683) (lf 133602810945683)) (node (lf 1990867) (lf 116009215295500) (lf 1990867) (lf 1990867)) (node (lf 1040503) (lf 828759097586614280) (lf 1040503) (lf 1040503))) (node (node (lf 1261056275853246472) (lf 102259078152232) (lf 8560145030894435418160) (lf 1261056275853246472)) (node (lf 4228341811) (lf 1144001175226744862) (lf 4228341811) (lf 4228341811)) (node (lf 1007691) (lf 116009618112550) (lf 1007691) (lf 1007691)) (node (lf 3547567) (lf 6494001588452941152268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 828760197903564820) (lf 13356032135)) (node (lf 10846928731713944436742) (lf 7822104113566684741648) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503777927) (lf 7600878308063751618604) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 1044957720908464176) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789794823) (lf 3424633) (lf 127555698163816) (lf 43432789794823)) (node (lf 11879669927) (lf 7822131139562495524888) (lf 11879669927) (lf 11879669927)) (node (lf 990904631520952460) (lf 9371846811632964010042) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 6124958618387998687240) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 102265520603164) (lf 7231916401692590342182) (lf 12013756563)) (node (lf 7852171301) (lf 900814488306286620) (lf 7852171301) (lf 7852171301)) (node (lf 729111) (lf 1099000914021089292) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 101164197445640) (lf 2056315) (lf 2056315))) (node (node (lf 7969822186296669536392) (lf 927848737165393964) (lf 1153025970157371442) (lf 7969822186296669536392)) (node (lf 9224227823600260169882) (lf 7527091324072197799966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 122609506451536) (lf 1663131) (lf 1663131)) (node (lf 3227925) (lf 1153018271025725452) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 792721504877281294) (lf 1204359)) (node (lf 10551960982613777399822) (lf 837769590745808950) (lf 1044939574403203134) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 810742494416699432) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 950373881590972452) (lf 1843423) (lf 1843423))) (node (node (lf 900803497552822404) (lf 3244369) (lf 1071946882005975076) (lf 900803497552822404)) (node (lf 10920940888539839889416) (lf 918813493921382416) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912455598217) (lf 9371873825534146887724) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 127557510299752) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 107212047613968) (lf 140753058922600) (lf 44531361898509)) (node (lf 855780697633505422) (lf 8264952076524132401176) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523123217) (lf 9371954912317672259668) (lf 44535523123217) (lf 44535523123217)) (node (lf 130857454665904) (lf 1071944681372106760) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 117110136316053) (lf 878296495940796446) (lf 9002803834970951778346) (lf 117110136316053)) (node (lf 11437260579116744491030) (lf 1144014369366392860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1630359) (lf 1044951121556996110) (lf 1630359) (lf 1630359)) (node (lf 17181868252) (lf 1153049057083326472) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 882806691564388366) (lf 4630618117)) (node (lf 1008894837821472912) (lf 918841538850160698) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630403) (lf 918834384642424872) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191840) (lf 950367284655325222) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 15944059559941) (lf 3539297) (lf 801734202898137130) (lf 15944059559941)) (node (lf 26941055131661) (lf 7822230214356251344912) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181279307) (lf 8265042163909842763828) (lf 7181279307) (lf 7181279307)) (node (lf 7047258153) (lf 140752455188542) (lf 7047258153) (lf 7047258153))) (node (node (lf 88520417992841) (lf 878301993096364056) (lf 8781415881189735350308) (lf 88520417992841)) (node (lf 1466419) (lf 7822338305145354944536) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 950367282642059272) (lf 14027432137) (lf 14027432137)) (node (lf 7852679253) (lf 7231871349203642138632) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282175639) (lf 1008893184392323102) (lf 1098971775352274986) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 954876376337989660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1004407180440879124) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 855771899526365196) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1006706695) (lf 3195197) (lf 1071944682177413140) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 1008919579315667022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1144030862041055272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 1044951123436044330) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 3211631) (lf 1098975076840013872) (lf 112711552868493)) (node (lf 59926403915789) (lf 819738698689249304) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 9371846809433940754486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 140753864745076) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638256168252850316) (lf 10939072540) (lf 1098979475154960420) (lf 7674638256168252850316)) (node (lf 6863008549520194945170) (lf 98959536488476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632900) (lf 950352989259120652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 8560081958509419560968) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954912905) (lf 113260637044776) (lf 882802291236175920) (lf 88520954912905)) (node (lf 8254873651) (lf 7379472335485979164702) (lf 8254873651) (lf 8254873651)) (node (lf 1827037) (lf 116010289201200) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 828755799320117260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 936849887495585812) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 810727101253779472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 7379535393577343860780) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 140752455073840) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3539321) (lf 17181376672) (lf 9731956875)) (node (lf 12819243175) (lf 810731499300388888) (lf 12819243175) (lf 12819243175)) (node (lf 61028197556295) (lf 7822347331036307374138) (lf 61028197556295) (lf 61028197556295)) (node (lf 2089199) (lf 8559928836122088685576) (lf 2089199) (lf 2089199))) (node (node (lf 46730922074131) (lf 109962102112284) (lf 855785095410728998) (lf 46730922074131)) (node (lf 101716973740181) (lf 1008900880973791260) (lf 101716973740181) (lf 101716973740181)) (node (lf 974919) (lf 1004384090293698574) (lf 974919) (lf 974919)) (node (lf 2089211) (lf 7674701293364533772296) (lf 2089211) (lf 2089211))) (node (node (lf 2080612379) (lf 1144008874291871788) (lf 1044939579503476798) (lf 2080612379)) (node (lf 434221) (lf 7379535385880762466334) (lf 434221) (lf 434221)) (node (lf 6510321749) (lf 130856044986478) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 1044936278015803404) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 882782500026875916) (lf 155653)) (node (lf 10671579283) (lf 900818892459933748) (lf 107764488437828) (lf 10671579283)) (node (lf 4228341815) (lf 9371783745845017919518) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1004393987374891044) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 1153035863748902932) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 927820693310242832) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 9371783753541599313964) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 1044951123972915250) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892722831) (lf 3383707) (lf 1098982773421408318) (lf 13892722831)) (node (lf 16040468623) (lf 1143997876691861528) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644899552838074382) (lf 9371954898024021098554) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927441) (lf 1153002877594271752) (lf 16040927441) (lf 16040927441))) (node (node (lf 46731190509573) (lf 116559171977244) (lf 1153029267886997542) (lf 46731190509573)) (node (lf 101716973625493) (lf 918833285130780700) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827033) (lf 1004393985898496014) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 7674728314962298044424) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597579) (lf 3211559) (lf 87970460565518) (lf 1597579)) (node (lf 105014166282383) (lf 918841538581725238) (lf 140753058496616) (lf 105014166282383)) (node (lf 12819292319) (lf 954857684640038952) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1071972720797663268) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 3359063) (lf 801732003874881574) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 6715389541134645952528) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311039013001) (lf 7379517383576880857140) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 130856850489454) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 837748700024881168) (lf 6494001601647080685604) (lf 44531361882121)) (node (lf 1071961176328683662) (lf 8264961083723387158552) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750363153) (lf 950349690455752712) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255348851) (lf 6493992579054663139336) (lf 8255348851) (lf 8255348851))) (node (node (lf 954862087049461892) (lf 819744752982736926) (lf 855777394937020458) (lf 954862087049461892)) (node (lf 105015777091763) (lf 1008908577555300380) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385289) (lf 140752454795278) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 7674485122781442850828) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 140747018698766) (lf 10000343173)) (node (lf 303139) (lf 1008908582051905594) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 918836583665713192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1071979318001647654) (lf 942181) (lf 942181))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 93469226663978) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 7822257235954015617040) (lf 3020251149) (lf 3020251149)) (node (lf 15772278987) (lf 8265096207105371308084) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542600) (lf 140751649931332) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316510998665) (lf 900803493189935128) (lf 7674638258362913259556) (lf 97316510998665)) (node (lf 92487031319405306755432466) (lf 774706000279355420) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085524113) (lf 1044951121154342920) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 1153012773199069192) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 94560953106467) (lf 882806693846089776) (lf 12282159239)) (node (lf 101717107974297) (lf 1144037459110920220) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 122605479493652) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 6272631652368769122316) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9002749779680795328532) (lf 9597689991)) (node (lf 125906229436549) (lf 1144037461594194016) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528711) (lf 7600869300864496861228) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 140751649718314) (lf 1925315) (lf 1925315))) (node (node (lf 918828891648401546) (lf 3195253) (lf 1044932980823097394) (lf 918828891648401546)) (node (lf 97318390243469) (lf 954846689523630104) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8265069186607118663734) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 828739306377019400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 94562496643100) (lf 936838889694953508) (lf 1812111379)) (node (lf 1482805) (lf 113254932480028) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 122607895674892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365750) (lf 7674647250169005228040) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715631349897) (lf 139651063988264) (lf 1153035865627951152) (lf 101715631349897)) (node (lf 102816351084699) (lf 9371720695450234617886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 12349341791) (lf 1827019) (lf 1827019)) (node (lf 3293455) (lf 828759097855049740) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 1044912086612508684) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 1008905279020367907) (lf 140753059119208) (lf 12550627467)) (node (lf 8523341879) (lf 7822338308443889827870) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 1004399484933111844) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432581) (lf 3440973) (lf 801730904363253796) (lf 84122371432581)) (node (lf 57727649128487) (lf 6346391609265000529936) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 8265042159511796252716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 116011228921918) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480967) (lf 3506559) (lf 140750643003460) (lf 10671480967)) (node (lf 12819193999) (lf 7822194189957278826520) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 9371954905720602493000) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040730801) (lf 792721504474628104) (lf 16040730801) (lf 16040730801))) (node (node (lf 83418980840616371454885892) (lf 123151745310748) (lf 1153049059096592422) (lf 83418980840616371454885892)) (node (lf 828761849185206420) (lf 1144013269854748700) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728711) (lf 950357387439915022) (lf 1728711) (lf 1728711)) (node (lf 17249034485) (lf 8560226073697495678984) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 1089541) (lf 3424553) (lf 738668411462385678) (lf 1089541)) (node (lf 8191210140627843072142) (lf 1008906383028650038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1144019321196298398) (lf 837768490630152232) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457315920) (lf 950352991003951142) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476770955) (lf 3318163) (lf 936839992696242214) (lf 11476770955)) (node (lf 15772000427) (lf 7600833256674315042832) (lf 15772000427) (lf 15772000427)) (node (lf 7969930299079227113608) (lf 7379535397975390371892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 17181696184) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389073414974177288) (lf 1008913528579162128) (lf 747687705345048612) (lf 10035389073414974177288)) (node (lf 3288702993) (lf 7600896311467144855576) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 950352988990685192) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577896691) (lf 8560027915313891016712) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 837759151492251678) (lf 882798992701292586) (lf 3691192343)) (node (lf 105015777091751) (lf 954873077803057180) (lf 105015777091751) (lf 105015777091751)) (node (lf 794713) (lf 950350790772703252) (lf 794713) (lf 794713)) (node (lf 141304358953151) (lf 1153002877862707212) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 792721505279934484) (lf 11074117765)) (node (lf 1351843) (lf 1144021520219095098) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1144016568389681192) (lf 112713432342661) (lf 112713432342661)) (node (lf 942147) (lf 1004399485335765034) (lf 942147) (lf 942147))) (node (node (lf 81000834017453136196747268) (lf 3178861) (lf 101166882226224) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 7822320286348798918672) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 7527109351664846848054) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 140752455336016) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559501) (lf 1008895936929988632) (lf 828760198977306660) (lf 114910844559501)) (node (lf 133602945179827) (lf 900806791724777500) (lf 133602945179827) (lf 133602945179827)) (node (lf 696403) (lf 140752454746120) (lf 696403) (lf 696403)) (node (lf 16443416757) (lf 7674611221371986198536) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261056275853262868) (lf 100059182333987) (lf 1071957878195994672) (lf 1261056275853262868)) (node (lf 12416630936) (lf 837756396002148382) (lf 12416630936) (lf 12416630936)) (node (lf 680011) (lf 140752454844436) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 7674584201973245181964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 1153014973027663892) (lf 10134610055)) (node (lf 1026919682161262724) (lf 6346364587667236257808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512007) (lf 6863008545114027376684) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1004407182319927344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 3252619) (lf 104465953980478) (lf 17043571204107)) (node (lf 96768634470540) (lf 6346391613663047041048) (lf 96768634470540) (lf 96768634470540)) (node (lf 8117504253868195217548) (lf 7527172404258653405242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740300103758) (lf 630578721870413832) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10403094675) (lf 100066497314844) (lf 1071946878650515492) (lf 10403094675)) (node (lf 64324987412517) (lf 810742494416699420) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1044957718492545036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105818200) (lf 882806691161735176) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 6789122479188201341064) (lf 837764093187670060) (lf 1098975073887158320) (lf 6789122479188201341064)) (node (lf 1126004372998078618) (lf 8264952079822667284510) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 116011631378500) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 8560081960708442816524) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 738678309348737038) (lf 1335429)) (node (lf 1302559) (lf 1144021519816441908) (lf 1153029269497610302) (lf 1302559)) (node (lf 69823216705567) (lf 8265096195010743402526) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 950363985986175012) (lf 778319) (lf 778319))) (node (node (lf 684626317392527492) (lf 3440975) (lf 936838893184614436) (lf 684626317392527492)) (node (lf 57727112224777) (lf 774698303698042896) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 8265060173910305767468) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 122608701341764) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 113262784528419) (lf 127554087125096) (lf 1187857)) (node (lf 16040583335) (lf 6862999526919656341528) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412365) (lf 9371954907919625748556) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248690353) (lf 936836692550746120) (lf 17248690353) (lf 17248690353))) (node (node (lf 117110136283283) (lf 107212987236382) (lf 7674638261661448142890) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 927841584031383580) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023647) (lf 950363984509779982) (lf 2023647) (lf 2023647)) (node (lf 140754267570396) (lf 1153035862943596552) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 828759097989267470) (lf 4630585349)) (node (lf 123705863954577) (lf 900822184887795747) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 1144013269854748712) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 122607895887910) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624500363) (lf 3473761) (lf 1098969579281874982) (lf 13624500363)) (node (lf 1417261) (lf 6715425569931664982032) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 8264979113515059462196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274569) (lf 122608298065982) (lf 7047274569) (lf 7047274569))) (node (node (lf 79724190736521) (lf 711652308504789016) (lf 7674611236765148987428) (lf 79724190736521)) (node (lf 1450157) (lf 7822320290746845429784) (lf 1450157) (lf 1450157)) (node (lf 123709085573265) (lf 122607895642120) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 6494001586253917896712) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 1153035865225297962) (lf 10268893331)) (node (lf 105015642841255) (lf 954875276826345500) (lf 105015642841255) (lf 105015642841255)) (node (lf 729113) (lf 116010825973780) (lf 729113) (lf 729113)) (node (lf 9445881521099197104318) (lf 792721504743063564) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 936836693356052500) (lf 13221798021)) (node (lf 1351717) (lf 927853686511222860) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1008919572671741992) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 950363986388828202) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3309933) (lf 1044931881311469616) (lf 112711552835723)) (node (lf 59926672416781) (lf 83565568294936) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 9371783759039157452854) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 17181597804) (lf 15772246187) (lf 15772246187))) (node (node (lf 6493974569610265067656) (lf 89620801110044) (lf 936849888569327652) (lf 6493974569610265067656)) (node (lf 102816619585683) (lf 1008893184392282140) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728659) (lf 122606285062156) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 7010555456314998652936) (lf 974951) (lf 974951))) (node (node (lf 88520954929289) (lf 107214866432040) (lf 855780693471903792) (lf 88520954929289)) (node (lf 4228341803) (lf 6641602572536254922782) (lf 4228341803) (lf 4228341803)) (node (lf 614427) (lf 122606687879206) (lf 614427) (lf 614427)) (node (lf 3211529) (lf 8560036924712169029644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 9002812830075578630164) (lf 7305658333200028598407)) (node (lf 10847144912192706764834) (lf 711647907975233552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8486430125394151096454) (lf 7822239236948668891180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 116010288775216) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961376916589078724614) (lf 3449251) (lf 12349341804) (lf 9961376916589078724614)) (node (lf 12819243179) (lf 8264852997332330070040) (lf 12819243179) (lf 12819243179)) (node (lf 990906280989720716) (lf 7822338323837052616762) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040911055) (lf 6493893499862860808200) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 102259078152220) (lf 7674638259462424887334) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 918828887084204060) (lf 7852171285) (lf 7852171285)) (node (lf 680007) (lf 140746884276236) (lf 680007) (lf 680007)) (node (lf 8523833459) (lf 1071957875511640072) (lf 8523833459) (lf 8523833459))) (node (node (lf 7969822190145161576584) (lf 954870334929666092) (lf 1044932977333436466) (lf 7969822190145161576584)) (node (lf 483381) (lf 7822239229252087496734) (lf 483381) (lf 483381)) (node (lf 2056347) (lf 127558315409512) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 855785093665898508) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 801728704132038670) (lf 1335431)) (node (lf 10551960982613777367054) (lf 878304194132918326) (lf 8781695118660283990078) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 819749693805658152) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 1044951123033391140) (lf 1827023) (lf 1827023))) (node (node (lf 900803498022609030) (lf 3391829) (lf 1098968479770247204) (lf 900803498022609030)) (node (lf 1400875) (lf 927820693310341136) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 8265096202707324796972) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 127558315606120) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854089) (lf 878296495001272336) (lf 17181180012) (lf 26939175854089)) (node (lf 1071961176731369638) (lf 9371756720948718764056) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412305) (lf 1004379691844468744) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753461969072) (lf 1098966279136378888) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 117110136283269) (lf 810734797835231262) (lf 1153018273038991402) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 900822184887795740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023575) (lf 1044957718626762766) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 140746616045576) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 936849887092932622) (lf 2483200005)) (node (lf 123156108132504) (lf 927848738104918074) (lf 123156108132504) (lf 123156108132504)) (node (lf 1663171) (lf 954863182198259752) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 1044951123167608870) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 24740957921293) (lf 3162467) (lf 101166479573034) (lf 24740957921293)) (node (lf 59926672416811) (lf 8264952072126085890064) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214667) (lf 9371846808334429126708) (lf 5302214667) (lf 5302214667)) (node (lf 7047028777) (lf 950373883738456132) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316511015049) (lf 837753097467224088) (lf 1153014974101405732) (lf 97316511015049)) (node (lf 32439284441139) (lf 8265096191712208519192) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724066449) (lf 936823494854443016) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679221) (lf 7674593206973476683784) (lf 7852679221) (lf 7852679221))) (node (node (lf 10671546515) (lf 1008895937332641822) (lf 140748897746986) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 1008919572671741980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 950367283447365652) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 936836692819181580) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617319431) (lf 3244349) (lf 1098966279941685268) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 1144027568137027662) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 1144037459110920232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 116009886122026) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3285391) (lf 140749300826160) (lf 112711552835717)) (node (lf 7315234829) (lf 837753097467166744) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 7822338321638029361206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639370194860736556) (lf 5239505895649074839560) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 7674638256168252850312) (lf 4496621596) (lf 855774096402137124) (lf 7674638256168252850312)) (node (lf 8929061901273753084066) (lf 100059182333980) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762089264516544363790356) (lf 1004396184787566604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 792708308456046600) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349909) (lf 113262784528424) (lf 8781532981377116962864) (lf 101715631349909)) (node (lf 34638576115755) (lf 7527046288075924013086) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 122607358967856) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 7010528436916257636364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 1044936278552674324) (lf 40134926016521)) (node (lf 12282290311) (lf 819734300642738192) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 7527109346167288709164) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 116010826219570) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956871) (lf 3187075) (lf 936853186835775550) (lf 9731956871)) (node (lf 11879637135) (lf 819738698689347608) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 8265069188806141919290) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958095) (lf 1152999579059339272) (lf 1958095) (lf 1958095))) (node (node (lf 46731190509587) (lf 109964249595932) (lf 936849888703545382) (lf 46731190509587)) (node (lf 134702591025331) (lf 1144008871808172060) (lf 134702591025331) (lf 134702591025331)) (node (lf 581655) (lf 122606285078542) (lf 581655) (lf 581655)) (node (lf 2056435) (lf 8560145008904202862600) (lf 2056435) (lf 2056435))) (node (node (lf 3959660571) (lf 1144021519279570988) (lf 104465953554494) (lf 3959660571)) (node (lf 434205) (lf 7527109338470707314718) (lf 434205) (lf 434205)) (node (lf 6510321741) (lf 130856850292846) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 101164465881100) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 1153029266142167052) (lf 548869)) (node (lf 10671579275) (lf 900827139937992756) (lf 140750643200068) (lf 10671579275)) (node (lf 4228341791) (lf 7527172388865490616350) (lf 4228341791) (lf 4228341791)) (node (lf 15101305045) (lf 950352990869733412) (lf 15101305045) (lf 15101305045))) (node (node (lf 84122371432583) (lf 3539273) (lf 747687708834709540) (lf 84122371432583)) (node (lf 22542605918217) (lf 954842291477118992) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 7527172396562072010796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 116010422992946) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3408255) (lf 140750240350270) (lf 10671480971)) (node (lf 12819194023) (lf 6715389545532692463640) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 7822338331533634011208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040927409) (lf 738678308946083848) (lf 16040927409) (lf 16040927409))) (node (node (lf 46732801187861) (lf 116561319460892) (lf 8560226090190170095654) (lf 46732801187861)) (node (lf 134702591025317) (lf 927840484519739420) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 950352989393338382) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 8560172030501967134728) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3227943) (lf 1098966279539032078) (lf 1335443)) (node (lf 8191075032088930599054) (lf 927848737836482614) (lf 140753461166188) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 1008900880973791272) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1071979317867429924) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3424599) (lf 101166211137574) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 6862963493724590800912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 7822239241346715402292) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 134154580066420) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398541) (lf 878304191582781456) (lf 828753601907441700) (lf 44533509398541)) (node (lf 1450033) (lf 9371765728147973521432) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1004392885984198664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679219) (lf 828752500516749320) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087250813060) (lf 819741998096760862) (lf 1153025969620500522) (lf 954862087250813060)) (node (lf 101717107957927) (lf 1144016568389681180) (lf 101717107957927) (lf 101717107957927)) (node (lf 729173) (lf 116009215361044) (lf 729173) (lf 729173)) (node (lf 14093884494345342271550) (lf 1152999579327774732) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074084997) (lf 3195187) (lf 738678309751390228) (lf 11074084997)) (node (lf 319523) (lf 1008908577555374138) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 927843783054671912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 1098994318696153126) (lf 876647) (lf 876647))) (node (node (lf 81000833945388945089052676) (lf 3342691) (lf 1098971778305130538) (lf 81000833945388945089052676)) (node (lf 7315234859) (lf 8264979093723850162192) (lf 7315234859) (lf 7315234859)) (node (lf 13893197963) (lf 9371900851529957670964) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 140752455237700) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 900803493190197272) (lf 8560081973902582349860) (lf 114908697043081)) (node (lf 92487031319406406267060242) (lf 810734797835190300) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14027399313) (lf 1044957718224109576) (lf 14027399313) (lf 14027399313)) (node (lf 16443662517) (lf 6494019600652427411464) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253401) (lf 94568939094056) (lf 936849889374634032) (lf 1253401)) (node (lf 12416630964) (lf 774706000279437342) (lf 12416630964) (lf 12416630964)) (node (lf 761931) (lf 1071972719723921428) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 6493992581253686394892) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 1153011674492731412) (lf 10134560903)) (node (lf 810742502000967812) (lf 1144037463741677664) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 7822230229749414133804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 1004400585250062384) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3228021) (lf 1071954578587369522) (lf 918828891447050372)) (node (lf 792728653582860428) (lf 1008889885857382424) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301325) (lf 8265096208204882935862) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291535) (lf 7010393326728413020168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 107213926793244) (lf 1153035864822644772) (lf 3422724115)) (node (lf 3557187621) (lf 116553870016540) (lf 3557187621) (lf 3557187621)) (node (lf 8117540287063797563540) (lf 950363984375562252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913385) (lf 8560090965708674318344) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307817394313) (lf 878300894926897196) (lf 1044931877821808688) (lf 119307817394313)) (node (lf 138001260109995) (lf 6715425577628246376478) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 14966784160) (lf 2056415) (lf 2056415)) (node (lf 3326223) (lf 7010555458514021908492) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1153049057351761932) (lf 1106053)) (node (lf 837756402512576650) (lf 1008905279020490804) (lf 17181376620) (lf 837756402512576650)) (node (lf 8523341855) (lf 8265060166213724373022) (lf 8523341855) (lf 8523341855)) (node (lf 1810645) (lf 950357388916310052) (lf 1810645) (lf 1810645))) (node (node (lf 110510650499205) (lf 3457357) (lf 101166076919844) (lf 110510650499205)) (node (lf 57727112241161) (lf 6862900443329807499280) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 9371846803936382615596) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 122608298688574) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706439) (lf 3539327) (lf 1044949473497514064) (lf 13892706439)) (node (lf 16040583339) (lf 8264916047727113371672) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 7822347340931912024140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248886993) (lf 801728703729385480) (lf 17248886993) (lf 17248886993))) (node (node (lf 83418980840616371656237060) (lf 123158389325852) (lf 140748629311526) (lf 83418980840616371656237060)) (node (lf 1098979476296319140) (lf 837769590141796380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023635) (lf 1004400582968360974) (lf 2023635) (lf 2023635)) (node (lf 17248985309) (lf 936823496532164616) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 872488965) (lf 3457321) (lf 1153011674090078222) (lf 872488965)) (node (lf 8191210140077751713934) (lf 1008906378532118582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516145) (lf 900818886352863272) (lf 516145) (lf 516145)) (node (lf 141302345474209) (lf 1004399485067329574) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 13624254603) (lf 3375457) (lf 1044926383753330726) (lf 13624254603)) (node (lf 12550758539) (lf 7822194185559232315408) (lf 12550758539) (lf 12550758539)) (node (lf 8560226109437932765320) (lf 7527109350565335220276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1004417078864248894) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750796) (lf 89620398440472) (lf 1153012775078117412) (lf 10035389090457605750796)) (node (lf 3288670225) (lf 7822257240352062128152) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 1004399483054063624) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 738665112927502344) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080563219) (lf 837756396606275614) (lf 1153029268155433002) (lf 2080563219)) (node (lf 135802505339063) (lf 1008916274136809500) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 950352989795991572) (lf 6510288921) (lf 6510288921)) (node (lf 141304358887615) (lf 738678309214519308) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 801728704534691860) (lf 13221601413)) (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 954873077803057192) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 950357389318963242) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136398098436) (lf 3195245) (lf 855780696961564720) (lf 81000834017453136398098436)) (node (lf 59926672416805) (lf 8265096187314162008080) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 7600896327959819272246) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 127558314983528) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773257) (lf 1008913529116033048) (lf 9002812838871671652388) (lf 97317584773257)) (node (lf 102816485367955) (lf 918821190502694940) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 1004380791624548364) (lf 1745107) (lf 1745107)) (node (lf 1103514964915290292) (lf 8560054936911655288840) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573011789929414664) (lf 100060054863912) (lf 140749837828144) (lf 10330573011789929414664)) (node (lf 12416614552) (lf 927828389891735582) (lf 12416614552) (lf 12416614552)) (node (lf 1007699) (lf 116009483894820) (lf 1007699) (lf 1007699)) (node (lf 3318163) (lf 738667311950757900) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 7674638249566820237332) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 6715299469142098378768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 7379517379178834346028) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 950373882396278832) (lf 1876069) (lf 1876069))) (node (node (lf 43432789811215) (lf 3375481) (lf 107764488863812) (lf 43432789811215)) (node (lf 95119165653132) (lf 6715326495137909162008) (lf 95119165653132) (lf 95119165653132)) (node (lf 936861435992506508) (lf 7822320309438543102010) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718443) (lf 1152998479547695112) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 107214597963804) (lf 140748495093796) (lf 12013707411)) (node (lf 64324987412501) (lf 819749693805658140) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 116007872856076) (lf 729159) (lf 729159)) (node (lf 206716105719896) (lf 936849886690279432) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 7969714099905612644488) (lf 900827139401121836) (lf 140749300400176) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 9371756724247253647390) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 122608701145156) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 792710507479302156) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 747685508603494414) (lf 1597573)) (node (lf 10551960965571011592206) (lf 837769590141796387) (lf 8560226103384309628990) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 9371900839435329765406) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 1004407181514620964) (lf 1040479) (lf 1040479))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 1044925284241702948) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 837748699420753936) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147913) (lf 9371864818334892130348) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 116012436881488) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 139651063988259) (lf 1071984265401319528) (lf 9346855575561)) (node (lf 16040386703) (lf 7379508360984463310872) (lf 16040386703) (lf 16040386703)) (node (lf 44535523155985) (lf 8265096221399022469198) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753462165712) (lf 1044923083607834632) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 99516071190661) (lf 774706000279396382) (lf 8560081977201117233194) (lf 99516071190661)) (node (lf 1499191) (lf 954863182198259740) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1004407180038225934) (lf 1826967) (lf 1826967)) (node (lf 17181917404) (lf 1044909887589253128) (lf 17181917404) (lf 17181917404)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 7674638246268285353998) (lf 1409392645)) (node (lf 123705863905425) (lf 900822184887869498) (lf 123705863905425) (lf 123705863905425)) (node (lf 581699) (lf 837769590141796392) (lf 581699) (lf 581699)) (node (lf 9445746397716005191888) (lf 950363986120392742) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 140748629737510) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 6862999522521609830416) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9371783757939645825076) (lf 1663051) (lf 1663051)) (node (lf 7047274537) (lf 1071972722542493758) (lf 7047274537) (lf 7047274537))) (node (node (lf 88520417992845) (lf 878288798956634136) (lf 8560054952304818077732) (lf 88520417992845)) (node (lf 1450129) (lf 8265042148516679974936) (lf 1450129) (lf 1450129)) (node (lf 14027448465) (lf 950363984107126792) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 6567788562548890320904) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 927848736225869854) (lf 1044928579286925354) (lf 10671562903)) (node (lf 100617327796375) (lf 1008918473160097820) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 122607895740436) (lf 15101272277) (lf 15101272277)) (node (lf 9445881518900173848766) (lf 801728703997820940) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 1044923084413141012) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 1144026468625399884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 1144027563506122792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 950367284923760682) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3342701) (lf 96767761547312) (lf 95117487743109)) (node (lf 3020201997) (lf 774702701744455704) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 7822320307239519846454) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126030764498567338) (lf 17181696108) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7674566190327676371080) (lf 107212987154460) (lf 1044936279626416164) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 1144001175226662940) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 1004392886252634124) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 7231916385199915925512) (lf 974903) (lf 974903))) (node (node (lf 101715631349911) (lf 109964249595944) (lf 7674728336952530599984) (lf 101715631349911)) (node (lf 3959840811) (lf 6715389548831227346974) (lf 3959840811) (lf 3959840811)) (node (lf 1007643) (lf 116009886548010) (lf 1007643) (lf 1007643)) (node (lf 3293449) (lf 1153012773467504652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1153019371074240532) (lf 1122313)) (node (lf 10847144904496058220550) (lf 79167521783824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 122607358541872) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961593089371192508422) (lf 3473785) (lf 130854233047150) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 9371657641756916432920) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 828740405888663560) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 107214866432028) (lf 8560081975002093977638) (lf 1220629)) (node (lf 64324987297813) (lf 927836086473162780) (lf 64324987297813) (lf 64324987297813)) (node (lf 778311) (lf 140752454778892) (lf 778311) (lf 778311)) (node (lf 8523833451) (lf 140749837500424) (lf 8523833451) (lf 8523833451))) (node (node (lf 7969822190145161560200) (lf 1008900885470511148) (lf 882809992917844030) (lf 7969822190145161560200)) (node (lf 483373) (lf 8264961087021922041886) (lf 483373) (lf 483373)) (node (lf 9224371956932425629850) (lf 14161281132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293461) (lf 882806691430170636) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 101165808336910) (lf 1597575)) (node (lf 88521357615255) (lf 900819985864507427) (lf 1153035866970128452) (lf 88521357615255)) (node (lf 12819325087) (lf 837764092583575592) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 1044957720103157796) (lf 2089183) (lf 2089183))) (node (node (lf 900803498022609028) (lf 3424597) (lf 140748495519780) (lf 900803498022609028)) (node (lf 10994520700901422022666) (lf 954842291477217296) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119310502109321) (lf 9371900847131911159852) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 14161477740) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 878300893047848976) (lf 140753461575790) (lf 44531361898505)) (node (lf 1071953479747289230) (lf 6863008534118911098904) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750395977) (lf 1004380791356112904) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153052362061512880) (lf 140748226887688) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 810731505810817156) (lf 810734798842003486) (lf 1153019372550635562) (lf 810731505810817156)) (node (lf 11437512784544503578646) (lf 918836583665713180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002143725928598) (lf 1071972719321268238) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 69827243663423) (lf 720654015100207116) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 1044936278150021134) (lf 4630683653)) (node (lf 123156108132496) (lf 954865386523361338) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 1008906378532012072) (lf 1613893) (lf 1613893)) (node (lf 9445746397715736690848) (lf 1044957720237375526) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 42333143965709) (lf 3195235) (lf 855777398426681386) (lf 42333143965709)) (node (lf 3020251173) (lf 6863008529720864587792) (lf 3020251173) (lf 3020251173)) (node (lf 13893214411) (lf 7822338320538517733428) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 1044951125180874820) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 97317584773263) (lf 837759151089598488) (lf 828759099465662500) (lf 97317584773263)) (node (lf 63225878470707) (lf 9371900836136794882072) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101206733) (lf 950373879711924232) (lf 15101206733) (lf 15101206733)) (node (lf 7852564565) (lf 8560036922513145774088) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282159251) (lf 1008893184392585246) (lf 1153055656434892842) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1144027563506122780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 950373880517230612) (lf 15101272217) (lf 15101272217)) (node (lf 17249067233) (lf 1044923083876270092) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 140748226986004) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 1008922875703066708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 6715425585324827770924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 122606955888682) (lf 1892547) (lf 1892547))) (node (node (lf 774698310208405636) (lf 3342703) (lf 101167016443954) (lf 774698310208405636)) (node (lf 97318390292645) (lf 900803493189877784) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 8265060179407863906358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429720636300764741676) (lf 720652915320127496) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638256168252833928) (lf 13086556188) (lf 882795694166409252) (lf 7674638256168252833928)) (node (lf 8929043885775664726162) (lf 102258474024988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 950356287794053132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 8781442887394336833544) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 116561319460904) (lf 1153029268558086192) (lf 119307817394325)) (node (lf 105015911276715) (lf 7600833264370896437278) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 116010423418930) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 8560054939110678544396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 1098979474081218580) (lf 40134926082057)) (node (lf 15503646887) (lf 837748699420655632) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 7600896322462261133356) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 122607895986226) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431687) (lf 3219847) (lf 1044939577892864062) (lf 113809185431687)) (node (lf 16040468647) (lf 837753097467265048) (lf 16040468647) (lf 16040468647)) (node (lf 100948774286038799349235726) (lf 9371873833230728282170) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718439) (lf 6124985639985762959368) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 112161125400604) (lf 1044936279760633894) (lf 29139004497941)) (node (lf 99517816152213) (lf 819754091852234780) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 950349690858405902) (lf 974871) (lf 974871)) (node (lf 2056427) (lf 855758703239348232) (lf 2056427) (lf 2056427))) (node (node (lf 2080595987) (lf 819754091852234787) (lf 140750240546878) (lf 2080595987)) (node (lf 368669) (lf 7600896314765679738910) (lf 368669) (lf 368669)) (node (lf 6510321693) (lf 17181179987) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 140749837533196) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p39266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c47548e395723e4c7c7867925f23c0455588cd11c61d0c2ab85591f0a10e4347845f09964bba97ec84911da20d297bc74309964bda97dc6c70d2a1b6432788cd11fa22f297ccf6f070a1e6e96e83ce8f271e4c2f0879aa5ef155c2ac845f1f094bd621c845ea5e701cc2cf52f18c2213c2977cab91f263e3c33c86e0a5db21d43e488d10dc14bae21a84470e8621dc96fc8dd11d14b5618a8f7aa5a3132c0704ab9a5aa4b7c1718ab925a20aa47748f8f15564a5c7c284ef09ae32ba55cd2d525be0b8c7748f8f0d1a2aac4388f59049a0f44968929704da3e14277801309ae4a9c7b283d31ef60c3477c815902322ae296fc68d049a4b7a96ac68d049a4b5496fd2d104d14b563468871049a0bb4026826d25a30e1c7b74aab95560ad496a92d1049a4b7c7a683d725da3d92555c36510e23d641268267009a3e3c9758aaaa537093494d52ed9ede0f441b283d51ef60e941ae835b0e6205bc7c983751e014ba618c8ef88fa31f4446b52e791fa208a96ac2491e9a0d9496f824d056a4b5413352dfa5ce2aac9748f92a5a30d944388f59049a4b4415a92df04cd4bae16a8ee8a5a34b9c7c98aab25d23d347c78679248623343e1883125a14a5e12680550d1e09b2555cf8f06ca21c47ac824d254a09a41338f850d1201347c68ee909de135c5559297062e1c6a974c365049a0dac1ba8f651e0201440b7826d0caa0aa41b052e79f1e0d94126868d04d209b4009802d009a01540288ee91f0a3c0497386c91e9a0da47b282a9254d4b9e7c7867b09ae10d434686db11a21f2443a84470aae0da49448f64a5cb1f2441352e38c9e1f4446352e185a63e3a96fc04d05a23ba296ec1dd1e294b6e36482a0a5a30ad496852d9904623f441e52d788e600aa96ac04d1dd221c41688f58a5a70934346873104de004c1af52d185421b247c75299814a0aec14f4871a53221c47b752cf904a23fc41952cd908a23f447152cb82ce0d023e5c7cb10954b1e12692c690b34af442c52c9849a09aa963c04d04d54b1621c80550d1e116a961c43900aa1a3c22e47f7848e09d23e7c7cf0fed4b063e192bf904609d295ec8fd10614aee7c687111f294ae641292af91fe211a954c24d04cd13d62c583c089df13d42ef84eea533093417282df1f1e3ba47a692a925323e1434792af04d94ad626184f0a563089411c52afa5323e143478f8f05ca3ba416f8f4d25521b2415a8365255e3c049588f6507023e4c33c8f01006e084405286c9056a34fc95a86df019a4ade46a87df915a1f7a95ac4390996116c22f85b92567183c2b452b1806e084421c80a504920f5c0b382a510621f0c3ed87f1019a0634265855708bd4abe1c28f6ea5330b9477482df1e9a02947c786c904920ad433d84d725324abc7b283d7054a20c43e188cd0dbd4abe01d843506fe0e047808f93042215640668447255b1f74955c8ed10e94a661728ee900763e3c26b867b086a0b7c7a692a9014a1b2412482b5049a09b432a868d1f261b7c46688d10f861f244188875054a111c1e883d70ab23d9494c8f00a55302943648249056a0934009802d00aa09840288f851e0210d433d84d7042203343ed87dd0f861f244188875054a111c1e883d70ab23d947c992a78e620d82438c24d254a3e14954802d009a01447748f0110e209a41b28379070e3d947c9824b02ce1c9c2ac8211031a4a9c3f8487180a23c040268ee9005a004c21a824d0caa19bc344868d04ca3e347c78f9309ae1564223887110ea1f0c3e48823117a1f749558f4d014a0b2410880cca5570be417b82f31f223be479e86c70d2a017c123864f04f61c9c1cb835f1ec94aa69528f85049a099c1358365070a0de41c3866f1e023d947c981670ab2092c393874311c64a9e3e18845068a0f5c1e98f4d05ea3dea952c24d00aa1a3c13552a391a24a86476881aa53f19f401e825ea53b1b5405a82b2a5371a343988361002609ba94cc16f06c14a5e79e828d18454a563e488c10c9d4a4e41888fd11992aae77483271df2056408c8aaaa523181c2db8638a51f092402f8276a51b2414405528b8b02203c47a88a6a5131cc41c0874ea50f3cac1b88f00a50b017434c8276a50702d42fb52818ea61dbc93fc43111e623d4434527d8c3618cc31887b10be2141a93dc8f724f3238444252778c3616f42a286389e5b0a341428f2ca4eb187492a5273815a0b8406f4d69893a12442cf4d679ace35a42cf478b8f161e243365271a47e08bc937c207005549b634c8278896b12d42c384aea4d717040f952698b8207d2933c8b124cb240444e52638c0615741098809913e23d440452618bfe084c313925f900e2404458525d8972136a2bcc57f0af21e8a92dc61d08d212fc2948508a4b31e0492bc2a907dd4956234850ca4a71e1c3da52518f021e62927c4bf09d5493630f87610f0e1ee418883eea49718642da81ab043a0744924c80b120a1fea923c61904061de410d92458f460fae40988b9121907de0fb858b03d90fa61f585f507d1490e36486d8a4831a5436686eaa47f06f4102822ea47b48f45d283f716f548f61fc83ff190548ee30c81fb246948e61048228867b0cf41cf52378b6a1db291ac40b246148ce30985a30bf618a2918c1b3043118962d78624815f02ac05785f6a45f09241ea82a0a45b05bc1af522b848a096a914c04b01c1) (ReplayFast.packedGroup 6 0x4bac12981631e561f240168041007a3e14780843906f648b432a87350f321844307845e8f9321743e481631e5621749758f930d020f2c122825f103623b44688ab91f2948be95e8816986348bc618829ea5d7094c1be873106bd21e645688788f93094c0b18f2b06ca0dcc3e4835ea57f4b9c40b48ab82c63cac33b824504be096c45592be90bb4c1c42e8f8ea5a311ac259485d82de058c9438f010026008433783d107963cac122867d253e206c47688d110ba10041088f151dd2052493980e11e9a132c97552bf85123cf2618c0a71f220c1477c466f8796058c7958c3104a619bc1ae87311f260d6c0b78f0106ee4c1c1228681007a097c40e88dd0fea05cc0b09309079208440e38ee925a2062a337c3a71e7a0eac1d48397260e30c412981631e5634fc6a1930b1f261cc4953816f1e024a1c01e866f257e2aac7c652bf82c63cac12286770d320a2495f825e95570f3c3a7860f15554c2e1e5930b25754c3661683f916b54c2e0b18f2b074e3cf41cb93070d320a2447492bf902e23f495f52c182de012c0cf52bf82c63cac12292be955716ec55585668cdf058c79582450cde1a1412f8f8d102e1a6414492c084eb058c79582451a7e350c22e8d691f1a1a641448274a6134c1c618825302c63cac122835d06b61cc40b0816f1f263c04340803d06ee097c40e88dd0fea06240e383c8a60f058c9828f2a9863058c7958c31260b0b647c7530385ee3e4477c869b2603017c13d52ff87aa0a8414f8647001209ea968c029002600840b18f2b048a1a0401e825f103623b44688d3f1a86155c2ac8f8525fe3d347c78f150d92052496886dea5ff0b8496a929d0ca61b4c22f92f989d217da975c6c90dbd4ba6350866ca5ab0b841594ab982c63cac3408ab898630f2c1b2837b1e020df47c981631e560914340803d04be206c47688d11f2a2ae638592f6908b11b401543cb84a6058c79582451a7e350c7ac8845050a0a4c79e8f8d074e1a941418019003601c41e5835b06c60d941bd837d0caa198c3998f011f264bac01e868104be207c36288ad08ee35a443c8f85088b10d42ac844487973d640b18f2b108a0a1479e83a704a60a4c7c686a5050601c4039801b048a34fc6a183cb06be0d941bd837d1e023e4c01e86810596097c40b88fd106230c47c748e5848a0adc053829f106a23b440d825e8797195439983510b3e0f2c2e086c4908b3d6442288e51eb221141838d4091cb3d340b18f2b056e239440b88fd10622ae40538ef9062e0c4c7c88f7b245f1b349174d3d84224b8255cc1631e560b2c12282a31a7a1b341ea92d51f2121167ac884511fa205c472c1631e56091416588e91f260df47c7867d04b2096c943802d008205bc4728f8491d30914340837304b1211679e8f5902c63cac1228831157223a41b2837b06fa3c047c9803d0596095c40d88ed11a24be47a692e907aa21147bd48719f221a6c3668870908b058c79586811eb20b2c1228f8f0d92211497b52f982c63cac1228f59059600f412b881b11da234434092f7061e350297bcf8f1f224bbe36386d8a5c3028c08c80c4957320c441181631e5609141cb8ab904e6191c34d800900be3e4477c92ef05464b82977c1631e560adc970c3111e9923a679e8f5904a6058c79588e906b60b2c0b18f2b07a2091497092e99062208c150829f0c8e002413b4c3187a2058c795824525b64b82474c8311eb2094c0b18f2b048a0084009802902de3c0401e8c3125d20d7432a86630e461cc47c9868106ee097440d881d11da237446888e925d6058c79583770d023e3c97b86dea5d7058c79582b5056e0acc7a652e982c63cac16583d102c63cac12282a125c33d341ef8d41885e3dea618c1631e56208c79e82450c8e09dc02f8c311df134f612282b7053d30c67c786c90d8e3d341888f909573058c7958245072e0e9c79e828504e92aae6b4859f0d461b12473c5b90b3d23962b181a491c701cc14148ab86ca093c0b18f2b250e0d9c1b98f651f260e9c398922c90eb0834105802a90e30924411883104ee002415148458546029c9744805920a23ba3e9c6cd1f211f163e2800c8f931cc47c947c3817e0cc2392c24704ea09dc1cc805f1ef60c3477c44d591ca23fc46444cd886a19fc2ac844684cf16e42b4416382c621c49708f5882c72ae47c98267002600b4026805500a23ba47c281631e01059647e884482c7156433f82111ede2aac4388f59049a350469e8163080210bc1e88f7b02ca23ac0b38f6506f20e941ad4165849a1c8c3938f6506f20e941af41638ab219fc21a885d0f921fcc43a88e7031a063c22284470e86058c0b285b309aa133439285d911560744326c7d31009099e55c8f931f1e19e497c8f011ede2aac1268d3f04ce192c32687271eca0de494b826d1f0a1a242ac803f1f1a1b6446887c910ea111435e8c310c1e15b2133cab91f263e3c33c92f91e023dbc555824d0f863d941bc929704ce3e142ac803f25d61d0c26b88e71dd21f2417188d124863d323e1cab91f263e3c33c92f91e022aac125816711c61f0c422834507ae0f4c7a68f7b25de1a243478f8d1f0a10d497d830f1f214bbe55592f91e02059c12588e30f8621141a283d71e9a2ae47c98f8f0cf2093413582e31dd2084401b88eb0aae15647c2843908be18443cc85f109e123ae3a1818d0f9f)) (q (ReplayFast.packedGroup 6 0x107c91c5331883e20c2983d30710154cbe3c287830cd94cb62a987830e6d4cae309851f0c4d4ca630f878708461ee2993c1030a114c962a7860d0ad14c8e2a78568a64311242b2531f83663caa98ec54f0ac94c6e45c88b6a63305bc1ad5317a492073298ac1ab1e55027e30f842b0df61eda04ec09d001e027a989c5730c514c4621387b2a61f1bec3d8530b86920fa2984c34907d91bce37786f30cd94c0e30b9302a60f24144574d3f8c2e34fa982c1c304514c0e31488af120a34fe40589031a7d4c061fc8c1e81f3081c07c82269a8716a42a68d4290af21bc42b52ff916e22e443552f7915e4b764828902a5771e04948c6110f2d4a1e1fe8c1aa4fb185c3ac840d0f4549b645792329f2b185c3ac84170f453e4e158866c9f23106c0e192389f1f09fc1e14f858b5e18a27b2c42507793cf6933855e9e571864203820304313c0644e88819202220244fc8f5113d3be63018ee98a9a168c2af92672465350e2af81cd1a83227448087fc9a7f08642bf87a295731a7c3d848e3837607c2409c8b91025235e20182189183240440348ab8eda21c645b88b911f1217e405884b920a2192423c1bb0ec20ef2419c40b21d920c60db9238904f186c948425b8082096a411c60d0892159a40dc5b503a11f4e35786ad0b3d1e6e3c387238ec21eca323c24f0d5e238a1f3c04b01cd0f7633e86da87970ab4336436d91f222e440140e9815a037a002c0051eb203a46a0425d8b3612b2016c165102d001e3438d690d8900160748f7b005a3d941e9802d1eca001c7c9872702c63cac340836d048a0f747a683cb1e7a0bf412e8ef9014e0a9c41a88ed103621241a2800504be0b0c7c743cb87ba3d340168f65000e3e4c39381631e560db40748f7b048a0e641a1884b11ba20a441b83e71df20c147c886cd0d360f2a1f3c0a700be2ae415343dd805a3d940038f930e4e058c795836d01d23dec12282f705e60be477c8f3d1f220e6402f869b06864ae413d400782c63cac1ee885f000d0f760748f7b005a3d940b18f2b048a191c12e8f3d07321c8c7c882f9060a3d3477c83dd00be09ec41288ff10660f9a391c02d1eca03a47bd83d302c63cac122825d1e7a191c0168f6501d23dec1cc86cd1e9a0bdc77c805f04f6209447f88470c960d9c1a1425d85e60bfc3e98f4c800f03a47bd802d1eca058c7958245000e09741cb83991e7a3dbc17982fd1e9a3be41ee80a7054e20d44768f8f10360b0c438425d84ba3e4417f8f3d0d321c1c7c6425d8c9203a47bd802d1eca058c79582450d363cf417982fd1e9a3be41ee80a7054e20d44768849068e0d0c0b383651e021e6c7b7400781d23dec0168f6502c63cac1228f8f000e231c431882b107609747a682f705e63be479e805f073209ea12ec24507ba0b0c96d40079f2a001c3888f8c800f058c79582451ede09740038041007a193c7c28f010e461a2c1c485630e9d1c9609c80de84bb03a47bd802d1eca058c795824506ce1c9415f8f4d05ee0bcc77c8f3d00be0e64144926d257e0972392c02d1eca058c795836701d23dec1e9824504be205c47e882310620a846a18f4d1e7a0bdc1cc93011df10f2e13d8009054d03a60b18f2b07963d3415f80e887970f2c0b18f2b05ea0c1c7ac82851e7903a61e581631e56091439288ed106a03a47ac82851e7a0c541898d3e8e4b00b47b281631e56091440d882711821c9445582fb06020c0c79e8ef91f22017c366869b1ede09ec1cb88d71f2621c47c748d7848a0db43938ee904bd21c60b18f2b048a21c2455c7250796058c79582451eb20a1479e831506263e4477c8c311076218c46b92f690e30f1c1b28389253e3c02392c16310be3caa1e5c02d1eca058c79582450e4a3cf417d8307062a0c4c7ac8f4d1f223be415b8c31106a23b440d83ca8e4b1c947a6802d1eca058c7958367057e1c947a681631e5622ac55588171df223f418c88709dd3001c3274725805a3d940b18f2b05ea0c3c7ac8f910d361c9441188fd102e0b2c0168f6502c63cac1e5c367115500b60168f6e81d30c0c3e981631e56091418083ca81cb039400880e89a870bcc1f38f4c87970f2c77c445f84a6117a69fcf911df230c636683ca9157058c795824511552aae02f8245155609dc320864704b248bc1e54aab848a208c41288fd11fe205c41982590c860f2a455c25910bf19f47c747c98b0e162493e466f91ba217a22fc16f07064a9a1e5c0a7054509d63038568805b00b41d38f3d074a3dec337835707560ea41a483970796058c7958275260a1f247a681631e56091422f881711fa208c17c930288bf058c7958f01007a4a1c1228d3f1a86117a3e4c1631e563c0401e9287048a34fc6a182bf0f9223f440b845f84be22ac3408f8d08be3e4a3e4c82310624bfa1f3c1631e560afc1228c3084eb00b41d38f3d074a3dec337835507560ea41a483970796094c0b18f2b048a3e3c33e82d91556205c40d88fd11da208c41888d10f924bfc7748f4d07ce09d47c284d705f23e44916c6c70dbd09d61cb8439245a0abc13a522d8ac615843cc4ab98c8e09ea13ac1631e560914029802b00b209d413d86870d323e32555c1631e5600b4337835506922aac01c87c91dd12aae0b18f2b05b20f2c45592ba90bb10d426b84468f93012c96e819e88bf1a14555402d82c63cac7c782d910ba) (q (ReplayFast.packedGroup 6 0x271c4e581bb0b7e0ef43e9875d056209f4336802b0e96065c1c84c25984e182c3a9861708ca0f1457c85b5269206ac61293a30b6e4a1e48292870ff607329dec7390f294eee0ce819500554ee631081c3041208ba9dbc60f0f314ed605f8212a7671ce43c953b1897e17da9d7c3f916b1309e5ac8c2726014eb61ca83a707254eae9d3823ea75316b491987411155309e3c08b59184e07b423289c713960ff460d834907da082c1068209047e08f49d3c1bb078a0ee41de8589272609f40f981970055309e2328c27084e30a2613c403184e184c3a993a5183e1de43d18903120a22bc9b58b58a74b106423253a39016240c10c85d70f454e860e6836d0ed90eee1a483e905e60ee61dc859d07754e7e9b08768a48b491410c539983764d7e2dd81f0a68f17842f183eca50f05dc0c0817f184a306c2a7874d0ad13e463108f90952b10743cd41eda50e2be40f6861b16b22a549a38bc7269230942db936890bf086442f8430a69306ac0fd86190b6a180c0c081cd1a861fec39c890510163cac10c8c1f081e4ce43de8c28a68f07b430d8b59268e1192943c1ed0c362a542df936883db2d6454a8465184e184c2d6936b115e22cc48288f510161ffc0f68af9250e2f1c0d581cd1e5605dc0c0817f183e309460d83490a9e1d341c992a50ad94a1e9a4846483db2d646138a9508ca06ec9af928703da0ff460d8465138e0fe460f93990692011c1c6528788ca0f14943539d8df6187c3b0877b0f714d7e309936b1162240444e85ff0b5a4d7a9ccc34907220e343a5826aa6bf05dc1fc8c1f07fa1e0460d819b184a15342af8c238e721e62610c5bb26492a563058b59184e184c2d6936b116623d43ff939918422d64613861326d622c4480880708ca06ec9af8bc703f62a545ac85f908ca184461180e5017e3f0c10983f907fa1e3c0bb8c1f18360d241e2839098432d64613861326d622cc47a87ff0b5a30849cccaf9273207340c0860f18494c162f185db26094e660d481ab26be2f1a610cb59184e11940dd85f9139618443078c23184a4e640bb818718360f140f881f70b82023461084592737110487753998a9a11940dd861326d622c4480889d0b5a15741fe8441183630841e29397812649a29afc5e30bb64d7c2325395a4ca23c29c9c08d010e00aa9c8c7410ed92016402839ea71f24144284f3d8a9a17ec91987411e794e36054802a900b2014428538ba5ba23ba9c4c463114b24144528580a70f1d6c3af866ca70b4bfc2184f958bae3e529c0c5bb0ad14df639c876ca6f7186c2a185bd0c6d4ca61b3908e90db21bc4364e919216225e47088969bcb02fc26e4c1d80f607424e4c74d138b183c3ca44659bca30749948e91152a119461386330b7a16fc610809d15f20f3403d8f7688cb2d649bd8bc7138a27243118465048630a40f487bb27013a466f29329183a2d649bd8bc70b421d5c118823515f20f3461381ad0c264dac9a088af116e22cc0bb817f0302241445c88f51836309445288f90ffe16e43b7876d1036308439c847d090616049be8e90a65330745ac875726522f1c30c923b1016241447788af26d6309c30d83f9183e1e0430587c10f2a18dc39c85430eda16c4610538382ee1ce41c85329983a37945ac9329184e08cc1e687c127034c043108781083e47fc2068c2926ff1bec3da5329983a2d644e489c508ca30a43dd9328a6fb4a941ca532996b227244e28c1d08ca30a431083f9183e108c37d92529bcb2d6460e8de5178e4ca49bdc5a10366186491d880b120a1fec457936b184e16fc2db8af9184a4de60c081cca6534ca45ac53738eae0cf2994c6192476202c48288af265230a430f937326d716b42ff8628a65327144e48465184e4ace30d936a9bcb2d6460e92b30b424ca461385bd0b7e16dc6108af9184a06b42a68603030207343fe8901113a157460e8af9035a073440188b911f21fec48288a50eae0f346f2858108f21dba9bbc6130eae1de420987a325ee18a2994cc1d138a27242328c2926524c029bac5490c794ace5ac9375185218849599373a6e2309a994d3730b3a1bec99452b3a60230743ab85ad0c2617fc31488b7117223e43b68739116623d43ff9375185218842119373106206a42c88af9039a06040bb92b318494dd63108c1d081a0fe460f820926ea107c1145375836e0f3420f90ec88cb0fe420686170eae16b42ff8629115e22dc48288b910a22244481886b11f249f43d384310eda1dbc2e987750eee1a541fe86730c9e231c45f886311fe20ac421884f1192236c35f8169066209dc375852508ca017c27f4169873a0e8c0b48344a6e718842119238a6e31ef49b7c60b0c754db60cd8568a6d7182c9b4c7c10c754d9e3c5841907da0fbc1ab8f92a6cb02bc01553638a6e14329b0c57b09194d7e2128228a6bb182429f8636a6b71dfc3c853598d1209a29abc905120649f29aac5ff1f094d4e0808242a627219443589051172202c45b931304314d462f1934f8bea1e6213ac54f04e94d367c281ab1176086440ac86f10294d2e20c83bca69318849a3c1c32602106c91c5345901e0e7c9a1c8f510a54d062ff85af1f0a073499fc8b3267b23d43ff4d3f920a34fa99dc779263e0fac7ca53398c161e043ca533786760fb299ac86510d6241445c880b116e08642e586289097212c48153338c42) (ReplayFast.packedGroup 6 0x202c91d88b7117223e448185ad0f024f1463c8a9588424e823b3c61926d622dc45c88f91162240444e88af120a202c2d685ff0bb6178c3078767152a4f049e5c61926d622dc45c88f91162240444e88af120a240c2d685ff151a1d4c20787a70ede0ff461286e30d661af463183270a8e1c7a546cc6b151a327a3b3c60f247631d42a693cb0d661af463780930a8e12d49de843f0ece156a9e5d3b30ee14f1630c8753081e1e9c3b786e30d661af419b871f0a8e31ba638c5690c324dac45988f50ffe22dc45c88f910d622c4480889d115e241440581ed0b5a17fc70090fb18e20f3454a8419220e103c2178b1121ba06ac19b8ab300f20742638c56903da48ec3c093c5252243ec70080e51f8631c41e29349081e2a549e4cab3017e325a638caa5017e31c29e2c5690f024f149e3c60f17b54f1687d8e0103da4f143b786b30d7a4f1c04985471e3e12d414a92a5213d4f1e6378c8b078a2a3463153c583f618643a8857f0ea6086420187b318f2327c1e28a8d18d548c630c841724614f0e30f8a94a78310649df53bda7661db29b4c40327413ca6611876c84d701441354bdb8f021e5a576c1f703de06ec1e34a8d8a9a061c3a0855e94db1704049815f02ba02a4073804f009612b4443c59b03dd15a62b487c10ad229b4305861b03da2f745768239151a221c31e4aed8ad229b43058bdd15da07b42da860b0c361e049bd854917b618dc03f85b717c21534301818103961ff4480889d277a157a5efc61b26e92f7630d81ed0b7e18ec31b8237151a221e197851126f614cc29f8bdb17be2f7403e936d017e221c0998b0b90de1fba554d33d0fd52246482889094db082430587812662107c9b482351e524efc1e78a6d0f822c2c0f64a6da77e0f3c30587c126f629b40f6809d155201fc7bb53bf8f024c22794c7c11e520f340f6860b16174dec04e8b0b1eed3ca65528a6d0c16186c0f687c11e524dec559809d1552103403f8f82a6d3182c30d92390b164da2585c07900fa2c2a9d7c04301bd074e20d93088397074c2b981caa74b1f049bd53318c3608cc99853a18c3e3ca29bcc53b09dd1fb628e85ff0c2612e49bc87e90fda24144708891116a13fc2b78626a6ff15342d381870e82180c2af53218a9e4c829bcc0bf0a2e04ba411c54f10454db635e85b100fa118c28d848ca2a7013c06f4f298f764dfa5ead15303ca3ca2558c6110f2115a62b4861f15622f8c5ea823d26da1e6e20e87bb0f354db65ea924d879a1eec87d4bd5a49a2f5c20e83fd17aa4a1e1a48846a49b184c2d6936b248b1d5c45b88b911f21db4834c73918cb1eec3c94c258c263092614c2871ea5113e227856495631e04211820907de108c30f878118522ac42ce87bb0f6530a610484230c3e30a2133c54f0c1e1d341334c29836e08bc18887bb24a5307e20d81c315630824310923915474d4c11749998b524de2418c54f0c1e4db22b4c78103da15a46508be50412107c1f683ef10620d244cbc3fd18d520c62d6861326d622bc4828851116e22e447c833b083e22ec43787ef116623d43ff82090c4227ec4fe8c790eae1dbc60f82af162206dc418822f046203ac184810d02220bdc5598c9b065e2a8c28e834f026204bc015828f0422065c83445698f020f440f686170ea649142b4899713322f8c2d6936b115e22dc48288b910a2240c43588f90eda1dbc39c86730d6e2f5c1fe8bd506924d1c3cc46b78d6e1d4c206927d07fa10c43ba8777185115a60f687530c2e1e0410483ed07de094c19d924d27723e441aa834926a602c4118856915460ff46344aa3865e03ac2d6936b116e22ec45c886f11f21fbc3b783fd0612044417b928718c915a6558891d154616b49b5810d275222dc0158aaf117206642a7860f0b7623e49be8568a6930ff4218832f15454936104862103da1d4c30b924d081a31dc2d6936b116e22cc45d88b911ea21bc47c87ff0fde1dbc35986bd18de4d241e68b0727424e9412181010a8e08bc2c581a90b36074403b84b2a74b188486682f704554e86310832f052e2a9440d8101035208ba9a4c2090c4206dc418822f046203ac184811105ee2a94639832f250f1474098812f051e08448b881dd20d149360f687530c2e49341e6928718ee2c3c2da81ad073e2144980c90510ca23bc3fd84310ede0a5c0e852878b5a4dac45b88b910d623e4218876f052e0a341498f6b22f6454c0348283008e1944135524d841218843a98617036e20c41178231249a2ac463b832f086221944828851073a0e7c2b9928105ee0a3c8e181e51ea949362d6936b115e22dc48288b910a221ac47c84310ede0cbc146839d1549491620c840303da1d4c30b83d1083e265c4cc8be317ae16b49b588af116e241445c8851120621ac47c87a307fa10c43b6876f23ff1dd43bb86730d6e30a614688c78c9e05a44638863109d309e2979274984b4e149b54c1f835a0e8414781d096b318443cc4847878a211a232c54f26d907b65ac930108ca07b46148c271837186c20e87bd0f352f1e20e8209249a4ee257cc4151397185c92249c78b6a4e820f6c1ed275e307a0f6cb5907fa07b460d4633a72a1db20f6c46506921d4c30b8c2703da182c3c093a507da08245e3840f184a271c57c85b5035647fc9d18633250d271e232834907721e041f6820d041617bc1f48c270c36)))) (q (q (ReplayFast.packedGroup 6 0x4ffc6464aa583da4fc43108b0918f6320c03f860b0c6e4dd429f809d154e03949f68c7c90a74e8c0e847e98ad21fa442987bb154a202c556923c9017184c3dd877b26d622bc482880b07f2187c5ec923b262231b2552c5690fd2501c429487f836e08c404981ee90a707b455287c110a648f40f686130b5a4dac45788b7120a22e440588f907f232145ec840f0ea607ec1fe9231184a1dbc6308c6d065e1acc14b8293078a2a9c0498547096a4a9479348538f8248f430985ad26d622dc45c886b11f221fc21883f907fa27ac4f68c8518c21d4c2068b070ede1db46368c810d760f1439d8853154e31cc3848715239a4bec8e54c7393da27ac5ee8c7f0a3a471c385920b25f648225eec6fd24a9214e19b8852954b2a94556c60b26f52a9691e86130b5a4dac45b88b911f20fe46428753277921fe193832f154a214e11880930a8e04040ae47e98ad24fcc9fc87bb0c3e15a40f693ef0c164dc431b93d1046e14cc29f8bdd03f6186428886bd0b6250243a8876126d2214c43f9235101624143f48aa587f22a9a43fcc7328022a92429c32f154e2ab45528463263e06cc405880f120a23d443f8853091a502e14583a2a6d31dec9b454098f761dec9fa53ef83da15a49f7923c992b144c64a54078ef610ac9d054058e8e1d2c37953f983da15a49f793f30ad207b49fc87c128074ffc64153f983da15a41fc93f8a80303bc3f553f9990a320c9fc86bd0b62186c3058637081e4a042a4832f154d4ffe65086bd0b621d4c3bc840927fb1dbc47793fb920a185c48187a2a6df186c9b753f999062f649fbc7c127a14fbe9f8877b0f764fcc30985ab27ea1d449b586bd27dd4f6630f86fb27b14fd630f930ea7e34fc49f9c3f918f54fc61fc93f0909323b442453f18b56184c642936b0d7a1d4c9f7c8710edd4fb605f8eeea7d71de430b84130eb21e8a9f4c5ff0ef207f420a9303a6064f9e2b9857113954f9611881b70c420cdc080815d044e021c046820524dd4dd630d823526e94f8e3b0861f0dc6109c3dc47eb80fa1faa988c76126214f8630f86f90f6216640829362a7bf16b43bc841526054c9e31084690a624c9a9eec7570edd4f6e2dd8b068e4718842148722a7b310ac3da53d78c42178c2158228a4ab188492a53d581b200aa92ac11124a94f4e2a6855ca7a3188430585bf046618ea9e7d3b30ed14f263598718a78b186c31d8637276b152411c53ab8c0606046a14c7780fa3d822b4c5690f8231da42fc61910bd4e9e30c843110ca21a448288f5101623cc10c93a38afe1dba9c0c1e51eb51fae9b68131110623d43f547e980fa21fc3f4936d026602fc6484c778ad2182c5ed49f788c61232418c7bd26f51e6e30293b48ecf09341c7426b871e09ac1c845698ad21e040f6876713ee4da430f81fb07fa31a4418879b18ed20c63ab883093ef07b42b481fb0ece27e44fb821519421d4c20783fd18d220c463b9301161e0d2420c93bf041608349c05301881e1d4c30c81ab0b6a4c049d15381878a4eac87648318c3248d40d9880b101e241447a886511de1fec429843107460a34145876f0ed6206c2d085a70e722c3c4188c9ca69b1ce440347cd801a22b43e65287883a4a1a54ac78115294d262ff81fb24d318649a64bd5869210649df820b041a4e9a583c74d106127ee0d581cc932f0a1486648078a9e183c9c047678ece15a430c936b116e22e447c88af120a202c0f685ad03f608543dd8807047a08fc4fd81bb17aa265c1e2834911ae1dbc3b686b30d7a1ce4647838f0126151c58348d78c32235a5eac61926d622dc45c88f9115e241448181ed0b5a17fc0fd8753081e4c0c3d3876f0eda0ff461287750d661af435d8739052e0a4c5ea83c506920e441c781db254a3d8c7b6824b086a4bec7b94bd598c61064049854717aa2c1e95284b493f718649b588af120a202c91d88b7117223e448185ad03f631e43a9840f0f4e1dbc10d8c250dc61af4075829718de024c2a3800524ea13e463948078f7615a430c936b115e2414405923b116623d43ff81ed0b5a07ec3c0880713f610645838349268e49a458881ab03a2085c03b807900fe03ac5598c8f138b0cdc4e252698c324dac45b88b911f216b4635c7531e512c1e1e790ed081e2c4463581ab151b05fc0e649fb8c322c1c63c81ab0ea6103c9d148078f7615a430c936b116e22e447c88b11202201c0f685ad0bfe07ec3c093c503762a349a483c51bce378c9e789fd13f64f4435e8c8f0b8249a40f88093011602440bb8191042600ac9e4820d098617da9e8cc230ee14f3e20793cd883243b29a4c1ed132e18649b588b7117223e443585ad0ea6103c3b783fd184a4d2435e829718c610640498f12951b07b43dd93c50bc6183c9e0861926d622dc45c88f910d622c4480889d115e241448185ad0bfe2a343a9840f0f4e1dbc1fe8c2526921b8c35986bd18c60c9c9e5c5470e354f1630c936b115e2414405923b116e22e447c85ad03f631e43a9840f0ede086c61286bd01d60c9c1978c6f154a31c604989c58a8e05723b3c5690c324dac45b88b911f222bc482880b03da16b40fd82150f0231c411e823f0ece4f149e593c313894f2e0dd86190f020f141a487950e721db446bc7510afe235c1de49c58c324dac45b88b911f216b49e589c50e721db43a98996a78b18649b588af120a) (q (ReplayFast.packedGroup 6 0x50062ff862903f622bc9468216a7ff4bdc31448a1a4ca22c4314488f911e22829fcd3d324ca4fce4588626890f1804220848727a54fc60de802aa7df17cc28753ed8b5e18b29efc0b700554ef63a6856ca7730d2c0ba53a58d16116a9cad3950ab54e8625f8506a6ef12e427f53718baa13fa43ec1bd02e91f363e6887c88cf119c43e534f8f7a4d3a9b5c47d11494d8e343845aa6bb16e49915359a67a22f42da93a313314d5602a868f04dd4d3e3b093418ef61eca99fd28d266b22bc316532d8ef61ec2990c4b909f94c4e1a483b8a5b74c74991819d08b54b56029845aa59704048e647d5897e14223e2c00d0fb905ee018817b01061f143ea529f808a01242b3529980d6167a942c6070c6d49c60df802a960f185458347eb8a361faa931c613268149863099334a48f184c9894f2d8c4249c2774c54d24c527ae3099260920317044f548ff84064f7a47ec5fb1dd123d62d6937691e7105492348ed8c3a4d8a12dc68304b52386309936a91bf19c497748dd84a24b5242ec67b10b923661458f2c919f092c96548cb851e4a12124c2492531231612492da9187091494f421b8c32086a139c24704e518b6309862c868f092c1a3434384960d0a1a2c24b06890d06125834084ef091c13b427b848e09ea151c24905450a7e124829e854b092415242a184920a82153c249054d110e21a8442888f10d42234259848a096212fc24504bd13fe30a84fe8abf15342af455b8a9a156a315c6130c551e8e30b87a2842f186410b421d8c3208723d2c6170f491e8630b87a08f53185c3d445058c2a1412281c6150a0513f630a84fc8a0318542804257848a095a006c8ed00191fce47687f28f8f23fc3e347c591fe1f12439c8ff10e5216e47f885a903323fc40c48bf91fe233a447c8e1111d20be470882e8b0323d42c0482d91ea20b245ec8f511e5176648085d891172404445486390c6237a456c863119521ee431887a88cf22b423347e5915a1f923ebc8ad0fad1fd646e87f4914f23f445348a991fa2362327c8c30c9d229e45e864e90fb231432747c7917e193a2ecc8a90bb11606453858088cf21f4233400d8f8e003298cc75315f31de41018af884f3091c13c53118366086630c82188c4f184c313530f80420d82982c5b90c1a4c823d3c6170f4d4b4e3ab9236a46b186491a444f8c1e113a4f6c61f13d931f63e08c7c90ff170443f4bdd8a5e2f72953c77b27414a761299318a537187c9b844cd807e1332618c24918614a263469288a4ab094c953525387024a6a91fc38125a548e630f925284df0934137426d849a09b222bc43908ad117621c845c8e6f154c39b41758aaa05d2134c24d04d10a0e12782828c7b186c31e463b8c3618ea31cc61b0c7118de30d86368adb153c2b645678a9e159a2b5c54f0ad5132621e84c888b310e422c445b8872116a284c61d0a1118fe30d863e88eb10ec23a42b384a20aca285c61d0a15141e30e85068a1b1874286450f8c3a143a3dcc61f0f711ec630f87b08f6b187c3da436184a60d821b1c25306c50d7e129835e86b7094c1ad435d84a60d72116c6210459089e3108226a417188491c42298c4208a2115c62104551ece30f87b28f6f187c3db51cd88364ee27c2c75b26593c06128929c9907188491f4c7f836a07ba63dc049012931ce0e18425045f18841174b0988d6167a583c2170baa13fa298c4690a6212ca312c5af0c26074499f8624957312fc2784aad84fe1ac2552c04301292a8e0a8809c93ef06b41d1444f8a9e1d2422749ed8ebe2ae2482c7490e8a1bca245c6bd091522e635086c4916f1874234859e81f3188407c48858d6612aa440c61b26b9200e231925d0912220444544879e02121a3ffc6131f0a22dc45988b911ea23e43ff88528acb184c9aa448b8a9e01fc2da89050afe15ec0e888011006238445c888511f2122c3b8843f0e721592429c5b500fe1af442946298c2618a24f5c547012607bc2cd84b2920b153c2da86bd12061dbc2be88f711f2238445c88851006122c0e5843f02ee159a481c5b500fe1af40e8836d0edd22761198f9091070f140cd939890df18640d5821890a314644fb484b849a4d62405c84b08611fbe0bb93228fd31af43b746bb8efe1df4336456991ea220a257d33f039504ae2b481ed025616142c484af0ef61eec987455d8f761dec94844af8b42161c35d85bd0b8216e41fc8c851612320c64087530bfe15340c09233116222dc4598901117223d444e88f90ffe15743b781cb087e1acc03b8079095e151c55346bb8d760fe49f885a1190a2c2463d8c830ea601fc35e85b70ede320447c81811172200c0e546bb8b7e4fc4583412b8ad207b43f48aa50d6e48f40959407101504ae35b812b24791ade30593a48257184c31183f913d627b46428b0918fe16b49b587530c4222bc45b88b31176241445c88f510de2144481886b11f21ffc3f7876f0eda1aec39c86b718da070c2128aa3155a090c553822d065e01e407581cb042204aa556c62102024d3c1174aa3884a070c31085e315464c12552c1ed0fd215a45528aad0f76202c8e68c8d19062f8c58785b300fe06ac0e892491e552ab69f88c7327e231fc55691cd8c164f1263fcc8516124c045ec4aa5a80e2a9263ec60b26e92a962b481ed27e22a94639c7c1160f500c6464aa58ad21fa41fc8aa4955b) (ReplayFast.packedGroup 6 0x400a7eec2c705ba3f72adbd5b705960b4c8ae55b7a2820b648ea55b58cee097c12c803d00720a4c7d451a787ae469aad9cb0b117553d62d194f4826702fc09955b18d1a09a2a8ed51d0edd44961479124ab5f0a140f655ad815e49bc06f55ab93ce25ac05e891eab53012c0d255a78c0e16dc31d55a58b5a18a23c8c60f0e921e42ad1c5fd0c4d4cae2fe932aab43013cace559f823a40a2acec0a901c1566e39c9304ab3302b40705413a8261afaacbc0510ad9565602880550acd564e39c956caa1b2c74a82c1b30eae16b420b950d29b7536c31451e5a3ca052c7f947ef917a4cf43f748238b724c14411873902ee5412ac8c24704960e82ac7d527116117364088897101e186407784630b02173427f558d8e0248e2ac5c5b503991fbe2da92d30fde0732a82c7572a09562698e932300a6067aac3c5e10bc60fba9c5c2a905d10fae20b83eb24611e863b6938b0f41131e263802aab0b1434285859b0be608baac1c5b910455606359876ea4df012c0278566845755a4116822b038249baabfc0fb01fa00aaabec5af0c510d7632a835caaf71afc4568820a7e711042fd925d11164fcaabcd0cb07ae42e2abbc5f109d555d6104822aaae7162c2cd84b0aae314f425a556f89d617c455854c9a9924c42ab6d2d310e2159207fc47101fe1422aa1d2bf04ed541ea8383692a85541e82783712119540e9f595072a0555ae188822eaad308140de8228914317ec45055678eb20e7aa57d4af088555962a3815e90fb081443e556385520bb2ab0c1ad24c5557e02180e0aabb145425c8500aa8b525c4075373a6e6551498f555b85520fa2aacc78107d9555e2f887b4a7e307049f8555580f6072a98bc1810b5207ec98b55538b4e16c459a55518eae1d4c5cd554f820208b22a2c5bd0a8a12ca9c4c6152711553637d8718aa9707ec43755498b6a01eca0b5547888244329b9c1b326e555164098854aa870d9c823537388224dca813c11d204d4c5e0d993172621550695087dcaa7f151c25a553daa7a0b2c15f82d71fb154f6a9e8fc7058a44c2a9ec2b905a23f12a9dc0512a731a3413755318b5a54c2a9bc1ab262e21baa9ac5c90c5154ce3d392f70c4d54c62d385b5167954be300855eaa5b1a8c350859eaa5717ec2af55298d1a1d3aa93c88b09b954463428792a1d3544487454f7a9ee189aa88c36b2a21544e0d681cca1d3544c87455258e821804319552388824f4aa90c7530eae33a2a8fc76d2a3b21c4313551b8ea61d5c59355198ea61d5c67555178b6a22f499e876f0afe0732a8ac0a7053d544e1b3909caa230dcc846550f8a6618f2a86c5cb0b92272aa85c2a905cd542615483f0aa0f215c4875505835a271aa81c41326e554067cf8ef10246406aa7fc0bf1ffd53f63d987b50eb61bcca7dc74b0f2550e635b860b0a7e50e494854f9817e110480354f7a7f622baa7ad307299953ce03c81ca834f184427541a3834e004c0d149eb8a4602fc4f554f18302498aa77c54102b153b6305877b0f2d53ae0088096a9d305fc93154e7809a037aa72c0b10055538e088850ea9c3118c5bb94df8a661bf438f54dd8bbe18daa6dd429115d53661cf938f0ff5535e0348aa4a9ab10f42fb54d38df648e2a68c8712465533e03e8130a99b17ec31354cb8df2141aa64d30724650fae1f587a6a98f4a3498f54c58b3a08baa61c27d0055530634f86850cd952fe9198411040622bc9469310a97b21549a18813297724247ca54b984124efaa5bc04d04dd52d63a9876c8c4b01e431254b38f0e0fb2a33c0ef28ce1402a58c0ef042d51661019458a95f21ec4104109840e0424113523183f648c2a56c1fb043152ae23a859ea95303bca0a488f8c024974447855aa94f226440a821aa94b17643b98796a8db51b410b54a38b5a527aa50c81511f5497e92f8628a93f23e4a4ed31b0c51526e0779022a93302a406f5497917a1db2a4ac7870f71524e2348506a923174c26e548f8b1216740f7548d809e1162a45c59d03e152262f984f0a90f1a2c22e548581de086a990c4632641520e2fd85a30a3e11049fc48a19142157aa40c22f28ff041c086802aa8fb1af49ee547b8a5612fca015479a8961e62927c52b249d4e7e03e86bd273d51de37e88eca8eb0d5c39b54738b0e166c0f954718352085aa37c68f25e922d644b88b4a8db15f427f546b8a2a4c82a34c0d30055519e2ea8216a8cb166428754638ef61eeca115461835a2662a2fc4290451517629d84eb28b717c43cc46338c66157aa2cc41510dd515e027845aa8ab13f474887a0a8a702a40715451a4ca157aa27c425045151362d987390ada10fca0ed41d0911512e2f884f2a8931d8421487b8a88f025ca22c01b033d510e3c387b2a883225c408543f8d7617daa1ec1cd287715fc3b654398be213c4275804f08b9454e0549152a86f012c06f54359a82072aa19c4c109d550c63ae834d0e6d50be2e987a0a85b175c3d1542b855e0fbaa14d28d25ba3e567ca9230a84f1ef4a12c77b28471d8421387b2a50b16dc94248c9917e2322a10d41706da4f72a0fc209045d4ee6010819e960f06fc9dc4895901e2254583541d8afa0742a0dc77928331d4c3d147ef8e721fbaa0bc1ad03a1505623184fea8271f1c464541180921162938c1c524e1503e082850aa81b04140ae54038dfa142a933d2670ab5))) (q (ReplayFast.packedGroup 6 0x1e626ccc5950b2e18846cc8da11c8a0fe45a18eaf070a0dfc1de4e459b32399c72283f91d5f186c30f858516d22dac47f85fd0bf62d8c5b3874d264939163108e449d1704ec9c982ab016d399e12c80b91b4216542cb838506fe0efc18382fb05d939161fc8b429b4b17ec47f4da19b320fe430f862116862dac99d8b5c9b3335b412c861f0c3618846258bcd189a36642168c371bd62d7c11e85ff29b608442d18dbb033631226cccd6d16be18746238621179a186c62582590172179c2ca85970bb64d240fd8aff078a4f6c62485a3267e2a5c19982ed0f320e041de8307077d35b630f86211d86187c310840708122f4a6b5c5950c3e165c310842d06260efa474c05d259d104621682fb077d0f7641f833084e7029c1514259abe2104419382f12be24a3c20883dd04b20d9415a803304ae205c9738819107e587c056827284f3017413c4273866218742f386210bb6045408e812911d2044c1888309061a01647228eb904e60e647458ea51a970df43cc48e99b4236643848da484b3104419395f104b20ba23fbc61d0c4202a4afb425987ba104494782b506ca096440c883f056a58a421782b506ca187c31082a904b2205c6a588e925ce0c34216830f1b420e5c73343dd88224a3c15a83650c3a18846b58d6d2c5a02b41ee96290fee044c1868065085e34e23fbc365251e10446b58d6d056a58b41ee962905521fdc2178d4a8fef1fdc95f82589a97187c30d862111d20c1c2168e351baa0f1412048e98c3618846f58d391d5e3a3a3fbc6e3064e187c31082710d361fdc191839708590966122825b04ae0964474803d0cee352a757c1e504810f761b28d6d056a0f74198811d02523664217830d1d5d0f761b282b50066095c41087d11ada0f7423b957b06ca00cc12b88210fa23b3c76bc67d25dd3b3e767870f1dad0f7615a861b0c4258bc26580db047e37e436383dcac5f187430d96290a9558ae36682a2abef04d4afb5629822a0cc2abdc6770d2a55ec12c560b8d2a1afa769c129066135ce08a80e09adb091415a884125423b4a6b5c411064e57c41784d1d84ae347412c4d5187be10b268ec6811ae619dc6b686831ad600cc01e8d1d2c523542208c3350821581eb03830105f63612b03cd971ce30bf471c4411abe210441744d599ab239e418a83191c5e2aac6c54d598d9a30c41518d8b00120c4c9678e2e88231044736928f056a0d9473b867d04b2205c973830d060e0c3c6c58e2f1cf2017c9674bcb80d200aa208c5e90bce100c92b928f06ca58b45e582e12c56205c973841105e60bdc6ac8d4f1ccf017c1394bcbac5a4a3c15a83651ac239dc33e8259102e4b9c5e58e2f1cce10461cb960b0c3e1884209841117a5399e3fb82730d36017c73c83111b152f2e15a83651cee19f412c881711520c2c1848e791b1658bc30e8bcb1cce581c6238a9709f237740a58e709ccf0f4c73383a71cd52f2e36386210506582c34986e9082610545e5562f8bce176c00d827d2c160f4c73383630e621e62b05c61f0c422f34b058c4cac5b57c419a82e8ac57091415a8ed384b6095c12c8033007a19dc3408d4b8cfa352c7674ec3979a37162078c4c9a97352c6e28ed31d8658a62b195d6ac4b017c13b528fabe217a42f38d572c4a38249478e272c3e38341998303060a0fbc70b8d8107aa581c54b561f864e0ba2947d28f2c3e0cd4706561f8dc61874310832706420c74054806f2c3e044a947c2b51c120ba417d928f0d363812b13c3c503e94b3e34d8276a51f0bec18183011c0a389c6c0928f259e30c2b12d5f11aae187c30d862105c23834154842f1ba2385c709842d2c470f1411e562180be1a6413b561f826e3742b05c417186d57ce0fd85ff042557c6af8960b2be6186c310823d03ca3592b0ec38b2c3707cc11e56198bce176cb0656158c5618b42e39614ac2f0f4421656158ade13fab09c75311e558461bf81f2ac1f16b431654cd8b465332b06c3810f31582eaf895ff2be558269f48b64ac0f18743108bcd2c0b03bc62356038c36188411f55f3abe2179c30d86210bb608f4af695f2ac0310bc75d55f38bce165c2ed85852be607caaffc61b0c4257f60a1823eabf709dcafcc6bf115a20aaafbc065022557d630d8621047957ce1c58798abe3379caf7c5e70bb657b61c38798abd700e412b463b9d3a39ac1498e12873b16fc31d439b873a15fc1cd55e985260a547a955e7871e158c1c640c78076110c95680c6abcb4a8c36d55e389364b1296cc05f0d320cc496c8276a0e7578c83983712299578e1b4836720c54cfe077851d267e086aaf0c4630a3213faaefc11123995776398835eab3b010c09a959c8deb1bd42378506abb7183425f852b2bb3114c275543f8c2250faaebc4a10d0e012422e48098abe20243cd55d5812624040f786c30b364bd425655d38b5618b297dc67125f5574629b83390e35573e2dd808d033207baae6c0490d0e128422d55cb85c6013407347a18ea61e82ae4d1571ee20a1c8bf55c78c1e184497a55c583c2067a9f9c0150046037a892c68b0f253cd628f93f29e433cd4149828d052e3c8279ad125052a0a2479a5125a24a3c92ae1c68d070e1d3aae0c045013556fe0d694f0ab7b0e540b78362ab7756ec16282d7227156ee7f082bf1f9d56e6007801b0341469650c8a1d270d3f767ee91a5058a) (q (ReplayFast.packedGroup 6 0x36ee16682c11b160c3472642b79a9e35846ab82b7061a35726bbc2d705a238324ebc2cd03d910466bb84111bde03ac4eb82590bd2179c30d86210bb608f41e281dd13be352c1f649df8b2616542cb8585251e359c6dd821113be0b7475a49df8c3e18845b88b4516fa4cec5b749d784b218742f485e70b26187c30d85970c42176cb01823d078a07940ee93db085a0cdc0ac870f0a82151c3cc838706fa1d2c0ba83f108ae094418382af00ae01d462a802b03da275c4ee89e313be276497e8d6c9aef10446f796011cf6594cb188d4d1aee09642f285db0b0a580c0a98ecd2caa38ac1c28387254a373476d93231d8e13b4108855909a22ed2b2ac2d703da0a1c17d8e48aca7186c310823d1d7635dc12c85e90bce18841e281dd251e37341f6821106f2587c16b8e2aac63186c31081e5029e0902b00c4112c0235dc12c85db0b0a0b440f696531c560e141c392a51b9a4c8c76d96311d8d594e1428291052639246a68ed12ca30eb4b1b441188223ab2b27c6850d89592e371871a9e6b080c4374d6d8b623cd269ac6892c9910466f784111a6a03ac6b6561d8c36165c31085852c3535b66b2964b2c060964b0e964f2c06165430f861b0b2e18842c28da107020e2c1df842d047a59246b6561dac06096430d85970c421614b2783150e360544b0e8da0ac9f1c3c34481592c9b011c964564bac06096497e964502a2592cb2783492c9a0c54b1b871aac9f096430f8621085a0ed4b26d63903d9592e12c92fd2c8a186c310838d03b608f2b24c5e70bd20c3c1f856459cd607b2208cd350bd2179cb2284112c8f0bd41f852fd85ae4bf2b22d603029e186c310823d0bce165c2ed858503e60e0c3cc44118b2a187c2cb8621082134d66b28d351d3b57dc7474d35ac063ab4b22814f2c8e1c4412c8d351d3a0a540f65647829e3684709861b0b2e18842c2961cac8b053c30d85970c42161416b8da12c3a4bf616e8e229bdf37bc19b92fcac870b5c6e8561f968a102c5b755f184b2187c31083c503da04acadacad7168a4c045be52fd9c0203ac6f7815b1bce35546ee82d106ca179c2ed87090e1e37e43cc8dfd1bea0e1c1c488df1ba24a8cada4def9aaa37bc6fe95f11bba0b44b0f4def9aaa37bc16e8df89bdf355412c961f25fa4a946f78e00ac6308442ac8b789bdf37bc6aa85e50b26176c2c287110e2a37d42558df909e637cc23f84d7190d4bf612c8dd125fa37640f682f31baa0a2470087111be9587e12c8ddd023258660958a78a5fb374401c8365186220d4950825f0cfa37e2949c6812c61096619a82589ccf0ab415596411cce0a0a767c6ab050534f601b8d3c9d5f374414282931baa58dc6fa4e6b9cd6384c1488d349d53129c04c4e358e8e19b25e7d293248509665e78de71b420e1c5e78e352c323abc12c861f0c423aa41e2842d1bd53aa61e68e7f9cfe0eb46f54e7f9baa0a146e84e359bba2f3eb0c8eaf0c3e18845e78e351cfe39b271acbcf2c323abc12c85e70b2a187c3108e35049e57d41e281e5085a587c69c86a505220a0c70b801f00de098c1bc83870e6e19b415686f106413a560ee823c9d173b3c12f4e35979e5864757861f0c4238d473fc42d1c8b0f14afa4e3584b238e41458d3903ca57d25e7cbcf2be936de09d9602979f0d9415a82591d5e586471a8ead0e0639142f48e7f03b62c1c2ca85971d1e36dc97e9639077e09341c08bcf1d52575c74a85591d161fdc75cc2e3063d3a2e6b28eb91d1608444c352fd872e4bf273fcead04b23abcb0c8365056a38d4722861d0b2a165c2c281f32c060644b219645049e3a2cb2383bd1ad60c1c18a8ea51b26394c73f83d7147a13e43878e98ac8f0ed474756458b2a165cb1c837f077d590e2c9859704fa03f403a4e458c3e18842168e8e9c6b39ac30f86211c8a076c747842d072e38d497ec313060e0c541da8ea51b6e364c7298e7f02ce30c41eb92fd068138d671a828d1d3958662f485e705520fc4b0c938aac83197c140802aac7f1a94141563d80d2019418f563b86fa3682757c5e90bce100c92b84030c36188494795f7078a08f475754c38556530a745c5e90bca186c2cb86210b0a08f411f8e8b03e6065c01582ab01f6034405b4e8b8bd217940a18e8aac7339ac71a82851c2558de352963580d20a0ab19c6c9054558c601c825eac5f37546e882871a4558b69219293186158a61c38e0cac1306445834e45ac1239146a3561f9a720a5c7595609852e3a72984d2411c5e34bc1438e0ca4834904142828b1a4d490669582911c0939ce27c92409c8b0a5c69a4d998bd2179c9844d6d8e3605440f94c57806e08447224c5598aa315c70282931c7d315e14682851c3d31567068e73051238ba623d50516852f3e2ed858506fe0e049914aab8c3a187c30d862118aa2f3c623960918ad09662f485e704b2100c92b8d6c84b3366415a836504b20cccb018deb1ba20c0417a82fb1afa37645558dd484b3366412c80b905e157de2178e6aabe31c2c700557bac0637aaaa0c81907b94a3e310928f25df103c206840917e14a3e30f8621251e33542038bf8a51f187c310840508163012767d54101893b0e2f485e70c3e1884a84842c9d73186c2cb86210b0a08f411f808703e53abe6ee842f1bd5399e00f866c9c8b1f7c0624d999b3217a42f38da1070254226d0c5e70bb6) (ReplayFast.packedGroup 6 0x57826cbd0ed085e43326c7d1b30572478a6c5c5b70c0e4c726c4c5f50f2d34e62a38d5491b33c8469c88d922560a4479f4d85887210ec2e084b09b0310546bec7a31af715fc10c4d77802e009406f80e71ae315040d34d6b84aa0b64add43e187c217da6b3c61f0aa210ec695c7611a5535963c085f69ac31054a424d5d8a56069a6accd590a2a147c5284d5994aa146452741a7887210f40d34d578bfa145425c958f2999355621c843b012617042564d4f887210f430884f29a9b1704aea4d478a8e025269ccf211eb6451c14391769a5706ec2cf4d27a9ea0862691ca5714a6110453148dd815a237268fc6e32791347615482e907020fa25ecc6070acd232e34f86cf0cd91fc62e485d724d118ee2ea9302856f003c00c80e284b3096416582b684b3096470642b785b239da12cc2d31c45059637b86f10cd904fe15b8de70c36188411f8259027e050c0a587f1056e3a6409b8d9302ca3a9427c88cb1cd6277c31d48cb8c3a07b41ff8b6482cb0adc3f88e9d1d5a059409f82592c921c0c1ef863b1b4207b41c08e13057e0b6472f45858dae19b2161c24711950ade15b813f0c3618845ec8585056e059409f82591a3a05140218d2324e637446ea8e011bb21c446fc8df505860a240f64d1d8b0a04fc12c8d1f1a39348e2f485e706f22aaa68fcdd51a4658bc14789df1be934760b282b7064e09640f683ff1a3900b601683449a3b187c3108b6b1686103c2188deb10ca106494692dd1f2a2d72555d64707d9218643087111c9238ac1438d4c90c321847028e1f051e349a430c8611a560a246a34861850e0a5471f45e5828a535a2cac06901290ade15b858582ca58ec160c5e90bce0fb418383f0856f04fc12c82b70086013498482c103d90ade15b95ef0583347c16982cb1c450ade12c81ed02ca0f4409f83650bd2179c2f285db058204acaf78c550e1e10043cc886106fa1d343e883f10b0a02b492095d7056d161662a8e0d0e0639e476b8e76858309640f68e491cf60a14145828d1c56353469a8ed082cb187c30d8621058210b42c283c5047a0592124c2510566199401541658bce176c3cc86210c3e0b0421685852be205941c3824882cb188430f82c1085a16142f385db0f320e1c0b295f08b0b16146f38d1d0c42187c160842d027e16542cb83bf1ad60c546c98ea52c06052c55584f91d3116166f396030c42379c09f861b0b2e16140a18da10706586a68ecde7027e09643f8863b13be57fc735463b8c760134964868d1b411fc669c813e858309642ca85971a3a3a7416087f1251e0f041798e53058e3a82160ce9d058204fa69cc1492c05347668e8d4f1bd657d40f28d392bde385c14882951cda3acc3888eba9a9f09642f385db0fe2353c6fc879905b20e1c6e84d4fa51e0f1421782590fe204fc30d86210482052468fc5e70bb639dc3cc82d92c51347612c81ed07fe0fdc5af4bd9829208fa4efc689258d1046207840716650b06abd81491bd50ade27580e6849337446fc82cf1bb9059617a8dd11bf20b0c6ec413f882205946c98bd9027e0924160816508220adcafb82d11cd90ade2f485e7056e36dc4ef961c97b305946b2413f827e0922160c1650582379a4ebd22f2bd50b061608165082204fc6c98db72c3a3a3c2f485e713ae277e1bf8d1d1ad5275e6db82592c8904feb018165082204fa160c16508220924afb813f2c0509260b28de6827f04fc6c941658822059412482c11b2e36046a78d7d1c8a0b5c12c86210256587a3f8c61f0c42277a160c24902ca096430f862105820f143f88d9913ae277e4ef8be5080e32124efc40f08122f624ebc24905820f1430d8621047a590c6aa47f18b26165430d85970c4216146f58d671c2e37341208d39027e1fc44eb8e6c8fe30a441438e711cd90b06124816504b217a42f3862105820fbc1f6830906f61fc46aa8dd11b5237ac16b89de8fe30dec12c86212c0604fc3f8842f1ac236c46bb89df8422587a3f8c5930b2a165c2c28d671c2e38e47368d772b5d0b06124816506ca164c2ca85970b0a4a3c6f58d671c2e3734b01803905ae34e408a813f1cda0a44aa082568493059412c85e90bce0de41c283ed13be10440b285e70bd20de41f682490b2a165c1e182fd0581092630d86211b2e35f4b11928e82cb10441b2861f0c3618841248379070a0e1c68f8d4f1afa363c6bd8da3047a00dc10881670e4e071c1e28189085a1fc41e881650689347e12483790bd2179c30f862106020b042168d1d861a0fc2160c61b0c420f1411e8d551bba0b44af842498822092416083011b010b0620882490806096468e8d4f1afa58c468f82c103da0a1cb0342c185820bd46c44d1d88220c04124c3650c3e188415b82491aaa353c6b08d571b7638242168d1d061a0c641e888171aba35c495e8d2f8d9a0a82124c2b7049200e46c28ddd1b1637346978d59050e0c4c7174d5986ca095c40b92e7257a0c346ac8e4c9b0b09646f78d8503d9367639383449b0b0a4c14882851b3a347cb288d849bdf100c6f782911c1239fc7578d229c13373418992409bdf09640f642498c3e18846e88d811c1a36ec216830d06320c4c1e88e091c4e3814124883525ca3734693924111d1373630d862103ca04ec1204dbb84b2186c31083ad078a07b4120813b24810ade15b8dbb1b02383415d830d1c11))))) (q (q (q (ReplayFast.packedGroup 6 0x572b64c4192ab55b1eb36880ead8b49bc070405788a24a7c937959500ad1be63e486f90a66177c2f085070b321ec2990c51326415b0e3798770ad6716b4207875303564a3c3f888af2d66272ab60d29709dd5afe35e876aaae311240499570ad7b036c0af56bb8b7e18e2b5ac75703665ad2b5cc66d09820ac436b56b5873e215498d88132d695adea5c88ef11f24a3498d96b5a46a5ace2e58628aa3f16b4a8f56b1917a1daaa1dc57328755abe3808770ad5b1d5c20581b307461dbc2188e0d04395aae2109256ad53437478f8291213d5a9e0bb81eead4b024c1998f2102bd5a8e1549586aa8b48ec3ab9544ad431d5c205966cad3f0cbc21853778a2a4ddab35c4632cd55a76220969cad33103cb4c568989725a22b4ec5a70c02156ab4dc3f703d95a663a992d90ae649fab4bc32f18955a560d992d896131d8c58456939a364f6c664566b81de12e4b3540e385c6038a20ec761083a5252b48c33916015a3e19b8b009c6b1d2c71a568d8f8214cc942568ba5ca1f72a53c0ef294e52a2a4bc753098e2be44848573292d59ae10e94412d1149fe93f876c8dab100c205966b164d132636a84c8ad13145c27f54a98a4212e4a5443a98752167aa69c7bf0842534a13ac5b704e95a1e13182e8908b10ec42256858f821e5ab41d66d29755a0623e8580acff16dc9379626acfb509c665567ba1f6509c1e456798f821e4ab3bc86908611dc63b084270f710db63b8836d103558be2da8753081e58baa87c6fd0e351f263df86f90a66543c3e48636aceb1d8421387b69cdb12e4736566d917a4cf49a18dd925a6562c40d839f07461c9c0b3966cace7103c2058ceaace31f5c041565b880e596ab37cd052602312ab36c34525720b0ab35c3492ab54abe41292af068920162058804acd31d2499148058eae06ac402837506d65364ac548058eae06ac9698805138d49a694692dd24d14f0e3dd93c2accf1d243cc56658eae16d443288692cc74e3c45e933d073e4b4c1b781ccacc31dec3dd8796acbf0ccc178565d880e103c682565b8816334ab2cc04d2ae9595e1b8915aacab1f4c14156538cbe199c3b28f94aca3169c319564983760f02402c369100955961e083b90eba0d82580c0932ac929ce580807d14e5591e96e87a6a8df0154a37564588822cba621c07b1885115e8928456ac871d4c3bc841527f959061c2963b80a209b2b18d4bd082e0e7ab17c76d11de4a3496e942d10dd56f6ade838eac5305bc1b056278b6e09d49d28bd8ac4711b4473561f859645bab0ec24d04a20b9ab0dd2dd2831581e2c4858b077d4d8e24c9362ac0705bc1f6559f9e3e567c86e56018b12162c1de49c78356271aaffc0ef09fd57de0328094abeb1d5c3a98c40abe31a3417292c6abdf0ed41b155e18b4e16c468455d59cf24e4aae5c07702b9119e39f8466ab1f1454ad140e3815a038aabdc6f70d6155d6346826ca977203ca5d55538eae22f49a192d3073e1ce419d8390aa830aa419054218ea65082a9dc5370dfa503aa92c2a90639391635e860108823912a91c6fd0a19043e087802aa9eb16b42fe874124cd535e13082f089eb162427a54c38646530c19051b5a36a0b1c911543d8b5a18a445988bd267a50f2a5cc7570ed9499e28f844124ce189aa48c3e9074e0c72a45c2ad04fe19b2a42c5232b45517e13e8074a8bb17f4abe54398d1a1e62a10c1ab15f1505e205840719a94bbe9778e171809503620792d90ae64a028e7d1cf21994c4e0d5875326264a3e94692dd251d4e56101840710bd4d062e49490a62716d447787fb0eda0dd4ac552fd8832496296cc753081e10c442f88650bae4fea947c40f24d350642eb886ea493102440584c6a39f471c31a91ce9e6b101c0d58f352492206a920d28d25ba086c2eb9418a34b106498951778b6a1dba8a1d0ed07aa42f2895c7bd268140ce8a482bf233140b681682bf20653e5621d85510b3d3b6e76d851517553cfe30f854f0c1e1dec0574f2181a2035c0154c7f8b76064c63f4edb8a26147c5de4e458b4e391276bd1ef0e1e479a768c2ff05f61ee2766cd1b098e3402763c0fd04fa39da75dd207241e135c7ff4eb585ea0bcc1e04eb3869e3a82757c6fb0f761c72756cff10ab23ea2752c6530cb61b12750c1b502e93a768a182d923b53a662c4948a9d1f37bc1414e7f837201d273dc3370a6e503273cc253049e0efa443c587110d39de23680749c2f101c70b4e718b4e4e426c9cd931b22167a736c54d0c02176272fc985130e00aa729c96f12da00aa726c73f0e760d143e5864e9c9306ecb13476b8ed615c43b84e45a72a1dc24d4c395071a1cc41b149a5934a26a40154e3f8372022c0f74e39883e55d2717c5b503065492715c409080a2e6a713c1c3084a08b2452c61725ba22942e794189c4714d431c85870b1614242f982269c3f1804a914e17880a10245fc486190c24c22709c7612349383614692d89c1317fca6d4a8d835a2a32702c7c1287138062da94209beb1844a2e44878b4a121a6f7c24f2c8137662da93dc9b9b16d4a0b4dbb815a572a6dbc047255136c62da95529b53070ca2f425b883652e2122c24504b5217601d885c97b316dc5ec4da3871654ea227c5b9089d131e3bc8409283111c6286850b08e2131a473c54f11cd13f628c846309f9368610486210f0218442fb4d998972) (q (ReplayFast.packedGroup 6 0x30e63a68274962304ac5878cdb260230e2587c3492d91253e5d8930116c125362108945a536162489548058b6a06ac106860b24ee20144a2894d03f60fe4a9b8cf302ee0604b178cef0e7209d24a6cb9d26322ec24a2c20d0f7a509cb694805880e102c207967d19e510460c287cc841b1044106880516360ff457348298e8a51d2402c20d082225140d585b52a362014b17928f26261ce43fd8b8b13f626640bb91131989201666483fd178908362088b11041a2b9c0fd894d129e1e0454a8b412c961d4c4028b25036648d4b6e94bd2c620ffc40a832707460cec587890f04e20aa43d383f10dc6082c18f80fd10ea3c8413082e6900b0d2420c955b07fe2c3a106c94508222c441e881ab0b6a546cb258805041a33ac5cc928f03f61feca9b899902ee099c673420d835610649df81f9041a217a402c8052d7a52ec0fd8bc4841b06ac1b283d1072e0d2420c93bf041a0fa487081f9101e54dc99e88cf03a21f2c03b8829138a0c441849103215259be14588e8ac97100c2079673178a0d24aad83ff1941546e54a8b10a49b0ffc4fc4b1188222c42589c3f507f22e2a588cb1116620fe45734b1188a259bc0d5931907f22f12228d46324991046588841108a22a54a8d8b1308325172589cb1327820ff456d551b881e2ba4a86c3fd16392c4ea868b12a8bb0f3c8764b11882211444a2945d116622f4457928d0b5a2a5458892dd251a0cdc2a386d5041a546c3b786b3164e592c3d34b11a4765414574420d866e151c1a48419277e0fa4aad81f904160834128821b01d627140ad8089011e35dc01546d5881e1b5457483ff1621355e05c8d56882311444a284112df20fe41fa8ad8adf32c541fe8adca78316b420596b706d65ad2208d45d115e22cc45d92dd117a21b49e08ec70afe10442d684310ede5be41fc84c715d15be6359832716661e9c37193caa7834f04a2e56f18ef62ce2a2ec5ad11c248cc3148ae50bfa1d349828ae0a78322bc94693c107f24c7ca318adaa78322bc9468add2476518c58f4ec7a5ba4a347958b33081e50642eb821896731d84213877107820bfc6cb49c7811207160e28ec688a325149e096f10b5a5acc59c83d108a255f4a2e88e10c5a5a842fc85cb177214442dc96bd260a560c2248b9b0e7205dc4e389fb0ff6193494688fb0ed61acc25a84ab253e166c1e7819f02de235a228c5ad2d6606ac459933d13f61144b7c94e929e2331ab7ccb8d03062f0a228c5ad08a22ce2ae5d107085e4372228c8b3267a27ec0bb860f0b72159c22895830356074403b88bb10da22bc9468547066e5b34ae5815d02be100c0fc80a924b2039ab7bc70117755bce129825107d14f064a28b392de616b4b5996f72d42151c19b93c0ad4323849198bc2a78316b4b59836507a222bc459928d267a5a84ae581f903f64f045cd56f783561d34133930502ee27ec931933d177222cca2e56f38f764f0cb694b3983562ce4b7983f51e6a0fdc1fc8f2b272a01dc5b6928d064e4e74457945d17095bce59c96b303565bcc65b94e9174d5bce59c96f18f760f3c87d56bda46a201440756af99a25abc67d53b78e8a5b0a402c8052d414e7629e96bca6bb0ffc64051138c1e4d72726c74d276d2ce6b5981ab0a8e393459c8f3507ee0fe4795939500ee2df49468327115e057ca2e80db17712ce6b5985ad174e07ec47088af11664a3499e8b389c9b06ac3dd877b27c2444c9488e4d07f23cac94689c9115e51749198bb49c9b5bdc684cba10a2a2e7a59cc3372b952cde1a484192ab62c861ff812a962f2ca41fc8ade928b5bcc6848945166e2ebc0d581fb133206043fd9537251e100c9538d0c928f0fe45d74945a46622cc99e8945162e2b7c4fd81831705251691988af251a17ec9ce96f107a24e744a3894506ca48cc45988bd115e4b749468adf03f648ec590834927862ce43a9840f28321e9c3b6876f04321ddc34a81af1c9a106487056f196524c7c47f8b2128c62ce29ced23311664cf4457928d03565acc4cc8f2b173a342e54a8bb09a1334246858b3719760fd4402931319e233649e18d0c9a174e7459a8cb92d660fd44028d0b19de4f0c66b539d962e183cb784b1791c20fe4457928d24764e74b7c83fd162d5be647088af251a48ec0d596b329d232f49e18ca4adef4da49a4539d9652332cb59934919e6100c9ce56f58c1e1d349284ab18f761dec55855cb8356572ab79c5ad0b6a2cda684d6f3166a3424b598d0b0f7643ec1e68bad27860fe467756f38e9a5bcc59b8c512602319468656f38c1e1d3492896f107f22ca4b59934926d233cab78cadf2d6659845d85477820a51dab77c3a706455b9626196e48913118c2898488addb0c84037c06f05055bae1e390faa8e303aca3856e98096068244cc899102a085a3eac52d0fa95b9e39c856aabab0f140dd81f71d325752b72c53d089213b2b71c065005551f62d8947cadc354d4a0c4eb384163acab6fc4e529195b7620581b310bd50aea15802a89ab1d0c26a86beadb7021c790815aa57315042774345868a4ae413b56a388425a8ab6ccb9d0d7a2d7ab50c1ab2d41572e10b81d101d6572ab6bc7fb10355b5633b825eaa2f05dca8b56d3879a43eab68c34908324d1a471c3c511c55b3e210955a8c8b0d14322825e9ac3080c6b0436d80fe1af41b656cd843a5b2e21880eb064e) (ReplayFast.packedGroup 6 0x6cc205950524c25a845b58431115e22cc194928d271e22f4b56437b97362e5c2078b172465014e10684bb067e4f0c029837b1202024c1e3939703ee06d40d2804b00a2251a480c781089e281c47088af251a48ec1fe8c2a86f74f0c47088af251a07ec1bd939703520ffc10c812b08060ccc6cb48338ea2167a1bdc8e1115e4a34419837b2d9e2c82419c42103f61704049948f1c7e07bca4a81a90dfe085c14180eb07fe04ac19982a90635014e106833f09764f0c41989010b5a17040498c6d272e07dc2cd81b5034a014c0289573095a423c35985110c5a22cc45e876b0ede0dcc3ab8b7e98db0cfc10684bb278620cc48083c698c706cc205821c98a306940b6960296274bfc91949018f02170404985470f7643ec5898197291e221c48087b1095a1c1c0278b0096271eec948854718da3532419c20d09760cfc9e1878127b6113c5038421162620cc5ae4b13841a0cfc9e193db078d015e2e0819900ad281e04983c71e224e5c0fb859d033209b484782870522429c76890cc928f0ffc09588b78666542a25dc33f041a12ec5d7894719b222dc686840f07fa32ec502c3c52799251e0fd81b30eae102c91d96dd07fa203c65d88bd26864f6c1d195e10ede0a3462848b7a50e0ff465d44bb867e083434e84bb0d3a083445b8087011a0cfc5038947140a0cfc10688b7011a021c34e8a07128e2384457928d03f606ec1cb83d1078a0d2446b8a2186ca238445988bd116223042d690df0eda1dbc1ff87270e7219cc095834307220e3c427817704c643d43e895f308ba1b8426b90ee928f25f44bd8bad17622d8443a9233081e4bfc4a34a07a7b62884502cb1307fa30945038a05185e0ca443a92fd18c52c4e20783fd197928862d6897d12f62ec45b08875081e251c50fc86510d6262696e931b2dc1251e2188329083249645b948b7867e083434e88b7097712ec9ed894703f617fc47088af251a4b7491d8cdb19ae1d4c20793030f4e49043bb877511c222bc946923b143e288447088b3117a16b43b6876f0e7e1a541ff929518de4bec41a82a9186243124a3cb912a0a2ec245bc69d067e22dc4c48b1307fa2c4c47088bb10da22cc45e85ad197a30bc3a9840f128d2c4e5d68b83176226363a993a8931322dc34e833f0c1e16b43c0898911c20ff44598cbd117a31aa4c4c5ad0f022ec45b08753081e262431485c92832242445e8f2893131d4c45988bb117a21b44a3c76f08620a5c20c8f12916f08340dd833f1c920f141a4858926951a7654a833e897712ec9e08d67170512ee5c883fd1949119e129824f07850cfe1068947116e3cf458983f9080e080c0498619131226345cc81b30eae4c7c9b996dd101a203c5c58327247a22f49a193db273a0e7c1d18bc1176e0f6c19f854d0b4e18042ec8581297212ec25c869d00c6119a589cf3d0b82024c7248b129e7b17040498ba51e7a2e940fd8cd32cb606cc3ab923b2dba0ff44078cb5117a4d0c9ed83a31a02169c3b7828d18953cf672483fd196922de1068947116e3cf41fc93190b5a024ca0b85fb0bfa4c1c9ed93e2a82f18a447f88af298e2e6a98cc5c1012639241fc93190bf617f49f1c3f5171a2e245c2959b292d4c6647f911387ea2e3279ecf3d2226238404988af251a48ec66a840f248203ac4e25113974e54145c74f3d8b5a024c88983fd174e1d4c20793a917463cf42e485fd28322e7c4849571117a560279ec40f0b5a18a458bc8af1176490443685472d9522de10688b7162e3cf41fa85ad263217ec2ff85fd17122dfc5c2959b2d6d4c6631488af251a4c7c1fc8b7e9e7b024c9ed8f3d260f080c1fc930726324c7cb6e83f7251a0c9c457939d24662de298cc40704062e5c2fd924708620fdc193939d16dd4c1e5c994bf17693cf62d685c1012617f431488af251a3cac0d4939703de31b61c48c64962f08342e080931c922c5a45bc20d116e31b49e083fd171d31b610688b701263cf49ed9307282e22bc45d928d10da4f8c29e931918da06ccb66541791c248cc5d14c6d971e3094193939d07fe31b29f1cb9f1ace333298cc40b171e33341ff8c6d06664e72983c20d01264c6445b8f3d27b616b42fe8629115e4a3498388b124ca05dc834952ea633523ca045307974648ec6684f3d99462e046b3d23b260e238245bc5ad0b82024c0dd81ef02ee444c1fe88b71e7a2e8a45bc9730b82359c3b081bb0ef6187c049854f0c1e31fcae788e72c4622dc230802b1e7e4c64b728b9ea6332e842fe8629115e22449f1946aa227024c2e081bb03de05dc7248b8111c222c41ff88c118c257cc05c9690a153103ca0b4eaf90d6172ca4e4947928e32e665c83f907ea2e0a65cccad07fa2e7258bd46316231eecb754947841a2c449ed8b17128e0fe45d88da517592c5e58b93db19e228dc51a8cef173a33cc2d685fb246607ec3a98e09260622bc4598ccb0eea4b7445e83c507fe1e9c3b78bdfa5f643d258bc407081e33ca588c3370df6502475785111622251c6784b118ea21eec2d6862d116622f4402d3c90edd09d630587c117bd08361068275100a253e3c0894d8c165a12402c60b24ee2c5a13ac20d0c1649dc0d585b5100a25344a7962f251e4c4c39c87fb170627ec4cc817704ea32e24a7ccbd07fa2ec24a6c7bd2cf52016106860b24ee20141e8894d129e07ecb5e83ff1621))) (q (ReplayFast.packedGroup 6 0x1b5447086ed146254645168ceb19521dbc154875527b631c447882ed0b92174c6738f21111602e406d808701fa337c0ae84410a22136a376c6ed0ea61dbc47792dd24821e9c07586e312031064aa046ed961e332236ac8af11664a3445e93a30431085e13a804b0b621af434981fb06da100c376967311c21b5419b88af11664a3445e876f0afe085c075842f02ba435486e96370e060c8a376c40f09761e0413a869306da012c35e833f0daa1bb43088901066e10bc86683c5128d240647088b3117a308c3b546d58d26012c35e842f07fe04ac19c86d48ddb103c1b6804b0d7a1bb419b8901085e4352480c33704ea345421790d30a26435c68c84cf1cf6573486846ed881e1a4c1b6804b067e10bc1fe83ff02560ce486690d3078a147c66044bb84ea012c2d886bd0d2611441b682150dda10b4854910721fe1c0c38783f92206440487e84bb19a51bb613a869306da012c35e833f0b6211dc3768753081e5034b2188bf0ede0c9c91e88ef07fa4b749208cb501d64f6c1e28ecd21f643cc387815b01b652349cd8cf68ddb1a4c0fd836d00961af419f85b10dda150448093a7064e0ca41fc83fd025632dc06d83c502b60bb418690ec9203150413a869303f60db402586bd0b6259744708337115e22cc94688bd0ede15fc10b80eb02b6036c59046ed84ea012c1fc83fd19f2341465b86ed078a43ec38790f28ddb0fe41fe851f196e0f1487846d5a1aa1a7638790dc8d27012c19f836d04ea1a7436a8b170b6204543498bc52a322c445cc46938d7a16c434988bf078e4f6c4808b9a8dab1a741b6804b042a10b485482750d7a16c488390ff0e061c3c881910121fa278425dc6c70d7a16c445f89c50652146428f86ed09761b7234ec36d00961a7413a86bd0b621b544f68bc50ea650343b78327065223bc5bd92dd08320aa43d390ed0dc652424f6c6d50d7a16c434988bf138a0c9c1948b7d05521064a4891070e0643fa36ac275081e2f1420786bd085e0cdc86a90dd0e1e1c0c86985190a3e2efc5dc84bf281d1a7613a836d00961af419f85b10d3a1b544f0cbc52c862e9236ac6bd0b621b544e2d3a71d5e10c246dd49d10d51b562d886bd117e1b548898ba6917f1d4c3aa876f0b92527a3aac75327f91b5619486bd0b620d941e290fb21e61c3c38190f121ee43d428c851f0d8e1b7446688d3115219bc376964308011a761b68633880e103c5d34451a47652849ee436d80961af423b877b0f76446c4f695110d890cfe13a836d067e11443198b03160a4fa4a828aff15fa0ff459b8afa8c670db419f8451009616c435e863316821d4c20783f9162250345988b25065204ac20c8b0f28b918ce02586bd06da0cfc0fd84510b62238445788b3251a22f43b7857f1d8e086420183370daa0f3c6cb436d80960cfc0fd85cf08a218cc1b68c5c8b9f06ac2d886190ea64a3c20789cb11de1fec43785cf0ede206cb40880e86db012c228833f0c660fe40d581fb0b624c0403f836d1a0a07441e787fb251a592c10c463387f206ac2ff96b329e253a43ff8c5b186a5bd4626433f88a2012c19f869d079e18cc56a8ae70d270f4487d84770d7a43cc38787110e0643c486690f721ea146428f83290d8e1b7446688d3257a22a433782a10dda1bac85e840f0d2643b4362964f07be100434490e88c67012c228833f0d3a18cc57d83f515fd18ce2d886bd0c651a7656a85b10d7a18cc57386bd15d25414a068adb06522c3c56b463395d2590c56e433f88a20cfc025436da1f606ac2d886bd2602240c1b690f30eaa1c4438190cd21ee43d419486c70cf21ba436c84bb917e236a19fc33f16d25acc5b5433fa60201fc79a8ba7178a16c40d5836d0e721ffc2fc9250841b0fe462541c5ac8a2caa025c2750095014e20c8d968097083419f84bb00a61a740498a6d0c6607ec0e2837b128e1d4c207804b078e281c78881b32dba52f4a05404b81261704576841900965a3a4a3c3fd1991012e3c0804b18a107160fd8093089e183c02b826d038a59cc1e3837b272e3c4484781a90522217a0e2c44f0c1e015c136809318fe34e40e28419138a0cdc07d802b049e0944532894713c118ce04985c114da2bb40bb8bc517161d4c2078c6d1782169c3a08e710c6623bc2e4961a98db183c02b809318fe262c69c8ca5078e4e5c0dc8c6c994b262c0e28c6d805603ec4e24a6d98e2024c2e08e4927b634e453695192ce6299452f89e1145a169c5884a6d8126151c4e2833718da057c07d80fd27aa29b2638c1911d6531b604989c501fa0cdc2a3815f273a5a9406b81911a992c460d994bb297a4b6445e83a3051a4f72580d3c31621281e1fe8ca886f70ff4619405389760cfc106805306f6238445788b1251a23040fd85c10126271419b8b0101d602e410b95f303525a9a1bdc5ad01260dec5038b1718da541450f8b7f08620c9c1fd8b6f273a2e4c2fe8629115e49040758c7098db2e349e08b9a962f102c2078b9a940f0dec2e08093037607bc0bb8a07162e103c6364a1f8b5a287a636c7530b5a106478989c5066e03ac867924111de22bc3b79233052e2d9a58bc5ad2d422e345e188b10bf61d04a284a07837634e41bd8093089e31fcae7826d038a10644e2833701f600ac12782511322256c4a3c8d9063a103c381910686f7024c2e08e4927b604541bd89018b5a) (q (ReplayFast.packedGroup 6 0x3a4619a81650e31388e2fe85758a4618aa27dc57509f61762281c7610f71140628185010af650ba62ec1031c4608d42ef85e30a1222662cd822688f71bf423d47a9915e4b7426388b30ea606b4206966c8bab147462e88af27422262282c21d043615f42bf85d50bae141474887a8918b0b1c4624c4380f2310a831d07f06e6418a99ac1812a6d3cd60d594e89d67101c10185ad1e6a21bc759928d02524cd2a07c5ff0c51502e101840704354ff62079240a7cf080c3bc93e70c593176448928d18b94f8e19794ce913318ac31685c711314bfe20792ef8a3a15be97f88af0add42a685492ee9c4708d471153e18b4654aa71fc20b1c7d4f362d695e09c3f169470f4e67849e399a404c60310114f062a795aca73f16c49cf45cd8a361732401c51310054ec6a3287b6a74f130436b4d8184064b7494687791b014d2e0d9934a9a4f15fc69353a38816103c674456f81de14749cb862d0b96171c2b7821b288257fa44cc57311314e862e5862a913303bc44c850098a303bc28e93970c56100c45787b9251a22443718c509a7f103c69f539d8a3a4bfa9cdc5252ba54e5e28e862b25fe22ba9cac70f09dd4dce23584aaa6e31084a4a4d7ba51a4b743d287a70bae35ea627c40f10ca21ac93092dd263654d42bc4a9f953e01ec627503785520ccc1764fa59f4a048c81b53658ff64cf494688b326c94c6619b9318a6cb55f42e5886e8fe316bc0d584170eb2536c3f885cb13954d2e3ac89caa63355fc0ac53078d1613aa97fc891251a03bc947c21d043615f49b8525f8356087288dd2ff0c5909d62d68274a227166c1e050f18ef61dc4a028798a1db03c437387cc9f1b58fc1914f298d863ca2071c04d01c507fe9e081fe9f0b162c1e14f3d865210c2421c84306613ca6360866c9da3102c2184ecd8f321d1c336874b0f313b1e2a894d49d6706ac9ca4eafac8e22ba73dc53b09d539262a9874e9c7f0d54750469784fa46922e2c09124d51356045926a88f7041429684bf0a150d163a094b883ff16b4b5b840b2d6a1c9c0d9926108621d5c30c81ff0c5248cc31685cb0b8a48d440788bd268616043b783a308f619cc34b828d09a907fe20584310eae06cc45788b3251a4e3c45e931f246a0874b5683a30ede07fc02f83290d320d122b1c4ef09e2158ca2d4dc58356562a6a6c7f510ed346619b81589a1b1dcc3cc4cdb865a0cbc0f64cd78a761c6a65ec61d276132ee28e80ef08ab224494685d70ba651b2087c4550acd042e085810e994b166403a4c6d84fe0c8a628cc5118d931fe3808ce298db1474a33485b90b6209262ec0ef28ce31462be85029883098c178448d80fa1232294c4bf0a52524a61ec4bf0a56532a61dc52b274130d619b954c984711a4a3b4b1b8d8212d2588c35502e921c63a094cd10e25afa582cf8d22c60a1c8c34b03884e3b441e04b018bfe497caf94afb8ef61dc256dc27d1cfd121e35e846302ee121a536c59103724d92510c2710dc60c7a503c60f2cc12816237859e920b1dec3dd8791120a3e1437949ed90ea50aa4f2c4191f1d27863bd87bb156250143d849cf8e9a2ac22afc1810abd273639c9250938b02bc073498982ee099a4acc7392969234e991856d0b724b12427c5fb03061d04a1e47c78f761dec9f041cf82ee073a376d09f050a42da35cc73929711ad60b7805103491a4e09a82e689770ff458d43dd87fa0fe465a437b9e420bb21b6c739068f1844928433f8eda09d6477898911f1085e33788d2841b101c6e2404b86da08343c08275068e085c02585b1067e30fc0d98757081648ec1ff880f025622f49a194b9073e1ce419d92510bc6542219fc36d041a09d41a38217067e4f0c62e837b081e28121b6c34711c222bc946923b117621b445988bd0bfe08340fd8217067e012c2d8811507ba12ecafa89cf139a0db462044bb868e083425d88e1115e4b743a9840f24821e9c61280eb0dc60c9c1ff8901025512ee19f81bb0096085c1a3820d11c222bc946923b07ba0f440fd847713ca0ff461a93db078a0d2463888d7144200440cb95d488a3159c9d2932287bb1e0423b87bb27862c049ed9291187a115caa38c3a841b09d41a38217041a012c10b834711c222bc946923b117621b445988bd0bfe07ec2d8811507f227444e98c3728c631343a9836d881e4c0c3b784310eee1dd435c86b507fe1f1c1ee4347842e09d41a3836d16d22d74a828a9516d50db610b836d04ea2da21b6c3470096085c1b695d3115e4a345af931f16b90db610b804b0a320db43bd87bb27c22d921b6c04b042e1a4a1a3c04b042e12ec228836d04ea2da450f875307a20e5c2d888bf0dda1ae435a84312ba60c9c457928d25ba49043d3941901d61b8c2eb87770eea08640d7895d12b24b8c20c884f21da0c8c1a383a721c11bb628885b1117e287c28c86b308620c9ca878b648977085c02584bb04ea2da434995d30dab22bc96e8b6b098e2d7a349c51104ea0db434986b30b62147c5b58753143e10c41938b630c221c6c37187a7121222f43b687390f3217c42788b5f01b65a6a349c5b10d26312cb218c5c8d2716c445f8b6a89770cfc10b87bb21f60f145af83f516b50db620184070816103c1b68451254e3102228d3c316d50db69538c4c842f012c2d886bd0d2611440fd836d067e09d425d8217274e0c9c19483fd0256) (ReplayFast.packedGroup 6 0x323428a8c86a6c713949b142a7814e13e4a6a82a68fcf167c1d9965481ef1a6c27c80f70dd6218c3f3408180b600d433d84812a82047c040418b8cf6062ab2bc3d106c557e62dd931ca18f0a3c853504b851e412a860c043028a526243bc2c710ed412e34c84830cf657e41614877ac8e0ad484490c708ee595c86090bd1f66013416990b910ee4aa41c2904a90ef00fc43b4445807e1112b2bd64721124b7e15a92a4a18f591c84482b5218e430c4ef8fb2a18f591c84482b5218e014495483852179431eb2b8f0b2c8e422415a92a52182120c01a965b20963ecc43bd2a5218219ec02695f12552431c1b28559088a21dc96f87430e4e42f41bc90baacaf595cb2dc2d32171595eb239089056a011c7d9814520c2037ab0dc06703b20252afdc2890d32017cafd4d9d82ce3672392c0a90e493eceb0d8fb3058e3f02b25d089058e4262b23c2d9057e4312b18cbb501822a1ab0dc2dd058a431268ac2b501c933862ac803f11d7059c393836f11d533063ab96312cd930465dc961b18220ff466096471a2a2384457928d24763382b23c60b0f820fe45ed8cf899c333841ff83f9192e2c3c67c5645846e012ab1dc2352c0558c60d69664ac4751fc796561b97720ffc1fc8c97298a33e2947c1ad0fdd20362078d7a8af3241c40687790af23caa449c893101a4a3aacbc5b90139512602a95969b5336a42fa9448ac07040471355ff848608fc0db941ea62f102c98b412d80f6146c09655f5a7e2167a9c0d1c927024352af0c51d28c957562d687530ba6171ca7b54318efa50c2aabc2a9206e04dc19040bd8bfe02f4a26c32d2b414f4e0c093d2a82b08f402553b1881e4d2277cd61b115d3abe7578564939706ac0fd840f1395157e301855e9603555c9d84809830216a440440978086025c00c80e08fc7146ca0a41cba89a05dc0e5400d8b4617fc77c8b0127a600ec051867f21da00343f180f6ab9f06dc20f941eab7716fc3058638ab670fa41f7820b2bb956b61549572ab43510c31553d7836e08cc9eb53418dae38d231dc4dd268218eaacdc1ab25b156060808e38a4b74cf4b3b45298a520c6492d444d8be6178c29e844d01b213b2a3cc61128f151d63469474aafb094c12783b8aae708243c3842307dd2c16ab99129051e2c12ab9c255052a2c128d4c7530f4d3d368d484831e9955c635e8753294155ae306844909d550b621581110f7217c42fa850f0b3608ba9ffd47f061a55a2257c4af0c514f9e0fd96dca257100c89552bf815603821f9c25304a20fca93dc55306c1453693d936c8fb33ed408b8f0c810321ec3ec8080818f120c0634d2b8c3e34aa745c2db0cfa3a2a831c24f04a20c7a536c1b514d92b463a98e708273052409c8226959f081c1134ac580260d8a560d06306ea595a55dc37322992abe1b5915a952308cc31f41d783d2075c2cf4279806609e495f922a950f55ac5438acf11c24f9c55d8ad115822a1c457928d25ba50a49f5927d15222b143b9841f155d2aee3bd93e7158250b4ab58acf0b5a18a4457928d03fe2a442158a87155f0fe41fe83ff158a2aec9ff8aaea98b082492353e7950e0fe41ff83fd27ce2b12a16d56b159e17fc54353ff85522c3c56083ef2476082454853e795762c3c55753d7a7ae0e72923c41f24b1313e2d693ff098d15c64328c4f248e4b742b8942c9b034f9c6c088aea60f53143dc4e058a7e1f0430587970f2638142f89306aad72a1c4a783f915894a7e94f8450aa8f181c94f9626a6a7035406e802a86f70d2c1bd4b3583862b361149353045d192e84782d921e900b6321864b005a097a2c2c5510aa617ac2f68584953f41441ba90f894e729cc54f807f00f22b32539ca73166909ce3648272aa83133c24084428c7f16fc31f452789f2149a6f5c58b07624a8a6f4cdeb1bd2167a322c8352542212432250bf87a60f5c85f552f8d920a92a95c6a52547191c14180710b3d453e16c88c2a0eb4a8c12f50658942532a830c019002202621b3d06106e20dcc1b39074a0c341841b48375229d4186830836b20c9547608d8fb4aa37437481481191f85542e00c801101293f16add82dd058e3f12223c72d0e660e4a0c6c447031954261d98006a9ab03dc3f288388547004415592c8801320ac41d827700120a8aa67d5a12b3a12b2281c1c30a0653362fa822ea9971a1c36254358b7a18da60ec5b3183921162e088450056022c2565179840a089a6a6c1110486389a62ed4351c3d14d629a8c5c8f9f1d64b18418b82ce1564393818b0f9e1d0a223cd4d088d45460b38188a0ef0a1c1489178a0cf41dc833836922a141de1b8836720ed515e3459456a98f05b410754ab8bf617f42ff8bb49f370a2c7cd54a18b5a5472a4fc5ad2801527629180c1292f388ca21d5b3025d505ea0b908ea473108c104944324721674ab55493808e5246344826ca91f1dec3dd8722a8eb0e2cb1d48738cea0b0c412c44310e620927e7c1e501293f1e7e78fc6a8db01f4290816288cb16ec23254678e9a1e4a8f8c21103191b4e36982b2a2b747c41b3915aa8cb583ca2ed2f7098d140644892dd0a01514601b8211018950f61c39574a85f44fc8ab828d224d50ae1088b749f9f0b2c16c82d71fdd3f1e7e782d305ba3f1a7e7d14905a23f3aa0bd0cd052643ca9d0c7d329551e563bd860b0f7a1e5283fc7590745)))) (q (q (ReplayFast.packedGroup 6 0x260c2ba800d136e245452e892b0f0e182c4ee400d842a245452e892b0c36182c3bd8c9b001a252c2da891514ba24ac60d8a271306102c30294d4922b24ac006894b13e61fec48a89b71b8a18144c149159256182c5058915147927ce495860b25ba27cc4db8a0b098e28f2505c78113b927ce946800d129606ac20794ad130524ae4958a5d001a252c52d85af130615949d888b3136e4cf41fc8a3d0f022774104860f14b20604a898a2708362cd2495ca5b001a252c4f98983125606b45138429166a08242ba49f394b626dc006894b0356260c495c00d129610e4a7894e924c6296450581770c1e4ef248ac3f91305235e29f81a6801b235c52c800d14b6245411b892b130616fc21c8017004a1f0435b888114a2295407094f891af260c9ed88d6922b00349598a5a91af0ff4505400d930600342bac3f9147900364c188e111624994457928d0c46245421987810aea27744db81fb246a289c0dd83fd14164f6c1a49287078a296446b8a5d081e4ff469f880d295a1dd43bb81b1035e27cc9f0800d0e720d1c6ac49f391c222bc94681fb246a289c1a488b3117a16b40bb937d0721277631082091d8d15d64c188e1116622f44589265115e4a342d686230bb618443078a5514b215d49bf8a0b13e626dc12d8a270eae1dbc4ee86bd14a21704a708f9493e707ec91a83ff144e2c3c4f954e18cce197c12d8a950ec953462dd9684a94b591cb2554438c42070c7ca4d59842a045400b802501c2295405f8a5b0a4608fc7de89dd065e3ed438a8fc28aeb296c2ff81b7037626dc51381fb1ab224ac20585749ab3289c2658a5b1aaa3564457928d246935663158a5a9aab14446aa8d588c0b10e40bb818117b229622bac1a9130652b494688af288618142ba8a5aa8870fe44a78a3ca6bf17b42f3859e90a316ac4284c4398862cca9add4430c4d36262f18d88a5ef183c9ad931d087219b2971c60f26394a6e0a580e4a417182c31b512b90c620ea07bc6c701ed420616f964c9aeb046476f4cdb9e160f5c7874c8783364d7a5edc77928324bdcad2426b8ece09aa449c7392a3d213e123869b25c50d761ae826c8fdf224c27b8b7b16fa1fbc6438b6d17b62b5c66d884f16f1336e2a787530c220fd45b887811f2208249058b6f197a100cb31882316ee14645b94c8796fa1fbc3088c8724a22dc4263890d26361844a32923316f21e6498285f516e6089c28c810316ed321e3a987390e9a2de45ed8ad729a248da5edc54112c6259c9f247ef83862dbc0db8ad70fde06a4a818bda8fdf06a42c58611081a1ea4ad292330b922de4a0c87ef1211224e449960316dd31be11385f3264d224e27b8b7b16fa224c5edd58116e1224e5ba85fd0b5a1d5c3bc841329ee145428f8b7718462dca27bc4f718fa1f2609587c109ee224c3e48a78956706b4b654903881a06b460e88a50ff51f269e88ad70eae16d40d686b70f922dcc5be807b2536103470087fb2d962294359832729c1224e481912a90233ddca23908089ef5adc5ed890318de045411c912b0f8216fc44085bf0c1618dc66d86b70a6613dc9f38b7689ef102c28880ef11260454072861909ee2dcc64381fb0c0a02fc25c8d75294913de0778c63102a243c408889709ee102c0d9811508c613fc2e9927d2cc22aca895c12b16dd31be5ed8c6f02562b5c11b8a7898df071c48196b70c165a0c5b786b70f824f149da81fb18de16242d08c750302173ca6a912b18f15a0e0e396b70f824ed4b56968316fa4c5c64f56838eae102c0d99682998333044345683a6264cecb4156cb80f616cc92d81d0ad5b1f0430596ad27892f6e4818bdaa5372b5caa48a7897b7182c94d87c117b610b48549106a5374a6cb56c5892811240e481942702562df2642c3f9190958eeabf831e920704ac4815619822251ea481c7c1120658ec53c961904b62dc466d9248ac335b2cb0c86b7120658ec53c8b7300f60f3cb564903968a5b2c0d586b716e61d4c48156cbac3204ac56b56c98f822202b5ec3110a0d317603d8c5cac3304acb0c54318e8e50c2b5ac3f516e15866b0c96b519b607b4a0686b70d7a2dcab5ac12b27ee2d12b0cd6b52c3258ecb5bc12b16895ad6b229618ad5b071c04e8f76ad4f17cc27556a5a66e0e7ab50c5652d370d943d4536b835a1d5c6ec936b1b995a463ab839e8df31efc37c433d835a0cf2b47c40f2cf55a160cd856aa6c31af49b087e8ad03065c74c526d901a49b2581c7611605240e48181ecacfb06dc1189332a97b06cca5e907eacc706b42d7862d115e598c459567bad3e07b2a09c1b70202089a959c5bf2565492e0888e388ba3103c99a45cd8e7e1ceca0945818b9a16042e894b0928b17442c047c98c161f245bb86b716e629e456b807b280e2b5c53c8239168a2514077840324954e86201934ea5e74bcc9d056278052005c0cf9626a49f184492756778bc21b5a8bed1c722fa0a148aa566b9ea63ce41428f269f273e4c1905329a652437aa23c045288d48a605492288ddf1bbc36b5665a2fe0a4c8b8565b8882200ab2ad087052642baab9c291210d31760c18c5ca66b07ec2d49334951b16bc5464c9b804a00a41078ec6992f19743624c8fab621e4a31fc2370c7d2ace5598c8f192e59ac64d5239a47255caa6ac1fb2a6d4ed6ad393b5250932562d885cc991b323428c8c94991b) (q (ReplayFast.packedGroup 6 0x594a48bc133034e214c488c98f298a4932450d407034d214e0d381330aea4fdc524456b833e15b21a2c181114104ce0d385ad0aea003421c843b068a04cc4a18853122201dc48b86291166247c39c8939148216e4258856b0d66545a49cc3450aea250c0068853123e1ce42d689170c5222cc99e8977133251840d48a1d0c461094494d3511599247e2d68575122e18a445988bd0c4210eca5c9237287628743a881c311ce29049d58976922f17fc4bb491192ee16b421c85ff11c212bc4598177030222f499e8a41103616e4b73943a90a7250c51c85192ba622cc45e933d10a62752099c1a7068a15d44bb88e1116622f40db85ad0c4204cc3b6876b0ea23e542e08a390d7a2752099c3450aea2444526897711c222cc45e85ad02661dbc3ab948f143904ce39c88e111762c2c099491192ee238445d8b0b116622f42d687530c7e1ce43b7813393aa1acc21c843b0d7a28e46fa85c11b0a12ac69c8a3b00ee1444493832f026518fe4bb88e10b5a22cc2a5c8bd2969136e3a984390b76183c9be931c868b0d143078a0a868b0d1450544d981d618fa1a2c43d0aa236841a285f9152a003426c84db13020ffca6289f089b71d4c2c585ad001a005c0148025003e1454ac788af1122152c48891cd01d6366426d89391cbd136e8e680eb08363e441048623166a170411884db017a24a2488c2090c46005c0148025003e394c20f9259266608bc56689e9046203ac05e89208a97003428a843d0aa236842c585890412188c310843b081a107c9998acd03ae08c42e0854b23f1136e104924713dd136621e85511b4216b4219891714c6295c4c984b90a2a563c45788b1116622444459265117a4cf49bf8a1504b628cc3ab94b928c21dbc39d89530b82348c52984db09b24c8406192fa868b2a542d68621001a24441a28a6314ae563c45888b324ca4cf44c9937f142a096cb298a33036e51844a9434592222a5400687530bf216b431080170052009400f891f1302397cac788b3117a24e4b29896f036e0d143d489309273096c9d4896a923f082448f841f24b224de1ff89f4923f238445892650c424dfc48f8a0904b6594c51281b70f52252248fc8e1116249949bf88b3267a082428a89370836473412d80eb24b24b2cad589e7289a247a49bc2090c42594c0d481b71332107c92c83ff1271244621e85511b4122ae1e291a48c7f0cb4a4e423b8b3a2b320d3c1a7138615d454a89b0834f00342ba89b11aca069c11d8029002e007c01289a513821d5c2d68911086610344ab88e107fa30944578275117e268419392dd07fe1db49ed94190f4e266c39c89b90eea0d1c97d89b51aae558a11dcd65138215d44d8823b12ae2384458926524a2183cb6889b926fe268211dc9572786270c3a987390b5a22ac47041a79aca00344e0823b0a2214540d389b4847708ec49b87bb13861d4c4e0960f116622f48bb9237122210cc00b802912ae08f44ca89b30c7e26e40d081810e764154384905b20b20ffc97d4995926e22cc45e933d10a6265211dc937002e00a44ab8d6b136618fc4dc81a10302421482f8547047535ae49b89c112ae17fc3ff89949acb15d44a789b09ab328e42208a3a97b3186c21e85510c16359210dc1fb04352c4e43b90d694ab25dc05f8a3a94a3024c935494b866a240248ad5ff1c71224e0c09084910b06aca78482381b640da31fc5b90c1e10e400b80290c7e159a302c6b30ea915d62ba800d0c0a252c52a83f90b5a005c33380290cd6009432f8657003e394c3ab8405122a261c5288931110a208c4c087bb25ee17f428a889294a334e44af891b0a3a446cb4f4915802e00a4012801f1ca610143118557122a34e44af891b16265a7a4a5c5c10b7a16e452a8915802e00a4012801f07f224c472f8e530bf624543ab88f511f248dc83489928c0b294452a894b0b720fe431180170052009400f89311cbe17ec3028c4f12ae523c4c9494b8c460fe449888850ec2510c11e89571d66012c48d48858b5a10e421d89931296102445f8547110929462a8843b0b8234e46958a5114ab0fe435b898e94a30fe44a5c91b2bc2264a400c231036e200231fc63f26392006215954e8e4710e400b802917b2362c31fc74d033d15d6006857512960fe431f891b0e46264c26389090ad24db44af472391ae186c1e887bf0c161dec52a8c9b0e4624c452888008c7f0f4431f861b1ab118fe2a48993098e24344098c7d0f82255c31f94591261356663e860b0ef6326a528c4391b161d34b1345758aea252e1fc897c8aeb0fe42ba8a51001a16acac788af25ba4a3400b8029004a007c26389931ad6252c4ab840726223564a128e529ad716acac788af25ba131ca0389929ab34b7426387bb1325294652883f9130129461fc800d0aea14641e894651326187c308877b14a1353e2a080db09dd30762a8843b0b7634aa55dc5bb0c1e159a52ec2312c05296e2df823726dd29662a48235104d140e311823c885310a42814a558c3e182c3bd87bd27a2326a528d407193528f62d19266944f42fc87049f39ad63f124eecabb22b526de508891f25de26824c1c2830649252e10181fd12ad24ae6bb8d4e9003005c0148025003e394c72f891b130225f40d685a9183a01ec220880124f21222302d315251a22bc3024915a63618161fc9233131d15d61fc898e801b) (ReplayFast.packedGroup 6 0x95c340867706ca398c1c48e5a860b0c1417e8e6111d238b24f0c6351bad26e6199818892fb153c4f0487390e627920c4c1890e7224de2f685dd0f3117962a88555049e01a401585ef0bd6179404a813d016d24b649b8dd690e71a6434a8e2d05fe39821f1c48310e506264dc81888713154c2a783e28313397473189e71ca227bc1c48daf007a24b440e87f509ee0c9c72883651cc60e241be8e4f0bda17bc1f8897d1b5e059c4f88365025606224f8c1c71bae0524121497d9b5e059c6ad821112fa2dc41e984f7247a4e1491949ef8aa6153c3a786851cb607b47288295079e34b44f4c1e51bad279e72582cb13ce396c14981ec93cf0b2c4f395af1c59279e1658e5103da0a446969637075a10bc72a49e58d7e1c542428e5893c7010c2c68583013602540a384aa93c311dc24184851cae5b7c72c49dd80b6047404149d9862e39824eac1431bad06860d08dd69397010c2a8855501525b8a0d0c54f0aaa076c0d049c3937238841638e0693730b6415f8e5c8a4f047c29340f7823603da293c4cf0a4d26de4db89b905a60ae47f049b985a226de4db82dd058e3f624dbcfef058a46624dac4d31d8126ce4d99007243e134c91049b39366488c26890129367133c26b900a92733fe47fe84cf1fed226e55789dc87c71a143a742798d3609e21f0c3e307c103de02f80f68a4f24e424092ab1136149a07bc0a301ed26963ae92e8934305bc0d0499b9d5a3fa24cac20929652326338869511be232435f4571881e15c24c0c59d1bd515de01c8e8a89f715dc27d497d806e47c2439c03510e525be2038d80917f16b445f496b92562782122c04104890d162d183448f0b16d4a894503842a140a33fc67f19c11bbe3c286ee929316a49e9493b8b6e551a49cc67b2a8124de0a78fce857b17f451e4273857a09ca498c36f1b39157e2d4855e925b0dc48a744458cfe1112414c78910511326023943c816b02d4264492b9aba0032372c6e521d924863088ecc923f418ca61491d835a554a2b1c60f0ac5245e2da9536914b1d4c45247cf83661f3a489c6231db5244606d965e91af184473d48a18b5e27ea414c75d105122763b189e49127181cb3f485d8c1e599a429c523292d205613f83c08dbf1b2443c88d50dbd1dae33a84d725da2172122c683295e0912373c051070a4aa2332c67d245518fe145966a821f1834087463d8c7a18fc8a2828d22c518fe144828523c118f68c39175052644a2317c62f1e7245c414b917e8c5f18bc145828d1ee118be7a9828f239115d63178575285d18beb3291268aeb0a1414491c88adf09a4954865300220aca26dc47708e910ce3dd94fc88231c04a1641a78e0206dc2158111285a08bc2cc93ee81e3036c2a08d4f0e36575c0ac40bb8c0602ec0c28212801b03c44a7800c8267182c31e920b0b7e08e2006c0f10f0204cc006843d0aa2104421985ad09b604fc2b78753081e5acc0d381f90b96175c0fd85f7272e53dc498891b0c2235520d3c00d026603c4208843309b615bc20785ad267e18bc0d3891b07fe24720d3c0f1001a04cc208843309b615bca82840f0b5a4cfc2ba862f034e0d2410a804b047a0f149ed8d391aaa52ac31688b124ca18fc527957113b118fe31f8665126e261a332ce1f27065a7231fc97d07fe27ba0d3c1a712dd18be0788133001a15bca82840f0b5a4cfc2ba96b30c5e248449d8a25206e4f6c69c80b9145235b4511462f961e03c22bacd7112562c3c490456f8b5a264ca0788af251a48ec51983ff161e27f226dc43309b628541fe899289b7103c13a95050ea616b43c080170052009400f8c6b0bf2183c31488af101a1b8c26d83fd2752397a26dc215136e25ac501804b066e10641ff9557025510ce533898f086648ec51883fd14222c3c9264433931e103c3a9928d102a219448783fd0f4e284437184331ae224b4b4f89e28867263c00b80250cbe007c1ff89f9066a0aa458795630506038418f81370095104654a80f0834f0ffc4f440f1834e04cc10a8575001a15bc02580f10c365914317894312ee326c3b988530ea6272a078c04b122608542198a490b5a140c4bb81fb11c222bc459928d117a1994526840f1a7e4ff431f880d09b635c469c82190d961dd407980f10dce290451d8a39035e1cfc20894828ccb25dc47088af251a48ec50e88b3117a10e433285510876197c32b861f1c2634ac60e81d70b82077c5208a3913aa1b1435e920320fa15643b5456f8aea069c099800d124e1f04524851d0ade1754207840b0dc6293457d8a1c90a71ef452641a78aea214c524813312ee069c44996450a22250c9428a41266a4c5c201840f143a4d3c52648938aea214c52481331126069e099857510a6292410a800d004a007c0898927034e08e407785bf1102249c00b802501c229547d34893842a005c0149645128615249da8a410342224a429c5750266085400688530096140c4bb88e1115e4a3491d8a1d0bfe34e451c85191472154421d865f0cae275436295710d7a293490681e91a55214e0998623042a08fc0d3c133042a15d40068025003e044c49380ef205104ce44e88530aea069c4a18977026629243918a410302005c01481a10872420c46b86b71ab122762ba81a702661f0452441a78266227448881a6913b069c1048bd890a7069c31081b710a6228448b85bf113a))) (q (ReplayFast.packedGroup 6 0x46415d80a5001636b414f883b0fa220e43f28dc70d9a10bc6dc8dcb075a0d0c02c80f5054e08546df842d0f3a0c5c3878dc0868710bc6dc83ad057658fc6e088df1b850d061eb85ef0bda0a7419d83f100be002c6d6842f062636e202fc21116be0aec052829f10720cbc62b400b8bda17bc14e833b07e20f5c15d80a5053e20e43ef800b042251441978b5e80170d9415d83d7014a0a7c41a884925ca002c1cc8271053a0c9c6dc805f1b8e59bc6908da703ca0c7c13dc22506ed017e1b283d70576029414f883510924b94005839700be045409181191a4235e46d381e52561002e1a083430016192413d405f87ae0a7c41c87e50bda17bc14e833b07e20c646bc805f01ea085421687af1b950dde09d8238862f1b34b1586951076218c37443058c6a386a181c28d1c390a9641a8849126100b6016864505490bae18a8db8831f156401d8033014a0844175887b088a11dc18194510fba1f6c3f992bd031e58ac0e38ecb154637ea181c1152c7a0262175c0a50fc21fe441d92e1031e58ac6fd8d9f0187071c0614245822a046404c80651af1068695e9632810b011c7e740339ca202140198e07031317b42ee95ec818704ecafb40858aaa154c2f685ef010a0fc41af83ef074a3942042c5530aaa0d8472780331c0e153c042836b048a3942042c1891ab6021469680331c0e01340618e4b2922396c14b81a0831302e42a9855506c2393c06180331c0e062472882eb05da1b9a175c0c31c960b4405c8daf04220bb45b64245ab86398a0d0ce5b00ee00cc703858d0b064a5c72b84b1090630ba061c0331c0e17bc2f685530aaa3944061837906c20d7c1d283ee818739440198e070bda1774af680331c0e030c72781890bda17bc1f88e5d05ca356c2f585dd252e395c27984d7195e17742f5929709e60fe45c241898066381c1b4836b1b5e51d473140c38066381c06195b1070e3942061ce63018600cc70386e71ca1030e0198e071b5e39449528e570186396c4ef884b1ab60de472782110cfd030e6d780331c0e39449528e570ab2021469680310b1a160c3598483096206240e380c31ab601349548e5d06ca0de40c58e4e8187153c64585eb0bba02e406184f31a0d030e0618bac831316342c180850d6612c46968e57090617ac2a785dd14e6375c0a481531ab6396427684d11a0d04f6a3a8936810b39440198e07008e50f449b4033806606846d740339bae04f46c3803d010a396c0c480331c5a0a2434c805f2a860e22019c033029e39440f2809d010a16342c185e5009212ac2f7859105f608bc4f282408313394401981e5027a361c01e80851cb6062412a8e4b05ce0a4c02181430712205c97396210b2a38b209ec08500660624728825500ca0bac6eb81e5027a278c173413d9ca200cc0f28e5704aa062409e8065010a396c15a809d13c611dc6ad82fd1c5a0a2412284d71cb90bae72880330606398c032803d0a9e0124a438477125a021472d86771c960a4c1c4882105d622b4716960b13b104f609e8692860700cc18183050276375a182c30303120ad401e80851cb619dc1bb825f103e21e40198305062e395c222847f1cb205446eb4317806606242f785eb0aa2155402482eb1c5a093c0348f2127bd0c164dc830383120ad401e80851cb619dc1bb825f102e4b9c1818e570fae0c1471642eb810a396c34c82890066012441088ad102e4b9c0c482550a9e58946c382eb08ba11dc18b42eb8cb2272c1754305810a396c34c8289060a58946c343058066012418247d780660124728806913d2025218bc67705121a6435f430383120ad401e80851cb619dc1bb825f103e21e440e87f500661564266844508ee132c2a78303150d02160d080851b5d0c0e04e9061038e063c05f955f1ab5068601980450341021604280331ca20c0c72c84a713d20272181c18904aa0c0c17443059ca227a4afb430383120ad4019854f2bae395c020868306e2097c41087d11cae0ad472e84cf245a1c1c7304085810a375c12a81890066053c173408593aa00ca041c477013900ce2f5858d0bba160c6968083010a39641818d87023e0c1401986871cba13ac72b84ad099e12045654033810634b401982871c5a1a9412783171c961c1c2c24033860a021472c8d2d0606361c08f805b0b1a17ac284887300660e2454e8aa1103e1464b38430583120c5c1998e4a860734b418b8e4b05fa38b414380330609021604183170e26392a041cd2d0312095472d897d1cb634b401982950712208445686770106582c73040839cb6020c08a8d2d00660a541c4881f0fae0c5c72588730bde16444ee8d8700b602146eb81c704820c0c11749dd862e392c72d8d2d00660a54182c389102e4b9c18240839a5a00cc18b8e4b052a0e2440f87d7102e4b9c0c48255010625f64be82ee8107020c02d83051b0d0c5e696803303120ad41488389103220fc18b8ed31cb10c5e6968327062e27844ee43179a5a0c5c4eece5b0e1e399218bc29100660e2440f87d713ba361c41088ad102e4b9c33b960b1cc20c5c1618e2c93c3062412a897d05d521ce43989e11a59279631a8e6493c3392c4f08e59025200cc1488389103220fc0c482b5066121ce4398d2c93c3278473248738066397433e89e51cb60a541c48821115a21cc73249e58bba160c38887130c6d0e260c482b52456) (q (ReplayFast.packedGroup 6 0x126ca08400b85a217742f6800b0f320e1c74f400b8bba17b4af6805f010a002c2ee83270bda153c3cc8739070236d47518e9b1cfa08441258b6712ba1c6c4a692fb0a222da439485fb2a3d021606180b9031e002c052808501ea08440d0854f16ce135c2208ec9094e2d82052cd35056a011c05c85dd0bd6063c279800b00be2d8c1088dc71b8636f46d3867b014a00ec46888d525561f7c2218477048a2a6c064813b014635e2061c0b90bba17ac0c784f30016030c6908d3b1a92084426b8b62818702e40c780c301ea03340d0cebd0e1e3b12066c0b9031e03d426b8ec90e1e3b52061c2d1017217742f5818f09e6002c02f8b630422371c6e180c31b7a19ec05240c382461f44421405b80160b440f6400b85a2016c1458285064e02e42f5854f0bba002c6d580cd1a4a3884aeb84f31c32135c178942a80170b4402d828d0516017c005803304a202e42a88555031236d47518e9f1a663a6c01b8211008e34d40c78e930cf6029446a82ab0fbe00ac97080651b21016e16881a100b602e42f5854f0bba030ca3792c3031e13c471e849b052e34a2061c05b1c8206846d6803700be390c05c83650bd6177471d84f30cf6135c05288d111aa4aac3f987df099a391c108838125c2033c5ba8e311b06048c13091511a52030c6e941a180b636b401b805f1c860d942a78e03059a0a4c1488e3d1a52575c71d868304be20843e88e41014b1b1c26b86da80b7016c052805f001600cc1b282d103421944352821104ae00dc2f6858f053e0c1c3dc82a30b220c242f78307045e154c2aa82931b363ac4970827b0fba399c950804904be1a0c75f429f853e38441d682a3885e385214fc2931d360eb42178eb084af095c14982911a89095e69282971c39068602d82d10bde02e4052805f001600cc19385ed0b1e164418483070f7208bc0d0828300d2095c178821104f72dbc5be84171689095e70a82911a6d06862c8800b00660c242f78307045e017c2c785ed0f7202e402d80a5064e0bc40d0838d06920b441088b7116fa2d1420a8e8c834302e419382f1078a0b4410895b480b7002c01980a504a2016c49b83870d1a0a8c69985510aaa011c5e5405b8bda177414b879904220b4401b80b907020e1c73e8e9b0496059c184818f1b223a4c051805b25c210d43e2418f8bd6153c2ee946f2586126427840a586ca002c01980a50bda1774af68db4814b153c0c78dab059a0a4c1488dc11a420c24aeb8d791b7a028c08c868304be207c3ef80850191017e0058033014a017c6d581a1050a0a7a0d0c0a5031e017c6d582cd04f635e41b28257103220fc0d0429f861636b213dc00b062200ca02fc00b00660c4402f40cd850a0c0a02fc00b0066084402f80cd014a002c0198365014604641858e030aee3902066c30b1b05017e052818f05a2002c01982510da2017c142836504ae206441f81a1085e033202fc2d11afe4b843ee92e500be3874112c28d2c41017e2f685dd00be1e620d0c119066103361878d94814b002c019830f001600cc12886d1019a0c4418580a5085e38da052c2d1085e365475880a5051a5a2cb1040cd8aa6154434f86890cd902966dc8d3d1b2902166e184d71b79017e2a98551298100e62ba81ec80170334005805f007202141bc87091c5102163848eaa807300e4066805f0e123b5201cc039057602941b2867d010a097a0c7c039006e36aa066c05f019a36fc05c85dd0576029414e83270bd60bb46e184f10d92134c6e58b750e06370433886db119a4af41fc952e819b084406640f589a226d2066c2bb0172177414e832705da17ac2788b75001617b46a58e9f09a63a5a005c00b1b66017c2178e810576029407a94510fb64af47438273019903d608c80cd86323632042c1a1102d017e112805f00160aec05280cd1d1236cc718962b006e084441a883925ca1f7cb37945125c234c46ef81151b1a01940428e7c819b089402f82bb014a0a7419383650a9e0de41c0827b04c203d47518e331d4e00dc108962b106a20e497287df2cde51440668d33024e132c0c7946f1d2509ee112838106f203d4751854f057608445bc8037014a58ac41c87df019a132ca378ea70ab23a4a112c05f0576029414e832704f636ac7128e29085e58ac70a8839063e1f7ca288dcf022a049c1128305047d09ee19380b9053a017c1b2800b053e0b9c15d854f04f60df407a82eb050a0a4c1488e471c7a34a410895d716f2156471d42eb857607b214fc2bb014a3a247188e0f2c560a144eb427b857600e413d881704ae0a14719427b8576029495e962b1d45017e00582bb014a10bc07a80370422017c7448e811cfa377cb1588390fbe514497081231b1a34c40f2827a80bf084401b842f04e20aec14e832701720d9414f8eb700be3a8c6fd83b507a20de41be82e71c4a3b645b786810736239442a8d9f102608946318b44853f084401b842f0576029414e832706ca153cb15883510724a843ef945125c203340938123065e132caf5829f06f20e04a378d331d4e3a4c023818e853f38541898d7e81eb002c15d80a506ca36cc6e38db52c560de41be88351b563724950929280bf154c2aa8e892bde3ada005c3d70bde17b414e833b07e2017c6da80f507ae17bc2f6829d06760fc402f800b1b5a10bc17540f587ae17bc2f6829d06760fc402f83411af2) (ReplayFast.packedGroup 6 0x340c47088af251a48eca038c0097c31d6420686110b5a238413a876d115e1ce496e8d0d24f928e65ee8cfa870715049f240bd944e0e0c51c8bcb04b62f2caef967d150e47340758bd9017a14741fe8cc297b353140954bcb95f62c3c5e54a39870628e25e5c3ff17c128e651c80f4976b0374a6b4a398c222a54928873914722b2ea628b2094732fd460b8921881a09d42d694b8870703d41c182150c46248411f8b2108320cd4aad938b068e365c1ab95c29243208c59047698f0210641a4889d07d20ac4490438381ea289c2ff87691472359c54f8c710842085431188232d9e0d1c543823f07064bac74c8aca9473359c51c4769a746359c67488e12a4209d4457880d24821b8c07585ad0c2251ec9288ce30e724e743b48a870d660cdc59dc5410e35143e287800c95971e1c6288c7f29292a8eb43866c944f188c5138aa31746307c5654b3786da52d2565cae50c4608f45a996b300962f0c543841d0dc61754b7b4aa3944e03d45518acb07fa32cc1cb8b0d11c222cc45e8a41147e16bc3118611084a2cd42fa90f10c222c666358d02961b2384457928d0c4608f460093b1035607ec0258d03150e1deca5896ae9597289c3118c1f144e2cdc5518a2727862b2c9d88afb87fa2faa565cc171e6a331a557d28905d12a8e5138b2f1447288c58783ff16192a8606993d494c74b749c781ad0eb2294e93e840d073e1dcc99b4a3389ca0bc2513c0f5144e28cc5318a52953710342d788da94c728cc5318cd1153615746744a9b8aca22cc45e8a9a953f0ffc63a4a9b8c22494439c8753246d298e2b2861114c65a6c681877b2b261e62539d4c5193d23a63ba828b255e23a2531c6112b264942519c62315ca2c8c59785ff2a6218a445988bd06da52e2513c0f5144e28cc529ca531745295e5a983fb298a2de2529cb9714a6295654a8bc294a718443ac840d24a21ce4527c275246d28f63f88a3b8aba2f0a519ca270aca22cc99e8a39151a28cc6594a3987fa329a519c56511664cf4457928d151a48ec5f583ff298a319a513cae514470ff458c480b8b5e49f440581ad1212243499e931b03a204a431648db901610c42e488da81eb2ed41fc8cf501ea30341ff94c5192503d607a8bb489db024c27640f59446344407a8d130bfe15c49f48cf5081e289c66e83fd197e2c3c6298f3d1925289e5118d1101ea541468940f581ea518c66e40f5944e2a1c0ff8d110eae102c0d9964516762ed40fd954b01ea28a61fc96c6944f289c688840b03661d5c2d692611da21eec37d9661064e1c6438e85f90d661444a504a27881606cc5da94ad0eae1be435b8d0f192a341a281c1c70a063acc0258a869447253c67a83f91769202e405927c9133288c44c4a25809a5242511c6fd020614dc2858c2711da177c2f8846f2c9e1e6244cc8990a6e288c0a7950e944714dc51181492a1d288e08185371a31284628f95d29413107c5044a0b89a624e2504c6fd2b0912be2d784ae91331bf408185370a1623b42f98898940721ecad449fd8bc60fc24fcc5bb03c24a7a4e2c5bb0a9e49bc4e249f58e5a1d924f8c655192d27be30886c529961a14ab749e9801e006407349e78b0e162435849e58f020fc2284c43d0a11278e496831c8a0f10ec21e8507001927864f089e305720b4c89c49e3a2920b1c89849e185960b6481949dd93ba3f941698ffc93bb0b7416891ca93b302b4369879693af02b415944478f020d443a384470e6d27564ca8e349373094449649b5925a1c624cac71d0d3e1c824becc8d1932324428f8c88854f1b34153450988761424006495d84ea52d2496c6fd001a059230ac6151cd9245e48b828d05163baa48bcee1052e3f52472c8e520620a5c77948e5851a0a2c77d48d59dc63f4c1478fec918717c437a86ba90f7008400980e690e7151c40c48438cd21d7401583590e6d1bb637690dc8a1314dc284483f815a09220c3c18702fe2cba115d47f045519262dd8648904321dc862481f897e1bd2324c60f0c9115b6307856c903b06ec0f98589077905ce0b9820e903354b436248178fa654b42ba47f98042004c06f47db8fb63f9a3fad30f05651f9634694b68fc30c9c094811d1f491f6e80182cf1f951f5e88a910b08fe44423d9c3872b611bfe37f875f26e1182630496ba8f5f08241f747298f8a1ca43d7845f0f651ca639487c5a1be4ca41b4836b20a251d487c47b3a11e0dc482847afa1f20dcc84747298dd22a7c92a801306ed1ba602896290caa09b2349ca27217e0f5485d46818c1e494226ac1b909a914c61a88736874347241489156858724c416183a089db170429841578be6178c06c852d020613b402481568c9356549544645a39210bc8fd45e5815e0f9a2bbc12b16d91546307966889331d0447e444383861094a4043998b6615a499e941c8713108c4ca4377870255d21a1c67b0076110a1a0c31902c6408c08e90d286330c6409081291de10c66786811f20350c5e8698f1502463ef2182c7b90e161eca181c3530e6d0bae3068cbc857717c42f095d88547003ca22429f81b613c213dc0112771097e44d81dd06cd095e0098098849722bc470424584660e720d0c1b7046608a207ac17f122d03360e18101045d032601888ea8187155493d40a58cfa41d436d40858cfa5794461405b878a07ca005c00b064e02e4178805a80bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f428743f38f020fca659c77b0c1e15449db9322994f1aec4a64c9f8552290264ec92d1f25326609d957f033207ca14fc541053d29ce1548a72821f06640874c97884e1dc4abe86f2992b0fe45644c418a660444a6e940282f353a40bc43f38412107c1f94a9ba7b62cf21f9c3f3290123a628a88b52ab915963888c4082f31594459933d115e4b749c785af0eb210340d68a9b2ac241fc93e8eaf073e07440bc88e89927151c6654c918462504a45ac8b50c55323602a84b48637093c128831a99130cd421281c3191632241179609290204441308bb5016a0ba2644c42503860f1464596091911322e21294310bc608843cc832306421d2ca454c898bee52043c78b3099031ce49a84c7f81fa55fc7908261116d31d6206840f17ed31ae206840919a531a6496843d29c60032633c3f91655318e1fe8cae98030fe46004c5ba98a31a262bc3f9196d314e154826105d131063818f8c87d71d641f54c2f81b651e260ec3f91809305e1fc8cd4967b0fe459e4c0d8ee64d5a600c3fd19452cbe1fc8b3290632cbc4184bcb836e2f2a5f5cc05247633525e5c425077a0f041a5827d2c452cc60cb8b30967f0ff45f64b3d87fa32da59ac3f91a092cc6130839490632d0457b8831164d2cbe5978ceb110a2fe2597d317183256fc5fc4229838608a2591c40d24b6518258cc209083e495a58ac1112b9d2c3667c8e1f19e52bee30a890695e7109459a4ab78eb2185c91881b325152ace104841f1599211ea18877b0ec239e43b88b0318821bca1bdc77b03760f143b08e79084e1dc4581884706f60f02554c04101492a7e2ac84de951b50149a04a73adda5492537d2651c3d266630189991a822522535cc8306bd1ede3bd87b88f6b1edc3da859d2999298e85190d5051e3c32529c2e9144a0bb2520c2e92cb20bb251fc3f907fa2fa2379c701001a1bca511c3f907fa2ada418c1fb106127be2f7822692070fe41fe8b1491e729bc91d8a6a8fab040c3ea483188165322402c3f918051f261fc8b308a7f0fe458f41a18f0e5aac5f1412d87f22bc205ec2450bc6068204fce3524a1025e05e80972d5a1efca1294d30df210ac9ec809f0bc217d42c4859d10624dd41178881150e03ac07a80bf183a0fe467d8cd1025a33ba04bc0bd0a7e025c3e483f91a06253c05e47c9817a1adc4a783f9180223cc2e78cee812f02f404b853f87f2253c5974097817a31f4617809704970fe46814097817a31f454386b71b621f041fc8a3f148233bc03d880517d60ffc3e4853f049603d40d18cb3017e025a402c07b0ea610344818e011566118c359832729be33ea3b4c71b0c6a1c62125c335084a070c30d9431129a3624a7d85ed0452092c35d453f866a1adc29f899513de1c82312c3351009092e74889950c6254b2096d549155204b205ec24b017a303447088af271e4b743128b3f0ed21d4c597841f04122b3459a81a914a62c8a312c0bd0496303447088af0c4a107c1048b351446298c1ff8a729447531454f4625817a092c60688e111664cf43128beb07f22a343d48d028c4b02f41258c0d11c222cc45e9531084a2cd42f185f507f22c62125d407017b314c05e824b15e6305457d8bf52d42305a125d3a30c4a48ec514928d04962cf2312cb232692339a05ec23d18a60fe41cb8b0d1796012c5438a230356315c05e85ff0a461894b598c5a98af346c9808c58961b2cbc5868d0098a72a54a318beb18a630721bdc27d06160dea606c3f9181a3402514c1fb1451314e4798a2918a30fe46004a298eae06b41fe9235081628a2617d4c507fe1f22606d4c5181930761fc8b2e981b0ffc64e444d8386033408089c7089a3cb25f5c3f919a12cde1ff84f6955f131436b4a3d852e4f7251dc75d0779261e557925092d756641744187a95251046b04097830e3eb404b8f0491e707ec0fe8c0090a702fc429414982a60524805450382ee498a1d1c52b249e449446140bd81ea02f459b850307461d844c2896b1475140e5e18409098e243c4368503150e5a7c5b3450391e62d4c51e850291e72f0c3a9840911e603ac4c38a8725de51ec5dd49878a060e8c5e183f517120f143a988f301d625bc0dd8985130e0cdc23d8bbb0a322eb40498a51138e53bc0cb819128d1140e5e184090746188c57285af0a062d4c0e1861104ea1d4ca3283f70eda14445bc87390f3217c42fa92f101b6090ca274a3b87ea2e221d1c3a3280e2e5c51d8b5287472e5c1d18ae517861de493e890d2636204c98f8b53147a2a1cb07851d2c322eea51ec985130e0e0a1d1ca3d16a60e8ca038bc2874706b42d784050ef249f43ac8a9b12124cf49a181d107460a2c5b34b3787f202f252bc2ad274d2956ab4947f0459289e0758f2c8ed317fc6278b3e817b02f407a8a27174629545cb81bb27862f0c4c289870c221da45c48b37081e295a59bc5ad04ea28e252acbeb150e28ec5a981b7083e0824117811117761474b0788b3117a29542d68b369477541451d4beb822a59f40ff8b5297c308c47c84a39939a52d205ec0bd01ea2f846689463144e02f407a8be119a2290451f85ff1a062fac6008383150e28e41ff8c81066a3034624832f2ae2471c29d8cee981b0f141fe8cb29473149428e8a3919dd2fae2ff81fb081e4c0c47088af101a4ff437180eb28f633ec65d8a87066e03c49ae4be197c2) (ReplayFast.packedGroup 6 0x2fc19a8af30bc617d429f9603120650c43cc8c8b0e9624b229fc169017e12ec0d8812d0bfe313c57985f303f2178c21283350386238445888af112224fc4a1824314e235347138a55165a03ac28e85010a7e1e7c27d968916560374279805505e114fe47088bb10da04b42ff8c4f09bb5a7c57f41698362238445988bd1162222c45792dd271e12ec09685ff189e24f44a085ad0ea60ad458f840d24fa52e461288bf07fa46a42e987730eee1dd439c83270d6619cc37192fb0d2a229c3278b590e3620f43e58c670a2205a426e828d0f8506c60d884bb825a0ad405f94c5047a12ec2d688e1115e22cc96e88bd0a9614fc0258933126a2bbc206927d27ba46a43ba92fb079a43d22a5c4bb11c222cc45e85ad055204b43a984192b0e27343b6453f89762384457928d0b5a02fca62823d025a23cc29f832f079a0cd4866453f95d6382457e44bb817e53140968af50f0214fc58784ba8a7f02fc59284bb00c605fe7268096825b04b40bf8b2f03622384457928d2476518c29f41b1817e1f220bfca95025a05fc47088af251a48ec5938b0f2a1905fe05f8a95168104b60bf812d280e2cba0bfd4c5152a2bda05fcb3702fe06c405f9645012e152c2d387530f82152419c871d0e421b8c359880d11de4f3a2a5c94f02fe06c405f9645012e152c0c081ab07f227ec0d789990ffa1ce459b843f24ca1e5461786b71619152e59b854b036202fcb22860b0f821524b30894d06721e4c4a989510efe27522a5c94f02fe06c405f9645012e0ff42a583f9262e4cd462b93a11945152e10a96ad163911e639c9544817f05fc23c8a87036202fc20785a70f8225343c987730e7250642a589088abf0cbc05d4479929e0fe40d880bf081e085413b894d0ee65064486890f102621b410d969f2c09018e2a6840f03f60fac3e7934b27ce1b2c395806284ef1f042998132817f1dac05f894f192902fe13b9427129e06c410a817f07f2340c3e086b71c0a169c3c9813319e6304439c85110a6602fc220888f19fd09de3b5894f04ee169c60b81b12a8a1ce4b3c427782fe092a0fec3f917d107163a99461035a1fec4cc938f086a564423c41b1929e09dc2df81b1038a05fc3e086b72d92482c2998c510abe2fec60381fd1811157e0e2894f04ee16fcb6487c114b6482c299817f18a216c430183f9151e2ff45ff80bf0882200c03e8bcc84ef253c1fc81c50f8205fc04b855f15e107169fb81c483fb07f43bc8afb098d07160e283f90f8205fc04b855f0d6e253c59441c587f21f0463e817f012e09dc0e2855fa76606ba0e2c6b70f8205fc04b85a7129e29c459581c5017e14842af8533165a4ecc447455fa43e5234805427782fe38120d8c3f903621f042a4920b0b1250240d88c7d129e3012122c3f9151d06c63b581b1129e1f049e88c1c8363253c0bf80970f821adc3c98e050e72304464a8b2f030220242af81fd1146193412241af8c062cca076c75724fd02ee20781fb25b25a64a068431035e06c439d873f10ca219c96e8d7b24822304a0c869501da02ec3bb87cc80c70fac20b869b297622f43a985a70eda1dbc55b873f051a10dc031884f105609da52cc54309552296b6d815c8f3702fc20686030b4e1d4c93f928108621cec432886725ba2304445927d2352175c2e992fb153e1e6a23cc1810c0629641fc85a70ea610345919461035a33843fd864d114a2664484938f11f649f48d4907f0ede1ddc34a828d08f217324fdc5a7030227ea631d47309592cce0c08a599a8615fcb284245993a2cca0bfc17f27b6253c52c82452c8a288a52cca59048a103c0fd83fd129e05fc9ed888107f2181c65787c126f65a3465694a7196109161fe894f02fe4f6c30383f9048929660bf93db07fa253c1fc8a07196d09165f487c10489224e0db842514a922062db96c890231aec7264723835a33020cec3f9195905fe663889314b21c8c0ce817f129e288a0cec5b70c0e1f04440937b033905fe66385b70c0e1f0452c888126f609ec4a783cf18c653fc1fc8caf19da05fc03d881098c753fc6334893929e16dc30387c1198e2964440937b1126318c51148938b6e181c3e0888126f6224c631c74d263a449496d4893929e16dc30387c1198e2964440937b04f6224a49dd4471275224e1e48fff017e0fe4631427b8b6e181c93780e104f6224a20bc417297933a634d86ea88e3141c2384cbf8f124f92504c0d3197d149e0888a08806b00d42934c69826e52624c0c59113011e2621d8c688dd30dfc374434389ae0d0a298c7890a61033621280cc9293180c4a4410f8b76043a671c04f26c533860d6966c8dcb16d49b5463b8bfa18ea079c0f30dc927b6b7989ec88671dec2194a6d8b2e29b23b5c7bb29d919de16a876a81e30ce407845798cee57ea20ac4150af1337612893fe8fb354043ec811d1ae9137e97d84de993b5554679478b925a31b464e41658f160594b5c405b8376016a5ebc3ff17ad30e60d9934524751d6e3ad93f4960b2c1400244118ec210420cec6070b6e1d3461c92db033a065432c87910bea110a668c1931c7d331e3e093b4998706640dd842514aa06dc0cc819303ba588c13e9564997b14ec65e956a997f150495a4a058c3a1d8c50248b58a2a22d4a354cbd8986560c224853b03262112634c6570cce31a23dac42b0df604043da4cbb8876)) (q (ReplayFast.packedGroup 6 0x28b45158a2f187e339c66f85a705d240dc629946f017203440a5884519b21af472284410ede1ce439d873f1dd223bc928817d030a203492085df01e654ec67242a786660aa405f806307d6105c5308a5f054d0eee1ff812b025a03b49ed805903422c3c1dd80bf158628ac5178c3f0abe339a1ddc0bf00c614fc9f342a798fe2882076c059034202fc05d83fd07fe0f74095833901da04c629385e325f903b605f8ca900c6149c3078cc4817702fc1fe83dd157a30cc5078a0d065e02ecb4c8cc50e721a0202cc0bf01f227044de812d17a2016409883c501da2f5440240ed817e2a4c11f832f07f2433460184190775016605f80f917a206840968c7517ee04c41fc83ff18062f8c9ed8c1501da300c4118c0f18e227044de8c7f06664f6c60a82a90f024e2c81b8c5328de03447908059091e26f44e09393022a0a9c28885370a8e052c6098c0b090e07da153c9c1137a2114605947d088223bc8d0903b24024b7415391a886db40d48e291cb1ea64334040814b238d03b62d380bf137e26ec549832f0f3603b41b68c0e891f0de41c3935107e1109e05f8b3e86f749f432791a8834304b405f81a107f20ff41ff85c50c4a1b2c3b084270f6e04ac380800d091e2b1c1bd83dc891f109c94382a92d9e2af4ac383330096123c4c346cb87fe0fe405f812b0d962a54563861f8666187c3dd86fb281253ec38e85890b3a163c4398c348d970ffc05f812b07fa0f7465496cf0eae102c19d8c388c4b17141ff83fd07f2068409680bf14ca299c5698d0519925a4c65087810b4e2f541548ceb2a3259cc91d8c39101e0cec45e879507e1171607c80bf18320fe454a8c02891f1dec3b88701001a1d840dd842708ce187c2a785bb196634ac0c9819903ba076c64c8b03078209f4979802b089e3cfc64b81590e8a123a293cc9f24a1123e24792e289ab10fc2208d4f19ed11e667887e91895068607c812d017e045411f81a108f213541fc923d1a0a4f6c3bd8d010b4e149c66981bb078a2ce2293c7572476203c45e86fb0f76189226ac1a101f202fc40244798a4e068607c80bf022a08fc09684d518e206840dd83c506924a1c20c8697077a299c3c0968113d9068609684d506ca06841ff8a950f0202fc67595192ce65a4c6508c390b4e0aa419d83f108f24d420d0c4d50f0203e405f89bd1382306437f83ff17c60684b5182a90be61406546925089ab02fc54a8946826302fc59f80f9825a04c407c872b06ca140456588e1117621b445988bd115e4b749c785ff189e16b426a85c50d962afa2e2c753081a49f4a5c876f086246a43bb87750e7219cc34a935119222a5c14685c489ab1cac2808acb11c222cc45e85ff189e16b42128a5d078a1374abe892707fe52d426a8aa68f2b3204a5c472b8b5a2b2c28088e1116622f451186cb99221a6e4ac93508a031cac9ed83ff1596238445988bd0b5a06dc09587950a0210941e2957d0f121a6a280c8e1117621b445988bd115e17fc62785ad0ea630dcb4f832f0ede52d420186b30d7a1ce419a8ccb26a22f741178ccf01d6147442985010d9633323cac8e1117621b445988bd1162222c45792dd0bfe313c2d68753081a49f4a5c876f23525a7c2e987730eee1dd439c869513a2274c6248b5925f6173462285251bc91cae1ff83fd159617fc62781b718c24c3447088bb10da22cc45e88af0bfe313c2d687532d3e0cbc3b794b508061acc35e8739066a32b49a88bdd045e32c4075851d10a6140465786cb8dc6335a34dc4dd078a52d459084d58e721354598947e8b8b249449188c7157d092e97d8f7281f304c409683ff017e03e425d825b084a0f14abe84dd14ba06dc1fc923d158e292462584d504960cbc075811128fe33f43f585c519e114fe543832f18b112ee05f84bb07b903e61ff8753036e02fc29f823101f259f46488101040a0fe41ee923d26a2292452293db06661ce49c98d011896055430180db2ca233dc0bb8e4510fe33c2327c77525f514fe05f8bd918d60fe41ee8ac719a64f6c6808c4b0b4e02fc5238a430ea60cbcb4f879b24fe219467b873925ba2d643b9941889bb06441a5887c82630ffc098424b878a10940db819703222f2c449947f2c4616640ed8ada826304b426e940717b2092c52e8c9517b2092c21288e111762c2c4598569036e193c1e2957d02560fe45268c4d065e1354088810d19fe04c40cb853e89ab06dc21283c52afa50c43108e27045e17bc2fa93511b121d2c4968c88826329340db851d26da33cc26a926b00ee024451381308c9f2f6459e424ba80e2f6447088b3117a16b4642824b192a32449a887392972305a125c8e11162499454d824b26fe315c60b88e1116622f42d681b707f252e45268a4b0e72193c0bb819703221a6ca4081f90bea27ac5ac8c108d3723841fc88bb10da100cb4f8c4c8c9f238445988bd0b5a52e439c83f9117621b42ff81b7189a0cbcb4f947d080633cc19a8bdd19fe14749a8822f01d656843f68211182214ec83744dda80e13722a5ca571c6914fe0c896228a4f02fc1ee44dd89ba02fc59a44dd89ba56b409544dd817e531465044bb817e0ff462d418b807e062a0d8c0e50c1a4f020b4c5370a4d04b61ff812b097604b405f81b10bfe238462788bb10da05a411e8af10096103c26e8a7082d305a425d81b1025a17fc627893f1286) (q (ReplayFast.packedGroup 6 0x3e40bc85ff11c222bc45888b325ba499445e817f19aa285c50d87532d6652d48bb8bf10e720ff46519351025a025ca788181129206a42578483038a2b32096c05911c222cc45e85b5296a1ce445792dd038e02fc3078185159a100c0969418830b01642c581a90a064c8a0bfc8e1116622f44589265115e4b742ff80590b6a071c05f94c502fe5bd404b94f1110a06040d7883126b225242bf89a3134e0614257848324b207162018c251d5e506414b86950eee17320bfc05907fa2f9c9d88caa82f301642da81c7017e33ac66994c517ee31d40fd93130ba2173ca6a8ca9012e262466c40f980b2071c05f8757035a03e4470956d29d253c40bc88af11661ce404b928d19c2183c201928f01e6162c4948bea81f31d5c02c81c7017e03e468283fd081a071465a8ce1012e242493e812d8ee6393207cc0591452071c05f8781298a30641fe81c502fe2fb2076c77b00b2071c3dd87931392018e39c81af012d01661ff812b00b2084c30f806280b30fe407c80bf047e084c031812d00b206ec1e296f080b3086402c88e1115e4a3491d821301da018c45d886d186e286450e8abf2d3e100c219421981f203b45478bcd0426016447088bb10da4da4b4f42139642018c15a8059042616b41fc81fb025a4f6c07688e1117621b445988bd1162222c45783350432083462689d113a631242188d3f101a52d445f873f0ee61ddc3ba86e30e721acc34a8b59252a4bec38d8c45108214443e1863a843304b403180f900b2238445788bb10da03b4109928d24760fe419a8219078a0ad40fd80bf0436103c69f880d117e5a7c21887750dc61acc35e82970e360db4025854702a228d451b824a86db08fc492892317bd086e096806301f2016447088af117621b40768213251a48ec2d683f9066a08641e281bb27b622cc45e88b1118202fc5258a4d0436012c1bd9401295a03ac20183bb0172036c0a195f3085e05dc1b68a5129190eeea18833505e20bb413182ad137231b4336437b949a292c1e2857f28761dbc39c86bd26a22cc467996090775086e11f821b159108668548c3719aa5a7c40688bf157e1b8c35986bd19261c6a109c0ed00b217fc07c81a107fe04ac03180ed00b2238445988bd0bfe16b407c812d017e0cd410983c504321d4c62794b50ede26b44d887390d7a4d445988bfb2c120dec1ddc9c70a8e024c1ee437b847e2a3c10dc32f2199086607680f91839084e02c83ff01da238445d886d116622f445792dd0b5a03e409690a9085a5a7c21883f9151e2fc44d789ab180a51f49ee8a3d06f62fec0498f7e83432f4c6278bcc833b1bfc3c082a90a0106169a88739030903b60968063033a0f140dd80ed08060d241de875100b2238445988bd0b5a1db439c934724a106760ce80ed00b22384457928d034248ec2078a9507fe31e20d0c19d01da06842068a9501f20ffc5f2419d81da100c03183350339068607c8bd681db03b45904185a97252d45fc40ed80c60aa40968c7100b2238445888c1115e4a3407c80bf066a03b40fd8219043606a407593db2ac64e2c05c804d049a098caf98177030a012c411850901a2052c0a1946f1e4221140ce81a1063e39fc37b86f1125a166471a8530834337bc18a86c50e35067668e80f2830b0cd49c59563009a0aa415a823f033a50f41a38184833b0cd49c58263049a558c02682a903ee07c42e0906101320384b1e83470e8e24b2076c33500c60aa458782b5025a31c402c88e1116622f4458888b118222bc96e938f0bfe16b407c80bf27b62a54ab1938b017203b40c281a1042607e42eb89e528320de41bf819d17f1068658783352ac602e49c58a9505520ad42d68177034252e40ce873906730de4153d35113c906862d689a713462fcc5fc8bf5283246a445f94b50e7615642e984de833b0cd49c58263049a558c02682a929721ce492883910bbe0cec1a8953b073624b400682712c75061602683d1047e4afc07089e501520de41bb901f21ea42f487c8679179e5452076c611068e28e439c94b917f1018e1fc80ed07fa06140318059185a0ffc63088e1117621b4457833528c632dc207880d117e5a7c37186b30d7a288c9e5819c81db03b40c2c06308322c8415480f3066a29020bec73901e74d4492c406380b22384457928d00c603cc91d8c0081e7018c076c0f9147d018e1e8805911c222ec43688b3117a22bc96e938f0b5a03e41e380630ea60ff41ff80ed03f638242078d3f101a30ac4ff8a0118be5a7c3ba8431156a1dbc193804b052e4becab181431ee503b63a98be71792267c4ce94b50ede103493e91ff0861018e02c88e1115e4a34031923b07fa2a54655406381f20ff454a8bee80b30ffc095812d01da4f6c1fc81a100b21d4c05f80f3148a290c5238c4b1a02180c031855f19a62b1c19c81bb078a50c4025817d0e722cc49a887932c120614381892d04c60ba41858574830b0fe405f8a45149255fc1e281bb06723404078891f19ee061415381db0776271c2a383dd9e424c621ddc5a708f233c453788f0854f34045288cf108b2135483c41858e720f140dd8177042215645288395072211641da8eb91fed05f62d387532ca252d40bb88f114a2499467884d50ab503ce1ff812b01da2c3c0d080590776012c09680ed18e20ffc09593db081e07ec3a980bf05520ccc41182a71462) (ReplayFast.packedGroup 6 0xe540b7838e90e717f4a8f44af830612ba433c5fd17b5217e37987b886bb16c43aa435b86b60d72429d1a723e520f628e8bb28c7718ec41e8f07052e425a3f8c7f116d1213e1c288d28b034124146905682fb213c2c0907702f921164228b68909f160479882851e8916067b09077229503be07785809093006c1af47f196d62b545a187f116b921165b58c4716b9210e1468f08907b18ec14982911e2d095e22f925504ae07ca1e5c2f105da098c1e542578036095a418c26304c224b433686df055a278c176827d27190dee32b837a8837106cb7946e18dc213740db84250fda1f34b11859901162b6a415c547197d152e3af877b25222d643d5854a8ecf094c3b3482592d60bc2411c10318dd0bae2a782ea903705442554815879a0e42408d2c505e1202e1a68a3a8e7f148c39f42c390924b9416147c9947a37321d1c47b0f91083e055820e825b24ac096436f87464a420c5c40d101503161b7818a805f00bc062480f80b218ca404c3352ac5201619a938a8c7f0c9c31f480380b22c5a0e2c135038919269ed86488f17165c4c047898cd61e2218dc31b0f151ff60cd8cc28fdb0f145e546df9976247a1d1c92b07451136212844c85930b2436f47eb8bfa23a23f4c66710851f9e48b88d487071e241c1472986ca1ca213cc28704f118fe138863e8f9b0444006947e8f971acc35847c98c2251ec295924f22a62ae23e1c5a30b5e2b92370c5c10dc115c620785708f4301645cc479b80b22d5a16dc059174d0b5616a82da8b9701645aa457190ca15c494692dd0b9617246be479582222a123bbd07123b615648f647758ab243423b0c25129ca3cb239fc5fd01824d6a39dc21528291cae215870102222c0237fc7012ce91086210958c8dc30f140dd8197012207ca03cc07903f601f456f45d7a39a29aa2d2c5a50bad1b760608eee8d970cbc63b4079838e01e40fd46198c3206cc3ab928b263d160623185b10c3206cc3ab858111290b6e16d91408d8b064475046bf80b225fa34cc05916a51a5602c8b4a8d07016453f466580b229d2327c0591699190e02c8a808c773c3486a82952115189635996b0845755a4115461f8dfe108453946038eae27da2ffc059081e10345a445d78c02596a2e8cf0d21a2120c86a45cf8242049c76e45cd824a3e822e2cf11218e43ca2caca99184e2a722afc4770d8908661d88218832b0654133455b80b2262a107c7f9041d14fe023826c80d701ac25541bd837a45e2298c01929d50d6e009835a8a1f16440f943bba87a01541c39475077514268958e7281bf003c00c80de8a071b7432186e08a03167465244df8286557a26ac0ad05c6539a266c067253112ee15a80de894b178cb534495a5561332247d2970e9a51ba243c5e1289511e62f1948888cf17c4978443f836e08ba21ec4e325f110ce11f94a486f7199c21e86f306f5109e3be95111195031e24185788147028c08b80c687ff2ba403d8bb083ab079c0ea859e87fb0de439b43f98032004404d42cf849a0b3a1f5c6212be90f769f8822e819f011c2ca40cba4e20efa001c0cb0006033a1ddd5c315760f3a109c0690086051c109437b8876143a1b6c47708b50d163418041050e01742408825259d0b3e346892c83fb58f40fe4001850a0b3c33e922d119a234497392a1259e0004332424b83c25702122c1e50485086e5ba851516ed08661d9859e8427586c04c8495094a1f9a0fec043028e3aa2004c6990d7e22b4004403b80760b5426b8343255a033a063c67109ae031a0fdca7715aa01ec5b040c58146045c06241c5808657da0d7ce2b174e10345c741a1aa76041437e88ed0bbe161c9e2419d969e2d342208b52830b2ee42208bb083030ad492887990da627820bfc6d313e505f6145912e82f31d8c40a412d821e32f2076c333026102fe39c87a081774534b5f405980b22c82031c04f09d5016602c81c7017e03b4031823d017604b4470817911664cf4587817d27620fe40d5888526922284025881b012e100c0bb860f030a099c2b693230872162423390f118862b220bec3f902fa03b43bd87710e021b8c05d812d02f22d6458785ff00c601640e38bfd17fe393445a80970afa53c20bec3f9017603b4587812d11c222cc99e88bd116249942ff806300b2071c4d689b1180a1d4c8bb86b303421ffc5fd817d012e06044a484af29e610fc03b953f048905f605d812d02f203b409f854f0c1e061422785b916122042096c0ed28c6016409680bb01da2c3c05f81c700c608f4b2e8059035607ec05f804b07f2217cb4b8ac6825b02ec0768b0f017e018c40240bb8176518c07640bb81760ff407680590b6a071c09693b1035622149a4940118ae28545098097080603ac4148781066a21743c5412d81760ff447088b3117a018c07680590b6a2fbc0fe94b5083205f205dc0bf00b2071c031823d07fa2fb4664804b017503e63a493b680c703b402c81c7017e2bcc2fa80f926a2393403140f9817e03b402c81c715e616d407c88e1116622f434d80bf01da01640e38c1f291e2cf207cc2b5097503b61fc80f9025a2a541fe80ed194505e602c81c70e721d341a28096825b03e402c8757035a04b447094e911664da4670412d80b228a407c80bf025a501c601412d8ef602fc1548421298a561c1f796f3138217cc0ce842681f301642da81c7017e)))) (q (q (ReplayFast.packedGroup 6 0x2df417581ed07e610845b843f385d629e427b8b7b1bfe0fcc5b7836f16fa16b40f6931f0c324a3423088af187a52145ba43f386de2df417586ff03d90dbe27b8b7b14f20dbc5a2840f0ae259ea1b7c2eb09ee2dec0f6896307e62dbc7c88b71189e17f41b78b7487e70bac27b8b7b0b5a07b453c81111c722dc49f58413121a4c6ca42910727362dd42948b7285d713dc5bd8a7905d62dd429185ad2b4622ec43687bb16fa51945b883f32d1e2d121f9d24b03d90bae1d181ed89ee2ddc53c8b7b0a3a0bac5a283f316fa583c457938f11224b740f6927d0eb24fac20685d30ee62dc4104841f122a03ac27f857d2d4907b653c8b7b16ee1474b0788af25ba0fcc5be81ed098e2dc20f6cb7707e62df453c8b7b05d62d145b7851d2c1e22ec58588b3117a4734075840b16e64f8c0f6440b83862acc7c8896712c61b845b687531ce2015c2c94407a8c62dba1f9ca7916ee2dec175940716890bae2ea92ff25de1b8c5be840b080e2dbc20e8b708363090c116405780ae4f6c121405780b22dec53c81b116ea388c45988bd16da090c17596b512c633448e680570f990bae0db8b6d0b5a259c5b794b90e721924403819303ba06641f9888e836301645b68b7b04865ad4087896303622dbc8e68cd10f9906c610485bb0b5a29e4310854f0f02368417581b1096e2ddc28e862d115e22cc44888bd29721ce440388a7260a07740ed84e116e63fe47b781170fc5197e432886b11224c6cb0a459380b22de22bbc2b905a646f22b1c493093e167a228c1ad06ea0daca6c951284f309e48b782c7227909e615f82d92379097e12f90e884af01645db412b80b22eca072c05912d101ce0398218817701644ad400181ca02ec235865d0cbe196c3308f2900021d8c328812b0e1a2ab2095c92d0e2d039632e8001017611ac32f865b0cc23ca43b1870b155902ee35480e527b6183c44a82570b76153c0dd8a050cba196c13c962906c2201c01087390ff20acc4f981ed02562dcc5bb80bb14f109e6330865d0ca20004496827f0ec6197c02b860f0f02334420c89ed08e61ac4388879681cb06ec3b18f8f0ac6000412b86a905ea1094330865d0ca224b40dd876308a20eb49ed860f112a015c1cb85bb0aee1e5c9af847301320394440823f213e447c85b911d1e3e529433e82788aef198432e8651125a16ec3e087110d62164c2bb878d036115de9ed860f112a08fc87494a50aed158e00082570d520c0417a84250cc21974328892d08a20eb49ed860f112a16ec2a781bb140a1d8c02b89f309ee07b43fa87150e221ac42398099160a25f42b1823f110d1fd63b186610cbe015c0dd85bb0c1e1e5c6c485f126be221405b92d68d530cd4000461ba3120a1c7cb44518ec606ec4814257866e00020bfc0d3015f130c978403980b22d0a000c7630cba196c0dd85bb27b6153c0008649015e09fc1e083bf02fe54b401c89e107be1fd20bfc27f2c7209640f640af84fe000432485bb0a9e06ec50286610cbe197432d860f015e179c30d82590f2e04ac0f6886118aa07943878f2916e62dec5bb85191be502be00086490ec6015c0dd85bb0c1e153c584952d0b3e1aa423980af1f8e07b446c8099167627e2057c0570002153c2dd81bb161254b43b1859f08e605fc35480af0f1a1c62057c0570002153c2dd81bb2a5a1d8c2cf84730d52198432f860f015e271401581930ace139438d417f8c92194430788072bf2064c0f092d511b207b4330865f1f8e2a8407440018ec6198432f865d0ca206ec2dd93db0c1e153c0009251100e57e43cc81932c52179c9af8b090fa611cc96a83bf26a6590417840018ec6198432e865100ae4f6c307817f0b26095c1dd82f100020e9c48f89170fee186c31085bb0cc2197c32e865b00ae4f6c3078f290a4e117c2288aed01b608fa48fc001074e0e9419186610cba1944496400185e229042f481bb0ec609fc1e188850cc202b432f802b0b261974328830d125a2b6c04585930cc2197c0158adb13f207942658dd11bf237f46ea80011bb9095e3b181bb04ae240e13f83be84af09fc48187630cc2197c32e865b037616ec9ed83c1123e3ca452983df08be095c0f981432731247e3b1817f0b2655ea48bc92d0d61240e30793db112a0bc20bfc0570a9e16ec0dd8b090ec6167c23987d32a5a198432f93db0c1e05fc17882e9015a00ac668819308a2036c04c88d911e74c3402c83f516bd05fe9ed860f112903e607c811902423fe207cd03d024e3e8a02bc0570c1e16ecaca926f066a0bc202bc60f00ae043c9ed80f90f821eec479805907f6240a07cc60f0b765654937801101f213dc9e3817f0f2d03e600a8017021e066440380f90c1e015c2dd959500264f6c9e39255122d03e63bd80f8922f419c02c890291e704ac0f68b7b16ea2df44798b7292072d6c5c58b8d170a2e0c479c5fd11e3147cab848edac0e016a474c2c72055235646a82d905ae3f0246acfaf05ba4262410cb1305722082468c8d105960b6486b48d1a1160b4c84c48c785ba47ba460cfb505963eba45ad0cd052e3c42074cfc701d2278240dc81b096115aea24856a915b0be417b8cba914f1834afc488191023812451c5ed0bce54b435d48a180b22a0a44ac5bb252e5654aba95f891271dcc4a645c98ea616b4a5085c90ea9223e44d929d158122160c9817490ff) (q (ReplayFast.packedGroup 6 0xf7218dc00d06351aa600688a48d030034653467d801a1ff20b2c00d02c919b600696228cd700343f6409f801a027a226c00d0899199e0068bd4888700342214661801a520232bc00d134918b60068e348c3b00349f84619801a3372309c00d14d917660068e908bab003479445d3801a5b0a2e3c00d1209164e0068f208aef00349384529801a232a283c00d287d13f6006887489ef003435d44ed801a4e4a270c00d277512f60069386896f0034997445f801a3cb2228c00d0cd900ae006802a88770ae48d1443985b23dcc14391808847108c8b482bf236d108e16c82c7226d0b3616682d905ba3f32210c68703d9106e20d82cb05b2479a20dd16905a6451a209c2c7232d102e8f382dd1fd9101e1639192880b0b1c169919485530aa401843f385b20b747e443db80b22d3a1eccb5d03fe2d0a1c4c7d3077d0dee8df906d0ab246ba1b7c36f1fa20b748b7436f85b20b5c80942cda2ca0b5c804425f86120552124d15d0fb60b348ea41a590fa1f320cfc05912e503962d6840f12b9009e0d2824901ca01640cf8027002a008c00e899112e625543c095051ca600340138015003a10644f6424980b2094412981a504be25ca072c1a500b203944b9825307f65b3c01841a587ea03920cfc55b0046009c00e801500b2067c72980e50492306c1b7419f802a009c0d2819f049a094c0729073072e0f220d2c2490f7a0164124877b01ca069411989550712518c4b6837b2db90e26128825303f2080c1f8897286f70c9c174425f841227920d2d5a703490926199855b05d2016412480e512aa097c989892e84bf01644aa80e5064e093412996990e72097a124c0e500b2009c00a8023003a0924729841b06df0fd44b94249872e0934013801504a60924119819f079241ca124c1a5104e1c54ad341a5849a009c00a8253034a09241b3433380b22642174c24d04a209aa137c251049a5874a9e803084d70ba44f08030849319a432c874e83db1784abb40e9801a0944a724029970252fc5c44025a552013415d401f88be58a439a8798802f56f41358ac52591003621d800d28ee005c01281ed0052195c00f833306de0924b7a88ad04de03a21b7c333002e009449580e1001a07b4b46860f0c3a202419a86fd0f120bc465d8c9b047e0c341b7878d2b950dbe0f6860f0872005c014856d2bf2067c1c28d968667005c012892b01c20ccc19a82ba8667005c012892b01c2195c96481cc83db01640f687890666005c0148025003e264c72f8957131e0dbc48d804b24da1b8c283814119750dbe91988bb10da103c1b741ed801a14cc0f6436fad3e257a199c3330cce19ac32b86f3002e00a433587cd19750cce1998059131e1dec54a895712ee080c006866b0e020dec283877101d61444b0788af251a502c91a8a1c86671be400642ef866600c2176cf5d0906476a175c47f1ef90b0e16c914a857726dc1768030843715dc8ce82c723dd07b637e850681d303a401841cd85de27cc01841cb88324c2a0d3d4b92a260b0c0e841838b5e01ec292939b116622f42b4933d039652d2064c7532721017620c817926cd015e2d185fb0c5222ec43688b3267a22bc96e938f081a1d64a8987a703060dba018c05900ae01740188b4509ee1cea018c057006203245b7840516e2100c080840d16fa08243c386fb260d032602b92cb00ae00c45b8840916fa040437d842880bb01745be803100ae1034207840916de2d145f08b7080bb4da4018c03109ee2dea018c0310c46015c02e8b7101922df40d38b450e761e0413a85ad00ae22fca5a86b30e722d645ba821b0a3e13b45b941a780ae069c9658b7d0ea609d456b92370e7216b45b78451068e1ea45ba85fd2b49032602e8b7101922d1421192a68193015c08a81ff27862dba02ec03100ba2dbc02b811503fe2d143ab85ad05762df40d3827528362f6c45f94b515ae24242fd8673035a4cf49a181d1073e03240e6405d8062017456b81ed168a0aec5be83f511fe2db42fd93db0b250aee02b87c70aba086a0f6ca5d00ad017601885110c46015c0e3873b168a16b402b896712c6523c5be827528362f6c92488bf296a242c2fc85c70bfa17ec19386b30e72225c5ba859316764c143cc86e316e60aec27e88c316ed00c6311805703da2df417581c70b5e18b445788b1116622ec9c788bd267a21b439d8b4508620e245b88031291e2dba018d38f0b5e184c02b811512ca25840d687850eae376496986031b9a1f241cf867300ba00c41ed83d911d615342fd86e50bb22dcc0bd84b7264e12f45bb4389978e0e245b7833b035a5a42175c1ed16fa2b5c1758b4500ae04540ff840685d7200402b41ed80ae1e740f682eb168a0fcc0d38ad687e716bc31688af116622ec9c792dd267a21b41f987a50f4e1de43ac8b7104b62dba1f9c05706ca0dbc5b792cb28362dc21b7c5af035a41fc9f5843103a2100442d966e85d7188c02b873b03da25bc5b8805712ce258c9ed85930bf6168ca6d8bd516dd07b63a98b6d0b5a18b445988bd28ca52d49d48b710e721a042c941a784621fba02bc4f716f607b417581a716de08fc02b85930bf61044aef8b7d189e2dc20d3c4f7034e08fc17541a785d613dc5bd80570b2617ec0d38b7d11ea2dc40f68b150485069e27b82eb03da069c12142eb85d60dbc5be81ed07e61cac5a243f386de) (ReplayFast.packedGroup 6 0x1d4c9e88a690b6a1adc321817b150e115c717844114f6481c3e086b70c86220402c8a83088210542c584370a6618c45429333039229fc05c83f7040110de4408a83243e144c542879512f910564408a830882310454281c90172080416e922084031e4c19a838705e105ee35b86430c16016453485b7091629da030c17b00c2085402c87c10a924a1452d8ae511022b8435b845715be110490f851303422b8a0bdc061042a0164534894f14fe1de4101841507ea29ec440805915064f6c13b8a870c2a2a12030c7c12c5e508439c806126721a0a030c753081e49a447791770d6606ac3fd958b136e01dcacd83270f8208540e393b52602185c02c85490e3e1b8c8d48909121a204c4a2925f10de118421b806108fa08042a2897902f62eb24ddc4f70f2d16ce03d85b3035a07443fd8c0d129926de0d5840f24d25b5a4d8c36f06690bc67e382f0935f0cd41e549adaa5a4b424d5c5e113f925f637e897c934f013c25d49a580b22eaa4d1c2b9058e39d204bc097174501e608a805900f1267e96f84ee8e471c8c218499d9776146c5d6499b80ea00aa4ccc0f11119264e7b982c71e9126464c8913305b2468a4c8c2bf058e45624b0c30f0e35072e1e681cb079d046e08d8e0b05a6388208dc2cb05b239d207cc0f91fca40d408d91c68fc30194074461f8c3e1f847cf812720351f86090951c86330c648699023023a3c5208bc11702c61f844b0498f899e2aa24a2c1ab0b6a2514437496192c23bd24c4d0d321ae133c86849818dfa260429987c112f9173e08b800512c2173c77a45cd9312478a08bc1170b9910e6ae4898f08720a3c893498f88723c9a4c5c98b05a60b64792498b9eba0b2c797498985b24512460c98905a223024c4c8c105ae422a4c3cf091e1a0a14783498185ee1bf429987c10e3925fe80482d31fd525f6286850b0b0e53724bbc4fd07e11f862e787e102c51a7e2c48f848a1f160c28745cf8fc2173a02ec69f00b90f6602c83d916d1240e1fd83f7129517962f2860f12052066342881892db4954839496b88ee026a4b4c1db0485259e23f8f6e92cb03d454385230a2e345a4b0c12102363b8a08bc11f022d17367d281290b990e861d08961052a44fa125c045049607846a349638d3e1a9418e4961852e0e8230fd0d31f7a0464811441d883a187a01ad09b2126405478380352129257e324928892bb0164534495980b22e6a4abc059171d254e0c9802a92a30164574494b80b22e02200c0590801045e3f08fa5022e3faa4a4c6d10565251e02c8ba49283393496148a7881210344538ba4927f082420f9558914f47343d045638c3a089a0bfc65b0982141a078c5411282036c233810105de056449f88a7049a1884308817f25e218742f584c1252e39343cc80f1258618b43538562928325042a08101127e250e30892df0b4a07b4a1c49418c22150496f84ef03da57c43cc493f809a011c0ac493d8d121c6a49ac38506f221f2499c2ab016d24be27b8798867f1d4c2d6833e8f0f0fec48842b5856a1e1a3d9c2b50f6520fe15a89d6802f0ad400b4025856a009237cc2b5107d00c637c80308dcb1b94018429f853e00c2412c825006124ae51980308dc31b84018454b8a9600c2408c811006124a615a945287470ad41d14927856a4eba30fc61f0061249615a93f281bf0ad406f42b7856a0ada491c2b5258d083e15a820e8c930ad4324491f856a50da076c0ed006104c6098803081e703cc01845278a4e00c2404c8090061246e4a580308d531aa40184847908e00c248bcb310061244658c80309217294c0184905948200c2481c2b5140521ee15a887a92030ad44f44805900a00c247acbb50061232e15a89d88bcb0ad42f247e5856a1f923fcc2b50ff1230e15a8c688adf0ad42b748b7aac600c2373c2b50dcd03c60788030915b0ad494d48a79a9e00c2452c2b5191d1c9615a872491470ad4b26489f856a430244bc2b526a9212e15a884a911f0ad4ad846d3856a1b4a2ecc5d900612236488803091130ad4a9c4887916e00c2442c901006121d6aad80308dbf1b7c01845938b2600c242dc2b51a6920c615a89de90033b0c01847fd9cce00c23fbd5d100611fd615a8db68fdf0ad46d143e7856a0f9a3f6c2b51e011f8e15a92528fb70ad491f426184c200c2171c2e300610b96172803081bb037401842df85be00c2170c2e100610ab615680308f930ad491e42ab855600c206ac0d5006109a615a82688b4b0ad49644335866a00c2073c2b501cd0ace15a82b285e30bc4018426384c600c2173c2e700610346068803081af035c018454d8be21e5a06dc0db00610f2e1e580308393144c22086010a9a169492e8889111a4e2444f81c91c3d1f1ea6280308f7b2c3c01842d5881a559a124c7db05aa09223d3cacf00551e960c8802a8f130604056826a8f0f05149d747858c161e623bbc2d105a640323b8cfb505a63f021f1ceef200e3f5c1f1900e8ec33f0c16e911c88271d8420991e68ec30ae416991b68e571cac16882d3200a40442ac8faa8e571ddc16e899a8e1b472c16391908e030ee427a837f11c501763688450801b003402e46ff801a228a1e5c00d0795042e006810a8df300349a946e5801a2a8a370c00d1061152e006854a8d7700343b0422b801a08aa213c00d084d032e00680ca87d700341f543dd801a))) (q (ReplayFast.packedGroup 6 0xb24af88e68859311dc6b18e931d3e033e33d84d705920d0a004c71f126e0e1c1c0836508ee09342aa83270dba18c4019879513461e44004824d0bda17ac2a985d5059e1b5a004c327134636d412689cb019e08947418e851d0e38c433a86c9001108962c6858f0b22160c6c983d72a2a20d49728e9b044a38ca067c24d1396033c0e38e7d0b1a163c2c8858307ae3a4c6c9803f2a2a20d43f9805922a11e563188327057518c638f800b126e0e1c31846dd8e3e002c49b83870dba18c63188d628dbb24dc2c1858d095a12c4346824d0db918c63188dba8f2302242c94767895a1c4c258471f8aa6153ca9489368de70aac01546dd8e0a1afe36085848c6314ec2f585dd09d5185e02c8ae48a5b14b426a88771bed185617b95ce8c03151443f816f113600a22e3c5c71752149454145c78a46147c54045c5874e58d21b3c39306ce00a22d9c96d005116a63b191130d61153614086b08a8b0e5456080288a6b02242e184cc8a5b37dc16c8dce85af457416b90028a4f3d041638f3289b30dfcb144489a2020b747dd447d899a025200bc2b30ca6198c00b44638b8a20c4230d0f505ba3ee222bc5910b1a15544cd444d8b0e162c03a43f3a05a0b641f9444188820b1c16c9134888346cc15f916488233c8c1638f2e87e723a481643ef80a216921aac3551fbe0b748db4355858e0b14806427b9a2a09d213bd1b9057e45b213ac3f31ffa0b5c8ac4249858e448a012c02504d506764638ff2806b00d484c418b8e260bc20c3c3350a4d055e2ef854c825b1064ac38526821f103446d4103aa6a49f207fd11d05b2427a03dc0b504d500a602c80bd00f62d1ca318b7f01fe2e2c5038a95005103fe3b580bc81830bbc44240bd80b22e3403d8b47004e02f44a580c1171625bc47f85fd0bf62e145c496b32c262b64075812d17061464a3d8b868183016403d8b471102018435b8b85022a2e0c13b8187170d02f602c80bd129e2e2a05ec059171a016403d80c1115e48cc5c480bd15b22d1c013878110ba5414ad28b7f0bfa20a400081651709030602c807b168e15c4207942927fa20345bf80eb0dc6246c79e8b5a817b016403d8b47038e02f4b598b8a817b01ec3e093b502f501ee02c807b16fe03fc3e08b8b280e2e3420680bd01822b642d787810f5209d431494b90bfa040a060c157017b016406080bd15b1030602c9407171a01ec5bf894b27d6243498d80ff0f822e2c06085af0c52240c2fe8999170902f602c9407171a01ec5bf894b27d6243498d80c1192202f42fa8b87121a4c6c48488bd00b203fc3e08b8b00f62dfc2d694b92b1e040e39c8b59170903fe02c810f01fe48e45c640ff80b203fc5c5810f25762e142fe85ad00f62dfc0818ad90f5218a20abc20919220302087c05901fe2e2c2d6807b16fe252c0878b8d27d6242445e93b32971043e3da80c0820703046c48c9081ff31f4060c05914f6040c5c5810f170a03fc03d8b7f0aba18445c680c1081a2e0420f893f24a21e0448a95b32bba1f6c17b87f90491043e07f832d00b201ec5bf8e23117621b4a038b8d081a10c2081c05914f603fc02c8881170a0cb448193310f821adc0ce40ff80b2501c5c687c71296016403d8b7f01822e2c35b87c117064f442d98ad88183016403d8b7f27d6243498d8779004e062c711939b24662b645c28b83025a2e2205ec1b700b208c429a8823171603fc5c1407b80b201eca318b8c80f7109402c810317161adc44087c100c22e0c5c280bd022a2b640bd893b04f601ec7c18eef018210bc19a8f60820701640e18623021e040c5598b80820701640818b87021e055c53d802728ca145428c8b85089a2e0a0abc623022a14741218f9102ad043e02c8103170e297453d851d02ae47340758209084a01640818b870a3a070c01387812ab21f1c1f7841106aa0cb417b8b852c1e19845ac88bb021e2c2c944812f01720bc2208d1cd09b224420abd4651295040e212805908222e3408181571715040e3e080bd0205055e02c8bdd1706226453d939b115e4b74aef84c712950426224930511ae113c3a284c108a1040e3e08533250a05ea07fc109004e01649cd8a1114f62e14081852d097e089c0de80ff02ae00aa0bfc65302fd10de1e288ec81df146c0774415804e13da02ec25100b90b9ea9e82e687331d9c013425384a61cc4228431b8ef61eec4e480270b8e1e4439886f280130a340044201a6d206ba076c7bd01d9072620c831a833b045403c809d1ec20cd468a86dc82f705ec0308533022a1f040998533022225f20bdc17b0d6e01843e080591102253c0ce81c915c22b7c56e85170c0216c42208457098e241c48483f7111615a419a925d0912048c8ef41c980c216a435b87c100b2220422b81c917521afc5cf85b30ef210241fa83f717261d545c294310d6653ec2ec41c980c21d4c2d487c100b238bc0e4897b17062e74a7d877908120fdc3408755066a1bdc9e441c9822a110403d809d1f15067602c80f5175a26745728ba30ea616d425c84630ef210241fb94550eaa0cd468f417b8d6e018402c888117562eec5d98ae30882148403d8c5d073226dc5c3890916a2131c2d98ba104b62e52030c061033a05ea0d0c6890e2d06763e08549250a296c02c888118fa1adc22b83db0c9e067490f851303422d420bdc0610f8201644408a830cca) (q (ReplayFast.packedGroup 6 0x1c4434880190f820cdc19a8d15068e083a00cc337066a006421f82f7020e269c0e64019836e194419b833505ea0c040e689c3044e345406f81d70746112c23a400d8102194432a8659002e09a41e3874b26a20f349ed813f0f761d943e087110e2a1c2c3298337066a0c9c96f800d04ca1b9c1bc85831d4200640db86610f9a100c2388227048a075c25a847501be267c02c843110d222f4aa893cd0ede5b649248c1117622a2ca368b6a8033003496f842d215209d417b82b311ba11c400c82a7096a0b12153c245091109d621682a70a4e0adc494898284d353ec1e34081866a003c38a8269001e1c5404089b0801f003c3dd82be801f0afc3e0827505ee0bd4040853d066a005c1e3800f2b9e10fc9a8838705ae06be02c81ae801f0afc00b83c7027e1c4413a82f705ea0be412880810a7a0cdc19a835f25be003445185a5070e0de425a800f00224d441be858321520acc32d86630eca0b1623a81d709110afe040833506de0cd4134c0810f2609a41c3853884eb020429e8335039a4b7c13488a30b4a13bc02882bf070e534413a89b301ea0dec18282ff0e0e0b141f14305866a02040e692df04ea0d144d991b509de0cdc182825700b220f445043558b12166425688b8868b09d419a8081039a09a415f8379049a14f454885bf0c6e177c2f089ab054e1bec1a242a7885a104213ac3350102073413482bf06f20e1c15383350102073496f871106aa228c25a8275066911be02c8200860b0cd404081cd04d20afc1bc8387049a0df4180811107d23f7485483050be21bd425b4305860a2abc25e437da80614342f884c50b3211bc39b845081030cd419b850f01021c4438a83350a7a0cdc00b83c7124a345406f86110b2249441be85830be6018c27e45919a2a184406f87f9124a0f1c9ed813f1246083c0db852d1386108c2c7802b0156130ca52850709d609140f489ad08b9163e021804f096a09d602c82748a5b345493987ed00c5083e68a8925086608fc10788dd0a5a05fa2c6c4b7068b1bbc25e87b081030cd4491853d038e0cdc13c82f905ee0bcc0568d1524e6249c265804f018e1c4c040916f244e463c9109223068a3e7208fc08122de3e749139045231e4884911811f090213e4143859481030b648b09167205e020479840c78b1a0b647ce9045231e489406392208b1b45ac8b0912f1e62412c8b74583aab20bd44f2453d879a005a29cd20f05ba3ffa287c8811a290afe4c88923031d0a5616c82bf05e6186c14a82891e810afe16c82bf04aa108c14a8f50895f220429e446184f20cd21eec2f505ee0f720d8c2f505ee06c221cc55901e910468548fdc87ff177cb3b42d785ae0b7416c8fca86bf08fc46a427b8486235200bc337066a005c1268251124a073213ac3f72db1005e13a8337066a345413a827b08220cdc19a835f0f261f040c782f50ade005c00c80110042143c23081b70d750d7e13a827b066a1a34451888f0e9a1fbc39c841100b20cdc21c84610f82182c35b817b0ed60d7c54583ff132510e602c8201066e0cd419384af0a1e501c0db81f30b42554493f4411866e0cd468a84110fb624fc257850e88231e0419b83350f0a143c2308615031d09ee19b827b066909d602c8337066a2204308827508221c54293899105ea0bdc29c8583066a10442ae8881087221122c1c33504ea104438a852713220bdc2ae8059064e573c21c8b6b24922d7a29cc991015a14e40d8861d009e13ac48a87ec8a730904325441184ea184495d85390f2509d630882750e2a104229ec3371a2a0cd229cd5f111962642230cd150486118221cc337066a1c5438882750a4e264417980ad124e10e2293c04d128509d64cf82748a1f08fc23044f3871e00a2257c7c11102182c68a8411831e0d7e13a83438f2e1e4c34685a50f02004436942498bf612ba112c423044a0a541448526844b0894124828f082108968969169051e3cba0c7c18f05ba0b1c7ed418fa3460b147fe4189a27e30a48b840cf8da209aa061c0650055003606785ed0bba58342aa8553019e0d7c0618189049a17bc2c889370d1a0032067c0cf0a7104f642c8400819f04f42f585dd0a9e0024961822509e606242f785ed019e24dc346908100660fc47498d6309ae36d473e8211031d033e11281891ac608942f585dd0a9e002496184f3068606242878e9305be00cc0c484d7019e01645b1807f1a65143e2ee850f0bd6153c00492c309e63a4c26b805915c10d0e0c482dd1ac5089611283428a73062474f4343868600cc0c48e9f058e0b921a1c2e5009a093417980ad11ba0bdc32988a308ad08962f785ed155506260c4871e831f0f5c5cf4009844a163c004854f28de1a3c12685ed031e4a4438186be844b0d0c33a800900aa153ca37824d0bd615542c685830a7212cc2c7863125e2272c1718031006601a41bb8e7d044a39a229cc3430a9e0024a3785390a7a126c33a85910dba0e2c93582431bc51b762a780090d1e392233ac54f0aa6570a318c54f28de17ac2ee82e509e1063e171818e8b1f4b7c00443438012153ca3785ed16b1002638f8009071624da164c2c91ade0b4c6af42c985a2163a004c9370d1a0b2449182c900120d0c6af858f85ba39d21a1c3430b0616343b34343926e1a3445182c980121c7c49b8387059200cc16f8e6885931c7c49b8009070e) (ReplayFast.packedGroup 6 0x85e10b8400874711cc2cf80710d610e861b89154836303dc5d786bd0361018602c806116d50dfe63884ec86fb1e0c3ad418f8ed6063a1bdc5bb2b2d0b3637d82cc831f01640c7435f90620b8a1aec68504a50d1e0a395e305e10d1602396350ca2169219bcdbb11a10cd61fa802886370c6c192c00d04d50c6e0998d15015a12ec027831b03da2d6218dc133001a34542738788860b45bc16591ee8603226c27942fd83ba090a115c42504550bee148863f224d060e1d0818285ef0034aa640c39ee63db426b8ee48153010c05480c285eb142461842eb8cfa000440342d786220c3c11640f1847a03c412142d5a306135c8c442cd801a1c72162c1a905a90afe32e865509ee2d6215bc059122506760d0819c8567006c14142a78d0a14a214fc29f1ef648442419216853f0a7c7bc848524250a7e24082ea852b42c416990a284f7472c148915884ef0b44776426585a60b74771425f84ca097a13ac2b91ea109a638682d30875097e12f91ec84cb0b4c15c91ba84bf0b1c8cd425d8d8a00aa122c24521ae0b447e0424585ba1dc2120c37f0d69083649c84d1141648120e0c6fd0fed060e7b895e91e4d000e001850283030bcc12f41398d722d62084c10914fe220430685890b7216ec5ce8add02721eec558831b265904e65d28183174d04264408ba512e615040848b9d0272161c2dd873b169603c43ea888d174214640068080827304544408ba512e6183409c829f133217c42608b4b16b207fc39d8001171d04e64b988810c1a28242a089030e9a4f6c726932326a21cec23384e1169607040788139030104262dc810908921b049b941fb860e320a0ccc19912a5072633d84d70db6000e95b80028363251c5e28baf0ef20d720d0c2d105a6404a0c7c0611515058e1d28d508267003417840b381664a0a000c7490e8a0004228410b801a26d207fc577078503de02c8b6881c7121c948401fa4a2007a040c5cd05a60b2c8b240798a9e14ac25f95db0dea141a035c00d0391005e15982ee801f011c646400d802e020417982f5066a003c96f833700d615bc00681bb078a0ee427a8eb50e021ba42cc81f31146216c32982b30166042c8308a59047d01ae0068081002e0bcc19a88ab00c5005e04082f305ee0bd417c8335001e0cdc07b853d002e0ac48e6823900f21f0403540798e221c4c03c40178102003c19a856f01ee0bcc17a801707720e1cb3c4017866a0cdc007808105ea0bdc17980f7002e220407194270ade0de407f87e30472047e9a88c7281ff389c2318489041a00e207bc081001e0cdc19a800d01fe090407b84d50ec101e696f824d0e2e068442d884b0cae0d2403c869f04ba0f0a07bc00d066e020407f824105e60bdc17a82f9066a003c96f87150e22047c09984b500f3135403c81631e363c2478c8ef101ee3b7a099d2df008e1fd404e8095069211b434f84aa823f4b7c26a87c909de047c451950b0ca60aca08fc4b500f201642e3816281ff070c0d84081810203fc37b870b066a003c126860b114a53ec4dd4017a5be216c00b407980f22574321805900fe07ea07fc133010303fc0078337066a00343c988a50d1a1fbc1c383812be2228c040811e826703fc0078335026600342df8793114a1a343f788a300b504ce19b80ff0d6e027400681330e2601ae007824d066a182c3c988a50d1a0e1c4dd827f00d616a421293c4826703fc0068335001e4b7c19b87170342212c905879302660d542c5838707023d92085c00f049a00440108443001903fe38a800f066e0cd403187c1001a03fc085811f84863eca085c0ff078a063a07fc5271a29037e0858470810310dc17d881c80c70fec014403584ee0b1c16c913a801f00d419a8063001e0f1c4c8400f80c6009c01a811f066a1c44211871501fe02040078337037634543fc80df08661094336804f0b1e07b43d74063823e1c5401a80ff0102003c19b8335048a00340dd826504d2093c17d827d086631cc22f85e30be6018a134c335066e003c07f800d04ca047c385803501020c94212843284cb0f1417e83010152227c27a891f00b5081e839838d0051047e01a8460818f1cbc1078414806b03fc0e3800f066e0cd417c82f705e602b413280350e221c4c4d3811e80eb39dc03a86a3299500d600780ad066a0cdc25d804f04ca0bcc17b80c701fe003c0568335066e12ec0278d1504ca0bcc17b82f901021c54308852d2b9e08fc103803484cb0994007420f80021d3a083c7810da503fe0408337066a041c107824101fd099605682b50669091619a83371a2a003a107c00d020e003c19b8335041e17d49488d14841f020457941078102003c19b83350e161c54388820f020d081e10382d90fad083e03b8243294a0bdc939804f096a00d403c8059052a29da083c081001e0cdc19a80df04862a94083420785b2409485885792229041e78382d91e310206257800e80d716242c38aac801f0cdc19a89b10e161c540e682cd05ea0bdc16b808104f60d7c0db95cf045e561410384790566194c007842900b201ac45384091a1102063e089b080d72efc5458517177100661e2838e802f011c04e80950a8616f4035400d810219543288337066a005c13487110f821eec1e383cd0eca04fc3a59351001a1a4400c835f0102005c13483cd0ca219543dd8765078e04fc3a59351001a))))) (q (q (q (ReplayFast.packedGroup 6 0x81c1b3815d00ea07a4352807313ea4a8a112d5b70bd217bc19e817321520c8c32d9509040d00d613580ab0be617a42f785e3061e0f84216871b067a531c0b9865b040e0ebc0034023826602ac4d34015849a094417480150046093c09985f3039a139413c87110e161c9415a850b006a08944ed4473847a234212cc577101504ce12c92df0265096696f8259001a09ac056810684b30964004800d023500262a780092585096627184e90bee04fc44b800d04b10dce1b9909d06ea411a1b9c37306e2417222ac09300c110762d193f887734d443a5874713710e7e25a8060873b01645d041d38412074a1bec6fb265a598417b837d0ebe177ca888451055a163209cc7bd027108ce37d841c829305248f242158aea00e20d4c32f007105a619480388273202440284192cb203ca097c5b70c0e122c01c41039d4a27c4352868908a103de35e803881db098417840bb915a2342030c0bb00c2501c3274061820603b403080bb01ee01643bd87bb12f6281c65c8bad18ca53ec3a394bf0ba62e42081c0f7020503b63b580bb817603b207bc0bb00b2342a05dc0bb00c2182c07b87c10739040e02c8b9c8177188c05d40f78176016407b894f173903de05d80f707a201644bd82330b7e193c99d8b91037632e4a1887c1129a53ec37f810a81ef02ec0bd87c10f261d3419a40bb81ee016403080bb00b210245ed83f50bf600a49ed8bac81ef03dc02c80bb81762e7207bc05915be131c4868813262a02ec02c8b9d0c9e0cd402c8b9d098e243498d8061020603dc56f4103898e243498d8909117a188402c897b0ea601842d6923724664fb431483f70e722eb42fe9351175201e44cc89a50a3a2a0207bd3db24662eb2029c00d00a502ee05d8215152a03da05dca9500c2016405d8a810c9e16b420f800d122a03ac08889a50a3a583c3c0893f0f8e22cc45d832d0e7e22f45858ba9025e2d6409c80b917220bc44af8c1e81ef02ec02c806101da193c5408571081e0306b4f8038817702ec0b4811500b201844bd864f0e7607fc5c881050dfa199c03180c0817701842d68059134a02ec076875301ee2ea4ac788af2cfa4b2c49f938f15662e4419d81a9081a0e7a07bc781041201645ac873901ee03345c840f792420182076c059176102ee02c8bb100b20184327878101762ea425e8b588177016408a81ff1722103c2b88753134a16b42fe89132b1e53dca9988af08aa1b8c00680eb00723cf4442406180b22eba01cc06100b212bc01c86d480c3016405d80390772018407b923307ea2d9c9ed80288177016456a84af16d600e41dc945d00c203dc2d78059095e2dac01c83b9081248cc9f6862916ce17f45b180bb16c24c1439c8753149d02ee02c806101ee4e6c28c8a7708f62d9201cc059095e018401c8845017601642578b6b007203b420684c500c203dcae7967d162a03ac53b8b65065a147432f8430817701642578b6b007203b43ac840d00c203dc56a87f10b5e06b420f82092ab20cec1cf885526864c6c4848102807301642578b6b00c203dc05d8ad5183e5acc01c40bb8832131403080bb08e60fec0148349078a4efc33396010d2e13f411f819711c511ce02c8472898b016425780610f8e131420c8844898b1f1c01c8059095e2dac03080f701e612f639c80e4895f518c0768a0700c203dc2ae94ab0b5a49143144489917a41a4a5c406180b21f0403044738f8e096c1fd8b5a80c301843b58b6a80c31e7403080bb08e60cb4217894f077223cc35b894d29f61de45b0877d0bb216c43024473929e49241dc439d873a569c0bd4441a1b61dd482643f38086011c178423b885608ec3dc433d85e220fc13542c588e615320e7c3a710920a0a0d9d18d090646120b1c1632ddd06c6185826a825b103c2b8843081db01645ae403587e6110427c8034817f06d40c881f2817b04b407680bf017a2ebc35e8b68817f040445340bd825a1e7407686b30ab6151c65f81b115ce2e941fb80bd017e492205ec4c712124d0c99e80f70ea61e743d083cd067a06b430180bd051e073c48e41b1820247343e38bc50f4210340d881b30b960f44b3e872315cd06c61948b6881db1d4c3b788ef25ba131c0768946825b156c2da85b115ce20ac5d740ed8ea61dbc477938f25961e84080893f083e0cec162941e817f0c9c5e2855b025a151c38d86e303822ef407685cb197e1f1c0668ae7174a4d442da8779017d03b64e38bc50ea6156c207873b091246a44068093121a23bc409876d0a0a1ce4075935101da05645d2859307ea582405e412d975e0c9c5e280f70d7a04b42e587c70202229c0d843d980b20ca45b4832900b21cec08a821516d6256c1ec83fb095e02f225bc3f7174d12be9ed866716ce36941dc41b3881e10c496c857103661e82096c40f00b222fc2449643128e0aa43de812c8913156c39d87530ae6169c2d88af917822ebc4a38cd1138e0aa43de84190b26561c44a888688eb474c7aa848323a1118e126825106491186900920909ae24e2224d01105a63fc2161c2c32c3d10ee00682ba88674b7c37387b30e5509d621982751eb910ce16382d31e8d10a61328f5c8847108c16e897e8847478c1689008860b0c14161c2d30585105627b9290882306d401543e38ef62d643a3874b0a96217a1e1d3db00020f1a1dcc05916bd083e328865d041d) (q (ReplayFast.packedGroup 6 0x98c135407580ea3e0a0b2c26b01760ab208dc1830071033e31687928137046c04d870304d60bc405680bb01b6137c18586ed0071026e06782f1028e1c7439d80bb01b6046cae686b304d602b426f82e9027e059439c86850136022445c878d1c9a170c29a83e51bda37dc6f884cf07b5026e39d82f101b656740a3826b015a137c06b82e90b26026c0de927507b6172c10485ad2b1e5ac4459416580721cec35980db2b3a051c26f80d7027e05942c9809b0aaa06f4300849724ea12a41ed85cb04120f342fe8515294215dc41941658e76006c044847100c24d442b183db0b9617f4632879b056e55c208dc2f10176036c0a3826b015a137c06b82e90e36046c30e82d682370bc40a380cf0e761c6c05d80db2b3a09ac05684df022a046c811910f21a6383418590ac8237172c05d82f101b60f6c28a81c10411033e17880bb01b656740a3826b015a137c17486a90126064408d80cf2822515c403411b84d60bc405680bb01b6137cace814705d21aa40c8855501ae021c15a81b501260dfc09f8173071a0e4c0f5881907721c6a067c2f10176036cace826b015a137c0a382e90d52064475083532c12046c38d80cf13721bdc316869082370bc406d959d04d602b426f82e901ae021c15a963f0126018413582f1015a00e40a384df00960f6c2e5851f131242b4142909481770bc413580bb131602b416589268177046c13582f1015a041c03b82e90176005495d8b59058e1d2c3a3817f00c214ec58d816482ff120c240841b0e1e020205dc2f1017601dc178826b015a039c02782c702360f9c22382e90102120403084b5056217520b4c2fb0311046e13582f1015a0ba44a4827b023634541f3887b135205fc38e87bb02d232fc1e6417f85e209ac056811b01ce013c1638d150a8e0184241841b0e1e0c1208dc26b067a196c32987ed02360ba409f8015082a05fc25282c711ae1c3c0308483083509ee13587ed067a046c174813f007209ec00a817f094a235c2a0806100fa014a13dc26b05e202b4083894d1c9a0ebc13d8739078a0bc468a826b015a25243e484732a6252acb0188ad0c521c6c31288b284f700e413d82d305b244fa1d7c26b05e202b41f38d15020e4d443c28545019a0f1423942cb82862342163ce9d05a63a74165915e8573120c1d782b905a646b215bc477056e144c281429f890a11fc7c482c71e9509e614f839e819316b42d38bc0813f166c2c592df10b612aa035c05900d62d5c2048b4b0b9617fc2fd89550806528c3a985a7019200a4985834905624d1c04f86f70ec609fc44e876f0b361f2a035c0590806203c401840f178a01ac13c802880d748cc457928d2de64c2c1a482b1268e027caac94310ca222740fc947100d514268f4848323b90bb617691e68a0f3bf48208483208506ce0d98f4487131d8c1c44505a3ae120c8f044b189620182281c059177913ce6dd821a89db1844083879889cf14ec03044d184860912262c387109d12be7878f0b19b63c7478c847b8d92082a016c0a7005911860ad861f00a505560aa84608303060418484618fb2014a206c3cd2b79101e2c585772a550ad60db82b4880306441e288e30696581a1f2c135037a010c31080d10b2618744f784cc87c30b4c87a43af880e476a1c1c54700c10ad60de87a684bf20dc337836508010896234806083a7153c021837b08f9063e02685a50ca61d2c928883f04bd05a6854842d2b6d014e0c7805280f3107c43a4053856a01e43c0800d070605a40e983c5047e014a0b4c22500b22a242d680790f022a2c53e81ff0cca24440b4810e8707089402c8a890b5a01e43c08a8b12ba090cb5986651f22244420f893f14fa365c206810f06f20b2c84842b5805201e43c0805915120ad453e81ff0f0e199215ac07904f30fec09c407980f200a41fa868280f31a0c1128059151201e454385fb189e2a2a03cc22500b22a2c2048a8900f2219c5414079844a4f6c4ae874d027e0164545877908124c145ac80610bea3be402c8a8912324fb428c807915090896a03866500b22a240ff87bb0ef6508c53e42178b7a0182106d43500c1082e1b58679042e1b62104c05916a1081e0cd805a83d30ebc1e641df80b22efa0b6c20d08c1051613581450399037e4c080de8267013c17840df81be0c92081c00d2a1d0386006871b06220aea06fc00d01be14cca8740df8a66220400686fd13020aec06f8c2708d216f461194ce81bf260437e800d049a037c081831e81bf2204006898105761bf4299824d009a037c010810501c102ae0be803880eb4854240921880e7093c126803480275904009826d287a0de45838ea1102900d646c803880474a4419282e108cd005600681330bea005423c82f10a76250444b4015801a15740998881009e139496f826b0046005401a871b08e60824102833d0df2196c83281010412057411195b7064609f40d7403584d602ac4a4820908e5005609980230072003496f826b002a00d41888072806b003496f8023002a013c1c1803511862342039c5e30bea013c309826b01562524185820b09fa13b403a88d8806b003496f81330aba139401180150bc617d40278613006a00e413580ab0bd217bc440871b0d0e01cc0b694c709da0f940ae81df1d2a205c180964f1ad21cb40b240738e3609ac2f485ef044a082c27e83e509da) (ReplayFast.packedGroup 6 0x3c025868d0f32041c031844f0c9214c2031c00d01020aec02582f10d1a1e6408380c50022018c007805301b200e4a85832b038e034c3e081491fde025c4ee40d980960a7a069c44905ba47b2040c081015a004400789268103004400683f3001e09ac68a84bb25be130c46b9060807f00fc0c64063801a012c3cb878100c6232c10d4063801a0672010cf0d062e04947da40118022003c0408d1509aa0204008800d009609d401087990e72063c3f24021801a20c420985f125be235c15c80608023003415d82f100960d0c0068185002200540629379272a0184241816280231f04025800d05d2598415d82f1001e014c268864900c6034c3e485ad295603643cc93510ee6041c00880210162045c3ec8511047e10fc02c844308065544a7b84b681b300341788063070e2772069c00f009649443f78381070e24fc11f81f6819b1d1c3c940bd9e9a11fc2428f4a817746c48d584811e9d009625a8061004a02ec2828f58817711fc2428f56804b12d40128060816b14247af4051843e02f2012d1e11eb612048ec400f801a014417880cd0d1a034c0128547001d0096066800d00a206743c6894d019a003402882f1111e003402882f110b6033402580d3033a1e343f780bb05760b24012813f070e1d34a3780d902b2041405a85f7044208f42e08c6281b3151c069c00d00a20bc406680bb004a018496280c501b2058c006806105e24b1442d81a10846012c069870f0f2d034e006878d03390336006805105760bc4012804b0f32041c00892df018a033403080d901a6058a06cc47f0906108c0a88184819b003402882bb00961e64083801105e20334069c6890b490336006802500a20aec9a8879300961e643bf877d020e004401080cd05e24b7c3e0881b0b36151c15d80b1004200441748159012608f438d830f0cc10336174858b0b7a170411e86610a8e17544b040bb80a2003417892df257101460288081004a052c2934081801a0332028c00d025a012c006826b009a00940a1890100a2240c0a580811062096c13484c528dd0096006802510410146006826b05d2012c3c0925100a225da012c265004a003419b402584ca0034069802501760364276838707c2433206cc00d10410096132800d01b2034c012827709d900960068024853f4944481427791122342132c00d048908be9128f9d09064882007c00f0b4902f6110822308bd027e02c955080a30e04444404b801a183c30880bd28de012c0288265013e01840b1847f0189058e3bb840a813f184402580bd0c1e51bc028825b02c6182c132824502760aec28885e30126027c11e8961045d0996308804b017a183ca37805104b6058c6dd81431041096e28884b500c206846dd829f082506860628481030b10a41328276818b031416882dd23b5014605e86890c1e1844a37804b007220c42d2819d00a21e3c395818501ea031419484cf1fdd058e3078611017a51bc02585110c16014c68a80f700c200340ce84d10f1e17040b1885b0d1212b4234896507de1caa0b1c05301ee018468a851128de003426885c1095611a44b2843313b903de292852104ad02f605e800d060902f63c7831b0f1e02f402585110c2217842ee85db001a0bc417480bb04d621ec480813702861794056802b1316013c16389030902018425a87bb0a8a0d9c38183c702c60d5c1ef85d6817b0034468404b809602e405e80f706de1c5417840f7801a03da0c2c2d105ba47b48ed80b920e208441ba867f005247041bc89dc81ef012c05c860b033a1e3c307861128de02f438780f705a20b748e582ed00c2151c02c96310e560bf486b40f7a8de05242a382dd00c20b4407b8ed6829302e402c96310e5625a412240bd809602e40068422810302046dd80bc818b3fa416990048097182c30786110096014c68a832d001a3fcc1fd878f00520bc47f784d11fe251bc0e38fe91fca025e1bc83851fc603147d4404b809600343088097025b36ec066c0bb00c5025e0068097017b10146c74097801a052c410404b801a012c3dd819c8097182c2fc860f00b2032405e8627115e4b7404b8fbd0096003402c860f0c22151c29b8061019a05240968bc3098e56045d1414980b22ee42639581173d04b6a4182bd02ee1ce40d040cd8d320f6c6b68b50812f17e402c80bd0c22025c0668177083a04b403081852ae200e205ec00d0c1601643078bc1017a2d5402581490f9231941ec8bc500d65a547f38419173102f630580bd280e2f12096c00d0a8e25fa066c09702ee182c30785f90bc601645e0862b11664cf409682310c2e1f0ca8980cd172d04b6305860f00b208f434c83fb07ee00a45d1860f130a182c5e0811503fe199c5cb409780b204b415a81490f26182c2fc860f178218ac11886170f762f0c62783fb012e00a43d4825b172d04b630782b50d320164307812d07ee2e8a096c60f0c162f0408a81ff172e4f0c5e183d902590ad60a4800d0343183c30882f128de1caa0a4c6110f1e052419382c309e60682158c34b069e2e3a13dc425001a433a11bc23700a5082642b864d0c060a2c6e641c1855a09aa065c75d008e006c01083590196132429f96410fd217d458341bda0360d0485c90d70e1219e4b1690d88313422c783811d2029055e78e902721b5008e0ab84150c2213c44ca82e5004505fe2e0806082e7))) (q (ReplayFast.packedGroup 6 0x1822046c059003e02344a58039057201dc4a3814f0e52078435e822d073a1464428887124f22e8c47b8226845b12fc00780db25e1053e0a781432d820bc2113cc210e725afa00fc01f128e08dcadd401f824a02344a582b90a3e0164116822703ca076c00f929702d9089e0928227129508b602c82b9024a02344a58143044f1ca4a7a81e100222aec5d1408d811a069e11b92b2811b016401c82b9010e023403b819f128e015c4ab83c5034e00ac1588191071a0954113888308022e8c13892330d7a22cc416829a844f067c0468087034e00ac0c8805712ae0f1402c82b1071a0e4434688a3160e17cc2aa81bb027e0ae409d81510286079c1c49403135e136c39681d4834f069c0a78143001e089a0d3c039034e0c9c19480d1044f0aac15d41a780ae255c00683c52199043e09c859e80af251c02c80570b5a281c5d192452465015e4a38057072e06bc16d8a1f0181015e4a38059021e2e8c2d1800f034e045c91980571166122416d420182fe0ae40f7410f821e045c0d3c397128e07fc34a8231036e08b41188947035e0b6c1138c81067d043e307800f072e01644a385af140e080416d8757067e043c39c87990ee61e8c0d3890f1082082419842c38f5a10b2113c1b70202089a116c42b020208b20d6c1bd044a08520d3c1ad0b6a1d4ca0c8755121222f499e9343034d090e0258053020208f208ac11118e5026608a8098812b045404a4113822a044a041c115010508fe08a823e82bf0454121405382be014a0adc15b00a505760ae8052811f023c02942bd8706014a044c08900a50ae622a805281b7036c02942b785de014a15ac54100a505060a080528297052c029415382a6014a09bc13700a505360a68052829f053c02942a78a92014a0a8c15100a5051e0a38052820b041402941018202014a11ac23500a504d609a805281fb03f402940d181a2014a06bc0d700a5050e0a18052810f021c02942318462014a046c08d00a503ee07d8052827704ec02942a3801e0df2119c00d04650a7e00783e2830f003c0c3418185e6060213bc00f11e909d6007891684d3003c45b42678e5e0a9a132c00f1011096e00788048473003c43a42218d12590210fc00f0f8d026623b8098843711dc22e40618966018210ac4ab00c1074e2568060837b14bc03041a3893601820d0c49d00c1023e0478060833b124c0304195892201820c7c6c100c106362258060830b1b0c030416b892e01820b1c4a900c10566251806082af12840304149894e0182044c08900c1022e04580608123024403041458b72018209cc46d00c104c62358060825b01645c9412580b22e7a08bc05915b9041e02c897081e701644ba40d9801a1b82069d5f90ad5031617483ca813b003c098409b801e03ca04bc00f108d024eb54870f0c7502060df8b1080db02fc01540638a860182024c00f0271009e00e946f00aa1a3cae384c5252d007624780550d1e571c3cc92c5003a09343bf877d0ba9007600e848f0f250076247824d0d1e0154ae38049002200743cc84f70d5a18bc01c401da8de015434795c7258a012400e80090022009a02fc11700970564029402791a609342dc800f0f3249442f3877d09ee136423592d111ce05ac01382e30d6e151c02992290486055c01c81bd095e047414b903e804f11ac47385b925a2012c31a815500da009a025c5b925a2151c38483a30486009a024d46f258a16e402a868f2b8e0934008848f0f261e6427b86c10e2a4b4200ed46f00aa1a3c00e4027857603a40aa4017a1960dac86d40118092004400b868f28de0076ae393db1129005e0088049002e00749d2401f874241ea00bc0110092005c9ed8459003b003c00e4017802201240078017003b024c0068824802f0044a08860f13f2201c00f830080235734024800f0022005c00e92f508b2017c345849f0346009ca8582ab0289009e013804b09be053c178404b8072018c00782ee804f009c00788252abe0734025824306e600a2025d3510c1618e41ee8238803b005c00895cd001e00740a2804b02860b8401c8063879e505a025c011003a003c17782f0803b183c00b8011001e542c1bd8c7b2d8a006c15181cd2b120f3c15485b2802f0044024800f003a116ca08885d0f02012422d865328220fe404e8145002e204404d83470286209a00ec13f0022012424f8493003a1774307860b2b8e1d2c02583cd01020e4cadc8095001a026a00ec0110092007497a8063079a0124008849f0926007497a80630e961e642f6813f01020e4c04b95b918f5025e00682f1028649dc04d408187560ea2031c74b00970e3c4d08394803b124c24f813f002257342a7844f28ce39343a687810efa00741cc95e72b7a13dc5848763076e085438586b0803b3934133844f0a9e127c09f8011001e0074044814504a2012a00ec049003a11f41e6876309ed007600e8c7a80234b14a37868f049a0124007800d0022018c044826d032a164a031c48f001a0044024868f2b8e578ca37824d2b9a1e642f384f703a61a9c38d4011a58a51bc024868f2b8e093400782bb00220224247826d11a6012e15584e08023012434795c72bc651bc29f8053098a57dc07c400f801e003404092df05e1003e006808105e200441f9804b001e121c3cc868d0b49003e008800d01020bc41f985a5001a020415d82f10022) (q (ReplayFast.packedGroup 6 0x10c4bb83cd03b207ac9af40b780d2093c023897709fa17b42f880d3016e004c01540f39042055431d804d287a12bc14b90e5222e446488a86cd041503be0758821012e000420c83132c6e03bc0388ef12a2a097c1e3407181d61064b1f80712c6e0c4c079829100fa0c640c481590d1259040f781ca81e703ac20c83132c6e057413586a50d12157c15e40ef90421f1480f813d2a29025e075831307a2023c13f83d7012d031e18980ea811f03ac18980c70002023c1eb9018811f031c075882110020004abc80ef19b6047414b829107ae430c844808f217903be00080ef07ae42f2077d637062a000415d83d7006700cc069c2130e35031e075831510420004abc90bb21ce0c4c80e8097014e031c0698c3105023c3c7db883902321f7c0ad945121be092c82740eb8d26037e1f4800081a737846ef80c71e1e01a4b1b8ecf21ca439c17a90e30426437a063c11d052e0a4486f90e5211a023e35286892c821e2c0474097a03a432c86f878b075a58d4787811d00720a5c14890e5211a1a24b20808f879a157c100408da1960c1c21790e080ff4d440ba406ba1fe424414990ce80c70ecc1d383ad07624d7c6f48063043217bc6ef83ed00ad018e1608de100af0f4c000401d89ce1c6a00ac0630419000600e801500ae255c4a38001038e00e403582db00fe5acc3ff86950bf62bcc04b85f51c9901fe01c894b002a0074000807f128e092404b8059011901ae000801d00fe016400a894700d6252c1248097011b1ffc2fc85fd09160424092406b8002007400a89470ffe00544a385fd0bf604944e78096803b00544a3800100d614449f688af112206f41ce84e7024a12e42fe88b1038e0af40af805712ae00340468403003a572c1148e270e1207e40758da90fd613fc16d879f09f502360068015128e000403581bd073a071c15e815f09ce049402b895725de1a542128e2704f6572c075832f065a1c3c3f590ff11924402035c015128e000403580eb001a023434a81ab003a087494688af2466025c50396b305b5007602c801c811b005402b8957128e00040e38101084a04440af839d0a3a434c21790fc80d7023400a805712ae251c00081c700d6057c28e8e2729361a52035c00d002a015c4ab819f0002071c035823d03861094047800f0486035c22f813928bd023e047808908bd01ae006801500ae255c02c8001128e16bc713815d0d2a01dc0d581d126ca007620192a701a500563e08015250a018c0978000802b1dac16d8001038e05ea008c0690131000608b8001128e037c1ce801105b61efc00e942727ae255c34a80ef00c60b32008c1170002251c00893f70d29004608b8001128e1e7400e880f00721d4cb4f886511264fea000c117003a01ac16d80010d2a203c2b880c0800300444a580150c46015c4ab81150bea01ac16d800f033e1d4c9d49351012e1d240008745125a0ab45574011802a188c02b8957022a00440838097246622cc45e85a300d61a6c16d40158c46015c4ab801d036e01ac16d8011001e067c1ce851d084a16b43a9960f116622f400a894b09ba0f14405817900721dbc359800d01b2060a00ac623003a0e7428e960f116622f42d6806b05b6015c4ab819f15a2025ca5a867d269900460a78097002a03cc0cf867d0b76003c9ed860f100e154417585670e8a031c49682ad274e00420a7c0150b5a03cc0cf9233116622f403582db15a2252c1e284dd0ea606ec2128039296a1dbc39c86bd04ea0416045866c802b0054035d46301e50056311801d047e03cc16d875300d60f140f081eb12964ea404b800d020a04943068c210ace22541078453002a07041299506820b148c9a6887280d70074311823f01e61ca44a58883012e48cc45d886d007201acb4f40f392ae188c02b40e5899a167c04c819c81a718cc34a40b9a9260bc204bc0591745007e15e839e803b007c00781a7128e0adc08280b9009600744ab80390a22583c45988bd28fa0af200ec0b9037600741e28097034e251c07981250bfa007c0078039056e041405c804b0a220b6cab882bc803b016400f800f056e041405c81a7128e012c288960f116622f44a5801d17462b44112401d803e003c15b81050172055411886950096069c4a3819f0c1e089ca31819303ba0b6c07282b505e21ce400e80d2820f16ec10340f3803e003c15b810501720ad402540b9829e0b6c3a981a7128e007c00780db024a17f406880d7017216b408282b7033e03cc083805900ae255c0bb894b131a2e8c113867d03321a5456d8139101e0394314851f0b921cf445895d52a664beca9342278c1e16ec0dd81f3100e22540e083c282ef01642fe819f27b62e8c01c817711e205fa0bbc3c5037607cc05f81770056520c09c8ada829f518c0d3805712ad04160a781a7128e040434a8105073a03f407d80eb001e0adc0cf822d044e05dc0cc8ba30932252c0cb87a4845b069c4a3801f001e2384a4f88af0afa22449bb812501b60ad4029414f834e251c080869501fa03ec075814f00b2089e4a3805712ae089c5d19463100e12f416d422780ae255c4a39233115e4ff4112d46305b5053e0cf817703ba066402c8ba311fa126439c894b04ea1e92046c39d044a548a00fc01f054e0234092801f0a2200e415c8077128e16ac50888b3117a15a49b0408d856a007e00f808d046e) (ReplayFast.packedGroup 6 0xd7c87d870f08c20c346cb4013832206d40f8400b802e524c023835f0d12088401b800b020e00fc0b5814908c201943f080b1126a0f3400982b90be65af4089403f808e00fc0ec806712d500fea49813f0d1254b42af400b9bb6002c6a94037808e005ca1e80370e1e1e4a01bc01729260de41108047287a0d7c23087e1037e01fa019c0170d4a00cc344803f2c6e011c0349493006e015c1d683c501d6157c04a835f06120af40ad4037802e00cc01f806b006e58dc02683b500dd013602680ea80d7524c42d86a5008e58dc127835f060e0aac12c80c4809b524c42d86a52c6e093c1a6834b076a036201fc04d0066005c035815506be00fc000803700ae025c0388f0a809b005c019806b02aa0d7c01b804d00df03bc85e404d802e00cc0358155144a0d7c026803f00021a24352824f06a20ddc228806f062a0ffc497406f802e1a94019806b02aa00fc000804d06ee0d7c12786892b0e24ba035c03f0002005c3528309062601bc410930b121500fe019803f06120c4c0638057228500fe00b8155005a338c019835f0d12248c01b870f21924474814910d0d9209cc33d80b6806f005c0198689006e00fc80d8155005a248c1af8ce321ae42e486886c9014e19ec05b963280c71ef4000403f802e1a94184831300de00fc07580010692027201bc033002e1a94b1b885b29261ef4000803f06be0c1c06290cf069a00da01fd0b92af20f541da90ce806709ac00b83090066062c2304033802e0c2435280332c6a00fa019c309006600fe049802c806709f4127800f055a0c2c18380ad0612010c36f8577002e1a94127803f0d0a0d7432b855f00660ef201fc601074e0d9c0f0896b0067058c0b58062805b0c640ae4017802e00b4040965504d62344183806b006609ac468803e81030a341429096807f0aa401bc00107a60232019c02d0c7602842e28307074e197435686ab00d60aa41b195690f6e42a2016c081007e00b400b80a1011e00dc17180eb062a0eb44008097006500de04780a1010200fc0168017057601a4023824d006e039c3794037857658d4185830905520c1c3288001011a59041e9905321fe3eec8809103204200dc10888df256e4b82073c2bb09920aa41d883ad0576000404683d3220a0dac014838500fd023e040803f005a005c050808f03020aea047c04d05c650f42578297222a446487281092185020601f8017065620841858245015a1c6c02682b501cd00fe00b803f011e0b4c14a828d222900fe0508017005a00fc2648081022203cc8724111851a4294079c36b0051023e0508017005a00fc2648081008e0e14131858101e60a3485290b1021242841718fb1042219fc85586bd2b8e023c013410987ae11ea079d11521ca03cc17190c307ae0a9446240f3a22a19e40238fbf006e084433f88eb2212155cae380270436023e3cc81a308cd00b600b80a106f2015c01f84c901021fd40164081a16a0a3488c402d81420de400b802d057602041d382a906b5020639c8379252e00fc0238081222a3efc88484d728f2023c82b856d0871023e0b795c481030a347d890ab216219dc2ab855904821602016c0a106f2005c026826d0ca200b4040803f807e0a5c42140818caa19440e7403fa15e0a2c78b402d802e028401685c50b020dd4014402d83c24b0200bc0a121aa00b453190a30512422c26490db0ce6005c1bc87f50a7e195486b803f2172011436483d1016e0a8201fd29721a2436c15482e30dd20d847da904d0882058426b821106ea00fa00bc00f014200b453190d521460a2484584c921b6435c00b808121961c9c12382a900020f4c867830f21b21c6c97d843521a21af40d14081904242e4abc80f2808b0de4000835b07aa0e94867402d814200b40228057874e0de41e340458142432c022800100ae0f4c1d690ce808b011482690cb06d200b486a80a107a20204047887505520c5485c90d90d9a435c014820b070e436a047c647068a4b7c2e884b102fe0f32040c3d1209a432c1b48397075a233c43a884d25be1ecc43c90d121b61af4222402d808a093c86a80a10c7601a401683a7075a432c075806b07a6000443a82af1182010c27e8081005500b6826908b06e200f40348ddb1bba58d4767865d21b200b4047836302e21f4c083c1eb0799023e84583d1011e003c154408f904242e4b6a922f1a5d00b6826908b06e200f4865816700ae0f4411c83070626208485c802d2035015e8658001011e0f4c18390ce808b028402b863b03c20f3405080570c7601a4022824f074e0eb4865806b07a6000427e955880af1b9c08383a7075a432c867887500ad041eb208651070a4a5c3239635079217440f184b08143028486640f3a1ae04f446240a1a82e43d487982d3051a22d485380a101e60c546cb40f38e3643dc0a382b50d8e3ee4af190ef01a701640e440a1a82e43cc45a8047051a429c0348de31bce43d433882d3012a02640bf80f30ca2197435587d321ee06ec0da86c71d1e1ff405080d3217903ce879828d214e43d4169941701e60b8c1848fb90232407a079d0f521e6505c45a828d214e01a40238095013205fc14181bb03e219c416990bd2486233495e804904e61ba4063901e81a758ac05bc83b0fa21b6204bc0ef01d6208404b80010832200432383150626093c07980692c6a194435680b705ce)))) (q (q (ReplayFast.packedGroup 6 0x39438d86a70d1e0154049813f0012093439084f70f5610f41028b592bfa238c4fa4061803a00cc0d18611049a119c2788479098601fc362838116b10076440801c80671a3c02a80ec803b18443478055012604fc004824d0066007410d80c9018e02fc018802b016610ea00ec03300da01543478093027e002412684e7003a1c2c381805f00c20aec2cd813901b610f40738051047d0076273803300da0154308868f0126007417282df0e2213c49d384c301dd0076273803300aa184409f868f0012093400e818f018a11e4171861300ca001a062c13f001209342fb84c1013b18b45ac403380da01543478093049a0314079821b09ce119c1728033003a063c27b403380aa139c23382e505c61a3c049824d0e061b3c019878d057e1b92036c0550d1e024c126806d018a03cc10d84e708ce0b9404e84270e4103ce0cd80c903ee07cc0db823e813b0154347871d01da139a036c0550c221a3c049813f00120934006806d0e3a017c15d80db0c2610f4073823f044602741bc961080bf0b8c02f406d80aa1a3c049813f0012093427284e70576086c05980c9018e01b2077c24d00c200cc2cc813908a200ac05f80eba87a0ff2009c68f00aa024c00980ea81db4f6c10d40eb8d1e0154049824d005606e4073807f0436032464340e783de59040fa40df82be002a064d43d2c824c92063c0550d1e024c0dc846503360e1c0f940c581b60ad423340c382fe085c11e40bd801a02f205dc0bb073d02f601c800380060cbc7a94003801e030c7b980bd00063b92061c0c51ee602f477284cb09a6030c7b7868f00aa0322062c00d05e202f600780bd1e920b847a982e3018a10bc1838f6a818b59ac01c40bd801e02f400680c51ee2046c06380df01b61e4c01387091eda259c00f40df853a10ea063c0bd001a031414e826b120a0e0401c8f630c5e0f5c000831507d102f6006829d05760a747b980c7017a04dc78840c79eea031c7b786cd10761f444318f11026e3bdc27c86eb0c821b62063c00d018e0a7415d40c986da0af2063c14b1e2103163818f76817b3bdc7a48c311ee902ee05e80ba816f1b1c069405980b20322001c0590005028e02c80a2805f0164017403b80b200ea058c0590cfd02a602c8b96814f01645e140a580b22f1204ec0df10a60f541e9919e80f301e400040978b9e012a02fc31100bd00de28d8036811f18440148187011d02160078084812b057c010409382fe16ec10d409182be005a047c3f5000102364a7800080ff024403f40158c161f0400a408585c20b941924083856e0bc2040c0d701d901c617482a72cf21f04038871d04ce253203fc08b005501ee3288655135d01c606694fb021501be154800080b706dc0bf805b09ba1094048810480d715542f585ef126600aa034c00d05d20102033c23f002d015e2ef945a80930124000405380720adc005404d8372043a023c21f000100fe03b81d5007e00e2022c05b02a2238a020c7bb054500de2928502806704c40304021801a005e01c800b802e00cc0058821007e01dc01b8041008e008414590a1215a04a402980d7144a50f48588379216a04248524021808e005c01f8037008201dc0058021008a28940268000808f005c01f80370082002c4108047008a0004485804d870e0ce2022c00b2172010401f803707a20114abc4047807e00cc14590b10066005c01f803700820884824800b2142208448582bb06ca0e1c1bc8ce3216a429485586790ab20f5c3938743259a24c2020c03f0066433414590a6807f002c4108033002e01040268f0b007e011c5128f111e320e1c1bc8f1d02123c3a026c00b0066005c02687030576015c0e2831e80cb0ba427b93a70dca1cb415f4057802e002c410890b04d60fcc15d82e90e0600cc09f831d063e58f409a80a9139602640da819118e210040b1816b03e2167c49a82c2809b00cc37680172926002c41090c9223a43ec26483792242042487540418016005c382870f057607f478f400b8066005c005803f06be0104023870f1e3d011e76f8f0d00a6049c78a40418016005c019803f06be01048518fb10246014c38790b680830a2c0058017006600fc1af869d00430084029403f930e00de01b82870516422a01bc0332ae6428a005c033002e002c00780370b0e058c01f90a703d6020c3768033002e1c3c38190ad05e242c485981c501b6405c28695cd09f242ac267812a807f005c01b81630b0e002c007804d03d6020c0208285007e1c3c38182f12132071406d80570a1a01ea020c03300821bb201bc00b001e00dc023804d00ca010600b908b00ce1c3c38182f121ae43643638041099657344c44041802e02940428041209a43440f095cd02ae020c06d406786ca0dc41e781e12099019600b8047001600dc387800f050a425438182f107e6426484d86c700ca5734849867b099e48b446688a919d213e480a832f0269019605680db02424054032809902d630ec30c811280af426c84a95cd2b3a424c80a850b099e13e4095404d932e423a023c00b007f00cc376403d815a35ca01bc00b00661bb40198017006e1c3c8564037802e002c01990a7210e37546e98251001e0bc41f990b1015a1c0c85986c7006e0f3c1e683650aee54b4832898f215500de6ea8dd303c20764824952d06e200f483280a5099e42aa005c00b002e) (q (ReplayFast.packedGroup 6 0x6c012802704620644016834b086d00b609b814b002201a406496170aca01d2013c0050b6208f430e805108be31cc201842b013e1dbc47788f925ba4c6ca0d8c1126560292012c01b001a0ba40008025047a0144639963e804b1a9400d81910abe1a941318685275a0a0a004c00d05d20044007801d01a2035c09b800100560094013827d0abe195413186850166002407640278022007409b800f01ae034400682e9004a0004013823d0abe003c32a82630d0a047c0764027801e00e42af865504c61a14045800983ba0f1400440238a02008a012c00d0dee1a8c35286a1004a0c7a00ec011001e0004006826f00f60aec2af86a30d4a1a8400e82ab01020096033802b0047115c2268e7f07d608f200ec6a10d4a1a8c37b800100220034178813f0aaa007428881410e1e0c8c201802300621e4a011c5550d421a8c359823d036a075ca9685bb1d7600141ed825701ea080ca558d272941007600282bb00a6012c11881d7061a59240b683db025a07fc12b4001801e000419a802300f2038c39a801c800300a41fa802d046e08c4008800f00520034037800101ba0314024814b0026027c012871b003e1b8c2d8842f01b617e43078027067600cc73880a9014e1f3c34c403391de23e496e931b235218a4052402d80520fd406e8a250189008e046823c803b040403c809301c90046034800d028609bc09d815100ee0bc415d83f3003a1bdc187830b004600b4007806f00260aac2bb803309ea0f042cc875d042a26bc050801b12d600e435e8011085e4e02019c00d04de07941e78379135e1d7407f402d82860034019802d13b900ce0068143027601a400e86f700460aec185830f02a201bc01680c9002100b60f283cc8047001415d830b061e0fcc178826f2b9a1a2442d805d0abe01bc15582b9011200ac64180cb1c2e0f348e191fd23ee00ec7fa401d800a050c00682bb05e201a409d81510e361accae6885b00de007406496370646585c11a8231079a05b460888bf04ad007600681510e3a050c178893d0e360aec42d82ad07e600340a1826f0cae02e409f813b0f8250c422886a30d4a0c8c212823d010e01ac01f4011a2f640e48e191fb01f23832004d657072500160088005010a13bc007807f039a0be40034005800a06a40264005801e004404788f5027e118c01e800902ca001404e842109ed00164408011009a1a84352818f103e00e403e803701be0014737917d03d602ba004c03d0aba22040078011005a035404788f50c22118c026800905c6129400e868909d607b430980232866015c381862d287a0ddc01989630d421a9404c83bf0056585c086831e807b004438d8881001e118c047804d0072040c37886f7013a13dc0f6826302e6063418580370c79004601e8039010a0042076c3d108190006119800081d30f4417540e7a4a20002072c5d70001038e488800081bb099400040db830e0002066c3d108dd03261e881ae8137026c00040c7adea0002062c25b000102f6134800081670f44ade40a3952a0002050c3d12ac902661f880008127107c0004011809a004404984e70e1e1b2a049c04d09ce01f435e832f1eb50046440800f007a023c17480dd009a037c9ed8093043e000405080590a56139c00880990d7a043405187090646100c212809f0ede23bc47b92dd24f2506c9b681de8147003c01e80dd01aa18740478d89019a4a44a7d85630216079c37f40a1811e10ac14f4093abfa002a01ec00f007a038ca3c808f0126003438782f1070e028401c4093910201340af823f01461c3c006826f001e0bc401e848709ce01345ac808f27b609dc0499289070e069401c86bd1ff6472408c903e815f133404c40a3801e00f40714093811e0e2ca3c4083a3d6477c7f980a31ec1013615a804c80ff004c277406d82fe0ae40e9403380720e0401886c50065013600780db056e00b6277801305e1001e006803d0e3600e401e806d00260704041802d2b9a4bd41b6854f0342065403f804d049e114404980070b2e101c155826a800f093c2a7800726be04fc73583cf078e0e9c1e187368127195c399872d06ce0c042b083cd08ca0f1a026c1950342004c0e0930905d209ac22884f7055601342cf872d2b8e1e62026d3090b3a15dc048804d082102461e6808b82d202f203fc083007a01b4016836d031d00b6041807f007200f40368013005a157c10d86a50d42207c2a782f1011e036c09f803700fa037c8be800501260764072402d802609ac174808300fe00e401e806d038206840ab81950116063c22882f101b6138c27484f701be184c048862110c20c2401640918b3e17dc39693508117154c0c784508107004c099407f910201fc01e806d0026063c099836c80ff00f403682e90d01019e3e680e900ce03f2016c23f005901b6343871a80cb0bfc0d8404fa19e3c4c08e9020807b004c027803d00c3052c0a982f0809f013c01ec00d002624ac01e404f809e053400b404f8026020a01ec2f104d6013c01e4055861600d2029c0910485004e0099296804f26ac00040138026009a019c23d0015004e4408009801203c40098052806351d41c0887c803b0b940484013812a0026347824d003a00cc0d1808b0012076cb208191002600c40574009849a0074019808b02ae0ae40d1888100c20b94018868f00aa024c09f8009036a) (ReplayFast.packedGroup 5 0x164b4a9429082e23bc9ee828d0071006e00180488013000c0234007811a000e007800700060034000801b0382197433480ce80070024001824d0d12006c32e868080130074001800d0022002400980aa803b000c00386a50002093c00d8663019d001e0018703000e1f0400440038022000c006801d0e3600340328034803b0184001c00d0026004400f801b0caa00940a58141004e1c24000803900061f9c00e82ed016a1b1c06991d91eae0a3c8b94003804a00440a5801b0046000401c800d0576004c00f830700560d341bc80c923f611d414b80028057009400881410296006c01180270e12003415d8307000200e4009801f2862032423a802b005a3b9c7c080b71ef100b600f800d08ea0a5c800921d016e484a015c02b052e47d41e9921a80573da41e98f7e803b00343f388e50c5e0e1cb20837900260074015802f052e1f7416a918320d612548c5402b9e6e3cec7a180b11dfd00760098e0d05160072013c00d0576004c00f85070e3208bc1858083036638347cd8038804b004c00880230036003438d805f057602ec06b83d504f21df41fa8029286200e418a96170c5e08c40f480ea80471eec17b401d9f323d9c7c380b11e05006e00680110002003c00e8073003624b40b9826300a9006e0118011001a0074039800f0002001c00f80810ed21c6c0a589af05760aac01c80410d7a006c0158def0a020b1200dc13f003615540138231032200944f38323008a585a012c6ad0d5e0c1c0eb8644804700740a0813701c1007600682e90022003c000800d00720074381892d02e6098c185817c803b000400780070012003403840098012061400882bd06aa063c3598001027e003400782e90102009404b80d1003a24b42288165055a13dc12a8585063e0c8436b84030be6008c0168c7304fa097411e402d84e200e495185a102fe030c11d809f0ede23bc47b88fb25ba20bca0d829912b208244a84023876a0accb2b401d8022003c00482bd001a063c0c28355004a025c068800101020ba4359801d06760d3439a873106a600ac09c81d3004616840618271280e03343cc809f0bf21dbc47788f9271e4c6c1cd86290f4100763318011001e002415e800d031e06141aa8025012e0344000808105d200b400e826b0062064431683668063006c01c823d0c3a117c21281fb012100b600780d1005604e40e9806d0046051413e96e90c5a205200ec00d0022003c0008081003a00c43be8302803b08f4061801c804b0004006808105d2004407d80fd020204dc015823d018626bc1788353003b02fc36285f501d50026008800f003a034406b81370d66000400682e90012))) (q (ReplayFast.packedGroup 4 0x1d442bf857b013e1d4c1998c110a46388c45788b3251a15a4007800d00923cac3cd800b038200440148039091a037c0c2818f00320d34228401180d20ccc02487390e82029c9a88010801701a4199804900020cd4130866b02be08aa003c009000e002c002824d0e7200043118069001a012400780130036304471188bb10da00740538741005250c49a8803901be5a7c0dd83c52c12100c0bc80d8803b000400780130c464b8c2dd809480370014000862328ca313c07b85230a3a52ac0a281ad0255002e0048001035201a439c801b0806032404d40078012001c005401b800a0004034843110d6287c98d8e231821002e39c80c5000a0034000862300d203249a882f104d602b46b98043006a0c1c184804f047e10fc0af40078e72188c0058007005100460748af280170034000803901be002c1e2818303b61512004c5ad00d252d4a1d876d0ea2027c0038029000a01a460880010a46388c00788b30ad222bc94683330c46003403180391e564e7c06f879b00b6065c335400787ea0122001c005001a0004155830d2a36567c1f98d72800300840018001000e003c0314007800a000400880070c46000c0078069018a031c00994ab00b200e404f8629116622f43b786b30d7a007a003c0070002006c3d080090b96000c05180c7014a) (q (ReplayFast.packedGroup 2 0xe43658000801325343be96790f82000400682cf0e3a144401c832f0776473a001c94d0efa59e43e0800f001a43ecae580032b4e570c1354007800a16b40008069000e23bc47c92dd2636388c3149233182203d42fc84c7001a031405e80c72cb2039a003c0050b5a0004311806900121ce400386b30ede) (ReplayFast.packedGroup 1 0xd002e001c0018069014a000411f80470812506c487886d0181000e002800f001a1f0400a8003001209ac17882ab09be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39266 : (runProg 6 (evenMask 217) (s39266,get4 s39266 0) p39266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h28 h30 h32 h60 h64 h78 h84 h87 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,Z7011,(R u1 Z3 1)⟩,⟨(R u45 Z633 45),Z4423,(R Z7748 u28 28),(R u45 Z633 45)⟩,⟨(R (R u30 Z1544 30) u62 62),Z5262,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2334 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3653,(R (R Z7256 u28 28) u64 64),Z163⟩,⟨(R u87 Z981 87),(R Z4759 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1850,Z5458,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6502,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3875,(R (R Z7373 u16 16) u118 118),(R u87 Z334 87)⟩,⟨(R u87 Z1182 87),(R Z4946 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,Z5738,Z2020,Z2020⟩,⟨(R u87 Z2833 87),Z6758,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z472,(R Z4160 u78 78),(R (R Z7527 u28 28) u118 118),Z472⟩,⟨Z1342,(R Z5116 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2225 43),Z6112,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6860,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7060 u16 16),(R u65 Z28 65)⟩,⟨Z752,Z4479,(R (R Z7829 u64 64) u118 118),Z752⟩,⟨(R u87 Z1613 87),(R Z5318 u84 84),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6334 u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z194,Z3712,(R Z7307 u16 16),Z194⟩,⟨(R Z1064 u23 23),(R Z4794 u84 84),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,Z5502,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R (R Z6556 u28 28) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z363,Z4004,(R (R Z7397 u16 16) u64 64),Z363⟩,⟨(R u87 Z1198 87),Z4993,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,Z5962,Z2062,Z2062⟩,⟨(R u120 (R Z2892 u118 118) 120),Z6779,(R u120 (R Z2892 u118 118) 120),(R u120 (R Z2892 u118 118) 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4204,(R Z7590 u28 28),(R Z507 u78 78)⟩,⟨(R Z1384 u28 28),(R Z5141 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z6889,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R Z7157 u64 64),(R u1 Z45 1)⟩,⟨(R Z828 u96 96),Z4532,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1742,(R Z5362 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z6386 u118 118),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3769,(R Z7325 u16 16),Z263⟩,⟨Z1101,Z4843,Z1101,Z1101⟩,⟨(R u109 Z1924 109),Z5631,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2660 120),(R Z6638 u118 118),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z388,Z4079,Z7426,Z388⟩,⟨Z1275,Z5050,Z1275,Z1275⟩,⟨(R u120 Z2091 120),Z6007,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u60 Z2962 60),(R Z6802 u118 118),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4236,(R Z7639 u118 118),(R u107 Z556 107)⟩,⟨Z1411,(R Z5178 u78 78),Z1411,Z1411⟩,⟨(R u107 Z2277 107),Z6214,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6928 u16 16) u118 118),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3604,Z7191,(R u1 Z101 1)⟩,⟨Z926,Z4676,Z926,Z926⟩,⟨Z1784,Z5432,Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6438,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3830,(R Z7345 u16 16),(R Z295 u78 78)⟩,⟨Z1124,(R Z4913 u78 78),Z1124,Z1124⟩,⟨Z1970,Z5686,Z1970,Z1970⟩,⟨(R (R Z2760 u56 56) u62 62),Z6717,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z406,(R Z4129 u78 78),(R Z7473 u64 64),Z406⟩,⟨Z1305,(R (R Z5079 u78 78) u84 84),Z1305,Z1305⟩,⟨Z2199,Z6056,Z2199,Z2199⟩,⟨(R u107 Z3044 107),(R Z6828 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z605,(R Z4294 u84 84),Z7673,Z605⟩,⟨Z1506,Z5216,Z1506,Z1506⟩,⟨(R u109 Z2316 109),(R Z6252 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3380,(R Z6967 u118 118),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z7023 u118 118),(R u1 Z8 1)⟩,⟨(R u109 Z660 109),Z4440,(R (R Z7755 u28 28) u118 118),(R u109 Z660 109)⟩,⟨(R u32 Z1576 32),Z5278,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2357 109),Z6300,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3671,(R Z7294 u16 16),Z174⟩,⟨Z993,(R Z4763 u78 78),Z993,Z993⟩,⟨Z1859,Z5474,Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z6522,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z3883,(R Z7378 u16 16),Z341⟩,⟨(R u87 Z1186 87),Z4955,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,Z5802,Z2044,Z2044⟩,⟨(R u120 Z2874 120),(R Z6765 u16 16),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z480,(R Z4169 u78 78),(R Z7557 u118 118),Z480⟩,⟨Z1349,(R Z5121 u78 78),Z1349,Z1349⟩,⟨(R u107 Z2229 107),Z6120,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R Z6865 u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R (R Z7067 u16 16) u64 64),(R u65 Z32 65)⟩,⟨Z773,Z4492,Z773,Z773⟩,⟨Z1617,(R Z5326 u84 84),Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6346 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R Z7312 u16 16),(R u65 Z221 65)⟩,⟨(R u87 Z1070 87),Z4804,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1883,Z5593,Z1883,Z1883⟩,⟨(R u113 Z2613 113),(R Z6564 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z372,Z4016,Z7405,Z372⟩,⟨(R u32 Z1212 32),Z5003,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2076,Z5974,Z2076,Z2076⟩,⟨(R u49 Z2908 49),Z6785,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z512,Z4208,Z7612,Z512⟩,⟨Z1389,(R Z5157 u78 78),Z1389,Z1389⟩,⟨(R u43 Z2246 43),(R Z6172 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3237,Z6905,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R Z7174 u16 16),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,(R Z5367 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2496 49),(R Z6400 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z270,Z3794,(R (R Z7331 u16 16) u64 64),Z270⟩,⟨Z1105,Z4858,Z1105,Z1105⟩,⟨Z1939,Z5646,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z6658 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z393,Z4092,(R Z7430 u118 118),Z393⟩,⟨Z1281,(R Z5061 u78 78),Z1281,Z1281⟩,⟨(R u120 Z2095 120),(R Z6014 u118 118),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u126 Z2989 126),(R Z6808 u28 28),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z567,(R Z4255 u84 84),(R Z7647 u28 28),Z567⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5195 u84 84),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2300 45),Z6226,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3322,(R Z6936 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7203,(R u65 Z117 65)⟩,⟨(R Z931 u84 84),(R Z4733 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1815 107),Z5438,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R Z6454 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3847,(R Z7351 u16 16),(R Z299 u78 78)⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z4920 u78 78),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1987,Z5697,Z1987,Z1987⟩,⟨(R (R Z2809 u23 23) u56 56),Z6725,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4138 u78 78),(R Z7479 u118 118),(R u1 Z420 1)⟩,⟨(R u30 Z1313 30),(R (R Z5083 u78 78) u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2204,Z6072,Z2204,Z2204⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6835 u118 118),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z610,Z4324,Z7679,Z610⟩,⟨(R Z1513 u94 94),Z5236,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6262 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,Z6975,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R Z7032 u118 118),(R u65 Z20 65)⟩,⟨(R u30 Z688 30),Z4452,Z7797,(R u30 Z688 30)⟩,⟨Z1584,Z5291,Z1584,Z1584⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6310 u28 28),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z182,Z3680,(R Z7299 u16 16),Z182⟩,⟨Z1001,Z4778,Z1001,Z1001⟩,⟨Z1866,Z5481,Z1866,Z1866⟩,⟨(R Z2574 u118 118),(R Z6541 u28 28),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u87 Z346 87),Z3906,(R (R Z7384 u16 16) u118 118),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),Z4965,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z5823,Z2049,Z2049⟩,⟨(R u120 Z2884 120),(R (R Z6769 u16 16) u28 28),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z488,(R Z4186 u78 78),(R Z7568 u28 28),Z488⟩,⟨(R Z1356 u94 94),(R Z5129 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2234 107),(R Z6130 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R Z3205 u118 118) 126),Z6871,(R u126 (R Z3205 u118 118) 126),(R u126 (R Z3205 u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7090,(R u1 Z37 1)⟩,⟨Z808,Z4496,Z808,Z808⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R Z5346 u84 84),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,⟨Z2479,Z6358,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7316 u16 16) u118 118),(R u65 Z232 65)⟩,⟨(R u87 Z1083 87),Z4808,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,Z5601,Z1887,Z1887⟩,⟨Z2626,Z6610,Z2626,Z2626⟩⟩,⟨⟨(R Z378 u16 16),(R Z4052 u78 78),Z7411,(R Z378 u16 16)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5007,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2082,Z5986,Z2082,Z2082⟩,⟨(R u113 Z2928 113),(R Z6792 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4212,Z7618,(R u43 Z530 43)⟩,⟨Z1394,(R Z5164 u78 78),Z1394,Z1394⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6188,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3258,(R Z6918 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R (R Z7178 u16 16) u28 28),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4596,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,(R Z5385 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6410 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,Z3813,(R Z7336 u16 16),Z276⟩,⟨(R u30 Z1109 30),Z4893,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1956,Z5657,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z6688 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z397,Z4118,(R Z7443 u64 64),Z397⟩,⟨Z1287,(R Z5066 u78 78),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6036,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,(R Z6814 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4269 u84 84),Z7660,(R (R Z590 u16 16) u28 28)⟩,⟨Z1466,(R Z5203 u84 84),Z1466,Z1466⟩,⟨(R u45 Z2308 45),(R Z6236 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3328,(R Z6945 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7234 u118 118),(R u65 Z128 65)⟩,⟨Z936,Z4740,Z936,Z936⟩,⟨(R u107 Z1828 107),Z5446,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6472,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z315,Z3859,(R (R Z7356 u16 16) u28 28),Z315⟩,⟨(R (R Z1147 u94 94) u118 118),Z4926,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R Z1993 u118 118),Z5720,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6732 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4145 u78 78),(R Z7502 u28 28),(R u65 Z446 65)⟩,⟨(R u30 Z1324 30),(R Z5091 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2213 43),Z6092,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z6843 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z614,Z4340,(R Z7695 u28 28),Z614⟩,⟨(R Z1517 u94 94),Z5247,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),(R Z6270 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,Z6980,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R Z7055 u16 16),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z4470,(R Z7807 u64 64),(R Z747 u16 16)⟩,⟨(R u87 Z1609 87),Z5306,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6322,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3688,(R (R Z7303 u16 16) u118 118),(R Z190 u84 84)⟩,⟨(R Z1011 u28 28),(R Z4790 u84 84),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1875,Z5489,Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R Z6548 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z356,(R Z3978 u78 78),(R Z7390 u16 16),Z356⟩,⟨(R u87 Z1194 87),Z4985,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2054,Z5846,Z2054,Z2054⟩,⟨(R u120 (R Z2888 u118 118) 120),(R (R Z6775 u16 16) u118 118),(R u120 (R Z2888 u118 118) 120),(R u120 (R Z2888 u118 118) 120)⟩⟩,⟨⟨Z500,Z4195,(R Z7574 u118 118),Z500⟩,⟨Z1371,(R Z5133 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2238 107),Z6148,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u118 118) 126),Z6876,(R u126 (R (R Z3209 u94 94) u118 118) 126),(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z7129 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4520,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5354 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z6372,Z2483,Z2483⟩⟩,⟨⟨Z247,Z3763,(R Z7320 u16 16),Z247⟩,⟨(R u30 Z1097 30),Z4830,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u45 Z1892 45),Z5619,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2642 60),Z6620,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z382,Z4064,(R Z7419 u118 118),Z382⟩,⟨(R u120 Z1243 120),Z5028,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2086,Z6000,Z2086,Z2086⟩,⟨Z2946,(R Z6796 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),Z4232,(R Z7627 u118 118),(R u107 Z547 107)⟩,⟨Z1407,(R Z5171 u78 78),Z1407,Z1407⟩,⟨(R u107 Z2270 107),Z6202,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3263,(R (R Z6922 u16 16) u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R (R Z7184 u16 16) u118 118),Z88⟩,⟨Z905,Z4652,Z905,Z905⟩,⟨Z1779,(R Z5403 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3818,(R Z7340 u16 16),Z286⟩,⟨(R u30 Z1113 30),(R Z4908 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1964,Z5675,Z1964,Z1964⟩,⟨(R (R Z2756 u56 56) u62 62),Z6702,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z402,(R (R Z4125 u78 78) u84 84),(R (R Z7449 u28 28) u118 118),Z402⟩,⟨Z1296,(R (R Z5073 u78 78) u84 84),Z1296,Z1296⟩,⟨Z2175,Z6048,Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z6823,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z599,(R Z4284 u84 84),Z7668,Z599⟩,⟨(R u30 Z1472 30),Z5211,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u45 Z2312 45),(R Z6244 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,Z6959,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3639,(R Z7250 u28 28),Z158⟩,⟨Z960,(R Z4753 u78 78),Z960,Z960⟩,⟨Z1840,Z5453,Z1840,Z1840⟩,⟨(R u49 Z2527 49),Z6484,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3863,(R (R Z7360 u16 16) u28 28),Z328⟩,⟨(R u87 Z1178 87),(R Z4937 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,Z5731,Z2006,Z2006⟩,⟨(R u120 Z2821 120),Z6742,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z460,(R Z4153 u78 78),(R Z7511 u64 64),Z460⟩,⟨Z1335,(R Z5096 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2221 43),Z6102,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3121 45),Z6856,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z618,Z4352,(R Z7742 u28 28),Z618⟩,⟨(R u32 (R u30 Z1522 30) 32),Z5257,(R u32 (R u30 Z1522 30) 32),(R u32 (R u30 Z1522 30) 32)⟩,⟨Z2329,(R (R Z6280 u16 16) u118 118),Z2329,Z2329⟩,⟨Z3420,(R Z6995 u28 28),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z7012 u118 118),(R u1 Z4 1)⟩,⟨(R u45 Z634 45),Z4424,(R Z7749 u28 28),(R u45 Z634 45)⟩,⟨Z1572,Z5263,Z1572,Z1572⟩,⟨(R u45 Z2336 45),Z6294,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z164,Z3654,(R Z7277 u64 64),Z164⟩,⟨(R Z986 u84 84),(R Z4760 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1853,Z5459,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6506,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z335,Z3880,(R Z7374 u16 16),Z335⟩,⟨(R u87 Z1183 87),(R Z4947 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,Z5742,Z2021,Z2021⟩,⟨(R u120 Z2871 120),Z6759,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z475,(R Z4164 u78 78),Z7547,Z475⟩,⟨Z1343,(R Z5118 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2226 107),Z6114,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R Z6862 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7062 u16 16),(R u65 Z29 65)⟩,⟨Z753,Z4480,(R (R Z7839 u64 64) u118 118),Z753⟩,⟨Z1614,(R Z5319 u84 84),Z1614,Z1614⟩,⟨Z2435,(R Z6336 u118 118),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R Z7308 u16 16),(R u1 Z195 1)⟩,⟨(R Z1065 u23 23),Z4800,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,Z5587,Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R Z6558 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z365,Z4005,Z7398,Z365⟩,⟨(R u87 Z1199 87),Z4996,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2064,(R Z5968 u16 16),Z2064,Z2064⟩,⟨Z2893,Z6780,Z2893,Z2893⟩⟩,⟨⟨(R Z508 u78 78),Z4205,(R (R Z7593 u28 28) u118 118),(R Z508 u78 78)⟩,⟨(R Z1385 u28 28),(R Z5142 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),Z6164,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3234 u64 64),(R Z6891 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R Z7166 u64 64),(R u65 Z62 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4533,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1754,(R Z5364 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6390,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3771,(R Z7327 u16 16),Z267⟩,⟨Z1102,Z4844,Z1102,Z1102⟩,⟨(R u109 Z1925 109),Z5632,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2666 120),(R Z6640 u118 118),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z390,Z4080,Z7427,Z390⟩,⟨Z1276,(R (R Z5057 u78 78) u84 84),Z1276,Z1276⟩,⟨(R u120 Z2092 120),Z6008,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2971 u62 62),Z6804,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4252,(R Z7644 u28 28),(R u107 Z557 107)⟩,⟨Z1412,(R Z5182 u78 78),Z1412,Z1412⟩,⟨(R Z2294 u124 124),(R Z6218 u118 118),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3318,(R (R Z6931 u16 16) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R Z7192 u28 28),(R u1 Z104 1)⟩,⟨Z927,Z4692,Z927,Z927⟩,⟨(R u43 Z1789 43),Z5434,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z6442,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3842,(R Z7347 u16 16),Z296⟩,⟨Z1127,(R Z4914 u78 78),Z1127,Z1127⟩,⟨Z1976,Z5687,Z1976,Z1976⟩,⟨Z2787,Z6719,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R Z4130 u78 78),Z7474,(R u1 Z408 1)⟩,⟨Z1306,(R (R Z5080 u78 78) u84 84),Z1306,Z1306⟩,⟨Z2201,(R Z6062 u28 28),Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z6829 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z607,(R Z4296 u84 84),(R Z7674 u118 118),Z607⟩,⟨Z1507,Z5217,Z1507,Z1507⟩,⟨(R u109 Z2317 109),(R (R Z6254 u16 16) u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,Z6971,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z7026 u64 64),(R u1 Z9 1)⟩,⟨(R u109 Z663 109),Z4444,(R Z7756 u28 28),(R u109 Z663 109)⟩,⟨(R u32 Z1578 32),Z5280,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6302,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z176,Z3672,(R Z7295 u16 16),Z176⟩,⟨Z995,(R Z4767 u78 78),Z995,Z995⟩,⟨Z1861,Z5475,Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z6524,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3884,(R (R Z7379 u16 16) u118 118),(R u87 Z342 87)⟩,⟨(R u87 Z1187 87),Z4957,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,Z5806,Z2046,Z2046⟩,⟨(R u120 Z2875 120),(R Z6766 u16 16),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z483,(R Z4170 u78 78),Z7559,Z483⟩,⟨Z1353,(R Z5122 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2230 107),Z6124,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),(R Z6868 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z7069,(R u65 Z34 65)⟩,⟨Z774,Z4493,Z774,Z774⟩,⟨(R u87 Z1618 87),(R Z5340 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6348 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R Z7313 u16 16),(R u65 Z225 65)⟩,⟨(R u87 Z1071 87),Z4805,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1884,Z5597,Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R (R Z6566 u28 28) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4024,Z7406,(R Z374 u16 16)⟩,⟨Z1213,Z5004,Z1213,Z1213⟩,⟨(R u120 Z2078 120),Z5976,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u49 Z2911 49),Z6787,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4209,Z7613,(R u43 Z519 43)⟩,⟨Z1390,(R Z5158 u78 78),Z1390,Z1390⟩,⟨(R u43 Z2247 43),Z6174,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3242,(R Z6913 u118 118),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R Z7175 u16 16),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4550,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,(R Z5368 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2499 49),Z6402,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z271,Z3800,(R Z7332 u16 16),Z271⟩,⟨(R u30 Z1106 30),Z4868,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1943,Z5654,Z1943,Z1943⟩,⟨(R u49 Z2692 49),Z6662,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z394,Z4096,(R Z7433 u64 64),Z394⟩,⟨Z1283,(R Z5062 u78 78),Z1283,Z1283⟩,⟨Z2097,(R Z6016 u118 118),Z2097,Z2097⟩,⟨(R u126 Z2990 126),Z6811,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4256 u84 84),(R (R Z7648 u28 28) u118 118),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5196 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6230 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3324,Z6938,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7210,(R u65 Z118 65)⟩,⟨(R Z932 u84 84),Z4734,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1818 107),Z5442,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R Z6456 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z300,Z3848,(R (R Z7352 u16 16) u64 64),Z300⟩,⟨(R Z1144 u118 118),(R Z4921 u84 84),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1990 u118 118),Z5701,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R (R Z2810 u23 23) u56 56),Z6726,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4140 u78 78),(R Z7482 u64 64),(R u65 Z434 65)⟩,⟨(R u30 Z1314 30),(R (R Z5087 u78 78) u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2205,Z6076,Z2205,Z2205⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z6840 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z611,Z4325,(R Z7681 u64 64),Z611⟩,⟨(R Z1514 u94 94),Z5241,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6264 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3394,Z6976,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R (R Z7033 u64 64) u118 118),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),Z4466,Z7798,(R Z693 u16 16)⟩,⟨Z1585,Z5293,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6312 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z185,Z3682,(R Z7300 u16 16),Z185⟩,⟨Z1002,Z4779,Z1002,Z1002⟩,⟨Z1867,Z5482,Z1867,Z1867⟩,⟨Z2575,(R Z6542 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z348,Z3930,(R (R Z7387 u16 16) u64 64),Z348⟩,⟨(R u87 Z1191 87),Z4979,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2050,Z5827,Z2050,Z2050⟩,⟨(R u120 Z2885 120),(R Z6771 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z489,(R Z4188 u78 78),Z7571,Z489⟩,⟨(R Z1358 u94 94),(R Z5130 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2235 107),(R Z6132 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3206 u94 94) u118 118) 126),Z6872,(R u126 (R (R Z3206 u94 94) u118 118) 126),(R u126 (R (R Z3206 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z7103 u118 118),(R u1 Z38 1)⟩,⟨Z810,Z4512,Z810,Z810⟩,⟨Z1678,(R Z5347 u84 84),Z1678,Z1678⟩,⟨Z2480,(R Z6362 u28 28),Z2480,Z2480⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R Z7317 u16 16),(R u65 Z237 65)⟩,⟨Z1093,Z4812,Z1093,Z1093⟩,⟨Z1888,Z5602,Z1888,Z1888⟩,⟨Z2628,Z6612,Z2628,Z2628⟩⟩,⟨⟨(R Z379 u16 16),Z4053,(R Z7413 u28 28),(R Z379 u16 16)⟩,⟨(R u87 Z1230 87),Z5011,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u120 Z2083 120),(R Z5990 u28 28),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R Z7619 u118 118),(R u43 Z531 43)⟩,⟨Z1395,(R Z5165 u78 78),Z1395,Z1395⟩,⟨(R u43 Z2251 43),Z6190,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3260,(R Z6919 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R Z7180 u16 16),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R Z5391 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6412 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z277,Z3814,(R Z7337 u16 16),Z277⟩,⟨(R u30 Z1110 30),Z4897,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1959,Z5658,Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z6696 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z399,Z4120,(R Z7445 u28 28),Z399⟩,⟨Z1290,(R Z5067 u78 78),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z6819 u28 28),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4271 u84 84),Z7662,(R (R Z591 u16 16) u28 28)⟩,⟨(R u30 Z1467 30),(R Z5207 u84 84),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2309 45),(R Z6238 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3339,Z6947,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7238 u28 28),(R u65 Z130 65)⟩,⟨(R Z957 u23 23),Z4745,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1830 107),Z5447,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6476,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z318,Z3860,(R (R Z7357 u16 16) u28 28),Z318⟩,⟨(R u87 Z1175 87),Z4931,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1994 u118 118),Z5724,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u120 Z2818 120),Z6734,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4146 u78 78),Z7505,(R u65 Z449 65)⟩,⟨(R u30 Z1325 30),(R Z5093 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2214 43),Z6096,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R (R Z6844 u28 28) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z615,Z4344,(R Z7711 u64 64),Z615⟩,⟨Z1518,Z5250,Z1518,Z1518⟩,⟨(R u109 Z2326 109),(R Z6272 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3415,(R Z6981 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z7056 u16 16),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z4471,(R Z7808 u118 118),(R Z748 u16 16)⟩,⟨Z1610,(R Z5314 u84 84),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6326,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3691,(R Z7304 u16 16),(R Z191 u84 84)⟩,⟨(R Z1013 u28 28),(R Z4791 u84 84),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1876,Z5493,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R Z6550 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,(R Z3980 u78 78),(R (R Z7391 u16 16) u64 64),Z357⟩,⟨(R u87 Z1195 87),Z4986,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2056,Z5856,Z2056,Z2056⟩,⟨(R u120 (R Z2889 u118 118) 120),(R Z6776 u16 16),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨Z501,Z4196,Z7576,Z501⟩,⟨(R Z1381 u28 28),(R Z5137 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2239 107),Z6150,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z6877 u64 64),(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R Z7130 u28 28),(R u1 Z42 1)⟩,⟨(R Z825 u78 78),Z4524,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5355 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2484,Z6374,Z2484,Z2484⟩⟩,⟨⟨Z258,Z3764,(R Z7321 u16 16),Z258⟩,⟨Z1098,Z4832,Z1098,Z1098⟩,⟨(R u45 Z1898 45),Z5620,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u60 Z2643 60),(R Z6628 u64 64),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z384,Z4076,Z7420,Z384⟩,⟨Z1254,Z5030,Z1254,Z1254⟩,⟨(R u120 Z2087 120),Z6002,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u60 Z2949 60),Z6799,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4233,(R Z7628 u118 118),(R u107 Z548 107)⟩,⟨Z1408,(R Z5172 u78 78),Z1408,Z1408⟩,⟨(R u107 Z2272 107),Z6204,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6924 u16 16),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,(R Z7185 u16 16),(R u1 Z89 1)⟩,⟨Z906,Z4656,Z906,Z906⟩,⟨Z1780,(R Z5407 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6430,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z289,Z3820,(R Z7341 u16 16),Z289⟩,⟨Z1114,(R Z4909 u78 78),Z1114,Z1114⟩,⟨Z1965,Z5679,Z1965,Z1965⟩,⟨(R Z2757 u56 56),(R Z6712 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z403,(R (R Z4126 u78 78) u84 84),(R Z7451 u28 28),Z403⟩,⟨Z1301,(R (R Z5075 u78 78) u84 84),Z1301,Z1301⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R u107 Z3037 107),Z6824,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z602,(R Z4286 u84 84),(R Z7669 u118 118),Z602⟩,⟨(R u30 Z1473 30),Z5213,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2313 109),(R Z6246 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3641,(R Z7251 u28 28),Z159⟩,⟨(R Z962 u23 23),(R Z4755 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1843,Z5455,Z1843,Z1843⟩,⟨(R u49 Z2528 49),(R Z6492 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3864,(R (R (R Z7361 u16 16) u28 28) u64 64),(R u87 Z329 87)⟩,⟨(R u87 Z1179 87),(R Z4939 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2008,Z5732,Z2008,Z2008⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6743,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z463,(R Z4154 u78 78),(R Z7523 u28 28),Z463⟩,⟨Z1336,(R Z5097 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2222 43),Z6104,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6857,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4366,(R Z7743 u28 28),(R u45 Z622 45)⟩,⟨(R u32 (R u30 Z1530 30) 32),Z5259,(R u32 (R u30 Z1530 30) 32),(R u32 (R u30 Z1530 30) 32)⟩,⟨(R u45 Z2330 45),(R Z6282 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,(R Z6996 u28 28),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z7018 u118 118),(R u1 Z5 1)⟩,⟨(R u109 Z657 109),Z4434,(R (R Z7750 u28 28) u118 118),(R u109 Z657 109)⟩,⟨(R u32 Z1573 32),Z5267,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2338 45),Z6296,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3656,(R Z7282 u64 64),Z165⟩,⟨Z990,(R Z4761 u78 78),Z990,Z990⟩,⟨Z1856,Z5463,Z1856,Z1856⟩,⟨(R u113 Z2550 113),Z6514,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3881,(R Z7375 u16 16),(R u87 Z336 87)⟩,⟨(R u87 Z1184 87),(R Z4951 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2022,Z5746,Z2022,Z2022⟩,⟨(R u120 Z2872 120),(R Z6763 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z477,(R Z4166 u78 78),(R Z7551 u64 64),Z477⟩,⟨Z1347,(R Z5119 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2227 107),Z6116,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),Z6863,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R (R Z7064 u16 16) u118 118),(R u65 Z30 65)⟩,⟨Z758,Z4484,(R (R Z7845 u64 64) u118 118),Z758⟩,⟨(R u87 Z1615 87),(R Z5321 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2456 u64 64),Z6338,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R Z7309 u16 16),(R u1 Z200 1)⟩,⟨Z1067,Z4801,Z1067,Z1067⟩,⟨Z1881,Z5589,Z1881,Z1881⟩,⟨(R u113 Z2605 113),(R Z6560 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z4007,Z7399,Z366⟩,⟨(R u87 Z1200 87),Z4997,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2067,Z5970,Z2067,Z2067⟩,⟨(R u49 Z2898 49),Z6781,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4206,(R Z7608 u118 118),(R Z510 u78 78)⟩,⟨Z1387,(R Z5143 u78 78),Z1387,Z1387⟩,⟨(R u43 Z2244 43),(R Z6168 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3235 u64 64),Z6895,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R (R Z7169 u64 64) u118 118),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z5365 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6392,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z268,Z3773,(R (R Z7328 u16 16) u118 118),Z268⟩,⟨(R u30 Z1103 30),Z4853,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 Z1930 109),Z5638,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6650 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z391,Z4085,Z7428,Z391⟩,⟨Z1279,(R Z5058 u78 78),Z1279,Z1279⟩,⟨Z2093,Z6010,Z2093,Z2093⟩,⟨(R u126 Z2978 126),(R Z6805 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4253 u84 84),(R Z7645 u28 28),(R u107 Z558 107)⟩,⟨Z1442,(R Z5186 u78 78),Z1442,Z1442⟩,⟨(R u45 Z2298 45),(R Z6220 u118 118),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z6933,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z7200,(R u65 Z115 65)⟩,⟨Z929,Z4706,Z929,Z929⟩,⟨(R u43 Z1793 43),Z5436,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2516 113),(R Z6446 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3843,(R Z7348 u16 16),(R Z297 u78 78)⟩,⟨Z1133,(R Z4915 u78 78),Z1133,Z1133⟩,⟨Z1982,Z5688,Z1982,Z1982⟩,⟨Z2801,(R Z6721 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z411 1),(R Z4131 u78 78),(R Z7475 u118 118),(R u1 Z411 1)⟩,⟨Z1307,(R (R Z5081 u78 78) u84 84),Z1307,Z1307⟩,⟨Z2202,(R Z6064 u28 28),Z2202,Z2202⟩,⟨(R Z3047 u124 124),Z6833,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z608,(R Z4312 u84 84),(R Z7677 u64 64),Z608⟩,⟨Z1509,Z5221,Z1509,Z1509⟩,⟨(R u109 Z2319 109),(R (R Z6255 u16 16) u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R Z7027 u118 118),(R u1 Z18 1)⟩,⟨(R u109 Z664 109),Z4449,(R (R Z7762 u28 28) u64 64),(R u109 Z664 109)⟩,⟨(R u32 Z1579 32),Z5286,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2360 109),Z6304,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z178,Z3674,(R Z7296 u16 16),Z178⟩,⟨Z996,Z4769,Z996,Z996⟩,⟨Z1862,Z5476,Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z6538 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3885,(R (R Z7382 u16 16) u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1188 87),Z4960,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,Z5810,Z2047,Z2047⟩,⟨(R u120 Z2876 120),(R Z6767 u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z484,(R Z4171 u78 78),(R Z7560 u64 64),Z484⟩,⟨(R Z1354 u94 94),(R Z5126 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2232 107),Z6126,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3185 126),Z6869,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨Z35,Z3510,(R Z7078 u118 118),Z35⟩,⟨Z775,Z4494,Z775,Z775⟩,⟨(R Z1621 u96 96),(R Z5341 u84 84),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6350,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R Z7314 u16 16),(R u65 Z226 65)⟩,⟨(R u87 Z1072 87),Z4806,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1885,Z5599,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R Z6568 u28 28) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4032,(R Z7407 u118 118),(R Z375 u16 16)⟩,⟨(R u32 Z1215 32),Z5005,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2079,Z5978,Z2079,Z2079⟩,⟨(R u113 Z2921 113),Z6788,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4210,(R Z7614 u118 118),(R u43 Z522 43)⟩,⟨Z1391,(R Z5159 u78 78),Z1391,Z1391⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6178,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3244,(R Z6916 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R Z7176 u16 16),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4552,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5372 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2502 49),Z6404,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z272,Z3810,(R (R Z7333 u16 16) u28 28),Z272⟩,⟨Z1107,Z4870,Z1107,Z1107⟩,⟨Z1950,Z5655,Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z6672 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z395,Z4102,(R Z7434 u28 28),Z395⟩,⟨Z1284,(R Z5064 u78 78),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6028 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2991 126),Z6812,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4265 u84 84),(R Z7649 u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5197 u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6232 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,Z6940,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R Z7226 u64 64),(R u65 Z125 65)⟩,⟨(R Z933 u84 84),Z4736,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1819 107),Z5443,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z6464,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,Z3854,(R (R Z7354 u16 16) u28 28),Z302⟩,⟨(R (R Z1145 u94 94) u118 118),Z4922,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1991,Z5717,Z1991,Z1991⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6727 u118 118),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4142 u78 78),(R Z7483 u118 118),(R u65 Z437 65)⟩,⟨Z1316,(R Z5089 u78 78),Z1316,Z1316⟩,⟨Z2206,Z6084,Z2206,Z2206⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z6841 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z612,Z4327,(R Z7683 u118 118),Z612⟩,⟨(R Z1515 u94 94),Z5242,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6266 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,Z6977,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R Z7053 u16 16),(R u65 Z22 65)⟩,⟨Z724,Z4468,(R Z7802 u64 64),Z724⟩,⟨Z1588,Z5298,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6318,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3683,(R Z7301 u16 16),(R Z188 u84 84)⟩,⟨Z1005,(R Z4784 u84 84),Z1005,Z1005⟩,⟨Z1870,Z5483,Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R Z6544 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z3946,(R (R Z7388 u16 16) u118 118),Z353⟩,⟨(R u87 Z1192 87),Z4980,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2051,Z5831,Z2051,Z2051⟩,⟨(R u120 Z2886 120),(R Z6773 u16 16),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z495,(R Z4192 u84 84),Z7572,Z495⟩,⟨(R Z1359 u94 94),(R Z5131 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2236 107),Z6138,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z6873 u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R Z7108 u28 28),(R u1 Z39 1)⟩,⟨Z812,Z4517,Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5351 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,(R Z6364 u28 28),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R Z7318 u16 16),(R u65 Z239 65)⟩,⟨Z1095,Z4826,Z1095,Z1095⟩,⟨Z1889,Z5603,Z1889,Z1889⟩,⟨(R u60 Z2636 60),(R Z6616 u118 118),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z380,Z4055,Z7417,Z380⟩,⟨(R u120 (R u87 Z1231 87) 120),Z5023,(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2084,(R Z5992 u28 28),Z2084,Z2084⟩,⟨(R u113 Z2937 113),Z6794,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4224,(R Z7622 u64 64),(R u107 Z542 107)⟩,⟨Z1397,(R Z5166 u78 78),Z1397,Z1397⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6194 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3261,(R Z6920 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R Z7182 u16 16),(R u65 Z71 65)⟩,⟨Z883,Z4624,Z883,Z883⟩,⟨Z1775,(R Z5398 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6418,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3816,(R Z7338 u16 16),Z283⟩,⟨Z1111,(R (R Z4905 u78 78) u84 84),Z1111,Z1111⟩,⟨Z1961,Z5662,Z1961,Z1961⟩,⟨(R u113 Z2726 113),(R (R Z6698 u64 64) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z400,(R Z4122 u78 78),(R Z7447 u28 28),Z400⟩,⟨Z1292,(R Z5068 u78 78),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6821,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z596,(R Z4272 u84 84),(R Z7663 u118 118),Z596⟩,⟨(R u30 Z1468 30),Z5209,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2310 45),(R Z6240 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3352,Z6954,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z7246,Z139⟩,⟨(R Z958 u23 23),(R Z4751 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1833,Z5448,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R Z6478 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3861,(R (R (R Z7358 u16 16) u28 28) u118 118),(R Z321 u23 23)⟩,⟨(R u87 Z1176 87),Z4932,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1995 u118 118),Z5726,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u120 Z2819 120),Z6736,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z455,(R Z4147 u78 78),Z7506,Z455⟩,⟨(R u30 Z1326 30),(R Z5094 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2216 43),(R Z6097 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3117 45),(R Z6845 u28 28),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z616,Z4348,(R Z7723 u118 118),Z616⟩,⟨(R u32 (R u30 Z1520 30) 32),Z5252,(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,⟨(R u109 Z2327 109),(R Z6276 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,(R Z6993 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R Z7057 u16 16),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),Z4472,Z7809,(R Z749 u16 16)⟩,⟨Z1611,(R Z5315 u84 84),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6330,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3708,(R Z7305 u16 16),(R Z192 u84 84)⟩,⟨Z1042,(R Z4792 u84 84),Z1042,Z1042⟩,⟨Z1877,Z5494,Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R Z6552 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z359,Z3992,(R (R (R Z7394 u16 16) u64 64) u118 118),Z359⟩,⟨(R u87 Z1196 87),Z4990,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2058,Z5956,Z2058,Z2058⟩,⟨(R u120 (R Z2890 u118 118) 120),(R Z6777 u16 16),(R u120 (R Z2890 u118 118) 120),(R u120 (R Z2890 u118 118) 120)⟩⟩,⟨⟨Z505,Z4201,(R Z7577 u64 64),Z505⟩,⟨(R Z1382 u28 28),(R Z5139 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2240 107),Z6152,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,(R (R Z6880 u64 64) u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R Z7131 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4528,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5357 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2485,Z6382,Z2485,Z2485⟩⟩,⟨⟨Z261,Z3765,(R (R Z7322 u16 16) u28 28),Z261⟩,⟨Z1099,Z4833,Z1099,Z1099⟩,⟨(R u45 Z1905 45),Z5624,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 Z2648 60),Z6630,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z385,Z4077,(R Z7422 u64 64),Z385⟩,⟨Z1255,Z5042,Z1255,Z1255⟩,⟨Z2088,Z6005,Z2088,Z2088⟩,⟨(R u60 Z2950 60),Z6800,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4234,(R (R Z7629 u64 64) u118 118),(R u107 Z551 107)⟩,⟨Z1409,(R Z5173 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2273 107),Z6206,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3293 126),(R Z6926 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R Z7186 u16 16),(R u1 Z91 1)⟩,⟨Z907,Z4672,Z907,Z907⟩,⟨Z1781,(R Z5411 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R Z6434 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3823,(R (R Z7342 u16 16) u64 64),Z292⟩,⟨(R u30 Z1115 30),(R Z4910 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1967,Z5681,Z1967,Z1967⟩,⟨(R (R Z2758 u56 56) u62 62),Z6713,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z404,(R (R Z4127 u78 78) u84 84),(R Z7464 u118 118),Z404⟩,⟨Z1302,(R (R Z5076 u78 78) u84 84),Z1302,Z1302⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R Z6825 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z603,(R Z4288 u84 84),Z7670,Z603⟩,⟨Z1477,Z5214,Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z6248 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,Z6963,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3649,(R Z7252 u28 28),Z160⟩,⟨(R u87 Z979 87),(R Z4756 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1847,Z5456,Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R Z6494 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3866,(R Z7371 u16 16),(R u87 Z332 87)⟩,⟨(R u87 Z1180 87),(R Z4940 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,Z5733,Z2017,Z2017⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6747 u64 64),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z466,(R Z4156 u78 78),(R Z7525 u28 28),Z466⟩,⟨Z1337,(R Z5101 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2223 43),(R Z6108 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6858,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4368,(R (R Z7744 u28 28) u118 118),(R u45 Z628 45)⟩,⟨(R u32 (R u30 Z1531 30) 32),Z5260,(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨(R u45 Z2331 45),(R Z6284 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R Z6997 u28 28) u118 118),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R Z7021 u64 64),(R u1 Z7 1)⟩,⟨(R u109 Z659 109),Z4436,(R (R Z7753 u28 28) u64 64),(R u109 Z659 109)⟩,⟨(R u32 Z1575 32),Z5277,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2356 109),Z6298,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z172,Z3660,(R Z7293 u16 16),Z172⟩,⟨Z992,(R Z4762 u78 78),Z992,Z992⟩,⟨Z1858,Z5473,Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R Z6518 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3882,(R (R Z7376 u16 16) u64 64),(R u87 Z340 87)⟩,⟨(R u87 Z1185 87),Z4954,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,Z5790,Z2043,Z2043⟩,⟨(R u120 Z2873 120),(R Z6764 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z478,(R Z4168 u78 78),Z7552,Z478⟩,⟨Z1348,(R Z5120 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2228 107),Z6118,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),Z6864,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R Z7066 u16 16),(R u65 Z31 65)⟩,⟨Z772,Z4488,(R (R Z7850 u64 64) u118 118),Z772⟩,⟨(R u87 Z1616 87),(R Z5322 u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2457 u16 16),Z6340,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R (R Z7310 u16 16) u28 28),(R u1 Z206 1)⟩,⟨(R Z1068 u23 23),Z4802,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,Z5592,Z1882,Z1882⟩,⟨(R u113 Z2612 113),(R Z6562 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z369,Z4008,(R Z7401 u28 28),Z369⟩,⟨Z1201,Z5001,Z1201,Z1201⟩,⟨(R Z2072 u56 56),Z5972,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u49 Z2902 49),(R Z6783 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z511 u78 78),Z4207,(R Z7611 u64 64),(R Z511 u78 78)⟩,⟨Z1388,(R Z5147 u78 78),Z1388,Z1388⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6170 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3236 u64 64),(R Z6900 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,(R Z7173 u16 16),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z5366 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6394,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z269,Z3774,(R Z7330 u16 16),Z269⟩,⟨(R u30 Z1104 30),Z4854,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 Z1931 109),Z5642,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z6652 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z4087,Z7429,Z392⟩,⟨Z1280,(R Z5060 u78 78),Z1280,Z1280⟩,⟨(R u120 Z2094 120),Z6012,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u126 Z2979 126),Z6806,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z565,(R Z4254 u84 84),(R Z7646 u28 28),Z565⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5193 u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2299 45),Z6222,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,Z6934,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R Z7201 u64 64),(R u65 Z116 65)⟩,⟨(R Z930 u84 84),Z4708,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1807,Z5437,Z1807,Z1807⟩,⟨(R u113 Z2518 113),Z6452,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3845,(R Z7350 u16 16),(R Z298 u78 78)⟩,⟨(R Z1142 u94 94),(R Z4916 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1984,Z5693,Z1984,Z1984⟩,⟨Z2804,Z6723,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z414 1),(R Z4132 u78 78),(R Z7478 u64 64),(R u1 Z414 1)⟩,⟨(R u30 Z1312 30),(R (R Z5082 u78 78) u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2203,Z6070,Z2203,Z2203⟩,⟨(R u60 Z3054 60),Z6834,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z609,Z4320,(R Z7678 u118 118),Z609⟩,⟨Z1510,Z5235,Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R (R Z6256 u16 16) u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3390,Z6974,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R Z7030 u64 64),(R u65 Z19 65)⟩,⟨(R Z665 u78 78),Z4451,(R (R (R Z7765 u28 28) u64 64) u118 118),(R Z665 u78 78)⟩,⟨(R u32 Z1582 32),Z5287,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6306,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z180,Z3675,(R (R Z7297 u16 16) u28 28),Z180⟩,⟨Z999,Z4773,Z999,Z999⟩,⟨Z1864,Z5480,Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z6540 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3886,(R Z7383 u16 16),(R u87 Z345 87)⟩,⟨(R u87 Z1189 87),Z4961,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,Z5817,Z2048,Z2048⟩,⟨(R u120 Z2883 120),(R Z6768 u16 16),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z485,(R Z4172 u78 78),(R (R Z7563 u64 64) u118 118),Z485⟩,⟨(R Z1355 u94 94),(R Z5127 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2233 107),Z6128,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3196 126),(R Z6870 u118 118),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R Z7081 u64 64),(R u1 Z36 1)⟩,⟨Z776,Z4495,Z776,Z776⟩,⟨(R u32 (R u30 Z1627 30) 32),(R Z5343 u84 84),(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,⟨Z2477,Z6356,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R Z7315 u16 16),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),Z4807,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1886,Z5600,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6608,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4050 u78 78),(R Z7410 u64 64),(R Z377 u16 16)⟩,⟨(R u32 Z1218 32),Z5006,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u120 Z2081 120),Z5984,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2924 113),(R Z6789 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4211,(R Z7617 u64 64),(R u43 Z525 43)⟩,⟨Z1393,(R Z5160 u78 78),Z1393,Z1393⟩,⟨(R u43 Z2249 43),Z6182,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3246,(R Z6917 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,(R Z7177 u16 16),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4592,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R Z5384 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6406,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z273,Z3811,(R Z7335 u16 16),Z273⟩,⟨Z1108,Z4889,Z1108,Z1108⟩,⟨Z1955,Z5656,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z6676 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z396,Z4104,Z7442,Z396⟩,⟨Z1286,(R Z5065 u78 78),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6032,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2996 u124 124),Z6813,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4267 u84 84),(R (R Z7651 u28 28) u64 64),(R Z589 u28 28)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5201 u84 84),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2307 45),(R Z6234 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3326,(R Z6942 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7232,(R u65 Z126 65)⟩,⟨Z934,Z4739,Z934,Z934⟩,⟨(R u107 Z1827 107),Z5445,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6470,Z2522,Z2522⟩⟩,⟨⟨Z309,Z3858,(R (R Z7355 u16 16) u28 28),Z309⟩,⟨(R (R Z1146 u94 94) u118 118),Z4925,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R Z1992 u118 118),Z5719,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u120 Z2815 120),(R Z6730 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4144 u78 78),(R (R Z7485 u64 64) u118 118),(R u65 Z440 65)⟩,⟨Z1317,(R Z5090 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2212 43),(R Z6086 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z6842 u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z613,Z4336,(R (R Z7684 u64 64) u118 118),Z613⟩,⟨(R Z1516 u94 94),Z5246,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6268 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,(R Z6978 u118 118),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R Z7054 u16 16),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z4469,Z7803,(R Z746 u16 16)⟩,⟨Z1591,Z5302,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6320,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z189,Z3684,(R Z7302 u16 16),Z189⟩,⟨Z1008,(R Z4788 u84 84),Z1008,Z1008⟩,⟨Z1873,Z5487,Z1873,Z1873⟩,⟨(R u49 Z2578 49),(R Z6546 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z354,Z3970,(R Z7389 u16 16),Z354⟩,⟨(R u87 Z1193 87),Z4982,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2053,Z5838,Z2053,Z2053⟩,⟨(R u120 (R Z2887 u118 118) 120),(R Z6774 u16 16),(R u120 (R Z2887 u118 118) 120),(R u120 (R Z2887 u118 118) 120)⟩⟩,⟨⟨Z499,Z4193,Z7573,Z499⟩,⟨Z1360,(R Z5132 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z6140,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u118 118) 126),(R Z6874 u118 118),(R u126 (R (R Z3208 u94 94) u118 118) 126),(R u126 (R (R Z3208 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z7112,(R u1 Z40 1)⟩,⟨Z821,Z4519,Z821,Z821⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5352 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2482,Z6370,Z2482,Z2482⟩⟩,⟨⟨Z244,Z3762,(R (R Z7319 u16 16) u64 64),Z244⟩,⟨Z1096,Z4827,Z1096,Z1096⟩,⟨Z1890,Z5607,Z1890,Z1890⟩,⟨(R u60 Z2637 60),Z6618,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z381,Z4056,Z7418,Z381⟩,⟨(R u120 (R u87 Z1237 87) 120),Z5024,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u120 Z2085 120),Z5998,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,Z6795,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),Z4228,(R Z7623 u118 118),(R u107 Z545 107)⟩,⟨Z1400,(R Z5167 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2269 107),(R Z6196 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3262,(R Z6921 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z87,Z3579,(R Z7183 u16 16),Z87⟩,⟨Z904,Z4648,Z904,Z904⟩,⟨Z1778,(R Z5402 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z6422,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3817,(R (R Z7339 u16 16) u118 118),Z285⟩,⟨(R u30 Z1112 30),(R Z4906 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1962,Z5674,Z1962,Z1962⟩,⟨(R Z2731 u118 118),(R (R Z6700 u64 64) u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z401,(R Z4124 u78 78),(R Z7448 u28 28),Z401⟩,⟨Z1293,(R Z5072 u78 78),Z1293,Z1293⟩,⟨Z2155,Z6044,Z2155,Z2155⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6822,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z597,(R Z4280 u84 84),Z7667,Z597⟩,⟨(R u30 Z1471 30),Z5210,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2311 45),(R Z6242 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3357,(R Z6958 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z7247 u64 64),Z141⟩,⟨(R Z959 u23 23),(R (R Z4752 u78 78) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1837,Z5449,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R Z6480 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3862,(R (R Z7359 u16 16) u28 28),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),Z4936,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1996,Z5727,Z1996,Z1996⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z6738 u28 28),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z459,(R Z4148 u78 78),Z7507,Z459⟩,⟨Z1327,(R Z5095 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2219 43),(R Z6100 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u45 Z3119 45),(R (R Z6847 u28 28) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z617,Z4350,(R Z7741 u28 28),Z617⟩,⟨(R u32 (R u30 Z1521 30) 32),Z5253,(R u32 (R u30 Z1521 30) 32),(R u32 (R u30 Z1521 30) 32)⟩,⟨(R u109 Z2328 109),(R (R Z6278 u16 16) u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(R Z6994 u28 28),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R (R Z7058 u16 16) u28 28),(R u65 Z27 65)⟩,⟨Z751,Z4477,(R Z7822 u64 64),Z751⟩,⟨(R u87 Z1612 87),(R Z5316 u84 84),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6332,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3710,(R (R Z7306 u16 16) u64 64),(R Z193 u84 84)⟩,⟨(R Z1063 u23 23),(R Z4793 u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1878,Z5498,Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R (R Z6554 u28 28) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z4000,(R (R Z7396 u16 16) u64 64),Z360⟩,⟨(R u87 Z1197 87),Z4991,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2060,Z5960,Z2060,Z2060⟩,⟨(R u120 Z2891 120),(R (R Z6778 u16 16) u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4203,(R Z7587 u64 64),(R Z506 u78 78)⟩,⟨(R Z1383 u28 28),(R Z5140 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),Z6158,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3226,(R Z6885 u16 16),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R Z7132 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z4530,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1731,(R Z5358 u84 84),Z1731,Z1731⟩,⟨Z2486,Z6384,Z2486,Z2486⟩⟩,⟨⟨Z262,Z3767,(R Z7324 u16 16),Z262⟩,⟨(R u30 Z1100 30),Z4838,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 Z1918 109),Z5626,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2651 u56 56),Z6634,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z387,Z4078,(R Z7424 u28 28),Z387⟩,⟨Z1267,Z5046,Z1267,Z1267⟩,⟨(R u120 Z2089 120),Z6006,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u60 Z2960 60),Z6801,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z554 107),Z4235,(R Z7632 u64 64),(R u107 Z554 107)⟩,⟨Z1410,(R Z5177 u78 78),Z1410,Z1410⟩,⟨(R u107 Z2275 107),Z6210,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u120 Z3298 120),(R Z6927 u16 16),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,(R (R Z7187 u16 16) u64 64),(R u1 Z100 1)⟩,⟨Z908,Z4674,Z908,Z908⟩,⟨Z1782,Z5431,Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R Z6436 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3825,(R (R Z7343 u16 16) u28 28),(R Z294 u78 78)⟩,⟨Z1122,(R Z4912 u78 78),Z1122,Z1122⟩,⟨Z1968,Z5682,Z1968,Z1968⟩,⟨(R Z2759 u62 62),(R Z6715 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z405,(R (R Z4128 u78 78) u84 84),(R Z7470 u118 118),Z405⟩,⟨Z1304,(R (R Z5077 u78 78) u84 84),Z1304,Z1304⟩,⟨Z2178,Z6054,Z2178,Z2178⟩,⟨(R u107 Z3042 107),Z6826,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z604,(R Z4292 u84 84),(R Z7672 u64 64),Z604⟩,⟨Z1503,Z5215,Z1503,Z1503⟩,⟨(R u109 Z2315 109),(R Z6250 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,Z6966,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3652,(R Z7255 u28 28),Z161⟩,⟨(R u87 Z980 87),(R Z4757 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1849,Z5457,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z6496 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z333,Z3868,(R Z7372 u16 16),Z333⟩,⟨(R u87 Z1181 87),(R Z4941 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,Z5737,Z2018,Z2018⟩,⟨(R u87 Z2831 87),Z6750,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z471,(R Z4158 u78 78),(R Z7526 u28 28),Z471⟩,⟨Z1341,(R Z5115 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2224 43),Z6110,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6859 u118 118),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4421,(R (R Z7747 u28 28) u64 64),(R u45 Z631 45)⟩,⟨(R u32 (R u30 Z1533 30) 32),Z5261,(R u32 (R u30 Z1533 30) 32),(R u32 (R u30 Z1533 30) 32)⟩,⟨(R u45 Z2333 45),(R (R Z6289 u16 16) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R (R Z7000 u28 28) u64 64),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39266 ok39266)
