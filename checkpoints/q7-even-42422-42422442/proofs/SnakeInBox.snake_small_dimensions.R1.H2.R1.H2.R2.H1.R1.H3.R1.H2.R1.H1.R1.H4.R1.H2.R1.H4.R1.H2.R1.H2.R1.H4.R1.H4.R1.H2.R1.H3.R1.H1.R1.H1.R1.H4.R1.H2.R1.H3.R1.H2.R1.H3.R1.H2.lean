import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s21247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265042159511796252716) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 74773770665992) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 104465953554488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3342697)) (node (node (lf 79791760605869320014209030) (lf 116011094310920) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 837764100167843978) (lf 1098955282677628940) (lf 837764100167843978) (lf 837764100167843978)) (lf 9003002017000365523092) (lf 123157785346115)) (node (node (lf 87420906365063) (lf 1004403882979688484) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025331) (lf 104464611803172) (lf 134702591025331) (lf 134702591025331)) (lf 1990885) (lf 138548665876504)) (node (node (lf 3691175955) (lf 630578721601978376) (lf 3691175955) (lf 3691175955)) (node (lf 101717107974313) (lf 801730900873592868) (lf 101717107974313) (lf 101717107974313)) (lf 7852597305) (lf 123157785346076))) (node (node (node (lf 1597579) (lf 7822320306140008218676) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 6567707499954620760076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758980235) (lf 134153036005484) (lf 13758980235) (lf 13758980235)) (lf 1008913528579162128)) (node (node (lf 7379454317793767399558) (lf 116011228561420) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 95119232770189) (lf 855774098683625486) (lf 95119232770189) (lf 95119232770189)) (lf 2023575) (lf 138552692867139)) (node (node (lf 43981606076428) (lf 122608164356138) (lf 43981606076428) (lf 43981606076428)) (node (lf 134702322458773) (lf 103365502828586) (lf 134702322458773) (lf 134702322458773)) (lf 7047258149) (lf 1135006072344838168)) (node (node (lf 396347555212083208) (lf 765699906710355976) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 105015911211163) (lf 1098968476817162276) (lf 105015911211163) (lf 105015911211163)) (lf 3326211) (lf 1134999475677626398))) (node (node (node (lf 11074084997) (lf 138552291016758) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 6272631652368769122316) (lf 127004935774343) (lf 127004935774343)) (lf 990904631520952460) (lf 123156241842204)) (node (node (lf 1155085) (lf 1004403881503293454) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 78072574181390) (lf 1466419) (lf 1466419)) (lf 15101272217) (lf 6641539514444890226704)) (node (node (lf 10403094675) (lf 1098994319501459506) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 101165808025656) (lf 105015777091751) (lf 105015777091751)) (lf 1621353596925313064) (lf 8265096191712208519192)) (node (node (lf 7969822190145161576584) (lf 6272640657369000624136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015844192414) (lf 91266445082662) (lf 105015844192414) (lf 105015844192414)) (lf 3260709) (lf 8265096195010743402526))) (node (node (node (lf 13355786375) (lf 8265096220299510841420) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 9002812825677532119052) (lf 57727112224777) (lf 57727112224777)) (lf 1745107) (lf 1008913530189774888)) (node (node (lf 112709673787531) (lf 122606687879206) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061900174174208146) (lf 846774596413046804) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 14832804045) (lf 7527172381168909221904)) (node (node (lf 117108257235091) (lf 134154580099188) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655861) (lf 134151156957292) (lf 3825655861) (lf 3825655861)) (lf 139104664576213) (lf 138549739716636)) (node (node (lf 105014166282395) (lf 9002812823478508863496) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377215173) (lf 93465736970282) (lf 125908377215173) (lf 125908377215173)) (lf 3260741) (lf 8265042157312772997160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135019267826745388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1098953083654569992) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 101162049732664) (lf 44535120437257) (lf 44535120437257)) (lf 3309933)) (node (node (lf 110511187370119) (lf 1004380791624548364) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 738678309348737038) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1827033) (lf 1008916278633300040)) (node (node (lf 113810124955783) (lf 122608298524708) (lf 113810124955783) (lf 113810124955783)) (node (lf 99517816152213) (lf 90170691780644) (lf 99517816152213) (lf 99517816152213)) (lf 1990887) (lf 6641584554839210524696)) (node (node (lf 10671562903) (lf 6124958618387998687240) (lf 10671562903) (lf 10671562903)) (node (lf 833265998702641304) (lf 828752496758816804) (lf 833265998702641304) (lf 833265998702641304)) (lf 16980549853) (lf 1008916274136809500))) (node (node (node (lf 872488965) (lf 1008919578309034036) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 738678309214519308) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 134148204101736) (lf 1679437) (lf 1679437)) (lf 89620398440472)) (node (node (lf 2885787659) (lf 116007872626700) (lf 2885787659) (lf 2885787659)) (node (lf 12684992653) (lf 846767998940528654) (lf 12684992653) (lf 12684992653)) (lf 729173) (lf 7526956208386795044880)) (node (node (lf 88520417992841) (lf 116009885892650) (lf 88520417992841) (lf 88520417992841)) (node (lf 9002839869819446395028) (lf 93469226631210) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7852564549) (lf 954865385785163800)) (node (node (lf 101715094462601) (lf 87970057682952) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844155546) (lf 765703203097755686) (lf 855787295844155546) (lf 855787295844155546)) (lf 3293449) (lf 8264952079822667284510))) (node (node (node (lf 13221601413) (lf 1008918479200059468) (lf 13221601413) (lf 13221601413)) (node (lf 1035920284480454790) (lf 855774098549407756) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 999912930287337614) (lf 16913031196)) (node (node (lf 42333143932939) (lf 122605076840462) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289650596080848748562) (lf 828750302298963988) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 1810643) (lf 927833891879059472)) (node (node (lf 1220629) (lf 950367285863284792) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 12617777232) (lf 105015642841255) (lf 105015642841255)) (lf 200118431940652) (lf 918821190502694940)) (node (node (lf 12550660251) (lf 855775197792616456) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 7231952432688632627242) (lf 565315) (lf 565315)) (lf 3211559) (lf 1135001675372003368))) (node (node (node (lf 11208417415) (lf 138552693866580) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 828739302619283468) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 1008913530458210348)) (node (node (lf 112711552835717) (lf 14161510560) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579221) (lf 828743702544842772) (lf 31339638579221) (lf 31339638579221)) (lf 1827023) (lf 1135019265947697168)) (node (node (lf 810731505810817156) (lf 134155385421940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655833) (lf 855775199671664676) (lf 3825655833) (lf 3825655833)) (lf 139104664461493) (lf 1008900880973791260)) (node (node (lf 8191075032088930599054) (lf 828737105206640648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 9002839868166017318962) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3244369) (lf 1008919577503727656)))) (node (node (node (node (lf 1335429) (lf 1135023665873322028) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 6051171644292049518604) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 12752224336) (lf 119310502109321) (lf 119310502109321)) (lf 3277173)) (node (node (lf 110511187370117) (lf 1004392886252634124) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 103364831592462) (lf 59926403964941) (lf 59926403964941)) (lf 1728711) (lf 123159127523395)) (node (node (lf 927828394321764486) (lf 1098994318561935396) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103916265447573) (lf 103365234393126) (lf 103916265447573) (lf 103916265447573)) (lf 1925283) (lf 8264898033328603856920)) (node (node (lf 12282159251) (lf 6567707497755597504520) (lf 12282159251) (lf 12282159251)) (node (lf 101716906541208) (lf 103365099520036) (lf 101716906541208) (lf 101716906541208)) (lf 2072801) (lf 138552155930652))) (node (node (node (lf 1409392645) (lf 1135030263480057908) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 828750301762093068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 59928551661581) (lf 89620801110044)) (node (node (lf 11476770955) (lf 116007872856076) (lf 11476770955) (lf 11476770955)) (node (lf 352295) (lf 765690008958222350) (lf 352295) (lf 352295)) (lf 6510288921) (lf 711647907975233552)) (node (node (lf 9731940489) (lf 950360688390766642) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 103366039699506) (lf 31339772796967) (lf 31339772796967)) (lf 16443547813) (lf 7822320290746845429784)) (node (node (lf 101715094446217) (lf 6125057697579801018376) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021045) (lf 828753597881057318) (lf 139100906021045) (lf 139100906021045)) (lf 3293453) (lf 1008908581716361246))) (node (node (node (lf 7231862348606289805445) (lf 1008922877246570580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 6567806579146423091212) (lf 31338833174565) (lf 31338833174565)) (lf 53331750395977) (lf 1008913529518686238)) (node (node (lf 42333143965709) (lf 950360686377500692) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602945179827) (lf 1098966279941685268) (lf 133602945179827) (lf 133602945179827)) (lf 1826971) (lf 8264916043329066860560)) (node (node (lf 46731190542357) (lf 122607895412792) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 12751994988) (lf 135802505322663) (lf 135802505322663)) (lf 16443662515) (lf 810740295393411100)) (node (node (lf 1946320908) (lf 6789167505832317108232) (lf 1946320908) (lf 1946320908)) (node (lf 1613893) (lf 104466222497834) (lf 1613893) (lf 1613893)) (lf 3162419) (lf 1135006073418580008))) (node (node (node (lf 22541666230281) (lf 1004380791356112904) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342749833) (lf 104466222252044) (lf 11342749833) (lf 11342749833)) (lf 63777580687380) (lf 138550545244212)) (node (node (lf 918828891648401546) (lf 14966587472) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412501) (lf 1098981673104474132) (lf 64324987412501) (lf 64324987412501)) (lf 794712) (lf 1135023663994273808)) (node (node (lf 954862087049461892) (lf 14160855144) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655833) (lf 6789167521225479897124) (lf 3825655833) (lf 3825655833)) (lf 1135041812513980596) (lf 1008905279020367900)) (node (node (lf 8191210140077751713934) (lf 103363220471816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 882803390747803698) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3162467) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335431) (lf 1135007173735530548) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 639588119879991308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118760746303624) (lf 107764756873284) (lf 118760746303624) (lf 118760746303624)) (lf 3219847)) (node (node (lf 6198790635083801870468) (lf 950360685840629772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234469) (lf 1098966279539032078) (lf 11611234469) (lf 11611234469)) (lf 2023647) (lf 1008922871206674467)) (node (node (lf 44531361898505) (lf 116009617686566) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 91270203408422) (lf 134702591025301) (lf 134702591025301)) (lf 1876069) (lf 1135001674298261528)) (node (node (lf 1253401) (lf 666607518889443336) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 104464611147812) (lf 103916399648923) (lf 103916399648923)) (lf 3195139) (lf 138552692867100))) (node (node (node (lf 4630683653) (lf 1135017069474545718) (lf 4630683653) (lf 4630683653)) (node (lf 3691323431) (lf 87970326118412) (lf 3691323431) (lf 3691323431)) (lf 120960038027460) (lf 107214597963804)) (node (node (lf 13624270987) (lf 950349690858405902) (lf 13624270987) (lf 13624270987)) (node (lf 1417385) (lf 103363623125006) (lf 1417385) (lf 1417385)) (lf 15101272277) (lf 918813493921284112)) (node (node (lf 1204243) (lf 950367285460631602) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 103366442352696) (lf 105015777091763) (lf 105015777091763)) (lf 15503777959) (lf 8265060162915189489688)) (node (node (lf 6789122479188201341064) (lf 855774098280972296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138551150198964) (lf 103365233934374) (lf 138551150198964) (lf 138551150198964)) (lf 3293461) (lf 8265060166213724373022))) (node (node (node (lf 2617368583) (lf 1135019269705793608) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 765688907835981836) (lf 57728185999399) (lf 57728185999399)) (lf 1513254010118275088) (lf 918841537642201128)) (node (node (lf 81000833945388945089052676) (lf 116008409694228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133603213631667) (lf 738671708118220820) (lf 133603213631667) (lf 133603213631667)) (lf 999920077649821850) (lf 8264961079325340647440)) (node (node (lf 46732801187861) (lf 116011631607876) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 10738270288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7852564565) (lf 918826688060915740)) (node (node (lf 253974) (lf 846774595607740424) (lf 253974) (lf 253974)) (node (lf 97926681115943859833552900) (lf 103365502402602) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 3350935) (lf 138550948724776))) (node (node (node (lf 79790579942186610048679940) (lf 950352988990685192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342096881098178570) (lf 1098981672567603212) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 134704470204565) (lf 138550680248374)) (node (node (lf 2080514063) (lf 950352990869733412) (lf 2080514063) (lf 2080514063)) (node (lf 64324987297813) (lf 765702107344224292) (lf 64324987297813) (lf 64324987297813)) (lf 1013431976714764448) (lf 819738698689249304)) (node (node (lf 2080579607) (lf 6124949611188743929864) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 765702103586127908) (lf 3825541145) (lf 3825541145)) (lf 1135041811574325428) (lf 1008906378532012060)) (node (node (lf 123705863905425) (lf 104462732099592) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490512007) (lf 103366441697336) (lf 13490512007) (lf 13490512007)) (lf 3178857) (lf 1135007173198659628))))) (node (node (node (node (node (lf 90117) (lf 1135017068803457068) (lf 90117) (lf 90117)) (node (lf 123156108083344) (lf 74774039101448) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 882806687403638840) (lf 1646665) (lf 1646665)) (lf 3178861)) (node (node (lf 79791760605869320014209028) (lf 122608298295304) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1053944578930204834) (lf 76973062553612) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 729111) (lf 16912957475)) (node (node (lf 113809185431687) (lf 116011094540324) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915996995749) (lf 882795697656070180) (lf 103915996995749) (lf 103915996995749)) (lf 1876163) (lf 6346391613663047041048)) (node (node (lf 2080563207) (lf 9002641686692668473352) (lf 2080563207) (lf 2080563207)) (node (lf 101717107974297) (lf 9002812838871671652388) (lf 101717107974297) (lf 101717107974297)) (lf 7785480248) (lf 16912957468))) (node (node (node (lf 1335443) (lf 8265042163909842763828) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 6789068428839538032652) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772278987) (lf 12751536208) (lf 15772278987) (lf 15772278987)) (lf 138548129062928)) (node (node (lf 7379454317793767399556) (lf 122608298328076) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915460059277) (lf 738668409583337486) (lf 103915460059277) (lf 103915460059277)) (lf 9076798002143725928598) (lf 138553498271779)) (node (node (lf 79724190736521) (lf 116011228807210) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 104465014456362) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852630117) (lf 7379517368183718068248)) (node (node (lf 396347555212066824) (lf 801728703729385480) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 102816351084699) (lf 90167202086948) (lf 102816351084699) (lf 102816351084699)) (lf 3350935) (lf 7379472335485979164702))) (node (node (node (lf 13221568645) (lf 8265096208204882935862) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 6567779557548658819084) (lf 127005875298439) (lf 127005875298439)) (lf 120960037978252) (lf 16911720476)) (node (node (lf 15944059559947) (lf 116011094360078) (lf 15944059559947) (lf 15944059559947)) (node (lf 30240126951443) (lf 738678309751390228) (lf 30240126951443) (lf 30240126951443)) (lf 14564270233) (lf 8264852992934283558928)) (node (node (lf 12013707411) (lf 116011094704184) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 101165808058424) (lf 135802505339063) (lf 135802505339063)) (lf 15772246187) (lf 1135023664531144728)) (node (node (lf 7969822190145161560200) (lf 6567788562548890320904) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819316918) (lf 1098969576328790054) (lf 12819316918) (lf 12819316918)) (lf 3309861) (lf 1135023664933797918))) (node (node (node (lf 10134610055) (lf 1135023668020805708) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 846777894411108364) (lf 57728185999369) (lf 57728185999369)) (lf 1728707) (lf 1008900880973791267)) (node (node (lf 112711552835723) (lf 116009886548010) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061901273685835922) (lf 801722102901522452) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16980353237) (lf 7822320286348798918672)) (node (node (lf 99516071190661) (lf 14966833232) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 6272640672762163413028) (lf 31339772813337) (lf 31339772813337)) (lf 139104664576181) (lf 900814488306286620)) (node (node (lf 88521357582479) (lf 846777894142672904) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111478853765) (lf 846777896961245234) (lf 117111478853765) (lf 117111478853765)) (lf 3293509) (lf 1135017068535021608)))) (node (node (node (node (lf 1106053) (lf 1008919577772163116) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 1098953083654602760) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 101162318168120) (lf 57729259970569) (lf 57729259970569)) (lf 3342701)) (node (node (lf 110512261111943) (lf 950340894631034892) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 747685508603494414) (lf 1417261) (lf 1417261)) (lf 1777863) (lf 1008916274136809539)) (node (node (lf 711647915559436422) (lf 116009483436068) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573477) (lf 1098968479770247204) (lf 134702322573477) (lf 134702322573477)) (lf 1892547) (lf 6715371531134182948888)) (node (node (lf 10268893319) (lf 846754804398145544) (lf 10268893319) (lf 10268893319)) (node (lf 101717040857256) (lf 828752498369429540) (lf 101717040857256) (lf 101717040857256)) (lf 16980549821) (lf 138551887462428))) (node (node (node (lf 1409359877) (lf 138552291000372) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 747685508469276684) (lf 125906229502117) (lf 125906229502117)) (lf 59928820162629) (lf 138548665933848)) (node (node (lf 2885804043) (lf 122604942393356) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 6789167509130851991566) (lf 103915460010125) (lf 103915460010125)) (lf 5973385241) (lf 7822104113566684741648)) (node (node (lf 9731956873) (lf 116009886089258) (lf 9731956873) (lf 9731956873)) (node (lf 9002857884217955877012) (lf 93469226663978) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852564517) (lf 1008908581313708056)) (node (node (lf 88520954912905) (lf 87970057879560) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 801732000116785190) (lf 846779546229620890) (lf 846779546229620890)) (lf 3326217) (lf 1135006072747491358))) (node (node (node (lf 11074183301) (lf 138552156831820) (lf 11074183301) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 738667311682322444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 122059683872910) (lf 1008893184392323102)) (node (node (lf 15944059559941) (lf 122606285127700) (lf 15944059559941) (lf 15944059559941)) (node (lf 1378130076700524562) (lf 103364831641620) (lf 1378130076700524562) (lf 1378130076700524562)) (lf 1810635) (lf 7822176171160722800656)) (node (node (lf 46732801122323) (lf 116010825613368) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841239) (lf 12617777256) (lf 105015642841239) (lf 105015642841239)) (lf 1639370194458083372) (lf 954849988058529820)) (node (node (lf 12550627475) (lf 747672310303211528) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 828755795293700138) (lf 1614019) (lf 1614019)) (lf 3309863) (lf 7527082322370501181480))) (node (node (node (lf 13356032135) (lf 138553499172960) (lf 13356032135) (lf 13356032135)) (node (lf 12416524455) (lf 828739304229896204) (lf 12416524455) (lf 12416524455)) (lf 64327135043605) (lf 1008905279020367907)) (node (node (lf 774698310208405636) (lf 14966816928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864371) (lf 9002839851673342902292) (lf 64325255864371) (lf 64325255864371)) (lf 1826975) (lf 1008919575893114896)) (node (node (lf 954846693886673028) (lf 116011630723140) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 466999) (lf 747687703466000420) (lf 466999) (lf 466999)) (lf 139104664330421) (lf 138550008184860)) (node (node (lf 8191210140627843104918) (lf 828737105475076104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 103366039044146) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3293521) (lf 8265096200508301541416)))) (node (node (node (node (lf 1597573) (lf 1135030262943186988) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 6272532573176966791180) (lf 1466531) (lf 1466531)) (node (lf 118760746303684) (lf 12752224364) (lf 118760746303684) (lf 118760746303684)) (lf 3309941)) (node (node (lf 92919001391241) (lf 1004393985764278284) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 104464343220238) (lf 59926403915789) (lf 59926403915789)) (lf 2023635) (lf 123159128334432)) (node (node (lf 1187857) (lf 950352991003951142) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 882796797167697958) (lf 134702859493557) (lf 134702859493557)) (lf 1990851) (lf 1134999475274973208)) (node (node (lf 10671546503) (lf 846758102933078024) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559987) (lf 103365099716644) (lf 105016045559987) (lf 105016045559987)) (lf 2064608) (lf 116562057658396))) (node (node (node (lf 2483134469) (lf 1008908583326974006) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 103364831576076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 59378795839500) (lf 92369915805724)) (node (node (lf 13624254603) (lf 122604942622732) (lf 13624254603) (lf 13624254603)) (node (lf 352271) (lf 765690009226657806) (lf 352271) (lf 352271)) (lf 729161) (lf 756683904920027152)) (node (node (lf 10805715085) (lf 1004403883919212594) (lf 10805715085) (lf 10805715085)) (node (lf 30790016974886) (lf 97867273142322) (lf 30790016974886) (lf 30790016974886)) (lf 15369543845) (lf 8265042148516679974936)) (node (node (lf 101715631349897) (lf 6567779555349635563528) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100906021037) (lf 828753598149492774) (lf 139100906021037) (lf 139100906021037)) (lf 3326221) (lf 138550948642846))) (node (node (node (lf 1105927) (lf 138552693702740) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 6789167508031340363788) (lf 22542605918217) (lf 22542605918217)) (lf 44535388905489) (lf 138549068587038)) (node (node (lf 42334217707533) (lf 116011094409236) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816485367955) (lf 6567779561946705330196) (lf 102816485367955) (lf 102816485367955)) (lf 1728715) (lf 1135001673761390608)) (node (node (lf 46732801155093) (lf 1098994319904112696) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 107762877792324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577880243) (lf 819747494782369820)) (node (node (lf 237588) (lf 846770197561163784) (lf 237588) (lf 237588)) (node (lf 46734412161093) (lf 882808892466692138) (lf 46734412161093) (lf 46734412161093)) (lf 3277107) (lf 8264961092519480180776))) (node (node (node (lf 40133852274697) (lf 950340894362599432) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524425) (lf 103363488907276) (lf 12416524425) (lf 12416524425)) (lf 119311307415701) (lf 1008906378532012067)) (node (node (lf 918828891447050372) (lf 14161281132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 882786898073387028) (lf 31339638464533) (lf 31339638464533)) (lf 6510280784) (lf 1135030261064138768)) (node (node (lf 954862087250813060) (lf 14966161512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825639465) (lf 846770199440212004) (lf 3825639465) (lf 3825639465)) (lf 1135041812513849524) (lf 138550545121308)) (node (node (lf 88521357598865) (lf 103363220668424) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 1098976173398556722) (lf 1630279) (lf 1630279)) (lf 3260771) (lf 8264952087519248678956)))) (node (node (node (node (lf 1597575) (lf 1008908583192756276) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 639588120148426764) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118760746287240) (lf 12617318480) (lf 118760746287240) (lf 118760746287240)) (lf 1008885487810928656)) (node (node (lf 7379382255801213173892) (lf 1004403881369075724) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 6125057700878335901710) (lf 12684992683) (lf 12684992683)) (lf 1826967) (lf 1008922871206674499)) (node (node (lf 44531361882121) (lf 950357389318963242) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 1098969579281874982) (lf 103915996881045) (lf 103915996881045)) (lf 7315726437) (lf 6715425574329711493144)) (node (node (lf 31337759285257) (lf 9002677715489687502856) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 104464611344420) (lf 103916399583387) (lf 103916399583387)) (lf 3285391) (lf 6641584558137745408030))) (node (node (node (lf 4630814725) (lf 8265060179407863906358) (lf 4630814725) (lf 4630814725)) (node (lf 10846928731713944436742) (lf 87970326315020) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 990904631520952460) (lf 12483584028)) (node (node (lf 11476885643) (lf 1004392886386851854) (lf 11476885643) (lf 11476885643)) (node (lf 1417361) (lf 103363623354382) (lf 1417361) (lf 1417361)) (lf 14564368585) (lf 113259361566736)) (node (node (lf 3422724115) (lf 116010422960178) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 104465953980472) (lf 101717107957927) (lf 101717107957927)) (lf 135255433986214) (lf 1135019266484568088)) (node (node (lf 7969714099905612644488) (lf 738665111048454152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551150198956) (lf 103365233967142) (lf 138551150198956) (lf 138551150198956)) (lf 3178789) (lf 1135019266887221278))) (node (node (node (lf 9597689991) (lf 1008919579651211336) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 765688909446594572) (lf 57727112241161) (lf 57727112241161)) (lf 1513262256791060496) (lf 1008898681950502947)) (node (node (lf 81000834017453136398098442) (lf 116008409726996) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6863008549520194945170) (lf 9002749779680795328532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101305045) (lf 1135007171319611408)) (node (node (lf 83418980840614172431630340) (lf 14161510504) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 134151156957264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852564533) (lf 113260972277788)) (node (node (lf 253966) (lf 801715505831755784) (lf 253966) (lf 253966)) (node (lf 117111747322053) (lf 104465014030378) (lf 117111747322053) (lf 117111747322053)) (lf 3178821) (lf 7527172394363048755240))) (node (node (node (lf 79791760533807327459983364) (lf 950357387037261832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431499) (lf 104463000764428) (lf 102815948431499) (lf 102815948431499)) (lf 9003002018649834406084) (lf 138551552819254)) (node (node (lf 2080497675) (lf 950357388916310052) (lf 2080497675) (lf 2080497675)) (node (lf 103916265447603) (lf 801730904363253796) (lf 103916265447603) (lf 103916265447603)) (lf 194620269543458) (lf 900803493189877784)) (node (node (lf 1677910023) (lf 6789032397843495747592) (lf 1677910023) (lf 1677910023)) (node (lf 466985) (lf 6789203550022498926628) (lf 466985) (lf 466985)) (lf 16577880247) (lf 138550679355420)) (node (node (lf 88521290481808) (lf 104462732296200) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503843527) (lf 103366441893944) (lf 15503843527) (lf 15503843527)) (lf 3211625) (lf 1008908582655885356))))) (node (node (node (node (node (lf 155655) (lf 7822338316140471222316) (lf 155655) (lf 155655)) (node (lf 303139) (lf 1098953083654373384) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 882806689014251576) (lf 57729259986953) (lf 57729259986953)) (lf 3195245)) (node (node (lf 84122371432583) (lf 122604674154504) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 1098955282677825548) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 5906153494) (lf 16912957603)) (node (node (lf 113810124972175) (lf 122608164306980) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995733) (lf 90170691551268) (lf 103915996995733) (lf 103915996995733)) (lf 1876131) (lf 8264852997332330070040)) (node (node (lf 3691241495) (lf 720654014831771656) (lf 3691241495) (lf 3691241495)) (node (lf 101717107875993) (lf 846777896021721124) (lf 101717107875993) (lf 101717107875993)) (lf 7785349176) (lf 918844280247222300))) (node (node (node (lf 7158066364012550996100) (lf 1135017069340327988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 846758103201513484) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893197963) (lf 1098986069003436100) (lf 13893197963) (lf 13893197963)) (lf 138549405024272)) (node (node (lf 1138699) (lf 950367282910494732) (lf 1138699) (lf 1138699)) (node (lf 12684992677) (lf 738668411193950222) (lf 12684992677) (lf 12684992677)) (lf 6510288981) (lf 138553498271811)) (node (node (lf 88520417992845) (lf 122608298573866) (lf 88520417992845) (lf 88520417992845)) (node (lf 9002857885867424759972) (lf 882798996190953514) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315693637) (lf 7527091320773662916632)) (node (node (lf 84122774184073) (lf 828750301493657608) (lf 84122774184073) (lf 84122774184073)) (node (lf 855787295844221098) (lf 1098968476817391652) (lf 855787295844221098) (lf 855787295844221098)) (lf 3178761) (lf 8264916051025648255006))) (node (node (node (lf 10000375941) (lf 1135030263614275638) (lf 10000375941) (lf 10000375941)) (node (lf 819747502366670982) (lf 6789140486433576091660) (lf 819747502366670982) (lf 819747502366670982)) (lf 113813078204559) (lf 16912769052)) (node (node (lf 24740152582155) (lf 122608164126734) (lf 24740152582155) (lf 24740152582155)) (node (lf 11289650596080848748562) (lf 765699907515662356) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 1008925627771322520) (lf 1134993977179881488)) (node (node (lf 12013756563) (lf 116011228921912) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 12752224416) (lf 101717107859607) (lf 101717107859607)) (lf 15772237994) (lf 1135030261601009688)) (node (node (lf 10671579283) (lf 6789149491433807593480) (lf 10671579283) (lf 10671579283)) (node (lf 12819316894) (lf 801734199408476202) (lf 12819316894) (lf 12819316894)) (lf 3326245) (lf 1135030262003662878))) (node (node (node (lf 11208351879) (lf 1135030265090670668) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 855785093665849356) (lf 11342766245) (lf 11342766245)) (lf 1990867) (lf 1008900885470511148)) (node (node (lf 112709673787525) (lf 122606956314666) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 9002812830075578630164) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 1135017066924408848)) (node (node (lf 117108257235077) (lf 14966833256) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 6789149506826970382372) (lf 3825655861) (lf 3825655861)) (lf 134706483601589) (lf 918828887084204060)) (node (node (lf 105014166282383) (lf 855785093397413896) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 855785096215986226) (lf 117111747289221) (lf 117111747289221)) (lf 3342661) (lf 8265060171711282511912)))) (node (node (node (node (lf 1138821) (lf 138552290934828) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 5460875833932270125068) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 101162318364728) (lf 57729796874249) (lf 57729796874249)) (lf 3285391)) (node (node (lf 84122371432581) (lf 116009215295500) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 765699907113009166) (lf 24741897609229) (lf 24741897609229)) (lf 2023641) (lf 1008916280780783688)) (node (node (lf 927820697673220230) (lf 122606553202724) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322573461) (lf 765703206855852070) (lf 134702322573461) (lf 134702322573461)) (lf 1892515) (lf 7379454317788934766616)) (node (node (lf 12282175639) (lf 639585920856735752) (lf 12282175639) (lf 12282175639)) (node (lf 101717040857240) (lf 828752498637864996) (lf 101717040857240) (lf 101717040857240)) (lf 16980353213) (lf 954875276826345500))) (node (node (node (lf 2483101701) (lf 8265096207105371308084) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 765699906978791436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535388872717) (lf 138548666195992)) (node (node (lf 9597722763) (lf 116007872823308) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 846770197963816974) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510288969) (lf 8264825971336519286800)) (node (node (lf 10805715087) (lf 116009886122026) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 1098971778305130538) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6778560549) (lf 138550948593688)) (node (node (lf 101715631349909) (lf 87970057912328) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 846777896155938854) (lf 855786745484361882) (lf 855786745484361882)) (lf 3195149) (lf 8264961087021922041886))) (node (node (node (lf 13221666949) (lf 123159128260704) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 9002749775282748817420) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 122059683840142) (lf 1008895937332641822)) (node (node (lf 24740152582149) (lf 950350790772703252) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816619602099) (lf 87970863185940) (lf 102816619602099) (lf 102816619602099)) (lf 1810587) (lf 8264898028930557345808)) (node (node (lf 15944596496389) (lf 122607895380024) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802505322675) (lf 12617777260) (lf 135802505322675) (lf 135802505322675)) (lf 1639370194458083372) (lf 1008893184392282140)) (node (node (lf 12550627467) (lf 747672311913824264) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 828755796904312874) (lf 1630403) (lf 1630403)) (lf 3326247) (lf 7822230227550390878248))) (node (node (node (lf 7305658333200028598407) (lf 1135030265627541588) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 828739304498331660) (lf 11342766217) (lf 11342766217)) (lf 63777580687428) (lf 1008905279020490804)) (node (node (lf 918813498284261508) (lf 14161526944) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 103364025778196) (lf 29140480991253) (lf 29140480991253)) (lf 1843297) (lf 138552290705424)) (node (node (lf 954862087250813074) (lf 116011630952516) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772715033) (lf 747687705076613156) (lf 31339772715033) (lf 31339772715033)) (lf 134705544077493) (lf 900818886352863260)) (node (node (lf 8191210140627843104910) (lf 104466222219272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 103366039273522) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3342673) (lf 1135023665604886568)))) (node (node (node (node (lf 1138823) (lf 7379517383576880857140) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 846754804666581004) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 107764756643908) (lf 110514207752328) (lf 110514207752328)) (lf 3252619)) (node (node (lf 110511187435657) (lf 950352989259120652) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741830492172) (lf 87970460336142) (lf 24741830492172) (lf 24741830492172)) (lf 1728663) (lf 16913121443)) (node (node (lf 9346855575561) (lf 116011094556710) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 91270203179046) (lf 101716973625493) (lf 101716973625493)) (lf 1990819) (lf 6641602569237720039448)) (node (node (lf 12282224791) (lf 666607517010395144) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559979) (lf 103365099749412) (lf 105016045559979) (lf 105016045559979)) (lf 3162371) (lf 123159127523356))) (node (node (node (lf 4630618117) (lf 7527172402059630149686) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 104464343203852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 112713566560397) (lf 98966985670684)) (node (node (lf 10403045515) (lf 1098994316951322636) (lf 10403045515) (lf 10403045515)) (node (lf 319503) (lf 846777894545326094) (lf 319503) (lf 319503)) (lf 5973286937) (lf 102264245288976)) (node (node (lf 10805715081) (lf 116011094655026) (lf 10805715081) (lf 10805715081)) (node (lf 30790016974870) (lf 97867273175090) (lf 30790016974870) (lf 30790016974870)) (lf 134155788124324) (lf 1135017067461279768)) (node (node (lf 119309428072601) (lf 6789140484234552836104) (lf 119309428072601) (lf 119309428072601)) (node (lf 139100905971885) (lf 104466222465062) (lf 139100905971885) (lf 139100905971885)) (lf 3178773) (lf 8265042151815214858270))) (node (node (node (lf 1006706695) (lf 138553499009120) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 846770197829599244) (lf 57727112241189) (lf 57727112241189)) (lf 53331750395921) (lf 138549405138974)) (node (node (lf 42334217805837) (lf 122608298393620) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213615283) (lf 6789140490831622602772) (lf 133603213615283) (lf 133603213615283)) (lf 1728667) (lf 8264952072126085890064)) (node (node (lf 29139004465157) (lf 1099000916973879352) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 107762877825092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108019665060905138) (lf 102265856000028)) (node (node (lf 237580) (lf 765686708812726280) (lf 237580) (lf 237580)) (node (lf 97926681079912863791333380) (lf 103365502173226) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3309875) (lf 1135007172930224168))) (node (node (node (lf 40134926016521) (lf 122606285029384) (lf 40134926016521) (lf 40134926016521)) (node (lf 828755251310133384) (lf 103363489103884) (lf 828755251310133384) (lf 828755251310133384)) (lf 134705007206597) (lf 1008906378532118582)) (node (node (lf 918828891648401540) (lf 14966587500) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864357) (lf 1098959680724140052) (lf 64325255864357) (lf 64325255864357)) (lf 15101304993) (lf 756688302966538264)) (node (node (lf 1237015) (lf 134154579509356) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 855777398694952996) (lf 466997) (lf 466997)) (lf 1103514964915290292) (lf 918834384642424860)) (node (node (lf 123705863954585) (lf 103363220701192) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893181639) (lf 104466222612536) (lf 13893181639) (lf 13893181639)) (lf 3309923) (lf 1135006073687015468)))) (node (node (node (node (lf 1204363) (lf 138550948823092) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 9002650696090946486284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 12617351248) (lf 13893214411) (lf 13893214411)) (lf 1008895936393117712)) (node (node (lf 7379454313395251101828) (lf 116011094343692) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234445) (lf 6789140487533087719438) (lf 11611234445) (lf 11611234445)) (lf 2023623) (lf 138552692867107)) (node (node (lf 9346788458504) (lf 950360687853895722) (lf 9346788458504) (lf 9346788458504)) (node (lf 134702859460773) (lf 801734202898137130) (lf 134702859460773) (lf 134702859460773)) (lf 7852597349) (lf 7379508360984463310872)) (node (node (lf 252215324504653832) (lf 738678308946083848) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 105015911276715) (lf 104464611377188) (lf 105015911276715) (lf 105015911276715)) (lf 3293443) (lf 7379454321087469649950))) (node (node (node (lf 9463472261) (lf 1135019268497834038) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 87970326347788) (lf 100616656707719) (lf 100616656707719)) (lf 112713499443340) (lf 116559171977244)) (node (node (lf 13624500363) (lf 1004393985898496014) (lf 13624500363) (lf 13624500363)) (node (lf 1384593) (lf 78072305549326) (lf 1384593) (lf 1384593)) (lf 14564368537) (lf 1008885487810871312)) (node (node (lf 3422740499) (lf 122607492726834) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 882806692772347960) (lf 101717107957911) (lf 101717107957911)) (lf 7047258153) (lf 1008919576429985816)) (node (node (lf 7969822190145161576596) (lf 738665112659066888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150149804) (lf 104464745562150) (lf 138551150149804) (lf 138551150149804)) (lf 3195173) (lf 1008919576832639006))) (node (node (node (lf 10134560903) (lf 8265096218100487585864) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 6789203536828359393292) (lf 31338833158153) (lf 31338833158153)) (lf 1513262256791027728) (lf 1008898686447255592)) (node (node (lf 81000834017453136196747268) (lf 116009483894820) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8929061901273753084066) (lf 6789167512429386874900) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 15101305037) (lf 1008908580776837136)) (node (node (lf 83418980840616371656237060) (lf 14161510508) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 10738303080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852433461) (lf 954855485616750620)) (node (node (lf 2080555022) (lf 801715507442368520) (lf 2080555022) (lf 2080555022)) (node (lf 125907840344261) (lf 93465468338218) (lf 125907840344261) (lf 125907840344261)) (lf 3195205) (lf 927851485675978792))) (node (node (node (lf 79791760605864921497911300) (lf 950360685572194312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 882782498147827724) (lf 129205167038635) (lf 129205167038635)) (lf 8117540287063797563540) (lf 123157785346083)) (node (node (lf 87420906365067) (lf 1004400584444756004) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 828752502127525924) (lf 101716973740197) (lf 101716973740197)) (lf 1892581) (lf 918817891967795224)) (node (node (lf 3691192343) (lf 846753704886501384) (lf 3691192343) (lf 3691192343)) (node (lf 466969) (lf 846774597486788644) (lf 466969) (lf 466969)) (lf 16577781943) (lf 109963645616156)) (node (node (lf 123156108132504) (lf 882780299124572168) (lf 123156108132504) (lf 123156108132504)) (node (lf 13893165191) (lf 103366441926712) (lf 13893165191) (lf 13893165191)) (lf 3228009) (lf 138550948757548))))) (node (node (node (node (node (lf 155659) (lf 8265060173910305767468) (lf 155659) (lf 155659)) (node (lf 319523) (lf 74774039298056) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 882806689282687032) (lf 57729796874309) (lf 57729796874309)) (lf 3244397)) (node (node (lf 92919001325703) (lf 116007604420616) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633913990596238000266) (lf 1098955282677858316) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777875) (lf 16913031354)) (node (node (lf 113810124955787) (lf 116011228758052) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460787) (lf 90170691747876) (lf 134702859460787) (lf 134702859460787)) (lf 1925351) (lf 1134993977716752408)) (node (node (lf 10268893331) (lf 6051171642093026263048) (lf 10268893331) (lf 10268893331)) (node (lf 101716973658265) (lf 855785095276462116) (lf 101716973658265) (lf 101716973658265)) (lf 6980042808) (lf 954873077803057180))) (node (node (node (lf 1089541) (lf 1135019268363616308) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 9002677717688710758412) (lf 125906229469349) (lf 125906229469349)) (node (lf 8634004080183119200394) (lf 134148204101712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 138548129325072)) (node (node (lf 1006739467) (lf 1004410478438940684) (lf 1006739467) (lf 1006739467)) (node (lf 11611185293) (lf 738668411462385678) (lf 11611185293) (lf 11611185293)) (lf 5973385289) (lf 684626310076760080)) (node (node (lf 9731956877) (lf 950367284923760682) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 93469226434602) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7315693605) (lf 1135007171856482328)) (node (node (lf 88520954929289) (lf 103364831543304) (lf 88520954929289) (lf 88520954929289)) (node (lf 855787295844221082) (lf 6789167522324991524902) (lf 855787295844221082) (lf 855787295844221082)) (lf 3211529) (lf 1135001674700914718))) (node (node (node (lf 11074117765) (lf 1008916280176803912) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981128999074) (lf 846766899294666764) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 122059683872966) (lf 16911982620)) (node (node (lf 42332338626571) (lf 122608298344462) (lf 42332338626571) (lf 42332338626571)) (node (lf 1378131176279400482) (lf 801728704534691860) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 1827037) (lf 7379454313390888255504)) (node (node (lf 7748434236364146507923) (lf 122608298688568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 107764757299268) (lf 135802102669479) (lf 135802102669479)) (lf 200118431940684) (lf 756691601501437980)) (node (node (lf 10671579275) (lf 846767998537875464) (lf 10671579275) (lf 10671579275)) (node (lf 12819284126) (lf 846777896424374314) (lf 12819284126) (lf 12819284126)) (lf 3162407) (lf 8264916056523206393896))) (node (node (node (lf 13355835527) (lf 1008922878588747860) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 7231952416195958210572) (lf 101716168335525) (lf 101716168335525)) (lf 1728659) (lf 1008900880973979692)) (node (node (lf 112711552868493) (lf 122607493185586) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 846777894947979284) (lf 31339638579237) (lf 31339638579237)) (lf 1843423) (lf 8265060158517142978576)) (node (node (lf 117110136316053) (lf 14966833260) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655849) (lf 846768000416923684) (lf 3825655849) (lf 3825655849)) (lf 139104664461525) (lf 113261240746012)) (node (node (lf 105014032031887) (lf 828737103596027912) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377182341) (lf 828760195219259442) (lf 125908377182341) (lf 125908377182341)) (lf 3211601) (lf 1135019267558309928)))) (node (node (node (node (lf 1204357) (lf 8265096202707324796972) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 720654015100207116) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1098979471933669432) (lf 110514274869385) (lf 110514274869385)) (lf 3178869)) (node (node (lf 92919001325701) (lf 122606285062156) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964965) (lf 828750301896310798) (lf 59926403964965) (lf 59926403964965)) (lf 1777815) (lf 123159128072288)) (node (node (lf 927828394321764490) (lf 122606553235492) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103916265447589) (lf 828753601639153702) (lf 103916265447589) (lf 103916265447589)) (lf 1990891) (lf 7822176175558769311768)) (node (node (lf 10671546515) (lf 6051198663690790535176) (lf 10671546515) (lf 10671546515)) (node (lf 101717040758936) (lf 9002839860469435924516) (lf 101717040758936) (lf 101717040758936)) (lf 139104597278908) (lf 1008918473160097820))) (node (node (node (lf 4630585349) (lf 1135023666410192948) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 801728703997820940) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 59928820162573) (lf 138551552573464)) (node (node (lf 10403029131) (lf 122604942589964) (lf 10403029131) (lf 10403029131)) (node (lf 2886000655) (lf 765690007347609614) (lf 2886000655) (lf 2886000655)) (lf 794713) (lf 1134990678644949008)) (node (node (lf 88520417976457) (lf 1098994318964588586) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 828760198708920370) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 7527172385566955733016)) (node (node (lf 119307817394325) (lf 1098966279136378888) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916399665325) (lf 855785095410679846) (lf 103916399665325) (lf 103916399665325)) (lf 3244301) (lf 1135007172259135518))) (node (node (node (lf 13221798021) (lf 16913121466) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 6789149493632830849036) (lf 1384489) (lf 1384489)) (lf 999912930287337614) (lf 1008893184392585246)) (node (node (lf 24740957921293) (lf 950352989795991572) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617462112403) (lf 87970863218708) (lf 100617462112403) (lf 100617462112403)) (lf 1827019) (lf 1134999474738102288)) (node (node (lf 29139004497941) (lf 116010825646136) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 134153036365940) (lf 105015642742935) (lf 105015642742935)) (lf 16577896691) (lf 138549068546076)) (node (node (lf 1946320908) (lf 747672312182259720) (lf 1946320908) (lf 1946320908)) (node (lf 1663171) (lf 828755797172748330) (lf 1663171) (lf 1663171)) (lf 3162411) (lf 8264952085320225423400))) (node (node (node (lf 1122313) (lf 1004379691844468744) (lf 1122313) (lf 1122313)) (node (lf 12416524453) (lf 9002839847275296391180) (lf 12416524453) (lf 12416524453)) (lf 48384216432660) (lf 138550545121315)) (node (node (lf 7527046280383705464964) (lf 14966833312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 103364026007572) (lf 64324987412517) (lf 64324987412517)) (lf 6510280784) (lf 8265096187314162008080)) (node (node (lf 7822230218758660702340) (lf 14160855120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655849) (lf 6567806592340562624548) (lf 3825655849) (lf 3825655849)) (lf 1135041812513980628) (lf 918833285130780700)) (node (node (lf 8191210140627843072142) (lf 882808890184990728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1098981675117740082) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3318163) (lf 1135030262674751528)))) (node (node (node (node (lf 1204359) (lf 8264961099116549947444) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 639588118269378572) (lf 29140078370853) (lf 29140078370853)) (node (lf 972888033719779464) (lf 107764756840516) (lf 972888033719779464) (lf 972888033719779464)) (lf 3187075)) (node (node (lf 110512261243017) (lf 950357387305697292) (lf 110512261243017) (lf 110512261243017)) (node (lf 59376648093708) (lf 87970460565518) (lf 59376648093708) (lf 59376648093708)) (lf 1827015) (lf 16913121475)) (node (node (lf 44531361898509) (lf 122608298541094) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 91270203375654) (lf 134702591025317) (lf 134702591025317)) (lf 8929278100447367282850) (lf 8264916047727113371672)) (node (node (lf 12282159239) (lf 666607518621007880) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 1098981674178215972) (lf 103916399648939) (lf 103916399648939)) (lf 3187075) (lf 16913121308))) (node (node (node (lf 2483200005) (lf 8265042165009354391606) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 882793497290637324) (lf 1368103) (lf 1368103)) (lf 121509793800333) (lf 100066497314844)) (node (node (lf 11476787339) (lf 122606285078542) (lf 11476787339) (lf 11476787339)) (node (lf 11611218065) (lf 828740403741523982) (lf 11611218065) (lf 11611218065)) (lf 729113) (lf 900799095143366672)) (node (node (lf 720655664502898824) (lf 122608298639410) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 30790016876566) (lf 1098976176351641650) (lf 30790016876566) (lf 30790016876566)) (lf 16577781927) (lf 7822338305145354944536)) (node (node (lf 119309428007049) (lf 846766899026231304) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916332548268) (lf 103365233737766) (lf 103916332548268) (lf 103916332548268)) (lf 3277077) (lf 1135017067863932958))) (node (node (node (lf 2617319431) (lf 7822338331533634011208) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 855777397084340236) (lf 31338833174537) (lf 31338833174537)) (lf 53331750363153) (lf 138549068849182)) (node (node (lf 80999653353768227677749252) (lf 950367283447365652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816619585683) (lf 846766899831537684) (lf 102816619585683) (lf 102816619585683)) (lf 1663131) (lf 1135006071807967248)) (node (node (lf 46731190509573) (lf 14966833340) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 1098986071956291652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2007157) (lf 900812289282998300)) (node (node (lf 1302559) (lf 765686710423339016) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 103365502369834) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3326259) (lf 1008908582387449896))) (node (node (node (lf 40134926082057) (lf 1004392885984198664) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251147) (lf 103363489136652) (lf 3020251147) (lf 3020251147)) (lf 121510330671253) (lf 138550679355427)) (node (node (lf 1171471) (lf 134155385176180) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 747687708834709540) (lf 64325255864341) (lf 64325255864341)) (lf 15101272225) (lf 810731499300290584)) (node (node (lf 1677910035) (lf 720652915320127496) (lf 1677910035) (lf 1677910035)) (node (lf 3825639465) (lf 765702101975515172) (lf 3825639465) (lf 3825639465)) (lf 9298262528114529304756) (lf 954863182198259740)) (node (node (lf 123705863954577) (lf 1098981672299167752) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503794375) (lf 882808893406216248) (lf 15503794375) (lf 15503794375)) (lf 3342691) (lf 8264961094718503436332)))) (node (node (node (node (lf 1335435) (lf 7527172400960118521908) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 720657313635139596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772262603) (lf 12617351272) (lf 15772262603) (lf 15772262603)) (lf 1008885487811190800)) (node (node (lf 7379454317793297612932) (lf 122608164110348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460059301) (lf 846766899428884494) (lf 103915460059301) (lf 103915460059301)) (lf 1630359) (lf 138552693514324)) (node (node (lf 360297316978098184) (lf 116011094589482) (lf 360297316978098184) (lf 360297316978098184)) (node (lf 134702859460757) (lf 828755800662409258) (lf 134702859460757) (lf 134702859460757)) (lf 7047258181) (lf 7822230218754297856024)) (node (node (lf 396347555212083220) (lf 747685508200841224) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 105015911276699) (lf 90166933454884) (lf 105015911276699) (lf 105015911276699)) (lf 3318163) (lf 8264898036627138740254))) (node (node (node (lf 10000343173) (lf 1008919578443251766) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 1098966279404814348) (lf 127005875314855) (lf 127005875314855)) (lf 120960038027404) (lf 116561319460892)) (node (node (lf 7453250302387237781643) (lf 950352989393338382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11544101008) (lf 78072573984782) (lf 11544101008) (lf 11544101008)) (lf 15101272265) (lf 138548129005584)) (node (node (lf 10134659219) (lf 116010422992946) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 101165807829048) (lf 135802102669491) (lf 135802102669491)) (lf 7047028777) (lf 138552290770968)) (node (node (lf 7969822186296669536392) (lf 9002749773083725561864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309471) (lf 882796791798988838) (lf 105015911309471) (lf 105015911309471)) (lf 3227941) (lf 138552290820126))) (node (node (node (lf 11208302727) (lf 138552291197004) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 801717706734059532) (lf 57728185999397) (lf 57728185999397)) (lf 12396644407632368042000) (lf 1008898681950724136)) (node (node (lf 81000834017453136398098436) (lf 122606553661476) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8929043885775664726162) (lf 6789203541226405904404) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16980386013) (lf 138550948528144)) (node (node (lf 99516071190675) (lf 14966816876) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 134151156957288) (lf 1515577) (lf 1515577)) (lf 1675403389523623988) (lf 1008898681950502940)) (node (node (lf 88521357615247) (lf 801715507710803976) (lf 88521357615247) (lf 88521357615247)) (node (lf 112713432342661) (lf 1098971775352045610) (lf 112713432342661) (lf 112713432342661)) (lf 3227973) (lf 7822320299542938452008))) (node (node (node (lf 79791760605869319544422404) (lf 1004403881100640264) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167022219) (lf 76972793921548) (lf 129205167022219) (lf 129205167022219)) (lf 9003002018649834406036) (lf 123157785895008)) (node (node (lf 113809185431691) (lf 950360687451242532) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716973740181) (lf 103365100175396) (lf 101716973740181) (lf 101716973740181)) (lf 1925349) (lf 1008889885857382424)) (node (node (lf 2080563219) (lf 630578719991365640) (lf 2080563219) (lf 2080563219)) (node (lf 3825541145) (lf 801730898994544676) (lf 3825541145) (lf 3825541145)) (lf 135805928259766) (lf 13825949724)) (node (node (lf 123156108132496) (lf 882780300735184904) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503777927) (lf 1098981675520393272) (lf 15503777927) (lf 15503777927)) (lf 3309929) (lf 7822320301741961707564))))))
set_option maxRecDepth 524288 in
private def p21247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x338c1bd81d903b6120c07b85871002202a2cec0090bde1672670c56b19c111fe23084e308fd34860e6842109b1347e03881a09a3b05242384d1b8762163a68cc1b9037606341c543738b220dca665c3b11995343e01e80ea83470efc665419d8346120c0ce437386e6343a686c483066d0dce1b98cc7077e33fc6868d15825a080a686cd15198d3426254815919a315742384cc188c2334238ac46119810dce68683b10f8e34241b987f309621c521b9c37319c61fdc38b84b7029e345e0be819e9a1313ac68b81c91a11345e6618d1583e60afa23dc3e108f51f2625587c899c311842718ce09a27062427581f303d207040de80fd02be33aa686cd0d1a1e07241d382c11a2633fc663812d057d344e3e3837b19c61fdc688c2390665343668683bf1a1d34366868d0f99c61e92686c7c706f607246848ce30fee1c5c0be8d0b84720cda684c7c706f634240f28ce30fee202c11c83370906161c400c53f18822002684c18909d607a415f810519c6202a683c4e50b1d34162308ce09a0703e40ed4d01896e067a67fc4eb032a07240f84cfd893e12741ab4cfb89c6163a67cc0d103a10d5620e84d886a70d4c250835499ef063467ac4bd037933ce26683a6998f13ac6634cf18292074a677c0d103a933b604a8c5099d70234042802499d315742c2447f897a11fa673c5570b09339603981a08f9305440cf47c799c61f1c2c887c899c712bc278413d86660cdc09e82ca99c3059c23f4cdf859a0c9a66ec0b30049333666681d8995711846554cdb96722d3c17a8afe99b3137427c4cd7808a05a400e80f299ab1184270847e99a7118423f4cd187b611ea667c46108f5028e0bc81d88143028400580a2999b120c2784ccb859a0e9a664c1c701fa07a2663c3bf032a30ea258c4b109e112962528470998b06340de4cc3831230ea088c4e70221087601d821c998313841ed847c990f0df425b81a08b8f01f42e386170b4914de29c8537094518561078539190d1446107838b068e128c29c8614828b143c288814505c132fe288850700be092265ec04501e532ee2e885ba997314bc23c8578996f084405882a3050d32d609380ea81eb02ec26c40f181e2003407a4cb383120d2c1e04caf842632ba658c52f0ae1018e05c84450216018c2514caf82860c346384cad84260d241234cab89b611fa30ac06b049116fe2df86150c0e1522654c0b70509329e1e4843107b1329626c80b3086a03ca651c00b0215328610983010aa20b7a2f1c5ef0bc5327e63d85ba939709544e54c9d8286326e0228168993310d426c4c97853a02c41404c95853a0a1a649c3f9004932461e4846b07ad323e10985070a1e093400b82e2991b084c00a801d049a14241714c8b8976128a644c04d08f205c2643c06b049531560268c548bfb18542fe4c85839a072c01245ad8c3216b22cac595001131fe0e583a68c27081c19882c68b3316640044529879214a423583d88c230834025831b0469174630b85d08b3f167c30945e18a9213ec30186170be10fc61e583f08b3701ac25145978c1a1842164c13b0416176c2f085970b3617442db82c906e2056a155c20d008e0aac1164c7d80ca0922305c245048e005428382888b47168c3054c7b8c2e171a637c20d009e14cc11945f789f6168c2fb49f98a2e00941218517004a15f40cb835a93b70ffc0124995841a14c42a88235001e0b7a3f8c5510ae1110e1068c7d18de279c22189950fe20b9417482f713b627c45028531046a003c638839313f1280e132820d13fa08c427e84ff18f527f6005800d0492141c14249d582760b123f8c7f113f1174e2cd85d28fe331fc50289f1140614c463e820d063a08d40068047009e25fc4fe843d08621fc414889d5072a0a02631c20d0606318a641c3cb009e14cc1f645b98796013c29983ee8b3f167c2dc45cf8c2e173a63fcc7d18de31fa640c4e3077931fe4f38581140131ee12480150509110e221831b13e1110e0258c7d18de279c10682350a6231ec500443d8886132c21e4c7d854a27c263dc581140931e6210843e98ef130c20c40dd81ba31d630485b18bde16c2639c5af0bbf18542ef4c718aa20b82637c26f041a31b44fe8c7118e631bc1174c7380962654023897f004e00341e4820d09fe14642988a03140a10c423583d90bb6165c2e7828513aa0824054829104f131c6137820d045a31be18789f098db08340278533046131ae3038c698c2a16fa633c543017a0a1a632c5cf0c2e180a631c39305b60b7400785010469044626d84b909f1043e087801502213186185857498bf0c0419c838c8e170dec1b5837d0e15317605e84d898b7139c25f84f89337139c23084b90945263e4c7899b05da26fa4c7c2f105de263a620c4e918813166058829d01d5228645088a30945315e61e81f10837071c01244158836122c20a4c55879611e429783f098a7130c0df4c5189860702627c26f160531361378a28989708341078274989312fc623c3f5083131161c38167037d310e2738c4187ea1132224c3f509ce112261fc41d0871070e2a184d88373070c24781b88bcf10241ea845f0bba18642f34c3d831e07140f84c3b839207aa61cc4b706e2161261bc093071530d61c381be986712942784c31830a0762059c0af01661362617c51109fe012c11a4c2d82860b7a615c2050439) (ReplayFast.packedGroup 6 0xc6c7054e0d854e227a705c1bf03f9382626882cd0755381e21587da9c0b0a9c4474e0380660862700c2f3172d31ce01a83d518e603626ffc02d185537f62938df918d6152a6fdc5211bb237e60198c2a9bef01f4651c5e50b552ec626081f919b12ebe2a882de96db0fec22344f389ca1362256c4ad09e5178628d85e0811b12f404681650375273611c8bae84af27345c58b6d04ae26f24e6cbb104a209744e64bb193d2094c5d84be989c613941f84bd1994603b25d5c9ab162e094c58349c39756098412a89c297572eac12989dc96e72e441468a7294ab2f445b98a55051e291a5b9c29116e52f4653b8b95051a2f625e2c00d003a05aa5c1c00b002e05aa538cc1317a20a445384227844e2e062b4832496f714c41174b7385262dca5b7c0470459297e1478ace94a309c41164a4394a2290c147828d14bd290e5c08291148529465e28b6f05262942572c01d02e12b7e05981ed01d52b4e56f8ae517060bdc5694ae585ea0bcc5724adf97d22b7c17c8b7a9beb01140b84df38ff6033c36e41078212041c0124df1809202b40764def809612026f6c04b009e11f26f5c5ab1bd317642a04de78976311a696c4b7187234b40cf4de58972136c6f0cccf1bc2334a6f1ccd3199e050c6f0c04d02d1377e26683a89bbb14dc1264715884a009220dc4bb0e2907b6022804908f903f66d380fd1b4e07bc0f681930835376e056810c9bb315042ec85c49baf07240f64d7d891e35f2081c3fd0206113a6eac50f0ae9374e5988acb05da2bfa6d3c1c5031e07aa6aacda707a9032e0e28d548187032c0614dd18a82373e03e85a90bfd373601e80ec9abf064c6af4dcb897e10626e4cc690b5d371e28485749b8b012c6e1c5310469370602683f09b7736ec5a74dbf87a611ba6dec00d050936ee59882ef15fd36e604b8385031a31426dbc37f00e206720b9c4e5087105b60b9800f02d9030e06880c307aa00262f280089b6b011c0754db3816e009268fc37f1a3d36c605882849b5f017c6a04dad879e13626d5c543017a0a12665c1c9199536a602382349b4f17942e24da5804a071e0e3810703d1100620084a29b47025c6234da18982336266fc3b119bd367e28485709b3b14bc1f44d9b815a03aa6ccc49d0831365e0c681c09b2b0fd42234d93810e062c0dd4d91894206f26c7c4d7087d36360248d8b8a5e0fba6c4c1030049361e2c08b429b0b14fc6704d83812606e216cc2d90aa9360629983f09aff12840e04d7d893e105a6bdc17d06e21f226bcc3f50af135de05680ee9aeb010c04d4d7380b6026a68ec5571a3935c6021803d087935be02280ea9adb107c28b42d18af60b442aa4d6b8a2e35a621184468bdf146c2a0854b0bde17ea6b3c1c903e1356e00e8168832306446ad4d2d8aae34b26b2c17d1ac70dc40d04d6180860faa622c41f09b1065e0cb8c449abf063c0124d5d83d207241e14d5b859e051a6acc52f07d915e620e84468ae715e428085729aaf14846154d55831e051a2d0c59d0b41354e25b85869a77013c29982349a730b341a94ca7809a0fb264ac4210049315e01f804308f9018603084a2988b064401249fd897a34ea2f3c3c90bcd0b2617582c893ab13ac62b4619898634e210ec52d0439182e108860a8c2f146c2a4460d84223252302c525194d180610589d48beb08444fe45f3897a3112163c20b058d0b2e10582ca858b082c1624279841209e21eac3c907a90f5e1e483d687b30f241ec421b840a086a110c2050441087e102821e8433081410c45998c3216622eec6190bb916f630c85bc8bdf186430245d98bb218022f6c5d90bd917962ec85e48bd717bc2f545a98bde16a22dbc60d0b6d17c630b85f08b2b185c2ca44fb8be613ea2f8c5f109f516862fa84fa80131684004423b840e08ea6a8c39d0506143c1408d4f803a0b82660c4bb09c233026a6c18903d511ee271847a9a53130c6944cc389d6330a294c0390a5132a61088ca898fb083c63e4c71842631c24cac30b132908d610682348467083411943e987960fa21f7c3cb07dd15562328554828f119c0a3422f841a08ba118c20d046108b6106822c8497083c125424d841e0932140c211050109261078248848f083c1234245841e0912240c461090111f6230847c884f0f3c21343eb87960faa1f6c3cb07d910061e6840085130844144428384220a0a143c211050d0a161088284889713a4225444789d2111a226c4e90899113e274844e9377110c4dd42e184260b82171c21305c50b7e10982de85b7084c16d42dd84260b72616c213185907be27581ee83d313ac0f44c3b89d630ea0f5c4eb03d507b627581ec9a9712fc66c4cff877e33fa633c21118cd280e14c8a02987b13ac61e4d49830e06ea6a3c043013107c627581f09a8b0fdc2514d43883a10fa6a0c03d013111ee230856708f534fe27483f5094534f617b82f9170934ee0de81c102c233aa664c4eb199133662738cd881fb03f408080249a7302540dd849f083113e627384f89a6f07d40de4d3583ea331a699c4e703ea330a698c4ed0b2534be1c1816719ed34b60a48cd29a5714fc2c34d27899a163a1b9c3731a4d34a60c481f3012a06ea693c59119c61fea692c0d11471348e0e2841a99c30dbc2c34c5b897a3382072c0e500490dce2c88372900307e462d415982b211c21b9c7c706e6)) (q (ReplayFast.packedGroup 6 0x322a46ac18d012e17ca464c1c909d613ca463c1c903d123160f981890382332467548c1891a0d622b8c4b909b6333a281c3cb0a26140c25e847d199e059c2b848bd95a62bac1738ada917709c411848b79afa3142457cb7317a90e861d084d89157139422048a3958e0bbc561460d8162183244fc37d1a01224e1d782230649223e26d847c911311e41f74201915e227a042c20111d602140998e2291072484147895e90ef151428b420191e2080243ac131057d21c60988dae8cb3017c04c46178a0e0a12305c4ff046116fe0588280898f011c1184201810a384c713813311dd02162df84c709d213ac042886f111102162df84e909d621bc30585bf010a080426384e709d6185c47e81fe8c2f21d430b460b8b7e131c30546178cb222ea2dfc0850b7e223a042c8d51c4608042638085025a04d446388c110e2196445d825d057a1f1a305ce23025a2312100c4c70c16231c43b860b010a125c24c849b0912185c10088a11212220c71488930f8e0a4c4b3489384c2259230bc89310ee223c46f8617052623d2449c8eb025a388a43bc60b061e255a305c60b09d60f1c18784e709d60e0c0fe88ea8c17131c27484eb0c16237c45d886f825a043a305c4c7010a13ac3058889116e21bc438887510ee1f1c12988bd11230d041e3487585262322305c08509d2139c2758e151c260f1c0878341070204b444788e110ea094c2c987c7076222ba100c4e709d606cc0948200898f139c2c9860b11aa224427384eb03fe07f4089838712ae021417284970932126c244830f12ce22844848527014e0a4c263489189ce13ac449487f802a0a12263c03306e6131a43bc4eb112121be27384eb036604d4100465989a221bc71181350cb20c2470983ab1406386a437c4e7093613ac244831b10fd182e30588d48cb3139c24d84eb0912382a305c8a3010a134443786590c16388c09a88ab1c260eac70d8a03057a21dc3e388af920a0a4c4af48ab89d6384c44dc2cd078d21fe0fe8e11037d21de43b887f120121be27484970912226c45588af1c4604d415e886f0832098c20687dc8c1713ac30548a3921a228a487c90f0b8524364868e22921f16a403c490d826a243c486891709ce126c275848903fa06fc18d8908922f04d410a8085057a1f1c43b887f90fe09844a6490d921e04d408982e5121a08540198963128e220c4b2887700aa1034701807d0b52170a486c90f026a021471082bd0f8e243443b8900921b139c24d84eb09122432487c8fd12ad24361908e0a91fb04d4273849b09d61224705831b12ce0a4c48448f1876219622dfc8ef0b7e23aa46ac8eb0cb20ec470988ee8c2f0b94187831105f60c4c46f88cb11ce23dc019852b044204ec2dd85d1059516fe04284eb0b7e182e1d883c48b7f0eec1ca88e5052223d2263cdc90441021604284eb098e0ebc1e285bf128e0a9471a45bf898e0ebc042828b05ca0c3c18882fb062613ac1e285bf065e24244b488d5126e14ac01b813b197516fe27583c5049e24244b488d5126e14ac01b813b044216ec2e882c50472245c122860b00ca2492263c28b05ca131c4788e090c2e0a6414e890112a2226c29380330b7e088230bc8f11c120a6449e88f11c1238cc24d8499098e385c1ac821109d60f1413d832f010a0a2c172832311fa243c4b9850b048621dc486803f0c2e009430181390ba20b124b9c24f0492017c43b493d9c66126c24c84c711e2382470b8359042213ac1e2827b065e0214127828b05ca085412f8323053a21dc02f803f0492142c0128973115e24f409c8527006632ee1628cbb044138d6484825f12c938ce27583c711e1131e27584e90576043c042824f092e126427384c71c66084414c8e231c4e0f1c1e28341070609f42c9853b0b1e15a42b185170036004c04c88e111be094c43a4e339c12249649282b3118d38c60af81909c5f01941224885885e152a43bc87704c609744864877910a097c43b4e2d80be0922715c11500aa01e270bc4eb073a0f12478c2bb1c4d021604282bb1c45021670b80850516237c47888f49c53139c275838703f9389e71188ee9c4b0e041ab4dc99b92035a711c4e709d607fa478cdfd085e23c270fc58f0b25386e2688499093613ac1d38359078d385e2638e1b1c2e387a710c4c71c3f163c32c4e1b9c36385c268830b05320eaa70ec24306b1386e70b8e1312ad386627f82889c2f0ed432c4e1589d213ac095810e9c23139c275813503fd021604283af092e126424d84eb0912384415480849c2713ac1e24e11878a2282459c0570475229e2068540912738441e3489187020f1a042c891010a0a2c17284970932126c27584891c2a17142d18e13053a22cc45085271c2e224c1e3834906820c8c19288b3099e131c2a588ab087e10ac62a88a69c2f0a7470b82b51111385e27484eb0576043a709c4e909d6382445189250566384c4634e0989d638241e34e158516086c290852712e5384e093810e9c230e0c0fe4e0f87060702704ce0907892246042889109ce13ac46f8e0d826607fa702c56305a1021604282a1053e227a32cc4e70b250216153889f1c1a0a9c7028223045608a410684d1099e139c24d84eb098e1224181831d063607f40ff88b3028e334c04a808502520fbc05f88ab087e229c012842b0cb1383670284e7093613ac2448e0d061e) (q (ReplayFast.packedGroup 6 0x33542ab8e5892cf339c68d485d8d1a338c0aa85910fc2196c32f87330e121f940648e630f9e208e1d88b388fdb11f46ac8cd28fc305542c8868d19c61f5a399c1550d1a1644671875e8e23012c116470982aa1644051868d19c61c42346c1d70a7e0dec674422786ea0dec1be870883af05542c88733044e338c6c282bd098602540eb8d190292074c2618095188e1e520ebc4c3012a05540eb83b112e60f1c5a2468982be1fb213fc7cf1a121faa028c4c302ca0142113c1551b0a1ccc67186890f121a3461888371b722174684882307620e0c1668e010fc2024c4b38d31044e18f40af823d047e009464283ab04fe3942700c37b167136e662d84e3097a208c1ba8e590aae33c46694da189c611842c583991932333a6c2c7331b0a338c26180950f0236840c68cf10375368661888329b0b338c423473382aa16443994d2f8aae324a399c73319c6028c0ed80f718821cf2662c56105b1322e10982110749310e2b58cfa8e67338c051873294a3325c0124839808a05aa3eac383031a06e45288e008ea70f9421d42d18aca0b42374c05b00491b961bd836b0ea506162598d8482ab05540eb87d50dca164c0bc83871b4206141b5883d0ef61ba467786da8dd313041c38093038205d40ec4185878e2cea0bcc1d902f2061439346e58faa055441c8d2f1b72164c260895112d205246d08d030dca1bc437484b308dd20e641c837d1c9e0af43ea48398faa20e40ec8179057a393a41cc7d502aa0e042c98d2f098234c46dc896919b20fac59e8d030dd11f8e3cc878b07a61e42374c6f10dca0f4c37447d58fc639543f1883918621f5241cc5930fc6076467481850a7e20e472488408fdb072c64547e382aa310c1af837b06fa1c4c697818d0fda12a42c984c112a21d840a484c119b21f9c67c8dbf0d9e33b43f14c4382aa0764674848302f2076c07b84f118860e0c2c984c109f22cfc5a1895119b2132c0a4844b0f2e331442f4c4381ee1d14389853f0e6a310c39f4e5586f60dac3ea4d31811e058c0dc4cc5885e0742307c5f10c1d32c606a81d48c17011c05882a10c160a124a8c3831989227e21886fc904f14b41104825819e075240cc35d070231f2338c065021501461f18c5703da37b402841558b260554338882709ba028c22487208ce3164c33884dd0892044405187431a121c02338c11106ea05542e988628cdf124426c455b89ba25442bc4449898213e20acc4af0b09055e23e8cb119a505560aa81110b25055669881570d421a74417879901930dd472c81d90ab605fc0c181d303aa0554064415782b2112468488190ab219bc33881d902fe060c0e981d502ae032606485a090332094236c3d308d911263c589630ee5056622481590e8620bc3cc8179029e227a0acc44902b21dcc390815102f2227a0acc4a912ae15740ac8700889311244368e4910d11f460a4863688931f4472a855d03b6130c27c84cb01ee112441547d18fa2399461888189ccb12a40ac8e650ef51f466dc8e670fa20dec72c4e6786ea396238dc36b06ea0df438d4e6586d63992236c4a908d9399625485849cc70e141c187ce9cc314fc6744e559caa20c26a2c57d1a89397e1bd836b0fa5397662b81be9cb706341c281be9cb3076472bc4830b09360e1c28d829cab15744364e538ad2158c28b4e519c0a145a724ce4903b5393e68186ae99570b34449433d867a128a649c4b9195507760bc81dc8b5b0f3464945a78b5a169a726c37d1c9712dc2c24e4981ee310a723c36b0b09226e1d5889b075139161ff853a9c87159c2c74c39896e0cd461c82f1033d3906638835c9b3f13f46cf4e3f970a2f8c1768ae69977135425145138a16144c2bf8cba9c7b12a42384e3b801603ba71cc2711c1538de0c6835a8e1f016c08546ab8e1e01d43554d81809e360271ac3151c67012c1194e29815a042a710c14305c1386e2be83589c2f23c464185709c2b091412380690a6d384625c8cab1ab2223a05ec0bd05113646246848f06ad2306247848d06b223046c84e0f80b60262701ce03168515be27f850f0add382e29882a7098d38266068b8d04c227aa701cacf033626b26c4c29d1b110d2e1a6834b0945122624484d89c0323046754dfd87f210626eac27b1b21362605880ee81ff03fc6c44dc584f60ea26d7c5310465238627483f511c1364611e80249afb017c04e4d6589fe37526a4c20d0645347e62b81ba9a03002c006810a83bb03e40ee4ce983b2120c2c34cd18afa0fec4cd4ccb896e0df42c34cbb879a118c2514c97897a05846a44c8b85a62baa5b9c487092a06ea575c187028d2b6e2438495037929462468d909183084c10783588c7f124c23282e106b118f60c688c1038118e602d803d013918de26181bb037a025c1c545d3895233a227dc63d0c7e0092041c6390c6e0092040c5d309f500060408001010525ce0c68e0e92d3063404983850381259e1c38d8292cb062c04481ba92c712cc1e9855d08d9255e25b815319a1254624584f8929b13e4245848f089e135c0f4493d852637f249bc4b71a3d184e1758612924b0bdc7004921896e359248bc351078d2226297888890e309b4438490d80822942484c0b7050108761df8cca840b081410e48fd8422325a302c0350c09223e25c888e91e30c846e2447b897611ea38ac44d08960ff438a48e188c2) (ReplayFast.packedGroup 6 0x93c013804f0082287c76c826504de3b745958acf16aa3b3c7018b19041202a41e4805700fe169463d8595116604ec197899516693b761488ac5164a2ca458f8b0d0816393c0cd80570bca16ac03f4a1f849e287c51e8a3712ee09941378525147628ac518840b00ae066c6f5807e9d973b2c5194edb965a0a3c5b04ed591c60a3c4794ec996aa0a3c5924a5f94be2b126c3cb29051e2d72399c73316991cde39b828b1b0e0a3c14580f11479361e0788a2c8e6f1cdc76a828d1d911cde39b828b1d963b640208271121a3b04636831b06060c3c6c38291165a2c94302cac5163a2c7c23580350592181276cc9ad0522268245dc04111753b5657c829116111cde39b8ed505223b5e1468b089dab1cdc57c8ec985262caa763c42d02361b823c6ced90f191f562c08b2c8d531aa406980d50d4d1aa635480cf0df91cde3ea8d8100de3b2c76a8ec706360c3c0dc8ec905222d847018b55159e11ac37780d30e6d3b2603781b916562b145968b1f164a066c218846b0e6d3b1e3ea8ed500de3b5c2998ec91d8e09bc1c88d1909863b6c1488ac5165a2ca4592846b0862102c42b4edb96c22d547678acf08d6215c76cc0d30ddd3b5e7658e931d8d3b56765831d1da7162c2b947d585161f54765831d1da3162c1de4ecf96ba102c5aa47d58faa3b261458ec91d96012c18d822d04de361a764c04b05160a447648b2d063608b4594826f1d991f5614587d509c63b2c1de830f1d8f361c1488ec716593b362c08b1e9b0f2d846c38b5c9d972d34764c29116413b1e58f8ec58b022ca2761c28b01e13b0618e8dc298cb09e42938c650a9936960fc81d6987305f461c4087810e057c6d2493786fa01c449b819d1d7f34bc72b4ebd82fa34b26f7c04f1bdd3aee10181ff0312359a575c05b007a2baa237c15108dd3ae60a881d09d6f138c26c4eb5831207cc463408f811e06fa759c3a50752072c5d74eb186f634aa190c53106413abe109820f06a536fe28f8dbe96d73abc5b5825b19b93abe10a826119b93ab62ae8e3c9d5711941704ea9831207a2753c0b9021934f628782e298e7102c6394967830e259a5ffc133024e07a2573cae71a7a2ffa752cea505d60bd45be4ea5970a0bbc5f14ea3811202446e2c025190a3712437c1e510dd3a7e0d88e9e993f00b44598c9f18553a4e1378e929d430a944864e9f807e09cc0958e0e8a23144470a4e9d872e0b8274dc527052637e274cc18903ea231a378c171037d1bbe3788ce30ddd1bc62c886f0988b311428b4e9780d60922628c18b0112314261ac495090e30d243bcc570fd91b8e07180e900491b2e231846509a621da355c6ab0d9601dc03886e28d571aac3984b0b885610241ea48ef85da0bc458548ed91de23b42514511868a144274ac18d09863512749c2a5061e08ba748cc6b044135766ae83c697df0054006809c972f2fbc56b8b9705e22df25f7cbef15c20bbc5784bef85f20bb45f745538a9e154c1954e8f8276056a746c52b05f200dc10f4e8b8a42087a744c3311cfd345e128821e86d30da468b4ce5896a3392743c05b1bb507160e281e89d0b062c0f9810103d11536147854c8b3f04ec235815b0b3e157a741c30d18593a0600b801d021913be25784ee9cff31ec4594ca38a3e102c0008ca307a939f640b82390f9d38ce233846102e1347e25e81651a3d0c861908e329cf70154014811500f9229e28d88a69cf309cc0d980989cef02dc1444e75801a0432682c4bd1a092bae09180ad0132009438781c515d539ce5f78b9705ce2ffa738cbfd06622fb2697c1491a5d39be223844b07fa042a134c3171b5d027e02f8269013d2b5656a82f1171d39b629b84009a7f05040b448e19a7e238423285768b3307d40c48d5d0b312536082894d03ee132c266844f0b97127c0f44599831207d40f742678682099a063c3c90b92172c2ee85990b520f54063807c9cd7003c0068397053e0a1c28782e09c9f00a428d84311b7f102c1ea426784ce0912689c2db05ba005c284824c918b344c0e288c4929b07dc4a64c8f8396393a16cc57b05b1129e2538dbe8c73048c31c49658986259205ec543017932361a4839d191a323c1444d2d86e234b256fc46115bd179e01785e68a8b107c2a24e69816e19c2256c45709591b2e36580730fbd0f2e1e783cb08810db6233846505bd0686038836d034119be274841d0cde15e26dcc3871b71399621080be9cc7163c2b185170ad2163a6d6c4631b5939560438e5a9ca311942ba4e4f85ae2baa6a4c2131a9139260448c529c0310f423c858e9b73025c6294d9381ee361620e844a9aff11841aac4e906a90f961f2847c9a6312740364d1b8a820f542ee85fa99cf139421f4cdd94022e7c1298bc097030e1c69849738842038421f4967892a062c66e43fb87f6128a444c53f06ee161a42ec48d1afd1f8605980f28fab334c24084bb19051cce1478b208e1312f46c9847d07ca0092346c04b02e111c6293821a87d30134444427f86d60df437c41d7857a1a3438481d7096605542c887e119c6198413f83751cbe1f3c0428c5b059a0ec43f583e909ca163c2ab868911d211c40a48d210fa90fa62c887eb06be100c3f283d3168e320c5c083e884ff338c0aa85910d1a09fc61887d284ff338c3f081550b221ccc346870903ae12cc42e84e512ce074c13f8149097a)))) (q (q (ReplayFast.packedGroup 6 0x6077824b0522026c14580010816101c090800906f30c3c13782ab045a01044bb4009945226740048736859305c40b482af897a333a090c09b024200042038b048243000420580ef0242287c1578ea10b022692157cea1135d0486000840b080603bc125829105160c7415789af024228fa157c0010816100c1258291051616044d28a31024309c4020839880a711ac01c852505160b2423b83d8801304c44d44001800203bc12587cb07a20a2c1bc843d008e0aac705823106360c0c18784fd057e09dc29283d1079208240988127082a06e430282af02420924029870d134a2cfc5648b2f005e2c2c09d80088e1b160456889af0336098c386412182422c3a302ca990b022a3a1bcc29105160de415f8605056228aa302ca350c0a0acc507460587a238bc095834112ee105451c860514610de614580f10516011c11884fd05560c3c18d83d10262049c0dc841501e6005412487d508561f6c3978379134a096c58747d5962a0abc54a47cb8002092c148809b051628a42da871d85662a22302c2631c0d16d609382be8003092c148809b05160004013802f0f9616d4514899d0262366c1578a888b6b1f2c1488271055e1812090c5811635000638e80ef04960a4414587cd013616d438e87cb049e1494125829115ee09ac5aa8d1b14522a240568525051610a42158cbd0a822b0c2ff819b0b52048400045b5849e1494125829101360a2c15785b50bf617fc2ee85a907aa10a43e5805500fa044c3ea826501e228a23eac0f1145516d612785b48f9b09bc1328b0f145616040238ec116351f2e3e5899f04ca26723e5c26d04e22bda38ec2b104951816145899d12ee26140238cb48b6b14942a040ef8496026c1458aff1d96011c2da824f04de09c41328b39134e2d2c588802f0816015c1578a91015a049c07784291b7e176c2f28c7b0b5622cc1b8807e8b6b026c57f8ecb049608247058b4b169e16d45658525079218143ea85f18be2176a302c407169116d67058b4f0516011c5a5822d062a160459c424b96421c7458f8605164a16d404d8af905160c3c50f826f165a0c3c2928403045a0aac117800b001e012c0208a2d09fa140456289a108622ca423587d50bb631ec2e88d3f0f96096c586824b065e0cec3008b1c8f971f2c66087cc8e3b2c843028b250a4a16d4201809b15f21c7450f8ec516591f5601c8c908e3b207c18d8039158918163028b1f01362be4027828b1d8a2cb47608b208c0b026c57c804f051614cc11a830f164116d604d8af9051618144d0871d049e09941378b29161a2c7c5938b250a66013c11a87d505ca013c29983ef08d20fa41858ac5163a00ac0cd8e8f1d1216d2593c09b15f21c745948265161a18144d0805704de2c7c127828b005e102c5938581165a23c41858ac5163a066c03f8c999d121692593c09b15f21c741378b29163e287c3ea481f86360c745628b2d164e324238ecb2901362be4145871d009623c41168b2d062a3b3238ec6051342026c57c828b18da2c94205802f158a32647658a2d0862393c2ed8c7b1966003c5938b7b045e2cb4280846b0e3a207c69fc2f1163a0b7c197833b161a208602b825b0475207e410881f09c237ba38ecac513422c7c0dc819b05ee1c72593c31d164d32ce6368b25045a3b04593cb2d08d62c9a64ccc6d164a14940238e0b045a2cb42358c9116422c9e181830f163a0b2458f460581362be41458041121a22ec13885310a662cb459283991d9628b4181831b061e1812472c52908d60b221ccc131164d026e145828f052628b41cc89a10262026c39bc273057d0f0602e81a90131026e1478733042a2d5439b809b006e2b1418f8ece81371cdc172821516aa0a3c1cc89a1052628b42938733051623942dd85c518f617646c3825f0136100c2a0409b826200f464c83c10136329600a80ea878309b45868131007a03ac05780ad151a016411d832f06622c745918393196607a41e04c99826200f4593cbef01d5239610f825f16511cde1478293145a0e644d08131007a239476a828b01e203ac39b8a5f886e02ca39bc28f052628b41458399134204c4078803d01d61084399843909ca0ef223bc42901e10e6610a83991d9200b41478293145a149c6c38261081611dc52f84290e6d297e2058261005a149c68d44778226049c5468b2700aa37dc585439985161ccc1478ee1073211dc52f819b163e11e476d8e8d0b8a17646c388a7164d165e09d82ca88f30c4c768447785161ccc76a828f052628b477083990332012401688e50a4e0854652821f0b7617042cb847716aa3264596831f08f132662e8819919320c1458e855f08d205ac09c82ca993306640b4813902862c741b882c488ef0124188816d1a7e335c23b8c9887330a3c1498a2d009200b4293828b07322b1476e8ca5043e170c2d48ed900f13296399804911ca3b5414582e508f23b6c1778b1d02860ef41db817109c611cc0598da101e511e60248c5508f210dc21a8171028213621ccc28f052628b447285271daa1ccc1458edf05ca0bb417c8b1d165a14bc02483bd076e2fa41cc8ca49dbf0124016828b1dbe087a770c26116513b7e2e185a91db201e476ec1130092366c5468119164d3b6602a8a8d196b02b465a4ecf9db616046c34ec99d922c0a5aacafd051e2c7a50fc28b16f623c42988dc31b52) (ReplayFast.packedGroup 6 0x292c5cf89bd1746046c21786b983a61ae23f3c24f18fa2dac66e825f13751e762178e0913d630345c6846d881a37ea212c1e5078e0f14096886f03f607fc27a84c108da164418d83430f390c6e3f382bf0f3a0b640c6801b1446340424e89170afa0d346b48447084a1c3c08581bf003205c418d851704560c923f3c2b90f3a127448b834d1ad2111c65484d7084a0eac38783bd0636396a3cec063013511b60f2812d03fe16440f2812d10de07ec545855701ee1f9c23681db0f8511b60ed84a90b0a0dec236879c8f470ae43d0479d8f3a0ae43d147e783ca04b4680886f03f607fc5458d8b09ea30fc54a87e7057202d254aca9510ae12cc7584a9590b212a47584a8b89862a2a031c4e909a6018a4b5c43112d5026e223809b088919d6217896c804319d42d0401b803600840854a8d924a0e4c3b54a8b9b2a311c212870e94bf130c6d14a3b88123b1a18dc31b075e09d415f444589d2124422284d8869713a41a584d3088d28e61728b97124a0ce41c5492595ce249456b82f515e1288e00b801d0215081621882048bd3288c20485df8bbe17a422c4a378692344a51ac14302d50f5e20583d6945b00bc6514a2b89ca19ba102c03b0409289e0148e2a90230a7c408446f895611ba511c5251615288609a8e788a9b149c2a6463f88ce18fa2cbc2f10b2d287e2118d94813f010404f49f9860639aa4c2cc7d0a0e32a24bbc4e51cc51c262708708926f3abc4fc40c38792030a45ec4e31c010d961b28c38911312cc444463f892a18fa45bc57b198921762718e42903f00f46cd407f833601fa102c52d1aaa081240ac04b062a08b2409cb8b04b62d921f2c4e107c92046187822f045a13fc0068286901b288c51382eb14412026261809103751a5e17686969007052469442c78bee175c16348019d76375a3fec09518a51fe60688eb88feb2a2c1588a8c8fb715ac0b447d58a7e01d450047cd83ee04423b5c76b15a60bac1778ad48f970ac454547c99d4a39ca34bc2f3165d1a4e34b8ce30b221a4a23ec4bd08f91e9e27581c91b59140e26d85028ed72b4c45e82e905da2e3a399c73315fd1526293854918d637fa39bca4514a60a3c53644998932124c2a182810e3f0e6c26c471d854a0c7238cc4e3199d1c36025831b04591b4e14c88ba8c23002c73a460f815a38ec6ed460582ce33d22fcc3a7050a143c16f44b582fa01cc25a8d628b6b106420a83df0b5911262c880b588921c642fc85b5102602d43fc87fd198e0efc0fb876b0da6183c1de82cd0c220e0467e86050af22032308c5b5102602d43fc87fd198e07dc369876b08921c641be87c700e224dc40881510339183e05a87f90ffa1dac0e483bf08921c641d382cd0fea180e0a781d286e3135c21c40b586e202d22dac4490c210dc622487190c0616d4224871906e2180e258881286e31b4c3b584490e320dc40be8ce50f92200c40884bf09b634b22afc60f0abd11262c98603089207d43d38d030da51c0e26081f519b1112630184c119b220240aa86d308a61122308c4b10e31180e67188131b4a1e9c2dac94d1019112636984f909ba20243b580f11a4905562da81550c06112426f876a8c07352c30185910da6181667788088c07200426584df1b2a20322dac591100505560aa85910ed505562c881110b6a05542fcc0a30f4d05560aa87028b6b1c6440887fd198e35ec3fc459f893a111a2cdcded1b850eb62cd8e6c8387070c1d64595815a39ba291c4e5187d11de2a88e8287b32c5c12f8af6863b0c745bd4399805e36fa1bcc03f02dd092e02683ea834305f40d041e789c235fa07fc0ff0e2903be217893c816b30c43d3409b83ce02d4004ce6f021d000604d824b052200245148001024e1c72000c09b04960a440048a2900022c0c02488df11ba0a2c0788a5f01d50026004800104960a44145837901de28dc59e80471d822d5c2c08b5281df0de4004824b009e0a2c76080ef16b22cfc2c08b5a81df0a2c63682650a6622ec02782350606093c760861101de2b345af8b3313562d0458b819b0056148c74480570c06169403c807f08a6151a077c28b18da14cc45d804f046a0c0c1728ec10c220a443e6824f01de26942c089ae81df103402b88a70bf217fc63d85d10b5208ec07783310b2e2b22077cb2f01de2b1a1bcc00900020a2c7658b47167214cc63688bb1b52093c13289a716962c4402b8b49081a229c2fc85ff18f616a411d833116620c2456580ef833600ac03f40098002092c148809b0516002457f8b4704de31b2004c00901de28dc6268c6c81df0c3c6d482ab0a66313a004ca2905662a2400482b115ed002613585b48003092c148809b01de00040048b07061e09bc1558a3a8013000404d8009160d048610480ab00aa1652004c009005e01bc00080ef0a4a092c148828b14762d040238ec10242184418d85010556093c1328b1706f22ccc198839902da335c234842907b239fc2ed4399962e2d04599833116be0bac03783d1116e18f440a840916b10de60a18c2d1c4205a41c9885d1c6d048614580471d822d7c5a0802f00de0f4456681b903360bdc235805316660c0c38f8c810901014e292859e80130004077824b0522026c1458009024226ac145804114762d047608ea102622d7c18d8303159a014c59941218002026c583400986f228a44ce827310e9)) (q (ReplayFast.packedGroup 6 0x31b4493846b014a21e40158491090e102c20b815d0332081444a8047045a24b417282fd00a6246a102c4610ffe134c26480c1040a10ec42b420581aa1e1a0aec491090e029420b8879124e102c269846109921aac4718133112a24a421d842d10ad029600288f900b2029448e800511f222ec2988204814b001447c80a5121a0c3c48f40a5800a23e402cc2a5123d0016002815d119d00164718037125614840528005123a06cc13981350142100c11b891304aa376402c4237814a04d4002891d036609cc0508491090e109402184128337148412a854082bb029401f834a814b24ac43c802d0a420984052805980b20a2c2b78c2a80b3057402c887904c224aa02cc15d049e0164002891d0992121c2c8892b09f209540d9831b1226010c212415d82ba0c14002891d125a247c18383bd0b760c4417d85d1119e165c48d415d8b220166182852b063e118c43c802d00b224ac0cd815c80b30c7c3e38379112a118c43c802d060a14ac11b821f0b8a176402c892a88c70c7c002891d04e61f1c1bc887511290de6149892c863f164c18285570992163c4968305000a24742698461099224ac12a8261122621e41bc88cf063e00f40218895124e1104149846b0862201218fc005123a017c18f442588c6119c107805f004a13542698871013204ac05f437988c2119c18881b106f10c7e51088e28637249c496892b09a6124426484871252104c21c840708562162183c005123a3a3474d88cf112a0c440224305925e001448e8479123d0b160998202846f0b9417c8045119d066e002891d08c20b9417782f91236233c1b6838502d90016002891e82bb3a2c052c5c50bb201662a0840d12510016002815d046d00164718005122602940cd88bf055204cc0788429119e00dc02c82bf049e09b443c892b1d16170c49485eb081a046422c419b855204cc07884c900ca376c6cd8049187d029611b8059112a00cc052887904ba24ac74585c30b520574467819b144e22fc471800712450576162892a814b029412f892a814b225447180a5119e0c1c495803300b2148474585c10b8a16dc2d1892d05260c142a5837d01a20572183c8e3026a225423086ef125624b4182c03300b23a2c2e285d90b46148423082930a82152c201858108520f4c4978d9d124d0b1618f85de846f11847698205925e01e62c0892a80b30b9417982f505ce233c497891b1256097c022889508ce3224183892700b221e2022c0451c650166496892b08160a4c102400586be08dc491800505ca0b9c244863f123e0e4c48d40058ade0014198891b12461194197846705c60e4c48f400580f222542a485bb0ba231ec128823b1166001402c8879117e109410982c5123501e62a4859f124e170c2dd85d112460c1403c430788c2119c01f830d02e10c1648f88e30bc60294467831b060e0c14497431b92360cc4300430788ca119c1c9830705c10c16294842d125102962308467007e0c6a03cc5490b3e249c01d85c30b5216ec2e8892304a2118443c80570bd2029403c88cf0332247c0b6831f060a24bc309891a8bd3045445f800711c5167e2cf889504a224a42f48043009a21e44678057023602922f4c5c50bb2134c23084c912561504201843f07d5167e2e285d904a2167c49545df8b0224ba2cfc4610092150420185811b1624ba2a4c5490adf149c49645499a2e009c016803710f2233c1a5c34b11c5122617282e706da246a212c03d08c6119c05686e886971184233831b835605aa13cc46108ce20e2110c8d30336220205cc48709110296129802d05e6066c4878d1680c7177c1ea401b823210ac2f4400783ca04b44378d0103f607fc26084f515160f141e3818d065e001c14582bf196a16441c28d4300360c6c2b9856f059a32a403181bf0e1e09b405c859f06b1018e14588f1063e295200dc28b196a04b40ff81fb1c2206ac0b386c11c2e0ef433880b714a9001e0f2812d03f60f1c0c6886f03fe2a2c27a84c1003634042128cd10b2209e42f780a50006001c6a1870f0ce2042c7378e110032019c2118063035a059c1a5857b0a2e1464360879d0442155c35c42219a023844360814901ee152448b8375044216ec2e882c51386076c3cd479d99060c8466746c18572385c13a427983ca04b40fd886f03fe109454584f51a02164413c85570bde350c70881670d733404708814903a61dcc733874e8bdf34040568e6f083a03b213cc12d03ca07fc2c883c703f60634437842519a22a2c27a8c930ae234140a481ab035a09e40568df1083a39ba13ccd431a020fb4641851904f215262a48a6912f6291453585cf805a09842068dd9185515262a48b89136a2e2c3ce840d10b115262a489eb13ce27a421788590a7e24f22a4c5490f3a046c35c454998163024236c2610a9109e607b891708da160417a85ef006608842dd85cf0d821f9c5008c9f04f22f047348bdc8d830bd401982210b8a168c2c0898302361b024c1c885140d1b060ed86c08bdf16044c08a8304ba1522236c5ef137e11b44c18a8504ba28166ff840d1bb111b62178a0b1852097423649bf8fce28145408df9193e16ec5e185cf0ce209e405b8bde8bdf1ae42f787e7150224f461345ef937e260c5428a8704ba10342f749bf8236282c504825f1279245e48b8581137e29345d08ba50236103421786e0922f) (q (ReplayFast.packedGroup 6 0x194c1e8858509661edc1ed85830f76034465885e108650c4e08181f5121a0c4c36b891f0d890c4e681841b020607d43d583130f5e06341ba84db0972074c2c287bf029212cc4478c93063a1edc297854f11c10c4e08181f503a60524649855719de246c723423d89b634142b2856d02ce12e42738461031a0e0c1668313046e34e420b8c5700be32120e8c2cd09b612e42738461190a08f40f38c45069e386a081c10303a21cb405187b283a3040c0fb872d0dbe12dc1be862b0b0a155c64981491b6e0ae43ec4103863e0744081837d0146195c32982e508d2354c19a8e4c82070c7c08184db0972074c0a487a70912248a315c6a11a5e3932081c1f703a212dc1be862b0cf21b6c33d85851082155c0818c930c5f20f4316c14919f118ae0e884db09723af20e8c1d103f618ac1bd82bd0e2518ae0e8891d0e0d07460fb86af0c5e0c7c26d84b903a20d7c1b5837b0e4e1c4c491856d091232ac48b41d183ee1abc0e4862b0c5a1cfc0f3873b01a207444128149111e324c1e88557086617842c1423d859a0e041a9823f047a321462249238392136c25c84e708c20b340ca83bf06260b4420b47358dbe33bc425431f863e1cd405186030f551cd618f8721123e1c1a18fc31f0837155c6788c92863f07dc20d831f1c961cec67786ae883733c418f8c9308361cd218fc375063d15ee24e857b1ad51cd62ab8e4d0b0a12cc39a410383ce072408181fa882f243c2be8416846f063411b491f86ea24760e98ebf03b1246e3dd84b308361eda189ceaf0626322a48bc1490d411d4e16980ca86270c441898c928a2b0584647410389b6118420e85150206072c070875319090fee274857d07f511ee50f847b0a2d244e5e382b31569243e0e18516921b07e408843e582ca0f9247dce811879157e2af84f891f33a1446048e389ba10fa460c1f9031233244a686931181233e1c08caa918333ac01281630ffd1d0e3a18324917f09f413d8517004a15f470e48b38126396a416c3af105922ae06a86e6912b0a4c5194893820a3ad243cc74106b1215e0b183b504520cb2421c43d087e0f746b6482d8446224c3a1cd1d06451d0625185371d2d1ca641284488d43215c224469d88d610ca047c163011d18fe31f8b108803005c0c384008abf13340f443f3838e042401241dd896a0fcc2af81fd03ba12c43e0455f87e6164405187c287e70fcc25ac74319c61d021f9c4b50e52157c1f986ef03421a721f9c3f30d3b180c25885979086087441643f382fa12dc2588867020a12141f9844c8abf164425ac4b706fa1a7435086030b0e161419ac51d0abd068625b837d02fa12d419a858519960da40d0851d10f2165a394c8950e511d0e2c88742912b22542588850912b1644429481990c236522bcc2cd083a15e45b6849d103233f243ccde90bad21d6038811c90df364c0ed40fd83e625a42458d83070a024c0c68cc91702057c07e88c1004a0d24080806c90c71114251486189ae0e9a42cc1f3198d03961d98d0681c303840724857819e073a41cc83919c621822e1c0950b8507760eb81dd0ddd20e62c88862900b307c5c9829314e90eb612a89c4869f0d3c1a883ac8fff13040fa81890375145626e8354888b019c24884d9088a3a9a282c5050a2a15d239bc29113d5185630a844c8b3f167c5e78737051a2e322e5c1050896113426b85ca8fcf13341d547c78a9e15fa3cec0571ba11e6e245848d0a750f3e1e7879a8aab0b4c63f43cd879a0f3c2238692850f02c4143455385aa158c2a985548f370f3422786928f0f118475b459b897a166a38cc00116551bc620e8b6c8b37138c69d859b0e31120627184808ceb19d44fc82348dd304346ed842111551b0600e800f01d51ae60068ae48d570bac47d467589fe14046a782868ce30be45c34357892a124c1ab42dd808208b216dc2dd05b6143c00e828687b319c41ec8b0e8ce319c45a08251160d19c612a825915f918fe5d5825504b62672309c99d04aa267a2f7c0710df517a629b8e2c8bc72ce459882e705d60ba45a78aff06422b2a2efcb3915fe0bcc56545d1831639222e1c4c3188d16ee1428dab0506073426c45a58b4a16ec5ba8291149116ee149828f14ad169653d8b9d051a2f6a2cfc73705220a4c5b8408f870e023a292c30b1b5d0f56292803507a915be05b810c8a9314841308c2a8a57049c6ed4529800228f476b8b2a891315b466944799bc205b2182c305138d118e11f835a887700346ad4425831a0eb41ae44178a6e0d721bcc7c9035a2e5a1a5c00f01390c7e1be8720860b0c145dc41578972055a18ec4bd02ad07ae0c481f503d50c6e0328ddc860f2ff42f08bfa860b09845b342fb88ce3aaa03cc07912d625ba11dc5271d22152a11bc383037d081624984951c4905764ad89430b022582052c0a512e104a646d897508d625b2052c9750b02253a03fc58112b501e6216867480b304a4707402b88c2119c24a84870de1001600288f900b2001447c807900560c7448f402b814a21e400288f900f223c4467802b049e09941378913123a24ac02b815d124e102c03f85a518f608ec1978331132a246a0aec057000a23e447888cf005611842dc8d3b08060c2c03f8c99123501e600288f9125e0574102826f00f1081600288f9125e205403cc0791239057649588cf000a23e403c891d04de) (ReplayFast.packedGroup 6 0xea413e824a811b27f461b808c839f021c0e480b50312073c10586650cd21fcc3688d0903e633240498e85011a203a105c2b9039f02d41058373076602d41c58087039e0aec30d861f060d082e04380c38de6224c43540b5810e082c06180b5043a108c1bd87fb05721f5a0d1c15f059e032a05ac0c30416068c05a408f8706062434482cd075e0efc6c88353074a023c6ea41a3810e21540e483af0345108e061820b0706021c0768c5b043a21443fd867f0cfa1a0425483b50b0a161c42685571a4e215c71885e118022d0c0f283e48417021c105837506f61fcc15c87ce84970624275824a8417021c07684b30416108c076420b8186021c0768373041612ce40d8d09109a21440ea8cef09c603046a188488417331c1d983bf17ea07540d989ed02363042061c0870416030c1b5832785721fda061c32701da316c04384b30cc6199c3fd880f0392202c0618a2b100d12ce15c820b864e0b940438e5f027a0dcc62d83b509661f5c10588328967021c09e8e5f039212cc3e98597095220fc6958585106e155c6ca84cb0b1d12ce043820b0cbe196c3f487eb1456030c3f2420b830a342c11c84830302395c19985870aae147410582cb0b1e175c26585f70d163654348413d9cbe1fbc42286a30d4a342c11c813c864f021c19384b305721fea259c4b3064e108e0e4808719de0ae440384e50cde202a193c087039e12cc1b985030ba60754677832701820ecc428884909c6350c2114503839e19b433588170f9e39f4685813d9a1a04f472b85870bae14742fb43278716021c0e781d5064e045c5fc44b3810e20c442a8d0919de0724435886d03ce2192211c0871099014e01c8052811b0234528441b819e22aa078c0f109c22b7a1e9c1ab07b10c9e5fa8b3903ca2ad2125c4bd09c6217420d41cf86ea0dac40b41c785720e2a0bcc087038e05e40fe81d719c61c120bcc17919c6071c043873d196204146c2873882f305e40438ce30e2d071e671808702f21c5c41286ac82f3338c0bc80870e5505e66718179010e07f438281d71a061ab20cfc3b319f505e667182bb010e0724356873d0e8a28ac677873881db021c2c940d18e460f4c392409b9ac2092c3ff40878b22021c04d8da501461cfc15d80b5196221bc39d409b813603b436f409b81360dec04380a301a2108c07686af0dae1b3c260818d0d12023c376862503b603dc1f240fb883a36142ca88e28137021c04d8d030dbd026e043809b0146108c07686af0dae188c31386250d121bb40ec8e5902fe060c2ac81db01ee03ec2d0802707c9026e04d86ef01db340c04340d1810e03446d2817881a3021c0688d030db5034661880868187034425485850b0e178434e8cf8810f030c04381f917621304211809b09f203b43e187ab0f76067c0c6838312a233b40a484a70f6d067e061808703f2130427c80ed08461eac15e87a106f6132427383c70f5e385411c89cd177a14fc5da87b706221862076c4cd0982108c4a681eb1d0a1a4c0768d35103a0e0c34a88c481db253421183c310561a2434a88c0810f030c2608423033e021c36287ab01da33644a8862d0f7503b621180c3033e021c3d586c50f660b341c1809b0f8603b41bd87a1095220b439440ed88461eac36287b3059a030c1c1809b0f8612a42c285870f7e155c39483af119e0c9c3d081ab0a7e31243db4087898207d466c81f51a6a0634260842301da0d7c1bd81c1037a00fc42787d90d0a1a1c043881c81db063436f881d1096213c1c1895101a2071c0b180ed1461067e06184230136067c3e186c50ca6195c3d784a906d61ca42c285590bee175c09e82390f45067e26081f519b206240e7819f0e69073e1af836b037a18bc36d419f9a66166426081f519b2067c254809b03a605243ff858500b611ac0e784f9099636545b68d61049a2d1c589839505622c920e7c6ed19de217a0cfc0f70982139c0c4851303ea108c04d86ef10721a7c41780d110a621a434483f3023a058c0cf40c38186026c0ee84890e0e253439f40c38186073a24cc2b90721030e04d81dd09121abc0618706891305440e940c3832a026c0ee8423018633fc1df81d302a233bc390873f0af21cea0e7c09b03ba122424c81cf03421c1a24cc09b03ba073c06181a103aa072439f80d10e76137433744898d5e35ec36d40c38e5a1a0c061446f82a238f20e7c7270cee030a0cfc06f0ffd030e1be81510952067c0bb817b1c7a354c2ac81cf08de067420580c28847026c2118d0903ba36943778d030847108c04d8d090dde16443e1894d10d110ce04a84188847108c04d8d0919de20e2211c09b09ba34240ee84c109f216440fa87c28837145c2be88628137164404d43e5879a1c521ebc3b10aa50f5628d854a803700bc00d43d18a3e0f5a1a7c25b114d0cd60168548863f10c41ea43138246207a133c06504cd08f625e83e4846f322c75140c78052031a0e8c4990509059e24d8966820701bc5b5409b8222040c48681d10dbe0c4c081868903ea24340e886c50c4a136c68285650ada059c28184b90dda30c436d818d046e08f46688c570a2e108c04d871483a3340c0e8431d8afa15ea0e8c10303ea1ecc081831302ce223c26d8d050aae07d418e865509b634142b2856d02ce140c25c835f06d60dec3d787a1031a08dc46a808f1caa074443b431d8cae))))) (q (q (q (ReplayFast.packedGroup 6 0x976141825d04be27ca141cbfb04c2278a13ec25904aa2e12105c20b0609092e55d8a1505262a7a00ac245048e005430b423997260a3c5eb420b8416095412d89b684532a7c1478aac84172e4c4f982531771079e5dc8b6704be2eb20edcc1d17220a4c53941d997aa0a3c5c841d58ec208e43bd4145814e04540a241d385160a0a0e7cbeb17220bb457641a3808219620cfc02900f9060e4b0895908d6234a06fc40307d9036e14e8db08007146c1ea80df0c12000c2d880da81b300a40538e7b0b4e03620c0c1b3040505fe0168dc9066905f6032856e82f30d1c251415189fa09220a6cdeb1cf5037e06f8c750a95051628d843118e504f635986f500e61d5a082c0a7022a035a07cc0f90d7504060a284d881ff13040c48d3681fb00045a640ed969a225457f40cf94c62e141498bfc819316ec52a408f945228fc29482ef072e28ba046cb9505ce2fb2043c1431be902062be835c804300840518ce3010e023401081990102023c24483b10201021e04387c5011b338c04640b58afa118a046c08101920234010837d010e12dc0cc80b50912074c2c28855109a07740a48557020a1134271848b19a5032607683b1027902066718080811f021c3d8408d811a0322040c021010e020430187a88103020407e8cff010e00840cc8d15198d0236671808d01460082046c2bb011a021c361808d010e033c0768021096e0df40cc85850f62155c04780e503ba1fe43dc40cf99c603b407e83b3010e00840cc808d03fa0df406785570b1e138c0ee816d02a2126456440cf9c9a0082046cce301da0234067821d01fd04f601081990912040662181dc81ff021c01080ed076a12dc1be81990b0a21342ab8c430b1e077426582b91b2a03fa067cce3010e00840cc808d019e03f601080870c06206a067ccc70576080a047c56b033d023667180ed011e0ed40108199010e033c4198c4303ba0544237855701ca023441d84cb094e20fc6ca8836819f00841da8199188635ec0ee408f804212c4040c08f049e008404380cf004212dc1be817d1c9a0da40a683370102248424281a10a3a10143ce408f804212c40108087011e033e3018816811f0df40be83651a161f3a040c36b0b0d00866718021057a008404380810572023a064c0870ff50206040808703fe00840bc80c9019e040416680fd07620e1c0e98149037209c4191410182020dac04380210db2209419341018102021c0ff802102f203241c38b3b078a05e4064808700420e1c04081ff1046164a064c021057a03241ba80cf010e340c36a40c982f2032406740ff89520402010c08700420dec3eb8cf1010e00841bd80cf0cba04f40bc80ed1cbe316c0bf86610fd20b341d88689031a0d7c3fe83230b72148c3f28cb106e608a407f417f810e340c366402182f2033c09e80ed1862020404381d903a639640ba848302fe060c0a4855703b6161c0ea851d0062029c0108383030207fc3fe8cdf020106061c189511672130c1d88100827b033c0bc8087027a0326064808703b2074c72c848302fe060c0a4855703b6161c0ea851d0062029c23f81811a1219b433585a083031a6434d85a0804319cc01040c9810e1a8c35288311a12074c72c886d0292155c25e80c919aa219209ec37506f61f3a07ec0871a061bca067c08701021ec409e808701021f140c087a9076203f40bc8385059a1a2462d87c1019e12a404386510c9a1ef43a1822501fd033e0438081027a1b0c0ea80cf05721e920c0c0fd02f204f41c28087010234243e084bd030207fc6788cf6830333c4459413d810e02043d8808701021e7c3e2817901fa0cbc09e87a907060b341d8837b0c9e192c5f18bfd17f6146c163413d810e02043e2817901fa0634328864d1a121f0423084bd116e22243de87b507f611ea07ec087010203f415c87a5104a0af436140fd810e020407680fd0f62021c3d6879f04720f1c1d88bb50f7a38bc30a40fd810e02043cf87ad06d60f1c0bc87a9071634244e68947128a03f43e04101908e3ac43eb40fd897a3852040cce30101030e27285231af2350c6c6858e811b0ecc2c7408182f2020404680b510b209f205ac28b010e030c047cdf303a902360c4808f078604f40f98cc9016a369c0f78101020a021c07e808c827b023c412824a811f021c0c481c9011e1a2406181f31992224c05a8e8501fb03f45c0868f004903f63f4883f0d1e0614012885b02c62022061c1c9010e32c441286e70de628ac375408f8392062404781f31992224c05a8e85011b021c414868f1a120234433408f810e072441286d51a121bac37781e708360752040c179010e073c040808f016a082c0f981891992068c09e801901f902d63498105079d023e0438179016a073c04086dd0706062427582cd19fe21641df8d391b220d5c36886210c3a14dc0478c7c81030c1c0e7868903920624043808103e633244498e850d26030c09ecb81004a0adc33240c3810e02d409e8373018504f615d8081810202d404382b90da1020605a8087039e1b64366823906d6187c30d82e5027a316c37784a91a160ccc6708181059614f40404307816a092c13ec1f3010e172c426424b810e1b720e7c087039e02d436e80870ff60adc105c0870b260aec1b941cf816a021c0e481cf19fe21641df86d10daa188430e8d0901861bbc1d98461116e) (ReplayFast.packedGroup 6 0xee610888be87630f2c42143af83ba25da1b7c1dd11350ca623384008623096c3ce4303892e111216cc0210dc90a6e1b78d1083bb05dc0018ce300420ec43c0419d87ce12020cac00116a105ee010877882ef000c2c9411f80421d3206ec2111b662752066c4bb0e8101d627e8dc680e301c409e80750df501c60cc807102790316010874e80e707743cc400380061644010804d0e9e369419a8700800708142c88021023e1afc38083350342072406e877b09ee13d41df819500e6164408f80210e021afc19a820503421dec67f80f7077e0df43238643000601bc17283af059a1124643819d023a05dc0bd80c5019a16742ea860117ca0e0415f411f840a164401086bf023e1dec69a8302823f00842c8836b023e1dcc618874f03ea04442e98798823f00842c886bf0c921914102800300de0ebc344844918621d3c0fa81890e063a643c880f701a6047c3cb845307e602443c542058b2207de010878283d700843a541c780421ad20bfc0210d6105d601086b681c3038421e415791de2cdc17c8afa82ab26945188115151d041621080e311c5037601081a10f06331c3bd407380421dcc324864506fa12dc27385850aae157416c879902ae11846f185710292105c1f0819d00e61e2a00dc17512f5000e0018591003604b40aa404d929a00c601087968037008400180f70b22006c0cc8443009a0c3c0bf83bb05160ae414d810500e236dc43a89ad135626a44d08031085e02a406e417f998e07da026c591003606642218003079a139c00384f709ea077c0f1804d05720a94010830f02fe0ebc3c1417f86fa12dc2c2819907220df401087610ee619c46db404d87760ef415f837d096e00842c28557061e06840bf82cd07020b641028c4b1a7233f405a890f04ca106427f8535065232a40a4804d033a32d4039859f0ec5006e2c8845b003613040c487ff03ea13e40e084cd062207ac1dc83bd077e071a0bac73713a1000e00182b9057a16441dd81751d32116e18780210607340c3a741758606110c463848f02ea127c20c80d7061e006c1be8ce48887006c19ac02101461d3a181c1fb19fe0c3c14ac01b03ef06840bfc0210ef5006e0108700800700842c8800300360a5427b83030ec2139c15f82a905360a940bf844d093e1274248874103ed05fe010817f140226344c081170d750c0e010801b09ce1d8420c8491093a127c15f874105360a940fb4295820a006c14a8302861f008435f430382fe26aa14ac11109ce105425f84191a96127c24e84911b020afc3a0829b03ef07dc053c0a7131907de15982b51381029e4c48255130d006e15d801b0e3a1c346368443082a0ef41878303014e05fc08240a7940e265c4ff8a0913d2277401c842b11c9006e15d83bb014e006c08240a78576281c4de80a7026611241498980814f0084053879680370aec00d817f8a7e035a053c44d0896122c26584f88037139c25f8dcb093e12742488741014e04cc00d8448814f231c09b401b8036095415a8986803725e44d88293139d000e2c88003014e31b420a83bd020a0c3c0bf837b18122adc606801b180905fe13183bd061e035c206840b1805035e010878a814f000c15f80d70006164427383bb02aa04cc27a80a7089105560108137129a1e5a09bc02103ae1d3a06bc59101ae0416010876081af000c15f826104c6000c06b810315462e241598b7717320d0400a40d784c2098c12d8003081a035c273810515362a74260838f06822a8206bc59109ce0acc09b81f709ea035c1dd413782aa04dc0608294814f05fc15980a7154905fe19a845b05262f844b8817e88b722b40bf8a5a866b242c5bc817f9b561c7a082c8b915362a7470a8347068a1d0206bc0d71b560e541cd890709b1035e5b88b6311222dd2053ca1905262b02001c2a505360aa415d828b004213b400182b3004213b4053810501ae284422d8a1881af00a405480d70b5e16cc63485a30bda05fc5608aa50a4e22120bfc335081a2a9c217845e820b285c5518abd015205fa053c0a70236284450c8a1b04c2146c50240a7957e2a8c2368abc800712a400180a7020a290452d845b84c210342534105805204142d985ed08ba116c206842f17c1029e5bb8bdd014e2962001cab315622abc509842f000512a62548a590232284a254c11502362aba253c6c718821b22242c305090905e61a2817889430acc5e9428d851a25f21e8c02f07a1029e053817e89330084320448985e62fe2091c1231d0d121660d89f108163052146c9d3051a26da0e2c18f0389120e24a81be88f713f427f887f049111be0fe8b4c8347010402f81a31d2a0272231c00b19490a1614582848847128469842a181620a846da4405854e36d2030c05d00c104be0978b4c81d70a2c0754371899a0dc20cfc057033d0f564d38a3302362d221e7cc6f0ad636021dac22f045a13fc6de4369899a363a1b2c18903e10d5e0ff80fc866f07fc39942218442250a199c131007a35f2193c3f91bb508d60998732846714cc0278233057208d20f3c1e704fa2fec1288b9282a3002c0a840dd81ba0f52183c0650a550c161828c17081a27ba182c407081227ca11cc239183d0b2e09880a0858f13f42ba42b7936e27d414789d285070a0c5be82e915ad0a0e17382f315c109f613e81e683b3076460e425d84ba2e4c4db82631709)) (q (ReplayFast.packedGroup 6 0xa2c63344f18516318a277c28b0be912ce145899489630a2c61742a5854a07321d9c3b303990a9e15381cc85530aa40e640e981d2073214fc29f03990a6614c81cc853b0a740e640e381c60732111c223039908be145822e84630a2c118422d851608b215fc28b057d0a06145828085770aec0e642b985720732079c28b01e508ae11581cc877b0a2c1de43b785160eda073c0e7039912ae6b780450d72138405944978262343a22fcbfd0b02307a22ec48b093e127443c43cd879a1b8a083c3cd020d11461e684f481bb0f3406e4449879a3112213c3cd1ca510961e68d5e846f0f3411b4167879a059a200c3cd15d50ebe1e683ae87f70f343844197879a065a1dcc3cd19090de61e6893686e70f3428b4025879a00921b0c5e319b611dc2ef431d890e12540e042f584c22bf2070c3cd01c10b9e0108748855b0ab434b84b0855b2b1c56482e7158506360c688ff12a60bbc498418d831a1aac488418d85ce0bd44a0410185f60402078c2a718d9020e1538265098d008e0ee86748023338c008401f804218c2008c49900420044318801f014618a200fc0210c6203c4001820d04260dd472c85570319004607880210006008c008801f00320ab4041845f0c750ab61b0832f00060834011801104260ab40fa8169071a38fa156c111000608340118011042605c42828b9681cb03940e642a3879a08446d9427b895613c211ec2ad14aa07320f0c58b1ba507360108ce308921da20cec40f0822128a0c6c3791b75051e010878e81e3008431a40c986860cfc1d240b5804218ca009c013031a12f4230850b0a1a15f40648d4509a203c428a80b5070a051c1d9816104f60094121819c82c30ea419c83aa828f0fdc0a340b581920fdc05a83f3028e08fc04b8274816b03c400980c908c212f40c68d450a2a02d4268857d0a16142427e81e10692067205ac3f70afa142c0c680b506b6090c0a383b309e9051e20082be81e303241fb840108c212f40c68d4509d60f1471340c98a12316c06480f1028e05840e682e1069613bc64b41cd847a07340a38c5b09c603c429a857d0a1a142c009818d097a118428a82a306920e740ce82ad094602cc4ed42a38afa142c27a824307fe06742514161847a07342be850b0026063425e846109d6128c1ff81610a2a0efc27a41618026063423084bd0afa13ac25183ff019203c404e814718b60fec2848e2105c205840df423d81e2032415f41cd81e2032415f8003028e316c07880c9097a11840c683fb0a120ecc71082e108fe0d2c64b84b303fe058619c88fa828f03240c6857d028e118425e83fb084a125c27584ef11d9051e07880c9057e12f4230818d0afa143428584fd0026138c0a383b305520f1427584a307fe162c23f82af02c211746534147847a0d042be850d0a16004c0c684bd08c2067425183ff028e321469183c4828f004c0c68461097a15f411e8341033a128c1ff850d0a16051c01281cd078a14342858013031a118425e857d09460ffc01280f118b6138c29a82a301660ab2151c5070026063425e84e3053a39dc05e8ce703d206b43f6423d81e203242be850b0a1213f4009818d097a11841ac853709a2384c15f814703c30ecc1dc83aa81e30ae407883850afa063411f8359016a0e4c1db40f181920e142be818d047e0d6405a8c5b1aa212f423083fb033a0fcc25e80f114aa00843b3419d892e14ea064c2bd03c2316c2718535031a12f423083fb0afa141c00980c90fda067411e849709c6118415d85bb14aa0dcc3b3423d831a128c2678ce6833b04cc0988d18819305840f08c5b09c614d4283801308c20aec2c8819d08a2032410080db11062412064c7e10191078627184fd0026162c23f82af02c2329c0cec57d0a1a142c4b98025048639120b2c0210e8d040e1518db080a3040c66e89cb1375004e23084bd031a00340088013047a138c0f68ded02ca067423f85610aca01442138553070a156468f800f18b615b40fa851103c20084671879483c3138c230831d09b207240f08e408adb138c0c68d1f09de0aec0284427884e145c2a182ac89df16440ff40518aca05942718051031a12f42a9838508fe155c1af8ded03da315c11e8c5b0b22114440284ef004205643af44ef804213bc10b89b7172215b420687848adb291c5ca842f172111461b987690eca11443b144ef8ee21dbc3b6845188a213ba2b2c1650b1611fa2acc16508fe138c0c68553070a0d7c68f858b09ce13ac0b2847f0aae138c25e8ded03da07fc15d820109ce0dcc0ac8768884f141c1fd84268aa712f42a945559b5613622a9c1651cb9152e3b0877b030a1e2a0e6c1cd04f60eaa2a4c0210ee114f627082ae8a6b12f46378ded1b5e0aba293c08b1bf9051e0b081468a270cb40a183248a070b7c3e444f599163712259ccaf18e20d2c0df44b195f60ba457e434b802e0d2a254c1dd0aa9129e51a832c88db0c3418085d0844b058c112445f877e322a22ecc9519cd116e6738592888b378c1d244438bf20ea2112c225065910ce26e8d4281b3045406c405385e2014a20bc51b0a8110062618432833b159c0ce433384da0cca1f9cc5b0b350f9e0ee8c4287c3077474e432b83ba0caa196c1dd06590c960ee83248647077419143bd83ba0ef21dbc1dd076d01160ee80448797077475043bb83ba3522155c1dd0555) (q (ReplayFast.packedGroup 6 0x26a02cc5910042340c35f4051809a035c2c880210ee6014435f890d1b4a1e6406289631d5a200c3c540518b2200843b98375009a130401884e71a0603140fa81890f0613e42af8d35022213243cc831b1d5a1f4404d404d80421644026877300b2255c0398783014603143e686bf0972136c1be84b700060a541df87970b0a01442ab8444809b16440108003009a1c0405180c50f060b341df83a500a21e5a026c0210b221c0405180c5009a0a5435f40d7804200c42c887908063164406b83350b22013401080310b221afa06bc0210062164402c8bb10d7d016601085910e0100c602c8cd9091e1644018870303ee30ec1df8294817b02f421c40598042016401885910e0617d4380405981f60ae401887030226016406b84f7020a03da08ec255139104166bc8327083103de018870300b2035c06080f700e2047202ccd7100b1035e01881df0226137406b84bf0606106206bc0fb00621c0c0f28105087a077c0f180710b72238c018870301ae08ac106841f02261374181899b04760b442be837284770e3c38589e4820b238c20f84dd1a8600c438180d7020a044c001823d04223a041448861059a174c14680710e06035c17284290e1625ec4da89eb006608ea146c4bf0b6903ee018870302261374001830f0aa603ec02c8193051a08f417382110a0e143c1d842e78aa6143411e428d8226154c21f8c79083e0a34038c113004201c2146c285051903ee0898031061e154c0ef81e505ce03ec26e800309ee10f421f84210aca043411e85270b710c3e07d81130c210b9e07d81130c22118408984dd0006139c2a984d9083e29c423084e70b3903ee20e811309ba03ec219827f809210e207dc41d09ba154c21f40318062044c07d40318b2200c213ec0891ae2009210bc06d0049075605985a681af000c0ea80d70042085c37b875106fe0e445c2825d17f62ff413e829310e2298a10bc02101ae07542c88003044e0e445c282170ec1035e0ea8591044e0e4406b843d05ce000c13f8cb90a5e1fc471f427f800624943e4816d0286379206bc59103aa000c1c880d704fe0f6c0b68573124a0b9e010877284ff0aec010827f05ce04f4353807702e90b9e15d807104ff000c15d80a10722089c4f140d78006075415d80d701420e44113842909da00845fc8b8517ee278c29685e7027a10242f740d789ba10e426982bb09ce12fc06b41d598de04dc08282bb080a10f209bcc6f0aaa10f2092c00512ba0a3c48140d7882a104c6a0849d00c102f602480ea80cf31041a583e480a302f405b81d5024a04dc3878c490216019c6b482851cd2164401082b905321d84028830f01ae114c68182e6824b0494219413783aa02f42c8812d026d049605e81d5016e09fc20e8e6f024a156a13fc0bd03aa02dc5e881250b2204da05ec0bd0aca112a05ec27f017a112a13fc44d093e122c24e84e709220ae43a083f50b22075413f85ed073a152c22e45ed84fe0d6c2a5c35f0bd909fe010854a83ab16440ea424d804209fa0eac94d0042000c35f81d50e020df425b85850aae1e0c0d081c90ef60efc1d382cd05ae1dcc6f2855d0f310756010894d0d7e17dc08484c103ea1c0c27c84cb16da07dc69a824d0ef60dac6ca809b83ea04443cc87910f16026c3f1845312c6300c5df8773070e07522fbc0210bea1c0426081f50312157a2fac0210f06068467f877a8bdb008406287611cc21e2a2e9c391059a0e3a2cdc0ad00ca00921dcc3b90755120e49f82e911b50fee2438482873707241db435d859a0e0c191428b85163b0a176c39b0ba5018e4aa82ef120100d620380350a3e018a0d5c1ab0405018e2168062855b0084156415782ae228c56842ad8b861d1a154c1ad03f90a861508ba116fe0bc456c42a185422fcc1768af485430bbc17c8ae283a30e5447e4103857a077400882a9076e0ef42cd8ec309ca000415080b107360e541cb82ad092e07445b983fb020615240ee81c31aca232c47788e683a309ac15483b7072e0e541cd80b1077a3b0c27281dd071a074406d835d092a126c0e14599931e26ca156c2a90a92000415683970b31178e5e68c0d052229aa2e1c021199a000c2e1875f1a060af435e45c38a920084666800306ea178c68186bd19d21e5429f85c30f11178e0518003199a178601086fe8a93077467180030a91175e28d825b0a81175601087808ba7070c2ce45cb87560ea41df8bae83231d4c0c883c289e7107c27940e185760af428280e10b960dc45ff45cb857a064e282843c81c30af4282820d0326063c07045bf8a3e101c68d44ab8a3e102c188428b851612aa24bc28b092d0a1e145828680470a2c011455585162dba1e6c28b0aa907361e681cc88a311440e645bb851635da221c28b088516ce1458d0e820b04140e643b585160ed223dc28b08f5118e1458462898f0a2c2634015851600522d8c28b0e210fce14583f28b5f0a2c6b742dd85160b722d3c28b1b69167614585ba86270a2c189459b85161b0216dc28b05b5166614585be8b2f0a2c4c24595851620520e8c28b03a1161e145870c8b070a2c307458185163b022bdc28b196915e614588ba8ae30a2c69d456d85162dea11bc237039915961458daa8ab30a2c6e145538516366a29bc28b1211145e14588f08a2b0a2c6a8450d851632a2285c28b197914161458c6c89eb) (ReplayFast.packedGroup 6 0x2a5a03dc25904c626c200dc59f0bc6020c03d801b0796298c1488bc680f7020c054859f005e102c03f809f05220c7c5d385e5178e09942d581dd0a92161c1178add09fa31f4555811500aa05140a7807a813f293c1328a6303ba08bc0a8822c80ff020c054802f0792146c2cf820700ae0294410832f00fe294c13b8a6314ca1524278809f14b901fe04180a904b60a4403f834f179502a62cf80a905222f241828bc68153167c5338a53060a07da052c5cd0bb2102c2eb40838b3e2f3c536820901522ff42a483cb060a006c603840b00520f2428f8083181e1c7428b824f04ca2ba45d98057014a172406385dd02960f42052c0570412208419784b317ce027e16185a081072ff41828c070a3e2ff42a483c9041215742f883d080ff102c2fd85ff0bba16a41cc80d3033d01e61418e3e80db008407c405380421a9a020c05b004900e62e1817e8057338c00180210d79001611f8041000a09c40988bef0809001602080470072014c0998005000607740158202800b01041538039000a0fec28b815c800b010413c80050072118411f85b912b22204110895b08161cc2029c041054e011c01c846108ce0c74029816f0a2e0c2403680a502060002029c039063a0104153800508c2014c15e860b03ea12d2029c03900820a9c0238005063a118425a8c5903e901060028461047e16e423084d30992110441c8079114a22c421588a8800b1184233804100a60104230823f0b72001403f830b030501fe230823f0b7200140c185311ca1001603f80410072118411f85b908ca119c249849503ba0a9404183e1051a0b7c002835b05220994452888b0ada11ac45a407f8082118411f85b908ca01fc094853118c101fe230846700a7012c1848170808300e4020894f127e014c2a482a509060bac28b897480a72574020c4d30992118411f85b900a6110403f82651406001406880410642163c44e895908620b9a020ca03000a099406884d30992118411f85b9088200e402080d5113901065018265007208fc020809f026a2b6a06ac461047e16e41fd802112b2088444f40d18a920a942c3871d05220a2203fc46108ce01fc02580d103ba05c2068c0d10926125401c835909a61324230823f0b72014c2208915126a250c198889d12b2220421888350816256a068c07f00720f2c138832102b901fe26984c908c208fc2dc8053088200e403f83cb04e22564249849506b22274218894300421d641b3877480ff134c2648461047e16e4029844100fe0a9444e805309a61324230823f0b72110403f82a50072088426483fb09a6118411f85b90882256421880210df901fe01c83fb092612541ac8461047e16e403f854901a2252444c887d11a2252c218840b02a61cba068c0d106c6048406a889682430ba419888cc81ab118411f85b9127221ec49d843108161cba068c461047e16e406a812102a60ba406889388243118411f85b911ae23644398431081620d206ac461047e16e4452888b02a6034203fc3fb092612541ac8915126a250c198822108c208fc2dc86f90e4a034406a88a480db0a9c023820d09aa119c2488495008a0eac14a8a03016213fc01285790af601b2029c2a700a6011428b8961007201fc4a140a580720292029c2a7008e118411f85b9024204a42c080528243020c0294103854e011c1068a030162183429b84ff0af2068a041c03900060aac1e5810307f60b12029c2a7008e00e4230823f0b72124c24a89430306256449a895b0a62382c71c8559010630d4440822106b2245420583310e4500e6122826f05560a9c023857b12ba0914153826f008e08c427f82ab0aaa0bf414a8287000a16547058461047e16e40c18961126a234c4ad88c302762564029803903320b2c4404039879200e41e881210bb50a5626a80db07550916137830f052a1524152871d079616c414f8245062a15242488493092a121c144839311410916230823f0b721194233896d048a221c094897105be0cec205891904b61f7a18ac29504de0c3c152822d001a3a4c27f8291050a001214fc5b10a92119423382e110220914144829100090a56187846108ce0a54346829e852b11942308294861f077418a8317053f1324230823f0b72134c220829e847f0c3c11f84611b02134c26480f1087d0b46248849305a10c3e248848704e21062182c1dd0ae20a9217dc03104050b9e010879085a314ec365429f92ba118414f818310710a7e44e843112b10a562988574851b0e4c17d4289911622d41788896848b236c4ba82f1127d08fe2488487082508ee20d878f01a61af2115c2170a26050c3e480fa845328fc51482ef145d08961958b9701f5085e196892501f50816702837883f301bc217811b060a1b820fbcbfd0522298a0fac0011c0507960308098834712542488467042d058e1148aba8223307c4fa826317f901061998d7d008208f2083c565074203d62b280f5050104160898ec281f700840268ce30ee103de01784aa81af07741c4403b8076209a062c20f0b35008e011829e81370e1c112408f87760042039c2130aa20dca02cc08f0a91014611f81a2809b014402684c10b22008432282050d1201646d281f909f2031426688f880b3013402882050d121644010864500621afc02c80c503ea062469a88c70ef60dac3cb81070212058c5c082451012)))) (q (q (ReplayFast.packedGroup 6 0xbe00082bd005e01f460f840d183900be000802f005a00a460c8b9501e229da03ec00100ae0af4089807d0b56176460f80f703360c440b78c19172a14740278c6f18420c5c2928e70812700040498b95014a27d401682bb183a10a408980bb14ee08f415e8c1f081a09842908311177600842cb80d9157502ee00080a513ea024c5ca82bd024e361460f826100421d6a052c001026a2d32049c2bb0002038460e80310852044c04989f5057a04dc2828c19087a00bc20484c7014a307c27e851903320c445168bbb02220e0c123409381c200c405d8093014902ee000812f03250296000846e813f12943ae409b8002073a041c001169501de00080fc80b3062c03081be805702cc0754005800200147618d07001f00c42c94005809a000411e85650402003c002802b050214dc05d85930f0e2f141b280a48057000400780050056016417f823d0746050c2b282bf013e02940c4809b06ca04f406e817d00b609d202cc001000a003c07d809f014a330c0d68375019d00ae0008cf31c3d001600082bf047a0164140839d01062014043828509fe003c100809f02020e1c07d859300ee341c0158dc103b61054002840d02e90166000800f057e08f405d80b700b205140418c8d013e029475481ab04e905161c0838508750166000801d001a003c15f8201047a016404185930056027c1c3817081db00040764059873a34f40e9400f8002085c04382bf044a08f42b28201013e02940c48387070a03ec28a82db06da0e8c6b384d9016e143422184ff001e23ec50f81db0b2628ac5f4847f00b1020e00087c901050346004841d021d016600080d100b229e209ec211088e0f941fe82a282770004765412d897a07b40b34101835a080a07cc0f915f1000e001825702020eb44da410184c2204a06bcb4105ea2692054c1690a7a05c2020c03d015a010203fc131057d01ee2468d9880c723240fd4059948e0be4512404b8aca03d40e584d8808b0b4c01240398ac2159c1b9402b88c2138c083402385720e42002c2290236268c4ce82ef135d000e12b825f00f500060bb8ce300020ecc00185d48003162c0008023005600e42c68005027a006a002c39b09d60edc2a481dd000604cc7618203057e0a2c0028a8d10020c4c13a83fb06aa0c1a002c00503a900e6015839b09d60edc011858d0b1600e400280a880730e541cb84eb0a9207740c6876b038614340f8848f029500ae1db8023000216342c58549000607fc099802b0096006c1cb8045031a00e2022c00303fe04cc022801a809700ac2a48377055901160ee83b48073152400d839700c602a2015c001000600e2011c0010006008c0158039857a07fa015c001007207cc1cd858b00563b0c03f8463145607442b783648057000401c81f300560edc0d684eb004609cc137858d0b16152409d839701520544150811b051100e61db800103ba000c101812d19fe0e32011c001057e04b41db802303e633fc06b40238002162c00182a903fa11fc2e18003023e30cc0f54001876e0114000800511b9000602c83970b1a162c2a48001004602a2000c059000201142c681dd0152237c15e85b08047239c46582f111ed0006025858b0a9200e40118001016216bc2d38156804700e4022804b0b1a07740008023072e32dc46f84f5020100e6025858d0b16053c15f826504de0f2c0ee85710a9200040118153090205140dc80390a86110401080030f1a1aa413d823a807306e40ee80030a1a0edc1ca8353100200e438d815482a70774258800102ba0a120a7c0450096163400088dd11be053a02cc0010095008e1cb8022808b012c14783b702a6012c147871900b20edc2c6858b042a15240ab8045015223dc17788e682a70e5c38c4059876e012c14982150b160162043c273057d012e025858d0b1615240ee8b6111ea23cc58482f905de2b3c59a817f0a5202cc04381530a160edc2398da082ff0e5c1db415383ba021c1578c9c809716342c58153009609bc5a1404b96c207742b8854905ee0bac5678b350096050c164416f80ae171c410415d88760fcc35c415382ba054c5ae415d82260afa0a9c3b702a60e5c1c9819482a7162c2a481dd05ba161c0a9857102ba102c117851909fa08b4013800b04920c4458c415d984a2bcc1788bf082a7282c4cc82f113bd05462cc898f13c20be44c8414f81520eda0a5c18f031211e20a2c1451019018e0318932828b051453082e914dd051617b82f114b904f61ba854882770afc1378529057e09bc00183bd076e162c2a48203035a04ec15083930b4904ee1de858b0006080c0d682bf04de0edc01582730a92169400383931486263c08c811b141a0bc450e407f877a0edc0ee800308c63b0c272807f09d60e6c145866f0a5633fc1c6847f0042000c3c98c330f2901fe23181ff1c5201fa094c7c70a9e0b1a090c02501763172009c5670ac2004c1b940d580421d7a054c395072e0bb203bc9b713b20bbc4fb407181aa02a2029c07100a605d401080770279047603c832301f50456009857482070e2c115850301f503e607c8ba904a6275a07cc26104aa270206ac0d5177a094c4fd40d584c20472054c0a91735034606889ef03f23062068ca3b085a27dc4c9846b1071031e12d8af681532da412d89b8814b07fc076409f840603b2041c32501f501fe00087190566) (q (ReplayFast.packedGroup 6 0x401181cb0752004411e80e9002e0ee4072804701ce317c17d800100cd008e00080e5008e08f407380550046000403e80e500aa08f400881cd008e03a407180e7011a027c6c580a5098207fc1b8800102c2019a052c00103160dc40b081bd0062383204fc001031617444b284c30b5a05840648e231975023600080e500aa023203ec00101ca015403e808d878e3aca03ec001047a0044072804700aa01f4046409380022e440008488811b0004073802383f603ec01185de80cf177c07d4055800207242e54047800208f4074804700aa13ac033801102e2326c719808d01ca072427983ab002611da046c00100ce08f402380e902e2326c04382b9000203ec1ba80110a8a004c1c583c317e9019e0188087000215ac11e80e9008e155c15c80550292038c03381cd011a01ac010809f000208f407180e90292011c2ab856b00ce000402a823d008e073404680e9007a0624186831901c6039c2a28427012602940d5827d03d20fa41b840a580020ffc02a823d01d2011c01e8189000631dc12183e906e20eac1e181f081270c1c0918002811b10741fe8109089d01ae010879480cf006424c8021094a13ea02ac001047a011c02a81cd01ce00c40ff80e909ca019c0358087007a0c6462883e8810f0004683406d878a05940368a9280ff0f640b2806d0fe901ae0008c890b1d019e00082b900aa08f4073803103fe011c07480e300ce05c464d80fb015201ac03ec545002501ae000838b06c1019e0008523021e0ae40ff84e508720dc4683841f06de0f1418c85690ac60de416c805080ab0154000820f003208f4073803103fe0ae405a8d4103620f6202ac0010022083c1098019047a039c01881ff008e03a40718429007e0394645803d063218f41e3401f80da007a023c031008d014658f82b3151d011e000814102860eac09f8467002e08f407180e7085200fc27582b9008e014408688fb038a0f0c0808203035e21e4115815f06a2155c07d800301aa0dd40ac405189ca05042338354808f005c0d5834b038a35e46ed40418baa071c01084ad0ef900fe0ff810b078a2c8c5808b51152602ac632403d8fb605aa01ac00113e203bc4be402f80421e22016c035007e00b40178265057d00d60008bbb007e00bc15f800100fa000460e803d13ea00b460f840d04de2ff4023803f006a014453b8029056205bc5ec833100810146000803f005a011c01e89f5183e03dc60c804f0af5011e000803d13ea00fc60e802d0236046453b8abb008e15ea01ec03f005a00bc01e403f800200fc5a68007182500fe000802d15760acc01f404198262fb41ce8536807b09c415f4035800200b401e8035007f0a645ec4035800200d201ec24f005e0afa01ac03505662aea01ac001006a27d40168c1f0222096c5dd8267182500d6000824f005a00bc4ae895f007a000401a802c807b31f40288e2e806b093c01782bf05320152019c0490b7500b60008035172a00bc60e802d13ea016c019803d1d3e09cc0438aef183e00dc2908d570b8a17642a08403080e02740218c18807b00041278b95005e25744af8e9f183e09545dd820f18fa38bc65f853906820cec0bc8401036e08f4050817d103239da019c001172a2ff4019825f183d00ce000803d172a00cc5778037006a00b44fa8bfd007e016c60e802f183e148474580fb0b82171419685b70bb2150420184071832010c29783ef1aea0a8c23481990272056a01ec001172a00cc5778037011e00d401689f517fa00fc60e802f047a00f40208139183e148474580fb0b82171419685b70bb2150420184071ae630640cc852f07de11a40ad40338002307c0008035005a27d45fe803f183a2e5429080330b8a17642a0845f00ce3082019c001172a086c10f8033062629da01fc00100b62e54172808d05e60044577803f02860a8c020823c80cf0004201840707d23062016c001172a00b40008c1d183e14842e7405597760ac45ec402d80022e540168c1d006a00bc60f852104c210342a085fb0b7a177474582e5057e019c5ec823d056202b45dd826b00aa2ff2033c001183e00bc4ae895f016e143429b856509fe143c002800903920f342c4857708d211d41e88c1880ab0bcc2d78aee806b000402a8abb00ce00d202ac00100d627d401a8abb00fe09b402a406b800200d455d802f00d63b0c0008abb005e30746c2811900421aea035c00100cf0a74067403580022e5401a823c80cb100c1f440358002084455d8a77005e307408b806513ea307c01a8c19008601ac5fe825f056a2eec13680670d9101ae0008043005e25744af82730782019c3648255177617a42088d7c80cb000455d8c1d14ee307c2908261081a053202ac2b5177500be0008093014a27d402a8c19183a102420a802f024e29dc21680210f0900be000802f057a0194124850700aa307c60c8c1d02262aec01a8a770566036c5ec4065800202944fa805518323074204802f00ca01ac15e81130576307c20a844d006a1f74130829680ab000405289f5057a044c05d8c1f01e2049c5ca8abb183a00b4130852100aa10346e840cf85662f6205dc001183e000401782bd01762aec15d85050b2e08f205dc001014a27d460e840d14ee00a415e811300aa0aec2828b9504c214846e8402f80022eec01789f5025601f615a8aba805f0004017825b183d) (ReplayFast.packedGroup 6 0x1334018813102660af42c980870012155c07a810700960e8c0eb81c9023e12bc001835f0b09000e06a800301ee005401e8d911b2d014e1b4800e80530af4075400f81ce0af401680b90a66039c12780530062003c0ff80ef003e019c50186d300a20104068808300ae00a420680fe801f014c05c8571010a02a4027820d01ce00c4007808719ce13cc21383e7062e145c18584210b72032c21280251b72022c120805500f60d6202ac203049a0152073c5050173014c018808f0aca116a05ac13501d901fe1078e15032e1d02029c435009210dc05c807f0922119c23080a901ce014c10880b1000a0afc0128d8d01161062029c05300fd02a6230823f0b71014e099805280ff10d421b84d900fe02142b880490152316405a400180021054017c04d19c600ba080c2bd01ab013467180d481ff373c20b407f826601fa07ec20d04220022000c001090903e6000822a81ef000408e40f18002040a077c00106ad03a600081e681cf000409240e58002092a071c0010fcd038600083b881b7000412e40d98002076a068c00107a9033e00088048193000411b40c580022e5a061c001124902f600088bc8177000442e40b78002080205ac001110502ce00088ae815b00046ef40ab8002374a054c0011209029e0008a74814b00042c740a180022ae204fc001148d023e000823c811b00044db408180022bb203fc00111d501f600083a880f300041d3407180022eda036c00114e501a6000897c80cf0004519406380022aa2028c0011621011e00089c6808300044d3403f8002285201dc001075500ae0008bd4804f000455640198002262a009c001152100260008009024a08f40188013010a139421481d9047200b428d85470c0e18242fe85eb004e0cdc15f8019049e02cc21a8417092e1212013c001047a044c09882b7081a1162009c0010026002411a823c80470004105401f80022d22009c001001208e4000800900620cdc0008011001200142a28013057e093c0ec8125047a13942148019086a007c00580270dd216fc2508162803f000411e84e500120494275802a803313ac05980bc8027000420e8b6d0072030a004c0011a0e0ae400080130012011c11e80e901c6039c01885450032008c27581890076010461e81f1003e13541b8811d030206d40288511007d0146275856b0706363470a85b500e202d2020c03109ca077c181866f024631dc020403f804201c43aa403b831235340f78371007618e46c584bd037500ee2618d79024606ea011c0010062004c11e80e703fe00045a2401f8aa2007a00cc0010a8a00c40098009047a03a407180e704060144068803b1b0a21c404c806d00fe008c00c805d071e00fc040842680a30004018823d01ce080c2a280130012011c07480e31b4e014408e83910ad60084061877e80a3154401f82e318e215a4102403b800200c411e80e7040615140098009008e03a4071842901a23614036803b0aa200fc02882270e1615a41678378807f0c041c8403b8002047401f8391071e00642b4856306e6090c038403789fa142408a4023872207ec1ec401f85c631c42b483010409005e000834106920472009c0010012011c15c801701f615140098079146e000401081e70ea9004e00082b901f628e400883c300620e4400980c3004217546198792802f000400483c31c260f1415c8031008e08f407480e7003e0c8c11280cb07060d0c1a085690406005c0e680990c7e02d200bc5450032005a00fc00100120f0c7098047047a084c167833906920d340e682170ad2151400bc3af05a21e6c03340098002011c11e80e701ca005c004801f000e00c415c81ff0392064410e83ab19420b640008912803f0004072856b01d2039c25483a508a20ea426a84d700c611b46c583708013000400b80e5008e008c18083ab074a0724004835d078d0026000801701ca008c18083a5006215141d581c9047a039c26b84d50ad215ac02383d7010a0024246848f098a35e415c81731122043c3cd819d06e602d400f87cb01f1002600080e5002e15ac01183010756072411e80e709ae13541d2808501d2038c2a282b9071e03241a080c3006e0794004801f016a2eac0538261151100de00083ab09aa0ee403384268047000407280170ad6011c11e80e90852023c19182d3059a0734011832300aa2c041728069007600dc12782510e1606e4236805f1b162c4a034c0010b8a168c016854d164100de10c8471006e2b3a02ac0011671008e0118053800223a2011c00109ca08f4073804701ca005c04283d70ad20c8c04782d3039a008c1cf82cd09b2112421a805507fe104c15c80a100a61c2c4d2406787fe128c034853a80ab000411e8017010a13940238323073e0f5c0728569011e112416982cd01d21e6c24780c51ab9008e1cf808f03162b6c0de81b90892017c3cd40178002011c11e80e90022008c00b83b905ae015403382b90715015600080550046004411e80e9002e0ee416b80e50aa2139423381cb06aa011c0738e2309b210d423e807d036a28842ba841509fa04a4194407d800208f401181cb07520044074801707720b5c1e3800100aa1394023823d0046072c23380e71c46136421a847d07520044074801707720b5c07280ff0aa20b042ba84fd057232b403e802118661d7414d877680fb00040f380d480ab))) (q (ReplayFast.packedGroup 6 0x660008031002203f42728009087e1084023841f084e000c0028007003e014415c80d5087a00f42698085005a006402b802707b215f41c7401f801a007c0148020800f000c15c803109ca002421f80471a8610f400080070086035401787d4804b01e4025401f8d12012a00ec3bf00950016002843c8027047c0bd8cc70095003e5d5800f0c25001e297806301be15ac00840058466001c0028012800f012c111804f0a6602a4106801f00560a9c14c80250996133407184e1015a0bf418482cd00921a240428e15000e02fc00e802908460162003c007037a06241b740258532007c3448533009e00ac0008223010a02a41068d21004a00cc0c5803100aa072401d82fd06160c2468281bf009200a2019c533009e00ac1068025031600d401480490066181201ac1bb1c6a070200fc0350002088c15382990062013c2998051003e01242708d43005e019a00fc545041a0da400f803b05aa0b341b9802100821e6c08c811b1c5e283a01ac0010446013c02b805d00b60a9c14c836900fa00ec166803100a23572019c2691c6a335200ec0e11cca011200cc05f00ad0046000800900620044673804700ea02f421e803f0de203ec001802f00ce00dc15c823307160072008c087006203ec27280110032002421e8ce71a8614bc032841f00e600e4031804f013600bc000402380aa007a00cc03100060ae40048001087a339c119803f007a00cc26984cf083e108403980190a9e004406a8061001a01fc0138025030e00d4011400980060022033c051003d018607d816d00a202aa015c00d097a0122014c02900560092023c4cb014900be22b806a804300840174027804e01840174015808e0054017404b99c601342ea403580c2128c025803480c714bc024404b8226012a02bc1130131015608981fe80a3044c101400f80de003a01bc0371b3d012e201809c8093100c1f7402f883200ba023c413005d00fe1ed802e807b0f7c0174035881e00ba019c3dd005d00b6208802e805702240174029812200ba013c3f9005d00861fb802e803300441b94009853a0a9c004400180020082002c04f0a662fa40148004802b010c00a80190a6636046418be918b6025c29a401d8126020200cc0150086006462a852f1ab22fa41f88411081e025462d801108c2022400e802b037a18dc07d81e10672389c013402b88c2126c09681870242023a00ec095012e035423081a70366388c2f480e88033006426480a48033005400c801d03520694196401d802a010c00c8c5b07d6025c06a83f10a0213f4042819d0afe38b41c183d300ad006600880150086006400e809501123734012808f014a2fa404b85011c3203c407c81b1191d00760258d6080330004001801905722fba00cc043003a006402581708033000c021801d002a11fc1f8850101f6030c06282e105be0ce40644015800200a406a8019002a351c02f839101d100a600182b88033010c00c83ed0176358200cc085002a010c208840f005213242718be90ad20064139838f004e0cac5c18001013100a602183e707e215a40524027867e0cf200cc4a706490056021853317d209c4002c3cf0149000e00c80010006005406c85650002001462c827f1d8500560048ec30165000e0138031004e005401780010042115c0028003187e01aa013c015005e0004010804d003500560008015000605cc21e8415084216ca00ac59100020afc761801519c6051a00ac021000a034c22a806b09d2297c50f8203111a167409d40058002138c27280051b02005426f8021003600bc15f82710829006e22b8453028d001600085890009005600a80c101b20066005827100020afa00ac4e500023b0c06c8001057e139476184e31b0209c453e897f14fe105402a4013809a164a006c4c3005d000615d8067002a003400081350275003615d800d1406002c09a812b00a20ad4009400d8576019c00640158576019c15e8505001b02d4005c001002a003415f80190016023a00cc015001a0afc1278021005a159400580d900360a4c00c80348037027c08d808c8017093c132800a8033008400580a700da103400c802f1b2a05f200cc119007900560018ec3001b019c15e85050006023c00a800d0046002a00ac2bd01aa118415e8505016e023c001802301b60054277847b068e0d1406683ec801b13bc23d83f08017040406a80010572000c005802f19060034024802d01b2033c2068076801b320c6ac80048017000415c8003004200a400c803301a2001c0058de709760f8c0878e810a4e078c06e808f04de006a005c02700160034086804d14be080a013cd8107e214bc002401980020ae4001802100323b0c6c080d901ca046408b80688033379c25d852700020ae400180010032009c015402986be0134080800100520afc00182750ae236046418de709761064293849f0be600ac01f8583004e006201fc02104060342015c071056200ac15a856f0141009e01081190236018c01f82b1009236240134019808e0ad400c4077806a023202bc0570659019e0998131057601dc00080b10092000c0794057867e0caa02ac40b005d014e1fa802e804301340108ce30d79012e27180a4807b046c01f402985720352007cbab04c2031a001c00f00a60124057800300521412001c00f00a602bc02480eb001e014c02484d109aa) (q (ReplayFast.packedGroup 2 0x41406c40078006013400080050036002c15c87d501a90016001804d19c601ac00380530009001e671804d0002003402885e1014606840094005802a164a001c0310b26004407e84e5001210fc2108047083e109c0018005000e007c15c803106d2000406a805106f6006400780d706020c641c780170049) (ReplayFast.packedGroup 1 0x1804d0002001400d802319c6001c06a853f030a308c00e817a800f000c003804d0002001400d82b904e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21247 : (runProg 6 (evenMask 217) (s21247,get4 s21247 0) p21247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h60 h63 h64 h78 h87 h88 h96 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u31 := (R u63 (R u32 (R u23 Z1581 23) 32) 63)
  have u160 := (R (R u32 (R (R (R (R Z1649 u16 16) u24 24) u30 30) u31 31) 32) u64 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u61 := (R (R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64) u191 191)
  have u55 := (R (R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64) u191 191)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u46 := (R u61 (R u45 Z2300 45) 61)
  have u41 := (R u61 (R u45 Z2307 45) 61)
  have u37 := (R u61 (R u45 Z2309 45) 61)
  have u13 := (R u61 (R u45 Z2311 45) 61)
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u51 := (R u63 (R u55 (R u23 Z2805 23) 55) 63)
  have u39 := (R u63 (R u55 (R u23 Z2807 23) 55) 63)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u45 Z3108 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3117 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3121 45) 61) 63)
  have good : Claims4 f s21247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5476,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z828 u96 96),(R (R Z6869 u104 104) u116 116),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1833,(R (R Z7744 u31 31) u118 118),Z1833,Z1833⟩,Z3800⟩,⟨⟨Z166,(R Z5994 u30 30),Z166,Z166⟩,⟨(R Z1089 u87 87),(R Z7025 u104 104),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2206,(R Z4535 u29 29)⟩,⟨⟨Z331,Z6312,Z331,Z331⟩,⟨Z1337,(R (R Z7299 u16 16) u31 31),Z1337,Z1337⟩,(R u113 Z2508 113),(R (R Z4919 u62 62) u78 78)⟩,⟨⟨(R u43 Z528 43),(R Z6726 u116 116),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1441,(R Z7440 u118 118),Z1441,Z1441⟩,(R u60 Z3067 60),(R (R Z5143 u29 29) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z6906,Z908,Z908⟩,⟨(R u109 Z1925 109),(R (R Z7792 u30 30) u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z4032⟩,⟨⟨Z192,(R Z6070 u31 31),Z192,Z192⟩,⟨Z1127,(R Z7074 u31 31),Z1127,Z1127⟩,(R u107 Z2240 107),(R Z4687 u62 62)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),(R Z6416 u30 30),(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,⟨Z1353,(R (R Z7323 u16 16) u30 30),Z1353,Z1353⟩,(R u49 Z2526 49),(R Z4989 u62 62)⟩,⟨⟨(R (R Z590 u16 16) u140 140),(R Z6766 u16 16),(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨Z1506,(R Z7477 u104 104),Z1506,Z1506⟩,Z3327,(R Z5206 u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5691 u39 39) u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,Z6933,Z972,Z972⟩,(R Z1994 u118 118),(R Z4170 u78 78)⟩,⟨⟨Z247,Z6132,Z247,Z247⟩,⟨Z1254,(R (R Z7163 u116 116) u118 118),Z1254,Z1254⟩,(R u107 Z2275 107),Z4771⟩,⟨⟨(R u65 Z437 65),Z6526,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1391,(R (R Z7357 u16 16) u116 116),Z1391,Z1391⟩,(R (R Z2651 u51 51) u56 56),Z5042⟩,⟨⟨Z616,Z6793,Z616,Z616⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z7552 u104 104) u116 116),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,Z3493,Z5298⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,Z6990,Z1005,Z1005⟩,(R u109 (R u107 Z2129 107) 109),Z4296⟩,⟨⟨Z277,(R Z6240 u16 16),Z277,Z277⟩,⟨Z1305,(R Z7239 u30 30),Z1305,Z1305⟩,(R u109 Z2360 109),Z4868⟩,⟨⟨Z489,(R Z6594 u30 30),Z489,Z489⟩,⟨(R u32 Z1414 32),(R (R Z7393 u16 16) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2978,(R (R Z5086 u62 62) u78 78)⟩,⟨⟨Z753,Z6837,Z753,Z753⟩,⟨Z1771,(R (R Z7623 u116 116) u118 118),Z1771,Z1771⟩,Z3637,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5486 u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z6876 u116 116),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R (R Z7754 u104 104) u116 116),Z1850,Z1850⟩,Z3816⟩,⟨⟨Z176,Z6032,Z176,Z176⟩,⟨(R Z1094 u87 87),(R Z7053 u16 16),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2227 107),Z4602⟩,⟨⟨Z344,(R Z6320 u31 31),Z344,Z344⟩,⟨Z1341,(R (R Z7303 u16 16) u118 118),Z1341,Z1341⟩,(R u113 Z2512 113),Z4939⟩,⟨⟨(R u107 Z545 107),Z6734,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1460 u96 96),(R Z7447 u104 104),(R Z1460 u96 96),(R Z1460 u96 96)⟩,(R u128 Z3196 128),(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5633 u39 39),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z6917 u16 16),Z926,Z926⟩,⟨Z1943,(R (R Z7844 u116 116) u118 118),Z1943,Z1943⟩,(R Z4050 u78 78)⟩,⟨⟨(R u1 Z200 1),(R Z6078 u104 104),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1135 88),(R Z7086 u30 30),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u60 (R u43 Z2245 43) 60),Z4743⟩,⟨⟨Z384,(R Z6426 u104 104),Z384,Z384⟩,⟨Z1357,(R (R Z7327 u16 16) u116 116),Z1357,Z1357⟩,(R u49 Z2530 49),(R Z5006 u29 29)⟩,⟨⟨Z599,(R (R Z6773 u16 16) u104 104),Z599,Z599⟩,⟨(R Z1516 u125 125),(R Z7496 u116 116),(R Z1516 u125 125),(R Z1516 u125 125)⟩,Z3357,Z5242⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5727 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z985 u87 87),(R Z6938 u31 31),(R Z985 u87 87),(R Z985 u87 87)⟩,(R Z2044 u104 104),(R (R Z4184 u62 62) u78 78)⟩,⟨⟨Z256,(R Z6156 u118 118),Z256,Z256⟩,⟨(R Z1278 u57 57),(R Z7178 u16 16),(R Z1278 u57 57),(R Z1278 u57 57)⟩,(R u109 Z2314 109),(R Z4792 u39 39)⟩,⟨⟨Z459,Z6542,Z459,Z459⟩,⟨Z1397,(R (R (R Z7364 u16 16) u30 30) u104 104),Z1397,Z1397⟩,(R (R (R Z2756 u53 53) u56 56) u62 62),(R Z5065 u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z6798 u31 31),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7590,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z3500,(R Z5325 u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5841 u39 39) u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R Z6995 u104 104),Z1018,Z1018⟩,Z2155,Z4352⟩,⟨⟨Z292,(R (R Z6258 u16 16) u30 30),Z292,Z292⟩,⟨Z1310,(R Z7253 u118 118),Z1310,Z1310⟩,(R u109 (R u107 Z2419 107) 109),(R Z4881 u62 62)⟩,⟨⟨(R Z506 u78 78),(R Z6624 u31 31),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 Z1419 32),(R Z7403 u31 31),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2990,(R Z5097 u78 78)⟩,⟨⟨Z772,(R Z6843 u116 116),Z772,Z772⟩,⟨Z1778,Z7695,Z1778,Z1778⟩,Z3691,(R Z5398 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5497 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6886,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,(R (R (R Z7770 u30 30) u31 31) u104 104),Z1878,Z1878⟩,Z3847⟩,⟨⟨Z182,Z6044,Z182,Z182⟩,⟨Z1105,(R (R Z7059 u16 16) u30 30),Z1105,Z1105⟩,(R u107 Z2232 107),(R Z4655 u39 39)⟩,⟨⟨(R Z351 u87 87),Z6342,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1345,(R (R Z7311 u16 16) u30 30),Z1345,Z1345⟩,(R u113 Z2517 113),Z4947⟩,⟨⟨(R u107 Z554 107),Z6753,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z7455 u30 30) u104 104),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u128 (R u120 Z3304 120) 128),(R (R Z5170 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5645 u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z6922 u16 16),Z932,Z932⟩,Z1962,(R Z4122 u78 78)⟩,⟨⟨(R u65 Z226 65),(R Z6086 u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u55 (R u23 Z1161 23) 55),(R Z7102 u116 116),(R u55 (R u23 Z1161 23) 55),(R u55 (R u23 Z1161 23) 55)⟩,(R u43 Z2249 43),(R Z4751 u78 78)⟩,⟨⟨(R u88 Z391 88),Z6494,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1362,(R (R Z7344 u16 16) u30 30),Z1362,Z1362⟩,(R u113 Z2557 113),Z5023⟩,⟨⟨Z605,Z6779,Z605,Z605⟩,⟨Z1552,(R Z7526 u116 116),Z1552,Z1552⟩,Z3378,(R Z5263 u29 29)⟩⟩,⟨⟨⟨Z87,(R Z5738 u29 29),Z87,Z87⟩,⟨Z991,Z6960,Z991,Z991⟩,Z2060,Z4236⟩,⟨⟨Z262,Z6194,Z262,Z262⟩,⟨Z1284,(R Z7186 u16 16),Z1284,Z1284⟩,(R u109 Z2321 109),Z4808⟩,⟨⟨Z472,(R Z6556 u118 118),Z472,Z472⟩,⟨Z1404,(R (R (R Z7373 u16 16) u31 31) u118 118),Z1404,Z1404⟩,(R u113 Z2928 113),(R Z5075 u78 78)⟩,⟨⟨(R (R (R (R Z693 u13 13) u16 16) u46 46) u142 142),Z6808,(R (R (R (R Z693 u13 13) u16 16) u46 46) u142 142),(R (R (R (R Z693 u13 13) u16 16) u46 46) u142 142)⟩,⟨Z1731,(R (R Z7597 u30 30) u31 31),Z1731,Z1731⟩,Z3553,(R Z5350 u62 62)⟩⟩,⟨⟨⟨Z158,Z5960,Z158,Z158⟩,⟨(R u88 Z1027 88),(R (R Z7001 u30 30) u31 31),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R (R (R Z2178 u41 41) u46 46) u170 170),(R Z4463 u62 62)⟩,⟨⟨(R Z297 u78 78),(R (R Z6272 u16 16) u104 104),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1317,(R Z7263 u30 30),Z1317,Z1317⟩,(R (R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64) u176 176),(R Z4892 u62 62)⟩,⟨⟨(R Z510 u78 78),(R (R Z6674 u116 116) u118 118),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1423 60),Z7413,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R Z2994 u124 124),(R Z5122 u78 78)⟩,⟨⟨Z776,(R (R Z6850 u30 30) u104 104),Z776,Z776⟩,⟨Z1782,(R Z7714 u118 118),Z1782,Z1782⟩,Z3765,Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5596 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,(R Z6896 u116 116),Z904,Z904⟩,⟨(R (R Z1888 u104 104) u116 116),(R (R Z7778 u30 30) u118 118),(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,Z3868⟩,⟨⟨Z188,Z6062,Z188,Z188⟩,⟨(R u88 Z1122 88),(R Z7066 u16 16),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u107 Z2236 107),Z4673⟩,⟨⟨Z360,(R Z6386 u118 118),Z360,Z360⟩,⟨Z1349,(R (R Z7316 u16 16) u118 118),Z1349,Z1349⟩,Z2522,(R Z4964 u62 62)⟩,⟨⟨Z565,(R Z6760 u118 118),Z565,Z565⟩,⟨Z1498,(R (R Z7462 u31 31) u104 104),Z1498,Z1498⟩,Z3319,(R (R Z5181 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5678 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z941 23),(R (R Z6926 u16 16) u104 104),(R u23 Z941 23),(R u23 Z941 23)⟩,(R (R Z1990 u104 104) u118 118),(R Z4144 u78 78)⟩,⟨⟨(R u65 Z233 65),Z6110,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z7139 u30 30) u104 104),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R u107 Z2269 107),(R Z4760 u78 78)⟩,⟨⟨Z406,Z6506,Z406,Z406⟩,⟨Z1387,(R (R Z7353 u16 16) u30 30),Z1387,Z1387⟩,(R u113 Z2617 113),Z5031⟩,⟨⟨Z612,(R Z6785 u31 31),Z612,Z612⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z7534 u30 30) u116 116),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,Z3418,Z5287⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5794 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,(R Z6965 u104 104),Z998,Z998⟩,(R (R Z2072 u39 39) u56 56),Z4284⟩,⟨⟨Z269,(R Z6214 u116 116),Z269,Z269⟩,⟨Z1293,(R Z7196 u104 104),Z1293,Z1293⟩,(R (R u109 Z2328 109) u125 125),Z4844⟩,⟨⟨Z478,(R Z6574 u30 30),Z478,Z478⟩,⟨Z1410,(R (R (R Z7383 u16 16) u104 104) u116 116),Z1410,Z1410⟩,(R u60 Z2960 60),(R Z5080 u78 78)⟩,⟨⟨(R (R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47) u143 143),(R Z6830 u30 30),(R (R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1756,(R (R Z7601 u30 30) u118 118),Z1756,Z1756⟩,Z3613,(R (R Z5371 u29 29) u62 62)⟩⟩,⟨⟨⟨Z162,Z5978,Z162,Z162⟩,⟨(R (R Z1067 u29 29) u53 53),(R Z7007 u30 30),(R (R Z1067 u29 29) u53 53),(R (R Z1067 u29 29) u53 53)⟩,Z2201,(R Z4506 u62 62)⟩,⟨⟨(R u23 Z308 23),Z6298,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1327,(R Z7294 u16 16),Z1327,Z1327⟩,(R Z2483 u104 104),(R Z4909 u78 78)⟩,⟨⟨(R u43 Z519 43),Z6717,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u32 Z1430 32),(R Z7418 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2998 u124 124),(R Z5133 u78 78)⟩,⟨⟨Z821,(R (R Z6857 u31 31) u104 104),Z821,Z821⟩,⟨(R u107 Z1819 107),(R (R Z7735 u30 30) u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z3793,(R Z5452 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5479 u62 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z6870 u104 104) u118 118),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1837,(R Z7748 u104 104),Z1837,Z1837⟩,Z3810⟩,⟨⟨Z167,(R Z6000 u31 31),Z167,Z167⟩,⟨(R Z1090 u87 87),(R (R Z7027 u116 116) u118 118),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u43 Z2214 43),(R (R Z4545 u29 29) u62 62)⟩,⟨⟨Z333,(R Z6314 u30 30),Z333,Z333⟩,⟨Z1338,(R Z7300 u16 16),Z1338,Z1338⟩,(R u113 Z2509 113),Z4922⟩,⟨⟨(R u43 Z530 43),Z6729,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1442,Z7442,Z1442,Z1442⟩,(R (R (R u60 (R Z3074 u59 59) 60) u64 64) u188 188),(R (R (R Z5146 u29 29) u62 62) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z6907,Z920,Z920⟩,⟨(R u109 Z1930 109),(R (R (R Z7803 u31 31) u104 104) u116 116),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z4041 u62 62)⟩,⟨⟨Z193,(R Z6072 u31 31),Z193,Z193⟩,⟨Z1129,(R Z7076 u104 104),Z1129,Z1129⟩,(R u107 Z2241 107),(R Z4701 u62 62)⟩,⟨⟨Z380,(R Z6418 u31 31),Z380,Z380⟩,⟨Z1354,(R (R Z7324 u16 16) u31 31),Z1354,Z1354⟩,(R u49 Z2527 49),Z4993⟩,⟨⟨(R (R Z591 u16 16) u140 140),(R Z6768 u16 16),(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨Z1509,(R (R Z7479 u116 116) u118 118),Z1509,Z1509⟩,Z3328,Z5213⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5693,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z6935,Z982,Z982⟩,(R (R Z1995 u104 104) u118 118),(R (R Z4181 u62 62) u78 78)⟩,⟨⟨Z249,(R Z6134 u30 30),Z249,Z249⟩,⟨Z1257,(R Z7173 u16 16),Z1257,Z1257⟩,(R u107 Z2277 107),Z4779⟩,⟨⟨(R u65 Z440 65),(R Z6534 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R (R Z7358 u16 16) u118 118),Z1393,Z1393⟩,(R u113 Z2726 113),(R Z5045 u62 62)⟩,⟨⟨Z617,Z6795,Z617,Z617⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z7555 u104 104),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,Z3495,(R Z5301 u62 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5826 u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R Z6992 u30 30),Z1009,Z1009⟩,(R u109 (R u107 Z2139 107) 109),Z4349⟩,⟨⟨Z283,(R Z6242 u16 16),Z283,Z283⟩,⟨Z1306,(R Z7242 u104 104),Z1306,Z1306⟩,(R u109 Z2361 109),Z4870⟩,⟨⟨Z499,(R (R Z6608 u31 31) u104 104),Z499,Z499⟩,⟨Z1416,Z7398,Z1416,Z1416⟩,Z2979,(R Z5093 u78 78)⟩,⟨⟨Z755,(R Z6839 u30 30),Z755,Z755⟩,⟨Z1772,(R Z7688 u30 30),Z1772,Z1772⟩,Z3639,(R Z5388 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5489 u39 39),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z6879 u118 118),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,(R (R Z7755 u104 104) u118 118),Z1853,Z1853⟩,Z3817⟩,⟨⟨Z177,Z6034,Z177,Z177⟩,⟨Z1095,(R Z7054 u16 16),Z1095,Z1095⟩,(R u107 Z2228 107),Z4603⟩,⟨⟨(R Z347 u87 87),(R Z6330 u116 116),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1342,(R Z7305 u16 16),Z1342,Z1342⟩,(R u113 Z2513 113),Z4940⟩,⟨⟨(R u107 Z547 107),(R Z6739 u30 30),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z7448 u116 116),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u128 Z3197 128),(R (R Z5163 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5636 u39 39) u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R Z6918 u16 16),Z927,Z927⟩,Z1955,(R Z4113 u62 62)⟩,⟨⟨(R u1 Z206 1),(R Z6080 u104 104),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1138,Z7097,Z1138,Z1138⟩,(R u43 Z2246 43),Z4745⟩,⟨⟨(R u88 Z385 88),(R Z6430 u116 116),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1358,(R (R Z7328 u16 16) u118 118),Z1358,Z1358⟩,(R u49 Z2531 49),(R Z5007 u29 29)⟩,⟨⟨Z602,(R (R Z6774 u16 16) u116 116),Z602,Z602⟩,⟨(R Z1517 u125 125),(R Z7517 u116 116),(R Z1517 u125 125),(R Z1517 u125 125)⟩,Z3359,(R Z5245 u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5730 u29 29) u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z6941 u116 116),Z986,Z986⟩,(R (R Z2046 u104 104) u119 119),Z4233⟩,⟨⟨Z258,(R Z6172 u16 16),Z258,Z258⟩,⟨(R (R Z1279 u29 29) u57 57),(R (R Z7179 u16 16) u30 30),(R (R Z1279 u29 29) u57 57),(R (R Z1279 u29 29) u57 57)⟩,(R u109 Z2315 109),Z4793⟩,⟨⟨Z469,(R Z6550 u116 116),Z469,Z469⟩,⟨Z1398,(R (R (R Z7365 u16 16) u30 30) u116 116),Z1398,Z1398⟩,(R (R Z2757 u53 53) u56 56),(R Z5067 u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z6800 u104 104),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7591 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z3505,Z5344⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5845 u39 39) u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1020 88),(R Z6996 u116 116),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z2175,Z4449⟩,⟨⟨(R Z294 u78 78),(R (R Z6260 u16 16) u30 30),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1311,Z7255,Z1311,Z1311⟩,(R u109 (R u107 Z2421 107) 109),(R Z4884 u39 39)⟩,⟨⟨(R Z507 u78 78),(R Z6630 u104 104),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 (R u32 Z1420 32) 60),(R Z7405 u104 104),(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,Z2991,(R (R Z5100 u62 62) u78 78)⟩,⟨⟨Z773,(R Z6844 u118 118),Z773,Z773⟩,⟨Z1779,(R (R Z7699 u30 30) u104 104),Z1779,Z1779⟩,Z3694,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5501 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6888,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1884 u104 104) u116 116),(R (R (R Z7772 u30 30) u31 31) u118 118),(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,Z3848⟩,⟨⟨Z184,Z6048,Z184,Z184⟩,⟨Z1114,(R (R Z7060 u16 16) u31 31),Z1114,Z1114⟩,(R u107 Z2233 107),(R Z4656 u39 39)⟩,⟨⟨Z353,Z6350,Z353,Z353⟩,⟨Z1346,(R Z7313 u16 16),Z1346,Z1346⟩,(R u113 Z2518 113),(R Z4950 u62 62)⟩,⟨⟨(R u107 Z556 107),(R Z6755 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1493,(R (R Z7456 u30 30) u116 116),Z1493,Z1493⟩,(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R (R Z5172 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5658 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,(R (R Z6923 u16 16) u30 30),Z933,Z933⟩,(R (R (R Z1968 u37 37) u46 46) u166 166),(R Z4126 u78 78)⟩,⟨⟨(R u65 Z227 65),(R Z6088 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u55 (R u23 Z1164 23) 55),(R Z7103 u118 118),(R u55 (R u23 Z1164 23) 55),(R u55 (R u23 Z1164 23) 55)⟩,(R u60 (R u43 Z2250 43) 60),(R Z4752 u78 78)⟩,⟨⟨(R u88 Z393 88),Z6496,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R (R Z1382 u31 31) u59 59) u155 155),(R (R Z7348 u16 16) u116 116),(R (R (R Z1382 u31 31) u59 59) u155 155),(R (R (R Z1382 u31 31) u59 59) u155 155)⟩,(R u113 Z2558 113),Z5024⟩,⟨⟨Z608,Z6782,Z608,Z608⟩,⟨Z1554,(R Z7527 u118 118),Z1554,Z1554⟩,Z3380,(R (R Z5266 u29 29) u62 62)⟩⟩,⟨⟨⟨Z88,(R (R Z5741 u29 29) u62 62),Z88,Z88⟩,⟨Z992,Z6961,Z992,Z992⟩,Z2062,(R Z4245 u62 62)⟩,⟨⟨Z263,(R Z6198 u30 30),Z263,Z263⟩,⟨Z1286,Z7191,Z1286,Z1286⟩,(R u109 Z2322 109),(R Z4811 u62 62)⟩,⟨⟨Z475,Z6562,Z475,Z475⟩,⟨Z1407,(R (R Z7378 u16 16) u116 116),Z1407,Z1407⟩,(R u113 Z2934 113),(R Z5076 u78 78)⟩,⟨⟨(R (R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46) u142 142),(R Z6809 u30 30),(R (R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1742,(R Z7598 u30 30),Z1742,Z1742⟩,Z3559,Z5358⟩⟩,⟨⟨⟨Z159,Z5962,Z159,Z159⟩,⟨(R u88 Z1032 88),(R (R Z7003 u30 30) u104 104),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z2196,Z4493⟩,⟨⟨(R Z298 u78 78),(R (R Z6278 u16 16) u118 118),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1321,(R Z7274 u118 118),Z1321,Z1321⟩,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z4896 u62 62)⟩,⟨⟨(R Z511 u78 78),(R (R Z6676 u116 116) u118 118),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 Z1424 32),(R Z7414 u30 30),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R Z2995 u124 124),(R (R Z5125 u62 62) u78 78)⟩,⟨⟨Z808,(R (R Z6851 u30 30) u116 116),Z808,Z808⟩,⟨Z1784,(R Z7721 u104 104),Z1784,Z1784⟩,Z3771,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5603 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,(R Z6897 u118 118),Z905,Z905⟩,⟨(R (R Z1889 u104 104) u116 116),(R (R (R Z7782 u30 30) u104 104) u116 116),(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,Z4029⟩,⟨⟨Z189,Z6064,Z189,Z189⟩,⟨(R u88 Z1123 88),Z7068,(R u88 Z1123 88),(R u88 Z1123 88)⟩,(R u107 Z2237 107),Z4675⟩,⟨⟨Z366,Z6406,Z366,Z366⟩,⟨Z1350,(R Z7318 u16 16),Z1350,Z1350⟩,(R u49 Z2523 49),Z4979⟩,⟨⟨Z579,Z6762,Z579,Z579⟩,⟨Z1500,(R (R Z7463 u31 31) u116 116),Z1500,Z1500⟩,Z3324,Z5195⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u51 51),(R (R Z6927 u16 16) u116 116),(R Z960 u51 51),(R Z960 u51 51)⟩,(R Z1991 u104 104),(R (R Z4146 u29 29) u78 78)⟩,⟨⟨(R u65 Z237 65),Z6112,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z7141 u30 30) u118 118),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,(R u107 Z2270 107),(R (R Z4761 u39 39) u78 78)⟩,⟨⟨(R u1 Z414 1),(R Z6514 u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R (R Z7354 u16 16) u31 31),Z1388,Z1388⟩,(R (R Z2626 u116 116) u119 119),(R Z5034 u62 62)⟩,⟨⟨Z613,(R Z6787 u104 104),Z613,Z613⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z7535 u30 30) u118 118),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,Z3488,(R Z5290 u62 62)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5797 u39 39),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R Z6966 u116 116),Z999,Z999⟩,(R (R Z2073 u39 39) u56 56),Z4293⟩,⟨⟨Z271,(R Z6218 u118 118),Z271,Z271⟩,⟨Z1301,Z7200,Z1301,Z1301⟩,(R u109 Z2356 109),(R Z4847 u62 62)⟩,⟨⟨Z483,(R (R Z6582 u30 30) u116 116),Z483,Z483⟩,⟨Z1411,(R (R Z7386 u16 16) u104 104),Z1411,Z1411⟩,(R u60 Z2961 60),(R (R Z5081 u39 39) u78 78)⟩,⟨⟨(R (R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47) u143 143),(R Z6833 u104 104),(R (R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1768,(R (R Z7608 u31 31) u118 118),Z1768,Z1768⟩,Z3632,Z5382⟩⟩,⟨⟨⟨Z163,Z5986,Z163,Z163⟩,⟨Z1076,(R (R Z7012 u31 31) u118 118),Z1076,Z1076⟩,Z2202,(R Z4508 u62 62)⟩,⟨⟨(R u23 Z314 23),Z6306,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1334,(R Z7296 u16 16),Z1334,Z1334⟩,(R (R (R (R u49 Z2505 49) u51 51) u53 53) u57 57),(R Z4912 u78 78)⟩,⟨⟨(R u43 Z521 43),Z6721,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 (R u32 Z1431 32) 60),Z7434,(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,(R u107 Z3041 107),(R (R Z5136 u62 62) u78 78)⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R Z6858 u31 31) u116 116),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u107 Z1827 107),(R (R Z7736 u30 30) u116 116),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z3794,(R Z5459 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5482,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z6872 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,(R Z7749 u116 116),Z1847,Z1847⟩,Z3811⟩,⟨⟨Z172,(R Z6012 u116 116),Z172,Z172⟩,⟨(R Z1091 u87 87),(R Z7029 u116 116),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R (R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59) u171 171),(R (R Z4546 u29 29) u62 62)⟩,⟨⟨Z335,(R Z6316 u30 30),Z335,Z335⟩,⟨Z1339,(R (R Z7301 u16 16) u104 104),Z1339,Z1339⟩,(R u113 Z2510 113),Z4932⟩,⟨⟨(R u43 Z531 43),(R Z6732 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1447,(R Z7444 u30 30),Z1447,Z1447⟩,(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188),(R Z5157 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5623 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R Z6908 u30 30),Z923,Z923⟩,⟨(R u109 Z1931 109),(R Z7828 u118 118),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z4042 u62 62)⟩,⟨⟨Z194,Z6074,Z194,Z194⟩,⟨(R u88 Z1132 88),(R Z7077 u116 116),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u43 Z2243 43),(R Z4703 u62 62)⟩,⟨⟨Z381,(R Z6420 u31 31),Z381,Z381⟩,⟨Z1355,(R Z7325 u16 16),Z1355,Z1355⟩,(R u49 Z2528 49),Z4994⟩,⟨⟨Z593,(R Z6769 u16 16),Z593,Z593⟩,⟨(R Z1514 u125 125),(R Z7484 u118 118),(R Z1514 u125 125),(R Z1514 u125 125)⟩,Z3351,Z5217⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5700 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z983 u87 87),Z6936,(R Z983 u87 87),(R Z983 u87 87)⟩,Z2035,(R (R Z4182 u62 62) u78 78)⟩,⟨⟨Z250,(R Z6136 u30 30),Z250,Z250⟩,⟨(R Z1275 u29 29),(R Z7175 u16 16),(R Z1275 u29 29),(R Z1275 u29 29)⟩,(R Z2294 u124 124),(R Z4782 u62 62)⟩,⟨⟨(R u65 Z449 65),(R Z6538 u31 31),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R (R Z7362 u16 16) u30 30) u31 31),Z1394,Z1394⟩,(R (R (R Z2731 u118 118) u119 119) u125 125),(R Z5049 u62 62)⟩,⟨⟨(R u109 Z657 109),Z6796,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R Z7584 u118 118),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,Z3496,(R Z5305 u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5830 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1016 88),(R Z6993 u31 31),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u109 (R u107 Z2140 107) 109),Z4350⟩,⟨⟨Z286,(R Z6244 u16 16),Z286,Z286⟩,⟨Z1307,Z7246,Z1307,Z1307⟩,(R u109 Z2363 109),(R Z4874 u62 62)⟩,⟨⟨Z500,(R (R Z6612 u31 31) u116 116),Z500,Z500⟩,⟨(R u60 Z1417 60),Z7401,(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2982,(R Z5094 u78 78)⟩,⟨⟨Z758,(R Z6840 u31 31),Z758,Z758⟩,⟨Z1775,(R Z7689 u31 31),Z1775,Z1775⟩,Z3641,Z5392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5492 u39 39) u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6884,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R (R Z7759 u116 116) u118 118),Z1856,Z1856⟩,Z3823⟩,⟨⟨Z178,(R Z6038 u16 16),Z178,Z178⟩,⟨Z1101,(R Z7055 u16 16),Z1101,Z1101⟩,(R u107 Z2229 107),Z4604⟩,⟨⟨(R Z349 u87 87),(R Z6332 u116 116),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1343,(R Z7307 u16 16),Z1343,Z1343⟩,(R u113 Z2514 113),Z4943⟩,⟨⟨(R u107 Z548 107),(R Z6743 u116 116),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z7449 u118 118),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u128 Z3200 128),(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5638,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,(R Z6919 u16 16),Z930,Z930⟩,Z1956,(R Z4115 u62 62)⟩,⟨⟨(R u65 Z221 65),(R Z6082 u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u118 118),(R Z7098 u30 30),(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R u43 Z2247 43),Z4746⟩,⟨⟨(R u88 Z387 88),(R Z6434 u118 118),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1359,(R Z7330 u16 16),Z1359,Z1359⟩,(R u49 Z2532 49),(R (R Z5010 u29 29) u62 62)⟩,⟨⟨Z603,(R (R Z6775 u16 16) u118 118),Z603,Z603⟩,⟨(R Z1518 u125 125),(R Z7522 u30 30),(R Z1518 u125 125),(R Z1518 u125 125)⟩,Z3373,Z5253⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5733 u29 29) u39 39),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z988 u87 87),Z6944,(R Z988 u87 87),(R Z988 u87 87)⟩,(R (R Z2047 u104 104) u119 119),Z4234⟩,⟨⟨Z259,Z6178,Z259,Z259⟩,⟨Z1281,(R (R Z7183 u16 16) u116 116),Z1281,Z1281⟩,(R u109 Z2317 109),Z4794⟩,⟨⟨Z470,(R Z6552 u116 116),Z470,Z470⟩,⟨Z1399,(R (R (R Z7366 u16 16) u30 30) u118 118),Z1399,Z1399⟩,(R (R Z2759 u53 53) u62 62),(R Z5068 u78 78)⟩,⟨⟨(R u109 Z664 109),(R Z6801 u116 116),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7592 u116 116),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z3506,Z5346⟩⟩,⟨⟨⟨Z139,(R Z5855 u62 62),Z139,Z139⟩,⟨(R u88 Z1021 88),(R Z6997 u118 118),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R (R (R Z2176 u41 41) u46 46) u170 170),Z4451⟩,⟨⟨(R Z295 u78 78),(R (R Z6262 u16 16) u31 31),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1315,(R (R Z7259 u30 30) u104 104),Z1315,Z1315⟩,Z2435,(R (R Z4887 u39 39) u62 62)⟩,⟨⟨(R Z508 u78 78),(R Z6638 u118 118),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1421,(R Z7406 u116 116),Z1421,Z1421⟩,Z2992,(R Z5118 u78 78)⟩,⟨⟨Z774,(R (R Z6848 u30 30) u31 31),Z774,Z774⟩,⟨Z1780,(R (R Z7701 u30 30) u118 118),Z1780,Z1780⟩,Z3696,(R Z5406 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R Z6892 u30 30),Z883,Z883⟩,⟨(R (R Z1886 u104 104) u116 116),(R (R Z7776 u30 30) u104 104),(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,Z3854⟩,⟨⟨Z185,Z6050,Z185,Z185⟩,⟨(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R Z7062 u16 16) u104 104),(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R (R Z1116 u24 24) u30 30) u150 150)⟩,(R u107 Z2234 107),(R (R Z4666 u39 39) u62 62)⟩,⟨⟨Z354,(R Z6366 u30 30),Z354,Z354⟩,⟨Z1347,(R (R Z7314 u16 16) u104 104),Z1347,Z1347⟩,(R u113 Z2519 113),Z4953⟩,⟨⟨(R u107 Z557 107),(R Z6758 u104 104),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1494,(R (R Z7457 u30 30) u118 118),Z1494,Z1494⟩,Z3317,(R (R Z5173 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R (R Z6924 u16 16) u31 31),Z934,Z934⟩,Z1976,(R Z4138 u78 78)⟩,⟨⟨(R u65 Z231 65),Z6094,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u55 (R u23 Z1167 23) 55),(R Z7128 u30 30),(R u55 (R u23 Z1167 23) 55),(R u55 (R u23 Z1167 23) 55)⟩,(R u43 Z2251 43),(R (R Z4757 u29 29) u78 78)⟩,⟨⟨(R u88 Z396 88),(R Z6498 u30 30),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1383 u31 31) u59 59) u155 155),(R (R Z7349 u16 16) u118 118),(R (R (R Z1383 u31 31) u59 59) u155 155),(R (R (R Z1383 u31 31) u59 59) u155 155)⟩,(R (R Z2574 u116 116) u118 118),(R Z5027 u62 62)⟩,⟨⟨Z610,Z6783,Z610,Z610⟩,⟨Z1563,(R (R Z7531 u30 30) u31 31),Z1563,Z1563⟩,Z3412,Z5280⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5745 u29 29) u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z993,(R Z6962 u30 30),Z993,Z993⟩,Z2064,(R Z4246 u62 62)⟩,⟨⟨Z267,(R Z6204 u31 31),Z267,Z267⟩,⟨Z1287,Z7192,Z1287,Z1287⟩,(R u109 Z2324 109),Z4833⟩,⟨⟨Z476,Z6564,Z476,Z476⟩,⟨Z1408,(R (R Z7379 u16 16) u118 118),Z1408,Z1408⟩,(R Z2942 u125 125),(R (R Z5077 u29 29) u78 78)⟩,⟨⟨(R (R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46) u142 142),(R Z6812 u104 104),(R (R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1754,(R (R Z7599 u30 30) u104 104),Z1754,Z1754⟩,Z3560,(R Z5361 u62 62)⟩⟩,⟨⟨⟨Z160,(R Z5968 u16 16),Z160,Z160⟩,⟨(R Z1039 u116 116),(R (R Z7004 u30 30) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2198,Z4495⟩,⟨⟨(R Z299 u78 78),(R (R Z6280 u16 16) u118 118),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1322,(R Z7281 u104 104),Z1322,Z1322⟩,(R u128 Z2477 128),(R Z4905 u78 78)⟩,⟨⟨Z512,(R Z6694 u118 118),Z512,Z512⟩,⟨(R u60 (R u32 Z1426 32) 60),(R Z7415 u31 31),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,(R Z2996 u124 124),(R Z5130 u78 78)⟩,⟨⟨Z810,(R (R Z6852 u30 30) u118 118),Z810,Z810⟩,⟨(R u107 Z1815 107),(R (R Z7733 u30 30) u31 31),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z3773,(R Z5441 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5606 u29 29) u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,Z6899,Z906,Z906⟩,⟨(R u109 Z1918 109),(R (R (R Z7783 u30 30) u104 104) u118 118),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z4030⟩,⟨⟨Z190,(R Z6066 u30 30),Z190,Z190⟩,⟨(R u88 Z1124 88),Z7072,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u107 Z2238 107),(R Z4685 u62 62)⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z6410,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,⟨Z1351,(R Z7321 u16 16),Z1351,Z1351⟩,(R u49 Z2524 49),Z4982⟩,⟨⟨(R (R Z586 u16 16) u140 140),(R Z6764 u16 16),(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨Z1503,(R (R Z7464 u31 31) u118 118),Z1503,Z1503⟩,Z3325,Z5199⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5685 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R (R Z6928 u16 16) u118 118),Z970,Z970⟩,(R (R Z1992 u104 104) u118 118),(R Z4166 u78 78)⟩,⟨⟨(R u65 Z239 65),Z6116,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z7158 u104 104) u116 116),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,(R u107 Z2272 107),(R Z4763 u78 78)⟩,⟨⟨(R u1 Z420 1),(R Z6516 u116 116),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1389,(R Z7355 u16 16),Z1389,Z1389⟩,(R u60 Z2643 60),(R Z5037 u39 39)⟩,⟨⟨Z614,(R Z6788 u116 116),Z614,Z614⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z7541 u31 31) u116 116),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,Z3489,(R Z5293 u39 39)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5802,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z6982,Z1003,Z1003⟩,(R (R Z2074 u39 39) u56 56),Z4294⟩,⟨⟨Z272,(R Z6234 u16 16),Z272,Z272⟩,⟨Z1302,Z7217,Z1302,Z1302⟩,(R u109 Z2357 109),(R Z4854 u29 29)⟩,⟨⟨Z485,(R (R Z6586 u30 30) u118 118),Z485,Z485⟩,⟨Z1412,(R (R (R Z7388 u16 16) u116 116) u118 118),Z1412,Z1412⟩,(R u60 Z2962 60),(R Z5082 u78 78)⟩,⟨⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R Z6834 u116 116),(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1769,(R (R Z7618 u104 104) u116 116),Z1769,Z1769⟩,Z3633,(R Z5383 u39 39)⟩⟩,⟨⟨⟨Z164,Z5990,Z164,Z164⟩,⟨Z1077,(R Z7016 u104 104),Z1077,Z1077⟩,Z2203,(R Z4533 u29 29)⟩,⟨⟨Z328,Z6308,Z328,Z328⟩,⟨Z1335,(R Z7297 u16 16),Z1335,Z1335⟩,(R u113 Z2506 113),(R Z4913 u78 78)⟩,⟨⟨(R u43 Z522 43),(R Z6722 u30 30),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 (R u32 Z1432 32) 60),(R Z7435 u30 30),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,(R u107 Z3045 107),(R (R Z5139 u29 29) u78 78)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z6863 u104 104),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u107 Z1828 107),(R (R Z7737 u30 30) u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z3795,(R (R Z5462 u29 29) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5483,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z6874 u116 116) u118 118),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R Z7750 u118 118),Z1849,Z1849⟩,Z3813⟩,⟨⟨Z175,(R Z6014 u118 118),Z175,Z175⟩,⟨Z1093,(R Z7032 u118 118),Z1093,Z1093⟩,(R u107 Z2226 107),(R (R Z4548 u29 29) u62 62)⟩,⟨⟨Z341,(R Z6318 u31 31),Z341,Z341⟩,⟨Z1340,(R (R Z7302 u16 16) u116 116),Z1340,Z1340⟩,(R u113 Z2511 113),(R Z4935 u62 62)⟩,⟨⟨(R u107 Z542 107),Z6733,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1453,(R Z7445 u31 31),Z1453,Z1453⟩,(R (R (R u60 (R Z3077 u59 59) 60) u64 64) u188 188),(R Z5159 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5630 u62 62),Z35,Z35⟩,⟨Z924,Z6915,Z924,Z924⟩,⟨Z1939,(R (R Z7838 u104 104) u118 118),Z1939,Z1939⟩,(R Z4043 u62 62)⟩,⟨⟨(R u1 Z195 1),Z6076,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1133 88),(R Z7078 u118 118),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u43 Z2244 43),(R Z4733 u78 78)⟩,⟨⟨(R u88 Z382 88),Z6422,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1356,(R (R Z7326 u16 16) u104 104),Z1356,Z1356⟩,(R u49 Z2529 49),(R Z5000 u62 62)⟩,⟨⟨Z596,(R (R Z6770 u16 16) u30 30),Z596,Z596⟩,⟨(R Z1515 u125 125),Z7491,(R Z1515 u125 125),(R Z1515 u125 125)⟩,Z3352,(R Z5220 u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5720 u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z984 u87 87),(R Z6937 u30 30),(R Z984 u87 87),(R Z984 u87 87)⟩,(R (R Z2043 u104 104) u119 119),(R (R Z4183 u62 62) u78 78)⟩,⟨⟨Z251,(R Z6140 u31 31),Z251,Z251⟩,⟨(R (R Z1276 u29 29) u57 57),(R Z7177 u16 16),(R (R Z1276 u29 29) u57 57),(R (R Z1276 u29 29) u57 57)⟩,(R u109 Z2313 109),Z4790⟩,⟨⟨Z455,(R Z6540 u31 31),Z455,Z455⟩,⟨Z1395,(R (R Z7363 u16 16) u30 30),Z1395,Z1395⟩,(R (R (R Z2755 u53 53) u56 56) u62 62),(R Z5057 u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z6797 u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z7588 u30 30),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,Z3498,Z5322⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5838 u39 39),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,Z6994,Z1017,Z1017⟩,(R u109 (R u107 Z2141 107) 109),Z4351⟩,⟨⟨Z289,(R Z6252 u16 16),Z289,Z289⟩,⟨Z1309,(R Z7248 u30 30),Z1309,Z1309⟩,(R u109 (R u107 Z2409 107) 109),Z4878⟩,⟨⟨Z501,(R (R Z6616 u31 31) u118 118),Z501,Z501⟩,⟨(R u32 Z1418 32),(R Z7402 u30 30),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2989,(R (R Z5095 u39 39) u78 78)⟩,⟨⟨Z764,(R Z6842 u104 104),Z764,Z764⟩,⟨Z1777,(R Z7693 u118 118),Z1777,Z1777⟩,Z3690,(R Z5395 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5494,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6885 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,(R Z7764 u118 118),Z1867,Z1867⟩,Z3842⟩,⟨⟨Z181,(R Z6040 u16 16),Z181,Z181⟩,⟨Z1102,(R Z7058 u16 16),Z1102,Z1102⟩,(R u107 Z2230 107),(R Z4654 u39 39)⟩,⟨⟨(R Z350 u87 87),(R Z6336 u118 118),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1344,(R Z7310 u16 16),Z1344,Z1344⟩,(R u113 Z2515 113),Z4946⟩,⟨⟨(R u107 Z551 107),Z6749,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1464 u96 96) u124 124),Z7451,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R (R Z3209 u118 118) u125 125),(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5641 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,(R Z6921 u16 16),Z931,Z931⟩,Z1959,(R Z4116 u62 62)⟩,⟨⟨(R u65 Z225 65),(R Z6084 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1160 23),(R Z7101 u104 104),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u60 (R u43 Z2248 43) 60),(R Z4749 u62 62)⟩,⟨⟨Z390,Z6442,Z390,Z390⟩,⟨Z1360,(R Z7343 u16 16),Z1360,Z1360⟩,(R u113 Z2556 113),Z5021⟩,⟨⟨Z604,(R Z6777 u16 16),Z604,Z604⟩,⟨Z1550,(R Z7523 u31 31),Z1550,Z1550⟩,Z3375,(R Z5256 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5736 u29 29) u39 39) u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z6949,Z989,Z989⟩,(R Z2048 u119 119),Z4235⟩,⟨⟨Z261,Z6182,Z261,Z261⟩,⟨Z1283,(R (R Z7184 u16 16) u118 118),Z1283,Z1283⟩,(R u109 Z2319 109),(R Z4797 u62 62)⟩,⟨⟨Z471,(R Z6554 u118 118),Z471,Z471⟩,⟨Z1403,(R (R Z7368 u16 16) u30 30),Z1403,Z1403⟩,(R u113 Z2921 113),(R (R Z5071 u62 62) u78 78)⟩,⟨⟨(R (R (R (R Z692 u13 13) u16 16) u30 30) u142 142),(R Z6802 u118 118),(R (R (R (R Z692 u13 13) u16 16) u30 30) u142 142),(R (R (R (R Z692 u13 13) u16 16) u30 30) u142 142)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7593 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z3517,Z5347⟩⟩,⟨⟨⟨Z141,Z5956,Z141,Z141⟩,⟨(R u88 Z1026 88),Z6999,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R (R (R Z2177 u41 41) u46 46) u170 170),(R Z4461 u62 62)⟩,⟨⟨Z296,(R (R Z6264 u16 16) u31 31),Z296,Z296⟩,⟨Z1316,(R (R Z7261 u30 30) u118 118),Z1316,Z1316⟩,(R (R (R (R Z2457 u16 16) u46 46) u47 47) u176 176),Z4889⟩,⟨⟨Z509,(R (R Z6658 u104 104) u118 118),Z509,Z509⟩,⟨(R u60 Z1422 60),Z7412,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R Z2993 u124 124),(R Z5119 u78 78)⟩,⟨⟨Z775,(R Z6849 u30 30),Z775,Z775⟩,⟨Z1781,(R Z7703 u30 30),Z1781,Z1781⟩,Z3756,(R Z5410 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R Z6895 u104 104),Z894,Z894⟩,⟨(R Z1887 u116 116),(R (R Z7777 u30 30) u116 116),(R Z1887 u116 116),(R Z1887 u116 116)⟩,Z3866⟩,⟨⟨Z187,Z6058,Z187,Z187⟩,⟨(R (R (R Z1121 u24 24) u30 30) u150 150),(R (R Z7064 u16 16) u118 118),(R (R (R Z1121 u24 24) u30 30) u150 150),(R (R (R Z1121 u24 24) u30 30) u150 150)⟩,(R u107 Z2235 107),(R (R Z4668 u39 39) u62 62)⟩,⟨⟨Z357,(R Z6372 u31 31),Z357,Z357⟩,⟨Z1348,(R (R Z7315 u16 16) u116 116),Z1348,Z1348⟩,(R u113 Z2521 113),Z4961⟩,⟨⟨(R u107 Z558 107),(R Z6759 u116 116),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1497,(R Z7459 u30 30),Z1497,Z1497⟩,Z3318,(R (R (R Z5176 u39 39) u62 62) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z6925 u16 16),Z936,Z936⟩,Z1987,(R Z4142 u78 78)⟩,⟨⟨(R u65 Z232 65),(R Z6108 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1239 88),(R Z7132 u116 116),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u60 (R u43 Z2252 43) 60),(R Z4759 u78 78)⟩,⟨⟨(R Z401 u104 104),(R Z6504 u31 31),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R (R Z1385 u31 31) u59 59) u155 155),(R Z7351 u16 16),(R (R (R Z1385 u31 31) u59 59) u155 155),(R (R (R Z1385 u31 31) u59 59) u155 155)⟩,(R u113 Z2616 113),Z5030⟩,⟨⟨Z611,(R Z6784 u30 30),Z611,Z611⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z7533 u30 30) u104 104),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,Z3417,(R Z5283 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5790,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R Z6963 u31 31),Z997,Z997⟩,Z2067,(R Z4247 u62 62)⟩,⟨⟨Z268,Z6206,Z268,Z268⟩,⟨Z1292,(R Z7193 u30 30),Z1292,Z1292⟩,(R u109 Z2326 109),(R Z4836 u62 62)⟩,⟨⟨Z477,(R (R Z6572 u30 30) u31 31),Z477,Z477⟩,⟨Z1409,(R Z7381 u16 16),Z1409,Z1409⟩,Z2946,(R Z5079 u78 78)⟩,⟨⟨Z724,(R Z6813 u116 116),Z724,Z724⟩,⟨Z1755,(R (R Z7600 u30 30) u116 116),Z1755,Z1755⟩,Z3561,(R Z5368 u29 29)⟩⟩,⟨⟨⟨Z161,Z5972,Z161,Z161⟩,⟨(R u23 Z1045 23),(R (R Z7005 u30 30) u118 118),(R u23 Z1045 23),(R u23 Z1045 23)⟩,Z2199,(R Z4505 u62 62)⟩,⟨⟨Z300,(R Z6288 u16 16),Z300,Z300⟩,⟨Z1323,(R Z7293 u16 16),Z1323,Z1323⟩,(R u128 Z2480 128),(R Z4908 u78 78)⟩,⟨⟨(R u43 Z516 43),(R Z6715 u16 16),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u60 Z1428 60),(R Z7417 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2997,(R Z5132 u78 78)⟩,⟨⟨Z812,(R Z6854 u30 30),Z812,Z812⟩,⟨(R u107 Z1818 107),(R Z7734 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z3774,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,(R Z6901 u16 16),Z907,Z907⟩,⟨(R u109 Z1924 109),(R (R (R Z7787 u30 30) u116 116) u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z4031⟩,⟨⟨Z191,(R Z6068 u30 30),Z191,Z191⟩,⟨Z1126,(R Z7073 u30 30),Z1126,Z1126⟩,(R u107 Z2239 107),(R Z4686 u62 62)⟩,⟨⟨(R (R Z376 u24 24) u136 136),(R Z6414 u30 30),(R (R Z376 u24 24) u136 136),(R (R Z376 u24 24) u136 136)⟩,⟨Z1352,(R Z7322 u16 16),Z1352,Z1352⟩,(R u49 Z2525 49),Z4985⟩,⟨⟨(R (R Z588 u16 16) u140 140),(R Z6765 u16 16),(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨Z1504,(R (R Z7474 u104 104) u116 116),Z1504,Z1504⟩,Z3326,Z5203⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5688 u39 39),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z6930 u16 16),Z971,Z971⟩,(R (R Z1993 u104 104) u118 118),(R Z4168 u78 78)⟩,⟨⟨Z244,Z6118,Z244,Z244⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R Z7159 u104 104) u118 118),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,(R u107 Z2273 107),(R (R Z4766 u62 62) u78 78)⟩,⟨⟨(R u65 Z434 65),(R Z6518 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z7356 u16 16) u104 104),Z1390,Z1390⟩,(R u60 Z2648 60),(R (R Z5040 u39 39) u62 62)⟩,⟨⟨Z615,Z6791,Z615,Z615⟩,⟨Z1610,(R Z7546 u104 104),Z1610,Z1610⟩,Z3491,(R (R Z5296 u39 39) u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5821 u39 39) u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R Z6988 u118 118),Z1004,Z1004⟩,(R Z2075 u56 56),Z4295⟩,⟨⟨Z273,(R Z6236 u16 16),Z273,Z273⟩,⟨Z1304,Z7238,Z1304,Z1304⟩,(R u109 Z2358 109),(R (R Z4857 u29 29) u62 62)⟩,⟨⟨Z488,(R (R Z6588 u30 30) u118 118),Z488,Z488⟩,⟨Z1413,(R (R Z7390 u16 16) u116 116),Z1413,Z1413⟩,(R (R Z2971 u57 57) u62 62),(R Z5083 u78 78)⟩,⟨⟨Z752,(R Z6835 u118 118),Z752,Z752⟩,⟨Z1770,(R Z7621 u104 104),Z1770,Z1770⟩,Z3635,Z5384⟩⟩,⟨⟨⟨Z165,Z5992,Z165,Z165⟩,⟨Z1088,(R (R Z7022 u104 104) u116 116),Z1088,Z1088⟩,Z2204,(R Z4534 u29 29)⟩,⟨⟨Z330,Z6310,Z330,Z330⟩,⟨Z1336,(R (R Z7298 u16 16) u30 30),Z1336,Z1336⟩,(R u113 Z2507 113),(R Z4916 u78 78)⟩,⟨⟨(R u43 Z525 43),(R Z6725 u104 104),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1433 60),(R Z7438 u104 104),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R (R Z3047 u124 124) u127 127),(R (R (R Z5141 u29 29) u39 39) u78 78)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z6864 u116 116),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u107 Z1830 107),(R Z7739 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z3799,Z5475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21247 ok21247)
