import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s25285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135012667535654947) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 927847084408291392) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 16375873652) (lf 62127843418185) (lf 62127843418185)) (lf 66528306077753)) (node (node (lf 10403045515) (lf 864790088797028380) (lf 10403045515) (lf 10403045515)) (node (lf 1089971177462849698) (lf 78074452492296) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1876163) (lf 846773498377797674) (lf 1876163) (lf 1876163)) (lf 3277077)) (node (node (lf 1319049) (lf 9371720700947792756776) (lf 1319049) (lf 1319049)) (node (lf 11585104751532353863706) (lf 9002803818478277361676) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 131957033566376) (lf 12617924658) (lf 131957033566376) (lf 131957033566376)) (lf 3424597)) (node (node (lf 57728185999399) (lf 7527136372163099492404) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 9002803822876323872788) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712696983758) (lf 98966985670684))) (node (node (node (lf 872488965) (lf 1144026468625399884) (lf 872488965) (lf 872488965)) (node (lf 3288653839) (lf 1144019866925072448) (lf 3288653839) (lf 3288653839)) (node (lf 64327135043605) (lf 9002803831672416895012) (lf 64327135043605) (lf 64327135043605)) (lf 17114816747)) (node (node (lf 112159649513604) (lf 1144014369366392860) (lf 112159649513604) (lf 112159649513604)) (node (lf 11363716796102272647188) (lf 7674638242969750470664) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7852630117) (lf 936852087995236394) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 104464343318670) (lf 92367030485032) (lf 104464343318670) (lf 104464343318670)) (node (lf 516151) (lf 129751768203276) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 15570108472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235)) (node (node (lf 97318121824393) (lf 1135006070466150452) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893197963) (lf 129752305074196) (lf 13893197963) (lf 13893197963)) (lf 132507192107241) (lf 139648916504604))) (node (node (node (lf 13221601413) (lf 8053850179) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567661961230) (lf 1135019264605585484) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1810635) (lf 1098981674178215972) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700)) (node (node (lf 5435940873) (lf 138546787188764) (lf 5435940873) (lf 5435940873)) (node (lf 31339772796967) (lf 747685508469276684) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003074085041038983332) (lf 97868346441776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391803)) (node (node (lf 88255274414891845003001860) (lf 864785691287486508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926222979120) (lf 846774596010393614) (lf 175926222979120) (lf 175926222979120)) (node (lf 139104127639757) (lf 15973449838) (lf 139104127639757) (lf 139104127639757)) (lf 3285391)) (node (node (lf 94569476931722) (lf 9371810780636921724982) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 103365502828586) (lf 130306155323589) (lf 130306155323589)) (lf 7852679219) (lf 864790095440904244))) (node (node (node (lf 4899020807) (lf 92365419511836) (lf 4899020807) (lf 4899020807)) (node (lf 106114751766697) (lf 1144052852273938516) (lf 106114751766697) (lf 106114751766697)) (node (lf 8389369885) (lf 8781442903887011250214) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 12013756563) (lf 131948912312348) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 90169349013516) (lf 66524279136309) (lf 66524279136309)) (node (lf 66528037642281) (lf 8560226095687728234544) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 88859811120682653817520134) (lf 1144008871808499756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 6567779561946705330196) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 130857453863016) (lf 7584211047) (lf 7584211047)) (lf 3375485)) (node (node (lf 11068262641749675245580) (lf 918839882200711232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364644900102929465358) (lf 12617777208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 112434676557187077582389300) (lf 918841539252813888)))) (node (node (node (node (lf 1204357) (lf 1144021520621748288) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 1080969471202066496) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965261) (lf 8560036937906308562980) (lf 7583965261) (lf 7583965261)) (lf 1693419988130267192)) (node (node (lf 7453250302387237781643) (lf 1080962874132037660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1062937482117349384) (lf 1482805) (lf 1482805)) (node (lf 1892547) (lf 8707655929791062081578) (lf 1892547) (lf 1892547)) (lf 3375389)) (node (node (lf 1269907) (lf 819747499211669544) (lf 1269907) (lf 1269907)) (node (lf 139100905971885) (lf 1062926485121597452) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315742795) (lf 134152364916786) (lf 7315742795) (lf 7315742795)) (lf 3424599)) (node (node (lf 57727649128485) (lf 8855301945472603127860) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077023300) (lf 9002812830075578630164) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 62129856946225) (lf 107215269134364))) (node (node (node (lf 1409392645) (lf 1135020368882270286) (lf 1409392645) (lf 1409392645)) (node (lf 7449485327) (lf 1080976068271767624) (lf 7449485327) (lf 7449485327)) (node (lf 974919) (lf 9002812838871671652388) (lf 974919) (lf 974919)) (lf 1711436586065756252)) (node (node (lf 112161729912964) (lf 105558753935388) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517816152213) (lf 936823494652919816) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852564517) (lf 12617859114) (lf 7852564517) (lf 7852564517)) (lf 3391789)) (node (node (lf 303139) (lf 1144006672785342504) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 792721504877281294) (lf 12953575607) (lf 12953575607)) (node (lf 68727060930637) (lf 16375513144) (lf 68727060930637) (lf 68727060930637)) (lf 3342691)) (node (node (lf 128104984289445) (lf 9372026952319524274228) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 801730904363253796) (lf 44535388872717) (lf 44535388872717)) (lf 132507192074417) (lf 107213658980392))) (node (node (node (lf 7231862348606289805445) (lf 139646433230915) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 401453) (lf 1144026463994642508) (lf 401453) (lf 401453)) (node (lf 1663131) (lf 114360215797796) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 5436219405) (lf 1080976068271767580) (lf 5436219405) (lf 5436219405)) (node (lf 93694038668630720082395158) (lf 882793497290637324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7449927719) (lf 1071953475719856176) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 125906229469349) (lf 864785692898099244) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305052832) (lf 1071960074937548814) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139104396091565) (lf 8560226106682844512324) (lf 139104396091565) (lf 139104396091565)) (lf 3506545)) (node (node (lf 128654337392778) (lf 100062001266742) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323533) (lf 1062942981286101034) (lf 130306155323533) (lf 130306155323533)) (lf 137455330025650) (lf 98964100112436))) (node (node (node (lf 11342520455) (lf 1144006672784883740) (lf 11342520455) (lf 11342520455)) (node (lf 105564995944616) (lf 138546787582048) (lf 105564995944616) (lf 105564995944616)) (node (lf 1040479) (lf 1044926379994841126) (lf 1040479) (lf 1040479)) (lf 3514795)) (node (node (lf 46731190509573) (lf 131949449314332) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953542185) (lf 765688906225369100) (lf 35737953542185) (lf 35737953542185)) (node (lf 108807751488355205487820840) (lf 8781695110963702595632) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490121)) (node (node (lf 1035927981128999074) (lf 1144008871808598060) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115941660810297348) (lf 90169885884436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523735147) (lf 3473789)) (node (node (lf 97318390292621) (lf 1080969471201968192) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855844045002) (lf 129754989854828) (lf 130855844045002) (lf 130855844045002)) (lf 138554908754148) (lf 105558753960000)))) (node (node (node (node (lf 1335431) (lf 13086916680) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 1080969471202164800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7584096337) (lf 846770199440212004) (lf 7584096337) (lf 7584096337)) (lf 1024123)) (node (node (lf 3020136461) (lf 864791188308672540) (lf 3020136461) (lf 3020136461)) (node (lf 29140480991253) (lf 8560027915313891016712) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990851) (lf 8707664936990316838954) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 1279072873654468620) (lf 7527136365566029725736) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138551150149804) (lf 936852085981970444) (lf 138551150149804) (lf 138551150149804)) (node (lf 16040960235) (lf 1540152) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 31339370061833) (lf 98962489540660) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 1098959680723943444) (lf 1663051) (lf 1663051)) (lf 62129722695761) (lf 10939432988))) (node (node (node (lf 4630683653) (lf 131954482479188) (lf 4630683653) (lf 4630683653)) (node (lf 4228210703) (lf 139646433132616) (lf 4228210703) (lf 4228210703)) (node (lf 761931) (lf 1062939679261130788) (lf 761931) (lf 761931)) (lf 139105067245757)) (node (node (lf 647183) (lf 1135012667535654940) (lf 647183) (lf 647183)) (node (lf 134702859460773) (lf 114358336749576) (lf 134702859460773) (lf 134702859460773)) (node (lf 15638241477) (lf 9003056036550084984874) (lf 15638241477) (lf 15638241477)) (lf 3309875)) (node (node (lf 1351843) (lf 9297969755648862617644) (lf 1351843) (lf 1351843)) (node (lf 139650863194294) (lf 90169483231246) (lf 139650863194294) (lf 139650863194294)) (node (lf 110016824881924623630630988) (lf 12752224318) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309929)) (node (node (lf 1044931881915957412) (lf 864791188845625398) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827885064449117683724) (lf 765703206855852070) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057660081) (lf 878307491996762156))) (node (node (node (lf 4765048839) (lf 138551552344184) (lf 4765048839) (lf 4765048839)) (node (lf 7583834161) (lf 8053850196) (lf 7583834161) (lf 7583834161)) (node (lf 6510321741) (lf 130852890460196) (lf 6510321741) (lf 6510321741)) (lf 17114808558)) (node (node (lf 1225023082331226124) (lf 1080977167783411740) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015642841255) (lf 6272631652368769122316) (lf 105015642841255) (lf 105015642841255)) (node (lf 16040911015) (lf 882808892869345328) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 8412526040113757855906) (lf 9371810775139363586092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624206496) (lf 129751902421006) (lf 106115624206496) (lf 106115624206496)) (node (lf 130307497500845) (lf 8707908152260916215888) (lf 130307497500845) (lf 130307497500845)) (lf 3375481)) (node (node (lf 59926672416811) (lf 100063611977782) (lf 59926672416811) (lf 59926672416811)) (node (lf 8117504253868195217548) (lf 801737501433020464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329415253) (lf 878307492667850806))) (node (node (node (lf 1006739467) (lf 927836086473162780) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 9372081028500401651824) (lf 1466419) (lf 1466419)) (node (lf 193520556818512) (lf 1071960076548161574) (lf 193520556818512) (lf 193520556818512)) (lf 3293449)) (node (node (lf 12147925139) (lf 139646433427484) (lf 12147925139) (lf 12147925139)) (node (lf 11511056563710617616424) (lf 8707628891700623392780) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 108807751488355205353373736) (lf 129754184122416) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342667)) (node (node (lf 26940786663461) (lf 1144008871808794668) (lf 26940786663461) (lf 26940786663461)) (node (lf 125357547602052) (lf 846770198366470164) (lf 125357547602052) (lf 125357547602052)) (lf 140203907735783) (lf 3383707)) (node (node (lf 130303739125925) (lf 918839882737614912) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1062957274937262148) (lf 1712209) (lf 1712209)) (lf 138554908639412) (lf 105559559266368)))) (node (node (node (node (lf 1335443) (lf 138551552344136) (lf 1335443) (lf 1335443)) (node (lf 4228259883) (lf 1080969471739166784) (lf 4228259883) (lf 4228259883)) (node (lf 131955422773452) (lf 792723698129174564) (lf 131955422773452) (lf 131955422773452)) (lf 17114833147)) (node (node (lf 81000834017453136196747268) (lf 100062001020956) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 8560036922513145774088) (lf 64325255864357) (lf 64325255864357)) (node (lf 7315726437) (lf 1098971775351849002) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 12819112079) (lf 864783495485456424) (lf 12819112079) (lf 12819112079)) (node (lf 8523358271) (lf 8560226075896518934540) (lf 8523358271) (lf 8523358271)) (node (lf 16846282987) (lf 13153894456) (lf 16846282987) (lf 16846282987)) (lf 3490145)) (node (node (lf 89462576903014139050622984) (lf 98964100251700) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99740291179273090748661770) (lf 12617678868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13577312605488510992464) (lf 131954482479132))) (node (node (node (lf 11074084997) (lf 139651063988308) (lf 11074084997) (lf 11074084997)) (node (lf 7449600039) (lf 139646433427528) (lf 7449600039) (lf 7449600039)) (node (lf 1007691) (lf 882808892064038948) (lf 1007691) (lf 1007691)) (lf 1139548161054703836)) (node (node (lf 1006739465) (lf 5637734428) (lf 1006739465) (lf 1006739465)) (node (lf 1098981675319574676) (lf 6493920523659648335884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15906676901) (lf 134151828045866) (lf 15906676901) (lf 15906676901)) (lf 3408183)) (node (node (lf 1351717) (lf 819749696624312364) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 6494019603950962294798) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 110016824868412175078228012) (lf 13960183888) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3244397)) (node (node (lf 1400875) (lf 864791190456238134) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 11141382182) (lf 114912724082829) (lf 114912724082829)) (lf 8892402629997261095088) (lf 1135001675037114412))) (node (node (node (lf 11208351879) (lf 864783491727163420) (lf 11208351879) (lf 11208351879)) (node (lf 7583703085) (lf 1135039055815114836) (lf 7583703085) (lf 7583703085)) (node (lf 8389369941) (lf 792724797640802342) (lf 8389369941) (lf 8389369941)) (lf 3162371)) (node (node (lf 1812111379) (lf 131948912214044) (lf 1812111379) (lf 1812111379)) (node (lf 12752183462) (lf 846766899294666764) (lf 12752183462) (lf 12752183462)) (node (lf 66527500754985) (lf 12617908272) (lf 66527500754985) (lf 66527500754985)) (lf 3178821)) (node (node (lf 1368103) (lf 918828888426643500) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 87970862792724) (lf 581699) (lf 581699)) (node (lf 9298240007368015970476) (lf 129756331606096) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506553)) (node (node (lf 26941055082509) (lf 9298239977124063477814) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1071953479075741744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528306045013) (lf 107214598307894))) (node (node (node (lf 9597722763) (lf 94566053412892) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 720652915320127496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 106994141370981130044981282) (lf 8781587019075087368230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 1252030384766599174) (lf 774711500521963560) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1414197357364789290) (lf 792710503989641228) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1080992019110461608) (lf 1098976173398360114) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457359)) (node (node (lf 31339370061863) (lf 819754096281436212) (lf 31339370061863) (lf 31339370061863)) (node (lf 4899528711) (lf 6567833605142233874452) (lf 4899528711) (lf 4899528711)) (lf 1144046262788374758) (lf 3506559)) (node (node (lf 103915728511141) (lf 9298077853035035983936) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 15570567272) (lf 62128917192783) (lf 62128917192783)) (lf 8523800691) (lf 1080971125838446656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135012670153392192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 9298086860234290741312) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 6494001601647080685604) (lf 5436448841) (lf 5436448841)) (lf 1693419988264583272)) (node (node (lf 11476787339) (lf 98960878764060) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 6493920521460625080328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876131) (lf 7010555475006696325162) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 10738630792) (lf 7084360464600666636328) (lf 10738630792) (lf 10738630792)) (node (lf 106115557138605) (lf 96766418878476) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925227) (lf 104465550524466) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 57727112241161) (lf 7600923348458071916596) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 96766955749396) (lf 44535120437257) (lf 44535120437257)) (lf 1974385) (lf 100066497314844))) (node (node (node (lf 1409359877) (lf 113262784577614) (lf 1409359877) (lf 1409359877)) (node (lf 7449485351) (lf 9372081002112122585152) (lf 7449485351) (lf 7449485351)) (node (lf 12544308438262509879364) (lf 96768029491236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2072701)) (node (node (lf 918828891447050372) (lf 105557948629020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996995749) (lf 8560081958509419560968) (lf 103915996995749) (lf 103915996995749)) (node (lf 7315693637) (lf 1044938479052324906) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 12751995022) (lf 1080956277062631464) (lf 12751995022) (lf 12751995022)) (node (lf 8523341879) (lf 134149814779916) (lf 8523341879) (lf 8523341879)) (node (lf 1941613) (lf 1071986461069115448) (lf 1941613) (lf 1941613)) (lf 3228003)) (node (node (lf 128104984289447) (lf 1144013269855109172) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 134150351650836) (lf 1679437) (lf 1679437)) (lf 132507192107217) (lf 139651063988252))) (node (node (node (lf 11074183301) (lf 13087211616) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567661928462) (lf 1144026463994544204) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 2056413) (lf 12617809956) (lf 2056413) (lf 2056413)) (lf 1139544861982818492)) (node (node (lf 5436219407) (lf 139646433034268) (lf 5436219407) (lf 5436219407)) (node (lf 31339772796951) (lf 765699906978791436) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892455) (lf 936845484885475376) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 88255274414894044026257412) (lf 7527136367765052981292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 103363622928398) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127639725) (lf 16376103028) (lf 139104127639725) (lf 139104127639725)) (lf 3375473)) (node (node (lf 128654404575394) (lf 918834385179476022) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912724033677) (lf 855777398426681386) (lf 114912724033677) (lf 114912724033677)) (lf 16846332147) (lf 864790088998453300))) (node (node (node (lf 4899020805) (lf 1080956277062172700) (lf 4899020805) (lf 4899020805)) (node (lf 132503030833321) (lf 131949449314400) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980353229) (lf 96768163708966) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 97866870849683) (lf 8053850140) (lf 97866870849683) (lf 97866870849683)) (node (lf 35737953558569) (lf 91268860657676) (lf 35737953558569) (lf 35737953558569)) (node (lf 62129453998121) (lf 8707800048277673082928) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)) (node (node (lf 100616656707719) (lf 1080958476085887020) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 738671706507608084) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574799) (lf 134155988795496) (lf 69826572574799) (lf 69826572574799)) (lf 3391869)) (node (node (lf 11068532859376786292748) (lf 927847081589669952) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929432590) (lf 129753110380600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434676543674628493180980) (lf 927848738507571264)))) (node (node (node (node (lf 1597573) (lf 112155286896675) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 105561170018368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 91270471270436) (lf 62128917192777) (lf 62128917192777)) (lf 2056315)) (node (node (lf 1155085) (lf 98964099989532) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 10738532360) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990891) (lf 9002803834970951778346) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 1269899) (lf 9297978760649094119464) (lf 1269899) (lf 1269899)) (node (lf 105565801316524) (lf 1098955282677432332) (lf 105565801316524) (lf 105565801316524)) (node (lf 7315742763) (lf 104466221613112) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 31338833158153) (lf 864790092555223092) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101424440460528091144) (lf 97866467393556) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 62129856913489) (lf 13086818332))) (node (node (node (lf 2483134469) (lf 1144027568137027662) (lf 2483134469) (lf 2483134469)) (node (lf 4228210727) (lf 1080977167783411784) (lf 4228210727) (lf 4228210727)) (node (lf 581655) (lf 97867541135396) (lf 581655) (lf 581655)) (lf 1711436586065690716)) (node (node (lf 1171471) (lf 105559559241756) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 1044909887320424456) (lf 134702322573477) (lf 134702322573477)) (node (lf 6778560549) (lf 104465013653546) (lf 6778560549) (lf 6778560549)) (lf 3457325)) (node (node (lf 319523) (lf 1080956277599633448) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 936836692953399310) (lf 140200686117047) (lf 140200686117047)) (node (lf 68727060930605) (lf 1044939579771912254) (lf 68727060930605) (lf 68727060930605)) (lf 3178857)) (node (node (lf 128104447385737) (lf 1135006070466347060) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 90170691354660) (lf 59928820162573) (lf 59928820162573)) (lf 132507191877809) (lf 864785690750451747))) (node (node (node (lf 1006706695) (lf 139651063988320) (lf 1006706695) (lf 1006706695)) (node (lf 7583703085) (lf 113257751511118) (lf 7583703085) (lf 7583703085)) (node (lf 2056347) (lf 127554355527716) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 5436219401) (lf 112158239719452) (lf 5436219401) (lf 5436219401)) (node (lf 93696104730989123407855654) (lf 1044923083876270092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6912794663) (lf 1098975073886732336) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 99517413499013) (lf 8855301941074556616748) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304816) (lf 12617629710) (lf 106115624304816) (lf 106115624304816)) (node (lf 132507057627309) (lf 114362363281476) (lf 132507057627309) (lf 132507057627309)) (lf 3277173)) (node (node (lf 1417261) (lf 1080963973643927606) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1071950180540858410) (lf 121509793800333) (lf 121509793800333)) (lf 2007157) (lf 107214464286772))) (node (node (node (lf 11342520453) (lf 819749693805658140) (lf 11342520453) (lf 11342520453)) (node (lf 131953275011240) (lf 139646433427552) (lf 131953275011240) (lf 131953275011240)) (node (lf 1585320401457348688) (lf 11140530214) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490055)) (node (node (lf 46732801187861) (lf 1135039055815114780) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023605) (lf 846770197829599244) (lf 66524816023605) (lf 66524816023605)) (node (lf 108807456308923179341512744) (lf 127555160834096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162443)) (node (node (lf 1035920284480454790) (lf 1080958476622889004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943859833552900) (lf 6494019607249497178132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8523735119) (lf 3506557)) (node (node (lf 130304007577771) (lf 105561169920064) (lf 130304007577771) (lf 130304007577771)) (node (lf 114363102478478) (lf 134153036365940) (lf 114363102478478) (lf 114363102478478)) (lf 1135041812513980596) (lf 107215269298240)))) (node (node (node (node (lf 1597575) (lf 13087014984) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 105561170116672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595533) (lf 8707628904894762926116) (lf 132505178595533) (lf 132505178595533)) (lf 1040507)) (node (node (lf 5167620109) (lf 100060390408220) (lf 5167620109) (lf 5167620109)) (node (lf 64324987412517) (lf 90169080578056) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990819) (lf 9002812842170206535722) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 864783493069537320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 1062952875548573708) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 936853181466918968) (lf 16846266603) (lf 16846266603)) (lf 3408225)) (node (node (lf 57728186064937) (lf 1144013269854912564) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 9932570644) (lf 5302231115) (lf 5302231115)) (lf 62129722695729) (lf 13086916636))) (node (node (node (lf 4630814725) (lf 10939727956) (lf 4630814725) (lf 4630814725)) (node (lf 7449600043) (lf 131948912312392) (lf 7449600043) (lf 7449600043)) (node (lf 1007709) (lf 1098968476816965668) (lf 1007709) (lf 1007709)) (lf 139104664527069)) (node (node (lf 13892706443) (lf 1144019866924613660) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 127552476479496) (lf 134702322458773) (lf 134702322458773)) (node (lf 15638241445) (lf 127554758180906) (lf 15638241445) (lf 15638241445)) (lf 3326259)) (node (node (lf 1368227) (lf 9371756731943835041836) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 6494001589552452780046) (lf 1581121) (lf 1581121)) (node (lf 110016824881924623630630956) (lf 1062957276816310340) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342697)) (node (node (lf 1044928033423917192) (lf 7527136373262611120182) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 792724804620124198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789224625) (lf 94568939520044))) (node (node (node (lf 79187223900077411688054791) (lf 139651063988344) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 925745) (lf 138546787385428) (lf 925745) (lf 925745)) (node (lf 8389402717) (lf 134151425392676) (lf 8389402717) (lf 8389402717)) (lf 17114808510)) (node (node (lf 1225023082331226120) (lf 113257751363612) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 104465887019174) (lf 6493992581253686394892) (lf 104465887019174) (lf 104465887019174)) (node (lf 66528037642343) (lf 1062952877964492848) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 8412490009117514285188) (lf 94564443029548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115489988768) (lf 738678309751390228) (lf 106115489988768) (lf 106115489988768)) (node (lf 139104127393965) (lf 8781695128555888640080) (lf 139104127393965) (lf 139104127393965)) (lf 3408249)) (node (node (lf 24741897609229) (lf 1135007169977778230) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 96767761121328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727597867109) (lf 107214598111286))) (node (node (node (lf 2885787659) (lf 94563637493788) (lf 2885787659) (lf 2885787659)) (node (lf 3691421747) (lf 1144052852273938552) (lf 3691421747) (lf 3691421747)) (node (lf 843877) (lf 12617826342) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 12147925125) (lf 1144052852273938460) (lf 12147925125) (lf 12147925125)) (node (lf 11511308769138242404404) (lf 9002776796880513089548) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 132506789404841) (lf 130853695766576) (lf 132506789404841) (lf 132506789404841)) (lf 3391821)) (node (node (lf 31338833174565) (lf 9372080991117006307372) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 8707628896098669903892) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507192058063) (lf 3408255)) (node (node (lf 103915460059277) (lf 918839883542921280) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 13154648132) (lf 53331750412361) (lf 53331750412361)) (lf 8523817079) (lf 107215269396544)))) (node (node (node (node (lf 1597587) (lf 139651063988296) (lf 1597587) (lf 1597587)) (node (lf 3288686607) (lf 9298239982621621616704) (lf 3288686607) (lf 3288686607)) (node (lf 16107839694) (lf 846773497975144484) (lf 16107839694) (lf 16107839694)) (lf 16980599027)) (node (node (lf 112711552835723) (lf 1080963973643681820) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 91268592222216) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852597349) (lf 11408965674) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 12819062927) (lf 9298023796645367906344) (lf 12819062927) (lf 12819062927)) (node (lf 4362592311) (lf 114358605185036) (lf 4362592311) (lf 4362592311)) (node (lf 16040943787) (lf 1062963868517138488) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 97318121824421) (lf 1144013269855010868) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 107762072190996) (lf 13893214411) (lf 13893214411)) (lf 13577312605488510795824) (lf 10939727900))) (node (node (node (lf 13221568645) (lf 131952334995552) (lf 13221568645) (lf 13221568645)) (node (lf 7449403407) (lf 1144052852273938504) (lf 7449403407) (lf 7449403407)) (node (lf 614427) (lf 936852087592583204) (lf 614427) (lf 614427)) (lf 1139548161054703804)) (node (node (lf 3288457229) (lf 6443040796) (lf 3288457229) (lf 3288457229)) (node (lf 1098977826827436180) (lf 8707529812508821061644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443547845) (lf 801737494453698608) (lf 16443547845) (lf 16443547845)) (lf 3211577)) (node (node (lf 88253503491431971867082756) (lf 819749698234925100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 846773496498749454) (lf 175926223028280) (lf 175926223028280)) (node (lf 110016824881924623227781164) (lf 15570796648) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3309933)) (node (node (lf 368683) (lf 8855301946572114755638) (lf 368683) (lf 368683)) (node (lf 112713566560397) (lf 792727003643379754) (lf 112713566560397) (lf 112713566560397)) (lf 1085498367650955440) (lf 1135014320024813612))) (node (node (node (lf 91268995678343) (lf 92363808899100) (lf 91268995678343) (lf 91268995678343)) (node (lf 4362477609) (lf 1144046255204073556) (lf 4362477609) (lf 4362477609)) (node (lf 6241820701) (lf 846773498109362214) (lf 6241820701) (lf 6241820701)) (lf 3227907)) (node (node (lf 3422724115) (lf 8053751836) (lf 3422724115) (lf 3422724115)) (node (lf 104465887019174) (lf 7674584201973245181964) (lf 104465887019174) (lf 104465887019174)) (node (lf 66528037642341) (lf 8781505959779352690736) (lf 66528037642341) (lf 66528037642341)) (lf 3195205)) (node (node (lf 3691323431) (lf 94564443127852) (lf 3691323431) (lf 3691323431)) (node (lf 614467) (lf 1062937482922655764) (lf 614467) (lf 614467)) (node (lf 9298226494919463764140) (lf 130855843250256) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539321)) (node (node (lf 59926672416805) (lf 9372026953419035902006) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 11812470832) (lf 1695823) (lf 1695823)) (lf 66528305913909) (lf 105557948629027))) (node (node (node (lf 10403029131) (lf 1135001672419213340) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 846753704886501384) (lf 100617462112403) (lf 100617462112403)) (node (lf 1892581) (lf 129753513033766) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 10805747849) (lf 774711501327269928) (lf 10805747849) (lf 10805747849)) (node (lf 1414197357364789274) (lf 846773496364531724) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1080992019110461608) (lf 11945836594) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490127)) (node (node (lf 26940786663433) (lf 9297978767246163886132) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302181895) (lf 792714902036152340) (lf 5302181895) (lf 5302181895)) (lf 1080995317913796814) (lf 3539327)) (node (node (lf 97318390243469) (lf 9371864829330008408128) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 1099008062188847212) (lf 6510223439) (lf 6510223439)) (lf 8523800631) (lf 105561169854499))))) (node (node (node (node (node (lf 1106053) (lf 1135012667535679552) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 9371873836529263165504) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 747687701855387684) (lf 62128917192781) (lf 62128917192781)) (lf 1693419988264583224)) (node (node (lf 11476885643) (lf 98961684070428) (lf 11476885643) (lf 11476885643)) (node (lf 1089970077883973778) (lf 765699906710355976) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1925351) (lf 7231916403891613597738) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 1269787) (lf 9297969753449839362088) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 8707664920497642422284) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449976939) (lf 9003074055346641010738) (lf 7449976939) (lf 7449976939)) (lf 3539285)) (node (node (lf 31339370061861) (lf 864790090139303988) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259970569) (lf 801722101290909716) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 107214597963804))) (node (node (node (lf 2483101701) (lf 113262784675918) (lf 2483101701) (lf 2483101701)) (node (lf 4228259855) (lf 112155823800392) (lf 4228259855) (lf 4228259855)) (node (lf 12544200348022960848916) (lf 801730897383931940) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 14020088513050675347548)) (node (node (lf 112161729912970) (lf 918839882200645660) (lf 112161729912970) (lf 112161729912970)) (node (lf 103915996995733) (lf 9002803816279254106120) (lf 103915996995733) (lf 103915996995733)) (node (lf 7315693605) (lf 1062952877561839658) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 12751945870) (lf 92367030583336) (lf 12751945870) (lf 12751945870)) (node (lf 1040447) (lf 747685508603494414) (lf 1040447) (lf 1040447)) (node (lf 68727060930667) (lf 1099008059235991608) (lf 68727060930667) (lf 68727060930667)) (lf 3260771)) (node (node (lf 128104447402121) (lf 1080962874669400116) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162635) (lf 765702107344224292) (lf 59928820162635) (lf 59928820162635)) (lf 132507192107185) (lf 864783491727163427))) (node (node (node (lf 13221666949) (lf 138551552344160) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1080976068271931468) (lf 1450033) (lf 1450033)) (node (lf 1810587) (lf 104464611000356) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 3288440841) (lf 112155823800348) (lf 3288440841) (lf 3288440841)) (node (lf 34638441930791) (lf 792721504743063564) (lf 34638441930791) (lf 34638441930791)) (node (lf 7449944167) (lf 1044931877552980016) (lf 7449944167) (lf 7449944167)) (lf 3506491)) (node (node (lf 99517413531813) (lf 7600923344060025405484) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691323553) (lf 9529917454) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057823917) (lf 8707800055974254477374) (lf 132507057823917) (lf 132507057823917)) (lf 3457393)) (node (node (lf 1053936882281627786) (lf 918834385984782390) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960662733) (lf 882798996190953514) (lf 130306960662733) (lf 130306960662733)) (lf 16443662515) (lf 107214463991860))) (node (node (node (lf 4899282953) (lf 92367030124572) (lf 4899282953) (lf 4899282953)) (node (lf 132504104607917) (lf 1135039055815114848) (lf 132504104607917) (lf 132504104607917)) (node (lf 794719) (lf 103365233541158) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 1220629) (lf 138546787385372) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 6494019602851450667020) (lf 66524816023607) (lf 66524816023607)) (node (lf 66527500509225) (lf 8781587024572645507120) (lf 66527500509225) (lf 66527500509225)) (lf 3424585)) (node (node (lf 127005875314855) (lf 94566053838892) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042054213) (lf 846766899831537684) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523751535) (lf 130857722298476) (lf 8523751535) (lf 8523751535)) (lf 3416479)) (node (node (lf 97318390292645) (lf 105558754000960) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967755) (lf 1310776) (lf 131405666967755) (lf 131405666967755)) (lf 139104664576181) (lf 105558753935395)))) (node (node (node (node (lf 1138823) (lf 112163272884296) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 1135012667535818816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 6494019616045590200356) (lf 6510223433) (lf 6510223433)) (lf 8523849851)) (node (node (lf 1946263563) (lf 1135006070465789980) (lf 1946263563) (lf 1946263563)) (node (lf 31339638579221) (lf 6125057697579801018376) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925315) (lf 96768432144426) (lf 1925315) (lf 1925315)) (lf 3440925)) (node (node (lf 10478164980977407000588) (lf 9371765736944066543656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138551351550132) (lf 9395699724) (lf 138551351550132) (lf 138551351550132)) (node (lf 7449960523) (lf 127555966140472) (lf 7449960523) (lf 7449960523)) (lf 3391835)) (node (node (lf 57728185999397) (lf 9298023803242437673012) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532530700077023240) (lf 103364025581588) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 62129856913457) (lf 112163272884252))) (node (node (node (lf 4630618117) (lf 10939531348) (lf 4630618117) (lf 4630618117)) (node (lf 2886000655) (lf 6443139144) (lf 2886000655) (lf 2886000655)) (node (lf 974871) (lf 103365099323428) (lf 974871) (lf 974871)) (lf 1711436585663037532)) (node (node (lf 5301723147) (lf 1080969471201902620) (lf 5301723147) (lf 5301723147)) (node (lf 134702322573461) (lf 9127264264) (lf 134702322573461) (lf 134702322573461)) (node (lf 15906709733) (lf 8707746001783609655338) (lf 15906709733) (lf 15906709733)) (lf 3359023)) (node (node (lf 352291) (lf 9372026945722454507560) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 1071944681774759950) (lf 17114341567) (lf 17114341567)) (node (lf 62129722466349) (lf 1062953978281427006) (lf 62129722466349) (lf 62129722466349)) (lf 3211625)) (node (node (lf 128104984289417) (lf 1144013269855305780) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 1062939682751217700) (lf 59928551661581) (lf 59928551661581)) (lf 132507057856721) (lf 864785697394393132))) (node (node (node (lf 2617319431) (lf 131954482544752) (lf 2617319431) (lf 2617319431)) (node (lf 401449) (lf 1144027563506270286) (lf 401449) (lf 401449)) (node (lf 137453719077018) (lf 9003074047650059616292) (lf 137453719077018) (lf 137453719077018)) (lf 14093884494345342271550)) (node (node (lf 1225005487863463944) (lf 1144026463994478620) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93696104730989123407757334) (lf 1062937482385784844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040927463) (lf 11811618864) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 125906229502117) (lf 864785694508711980) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304800) (lf 8781587005880947834894) (lf 106115624304800) (lf 106115624304800)) (node (lf 139104127590605) (lf 127556503011396) (lf 139104127590605) (lf 139104127590605)) (lf 3309941)) (node (node (lf 26941055131685) (lf 100063611879478) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1098971778305130538) (lf 130305886822541) (lf 130305886822541)) (lf 68727597867123) (lf 1135014320561684532))) (node (node (node (lf 92368171745412) (lf 864785690750451740) (lf 92368171745412) (lf 92368171745412)) (node (lf 131954281685164) (lf 1144052852273938528) (lf 131954281685164) (lf 131954281685164)) (node (lf 1585320401457348688) (lf 855787294433984550) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 10182836931262867980292) (lf 1144046255204073500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279119913) (lf 7010528436916257636364) (lf 66524279119913) (lf 66524279119913)) (node (lf 108807751456828358694338600) (lf 8781713125362212110384) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244363)) (node (node (lf 1035927981061849222) (lf 9372026947921477763116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125358017388738) (lf 6567806583544469602324) (lf 125358017388738) (lf 125358017388738)) (lf 110621361578709332567834702) (lf 3539325)) (node (node (lf 103915460059301) (lf 1135012667535720512) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656526) (lf 1540256) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 138554908754100) (lf 105559559241763)))) (node (node (node (node (lf 1204363) (lf 131954482479176) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1135012667535917120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131955422773452) (lf 93469494558756) (lf 131955422773452) (lf 131955422773452)) (lf 1007731)) (node (node (lf 5167751181) (lf 918834384642424860) (lf 5167751181) (lf 5167751181)) (node (lf 64324987412501) (lf 6494001586253917896712) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929278100447367282850) (lf 97867943788586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 10805797007) (lf 864783493874843688) (lf 10805797007) (lf 10805797007)) (node (lf 4362592311) (lf 12617613324) (lf 4362592311) (lf 4362592311)) (node (lf 15906726091) (lf 12751192120) (lf 15906726091) (lf 15906726091)) (lf 3440993)) (node (node (lf 57727649128457) (lf 927840485727911988) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181279307) (lf 1062952876085444628) (lf 7181279307) (lf 7181279307)) (lf 62129722499121) (lf 10939531292))) (node (node (node (lf 9463472261) (lf 13087211604) (lf 9463472261) (lf 9463472261)) (node (lf 7449436175) (lf 138546787385416) (lf 7449436175) (lf 7449436175)) (node (lf 761883) (lf 11006312484) (lf 761883) (lf 761883)) (lf 139104664527037)) (node (node (lf 13892706439) (lf 112155286896668) (lf 13892706439) (lf 13892706439)) (node (lf 846776247694688404) (lf 78074720927756) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16443613413) (lf 9003074050948594499626) (lf 16443613413) (lf 16443613413)) (lf 3522869)) (node (node (lf 1400995) (lf 819749695013699628) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 846767998940528654) (lf 35738356228145) (lf 35738356228145)) (node (lf 110016382146554406048989228) (lf 13154877508) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178861)) (node (node (lf 1044931881915957384) (lf 7600923349557583544374) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827939109294114897932) (lf 1062940782262845478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1085498367919587536) (lf 107213927219244))) (node (node (node (lf 9597689991) (lf 774711497837576220) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 139646433230932) (lf 4362477613) (lf 4362477613)) (node (lf 6510321693) (lf 6494019617145101828134) (lf 6510321693) (lf 6510321693)) (lf 17114710206)) (node (node (lf 1225023082331209736) (lf 1144027563506122780) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12752183474) (lf 6567779557548658819084) (lf 12752183474) (lf 12752183474)) (node (lf 62129454243913) (lf 1071960077219250224) (lf 62129454243913) (lf 62129454243913)) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 1080958476085690412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 765699907515662356) (lf 1597507) (lf 1597507)) (node (lf 9298240007368016167084) (lf 127557308317776) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424633)) (node (node (lf 59926403964965) (lf 1144014369366736950) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 936845490254381104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727597867093) (lf 927848737836482614))) (node (node (node (lf 5033271307) (lf 94564442800156) (lf 5033271307) (lf 5033271307)) (node (lf 3691405331) (lf 1540179) (lf 3691405331) (lf 3691405331)) (node (lf 876645) (lf 8560145025396877279270) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 98966046916740) (lf 6715389554328785485864) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228276267) (lf 93467883945996) (lf 4228276267) (lf 4228276267)) (node (lf 132506789388457) (lf 134152230699056) (lf 132506789388457) (lf 132506789388457)) (lf 3457357)) (node (node (lf 22542605918217) (lf 7084369478396991160372) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 9002776801278559600660) (lf 5302198343) (lf 5302198343)) (lf 140203907735759) (lf 3441023)) (node (node (lf 130304812884139) (lf 8855355995265201438784) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434569) (lf 13959954512) (lf 62127843434569) (lf 62127843434569)) (lf 8121147495) (lf 1080969471201902627)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080976073842098252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485355) (lf 9372026958916594040896) (lf 7449485355) (lf 7449485355)) (node (lf 16107839692) (lf 8560081973902582349860) (lf 16107839692) (lf 16107839692)) (lf 16980599019)) (node (node (lf 112711552835717) (lf 100063611633692) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 792708304966385672) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047258181) (lf 855787294702420010) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 10738679950) (lf 9371810772940340330536) (lf 10738679950) (lf 10738679950)) (node (lf 69823350956087) (lf 127552744914956) (lf 69823350956087) (lf 69823350956087)) (node (lf 16846250155) (lf 1071971067906097208) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 92919941079177) (lf 1080962874132398132) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 114359142055956) (lf 15772262603) (lf 15772262603)) (lf 13577312605488242360368) (lf 13087211548))) (node (node (node (lf 10000375941) (lf 131954482479200) (lf 10000375941) (lf 10000375941)) (node (lf 7449600015) (lf 112156629172300) (lf 7449600015) (lf 7449600015)) (node (lf 1007643) (lf 1044938478649671716) (lf 1007643) (lf 1007643)) (lf 1139548161054572732)) (node (node (lf 5435940877) (lf 131948912115740) (lf 5435940877) (lf 5435940877)) (node (lf 1098981675319459988) (lf 81373255860236) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443547813) (lf 8707664940288851722288) (lf 16443547813) (lf 16443547813)) (lf 3277113)) (node (node (lf 88255274414894044227608610) (lf 9297978762848117375020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028272) (lf 7010555459613533536270) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507057873101) (lf 1099008064067895404) (lf 132507057873101) (lf 132507057873101)) (lf 3342701)) (node (node (lf 352267) (lf 864791192066850870) (lf 352267) (lf 352267)) (node (lf 130305886871693) (lf 801734202898137130) (lf 130305886871693) (lf 130305886871693)) (lf 1085497268139327664) (lf 1144021519279570988))) (node (node (node (lf 1122313) (lf 918826688060915740) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 138546787582036) (lf 7583703081) (lf 7583703081)) (node (lf 8389369933) (lf 7010555472807673069606) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 10403094675) (lf 138546787287068) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 8707601870102859120652) (lf 35737953558581) (lf 35737953558581)) (node (lf 66527500738633) (lf 104465416306736) (lf 66527500738633) (lf 66527500738633)) (lf 3227973)) (node (node (lf 3691307015) (lf 94566053740588) (lf 3691307015) (lf 3691307015)) (node (lf 1614019) (lf 10738630676) (lf 1614019) (lf 1614019)) (node (lf 9298240007367613317292) (lf 8781713156148537688168) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3187075)) (node (node (lf 59926672416781) (lf 1135007169977974838) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806735) (lf 1062947379332612146) (lf 61028331806735) (lf 61028331806735)) (lf 68727329300565) (lf 105564055601216))) (node (node (node (lf 11476770955) (lf 1144008871808172060) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 76974940848136) (lf 133602945179827) (lf 133602945179827)) (node (lf 1925349) (lf 6567833617236861780010) (lf 1925349) (lf 1925349)) (lf 3522833)) (node (node (lf 1319061) (lf 774711502937882664) (lf 1319061) (lf 1319061)) (node (lf 1414197357364723738) (lf 7231916387398939181068) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 128108541542568) (lf 855787295239290930) (lf 128108541542568) (lf 128108541542568)) (lf 3375445)) (node (node (lf 57727649128487) (lf 9371765743541136310324) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912794631) (lf 846773496901402644) (lf 6912794631) (lf 6912794631)) (lf 1144046262788374734) (lf 13087211555)) (node (node (lf 130304007577765) (lf 927847082797678656) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965263) (lf 15839002732) (lf 7583965263) (lf 7583965263)) (lf 7986798647) (lf 105561169879104))))) (node (node (node (node (node (lf 1138821) (lf 1135014321366990912) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 105559559405632) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 846768000416923684) (lf 6510223437) (lf 6510223437)) (lf 1693419988264484920)) (node (node (lf 13624500363) (lf 98962489376796) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 792721504474628104) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990887) (lf 7674638261661448142890) (lf 1990887) (lf 1990887)) (lf 3293463)) (node (node (lf 237595) (lf 7084369471799921393704) (lf 237595) (lf 237595)) (node (lf 139101174472877) (lf 97865930522636) (lf 139101174472877) (lf 139101174472877)) (node (lf 8255283307) (lf 129754318340146) (lf 8255283307) (lf 8255283307)) (lf 3359063)) (node (node (lf 26940786647049) (lf 864790090944610356) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 8707664924895688933396) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946257) (lf 105564055535644))) (node (node (node (lf 4630585349) (lf 113262784872526) (lf 4630585349) (lf 4630585349)) (node (lf 7449600049) (lf 112156629106760) (lf 7449600049) (lf 7449600049)) (node (lf 12544308438262509879316) (lf 8707664933691781955620) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711436586065756268)) (node (node (lf 918828891447050372) (lf 927847081589604380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460787) (lf 96766150443016) (lf 134702859460787) (lf 134702859460787)) (node (lf 7852564549) (lf 1098981674580869162) (lf 7852564549) (lf 7852564549)) (lf 3424553)) (node (node (lf 1581217) (lf 1134999473396383784) (lf 1581217) (lf 1581217)) (node (lf 8523341879) (lf 765699907113009166) (lf 8523341879) (lf 8523341879)) (node (lf 68727060930661) (lf 15838576696) (lf 68727060930661) (lf 68727060930661)) (lf 3309923)) (node (node (lf 97318121808009) (lf 9298239976024551850036) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 792723705108496420) (lf 59928820162629) (lf 59928820162629)) (lf 132507192074449) (lf 107213658783784))) (node (node (node (lf 13221798021) (lf 139646433230883) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 112158239883340) (lf 4362477613) (lf 4362477613)) (node (lf 2056395) (lf 107763145932836) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 5435924489) (lf 112156629106716) (lf 5435924489) (lf 5435924489)) (node (lf 31339772698647) (lf 103364831576076) (lf 31339772698647) (lf 31339772698647)) (node (lf 7047274535) (lf 1062946276330897456) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 125905692598437) (lf 864785692092792876) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557105825) (lf 855787292823371790) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091597) (lf 8781587032269226901566) (lf 139104396091597) (lf 139104396091597)) (lf 3482023)) (node (node (lf 1053936882281627786) (lf 918834387595395126) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301325) (lf 1044928582776586282) (lf 121510062301325) (lf 121510062301325)) (lf 16846315699) (lf 107214464090164))) (node (node (node (lf 9740205152082650513412) (lf 1134999473395925020) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 1144046255204073568) (lf 132504104607913) (lf 132504104607913)) (node (lf 778319) (lf 855775192826708006) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 46731190509587) (lf 139646433230876) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279136297) (lf 6567806579146423091212) (lf 66524279136297) (lf 66524279136297)) (node (lf 108807751488355205487820872) (lf 8707908134668730171440) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457353)) (node (node (lf 819747502366670982) (lf 1135001672419639340) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681079912863791333380) (lf 9002749779680795328532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584211023) (lf 134156257230956) (lf 7584211023) (lf 7584211023)) (lf 3441021)) (node (node (lf 103915728511147) (lf 105559559307328) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 127555966599272) (lf 131405666967695) (lf 131405666967695)) (lf 139104664461493) (lf 105564055699520)))) (node (node (node (node (lf 1204359) (lf 113262784528456) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 1144019866924777536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965257) (lf 6567806592340562624548) (lf 7583965257) (lf 7583965257)) (lf 8389615723)) (node (node (lf 1946263557) (lf 1144013269854748700) (lf 1946263557) (lf 1946263557)) (node (lf 64325255864371) (lf 738665109437841416) (lf 64325255864371) (lf 64325255864371)) (node (lf 1925283) (lf 801734195918815274) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 1279072873654468628) (lf 864783492264230952) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138551351550124) (lf 855787292689154060) (lf 138551351550124) (lf 138551351550124)) (node (lf 7449960491) (lf 134153036005432) (lf 7449960491) (lf 7449960491)) (lf 3318163)) (node (node (lf 57727112224777) (lf 9371810779537410097204) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532530700077006856) (lf 1062930883168108564) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 62129856716849) (lf 113262784528412))) (node (node (node (lf 2483200005) (lf 13087014996) (lf 2483200005) (lf 2483200005)) (node (lf 7449436199) (lf 8053751880) (lf 7449436199) (lf 7449436199)) (node (lf 12618104422855913029654) (lf 1044925280483213348) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 139105067245805)) (node (node (lf 122887) (lf 105561169854492) (lf 122887) (lf 122887)) (node (lf 103915996881045) (lf 12617580552) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443580645) (lf 8781587021274110623786) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 417827) (lf 810742497369554988) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 10738581518) (lf 17114325175) (lf 17114325175)) (node (lf 68726792233005) (lf 1071961177536184382) (lf 68726792233005) (lf 68726792233005)) (lf 3228009)) (node (node (lf 792726454291169416) (lf 9372080995515052818484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344237589254090412032012) (lf 11007164452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057856689) (lf 864785690951942188))) (node (node (node (lf 2617368583) (lf 1135039060579942512) (lf 2617368583) (lf 2617368583)) (node (lf 532529) (lf 131948912312404) (lf 532529) (lf 532529)) (node (lf 6510321749) (lf 129753378816036) (lf 6510321749) (lf 6510321749)) (lf 140204578824383)) (node (node (lf 1225023080049508360) (lf 113256140750876) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730988573316399126) (lf 10738565132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15638257831) (lf 855787295105073200) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 6641602578041397330052) (lf 9298023798844391161900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305052832) (lf 127552879132686) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139104127590573) (lf 134153572876356) (lf 139104127590573) (lf 139104127590573)) (lf 3252619)) (node (node (lf 26941055131661) (lf 1080963973644025910) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 11409817642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528306159701) (lf 864791188308672547))) (node (node (node (lf 1138699) (lf 918828887084204060) (lf 1138699) (lf 1138699)) (node (lf 131954281685160) (lf 1135039055815180400) (lf 131954281685160) (lf 131954281685160)) (node (lf 193520556818524) (lf 1044938478783889446) (lf 193520556818524) (lf 193520556818524)) (lf 3211529)) (node (node (lf 10182981059645083369476) (lf 138546787581980) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 7231889365801174908940) (lf 66524816023593) (lf 66524816023593)) (node (lf 108807751488355205487591464) (lf 9003074054247129382960) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293515)) (node (node (lf 1384489) (lf 1135001672419835948) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 765693304271880212) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140203907735787) (lf 3359103)) (node (node (lf 95119232770189) (lf 1144019866924679232) (lf 95119232770189) (lf 95119232770189)) (node (lf 130855776895118) (lf 12751994942) (lf 130855776895118) (lf 130855776895118)) (lf 134706416615604) (lf 105564055797824)))) (node (node (node (node (lf 1597579) (lf 13087211592) (lf 1597579) (lf 1597579)) (node (lf 3288686631) (lf 1144019866924875840) (lf 3288686631) (lf 3288686631)) (node (lf 14027440332) (lf 6567833613938326896676) (lf 14027440332) (lf 14027440332)) (lf 1007723)) (node (node (lf 42334217805837) (lf 100061195714588) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 747672308692598792) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876069) (lf 1062942977796014122) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 12819112091) (lf 8855301938875533361192) (lf 12819112091) (lf 12819112091)) (node (lf 532543) (lf 7674728317161321299980) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 936856480001851448) (lf 15906726059) (lf 15906726059)) (lf 3473761)) (node (node (lf 57728185999369) (lf 98962489638964) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 1098981673104474132) (lf 5167996939) (lf 5167996939)) (lf 62129454063665) (lf 13087014940))) (node (node (node (lf 10000343173) (lf 138551552344148) (lf 10000343173) (lf 10000343173)) (node (lf 4228177935) (lf 139646433230920) (lf 4228177935) (lf 4228177935)) (node (lf 1007699) (lf 855787294299766820) (lf 1007699) (lf 1007699)) (lf 139104664395965)) (node (node (lf 113259295359110) (lf 113254932742172) (lf 113259295359110) (lf 113259295359110)) (node (lf 1098981675319574692) (lf 6272559594774731063308) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15906676933) (lf 129753781469226) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 1466531) (lf 819749695819005996) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 91268994875406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 110016824881924623630434348) (lf 1062963873886077008) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3195245)) (node (node (lf 1044931881915941000) (lf 864791189650931766) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082885) (lf 1071947981517602854) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919587504) (lf 107213927415852))) (node (node (node (lf 11208302727) (lf 819747494782369820) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 131949449314388) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820749) (lf 93469628776486) (lf 6241820749) (lf 6241820749)) (lf 140204511707326)) (node (node (lf 1543675923) (lf 6443139100) (lf 1543675923) (lf 1543675923)) (node (lf 12282380454) (lf 738667308461096972) (lf 12282380454) (lf 12282380454)) (node (lf 66527500755017) (lf 1098981674983522352) (lf 66527500755017) (lf 66527500755017)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 1135001672419442732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 801728704534691860) (lf 565315) (lf 565315)) (node (lf 8855504637150434525356) (lf 8781713142954398154832) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251)) (node (node (lf 59926403964941) (lf 1080963974181027894) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 1062946279820984368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727597867061) (lf 100066497658934))) (node (node (node (lf 5033517067) (lf 1080958476085461020) (lf 5033517067) (lf 5033517067)) (node (lf 7717969971) (lf 1540191) (lf 7717969971) (lf 7717969971)) (node (lf 876647) (lf 104464745218086) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 3691175943) (lf 7084324435803647606824) (lf 3691175943) (lf 3691175943)) (node (lf 1414164371210584090) (lf 6567833600744187363340) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 131957033582820) (lf 1062947375842525234) (lf 131957033582820) (lf 131957033582820)) (lf 3359055)) (node (node (lf 57727112241189) (lf 819754094670823476) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 93468420816916) (lf 6912811079) (lf 6912811079)) (lf 9372026984762366017742) (lf 3473791)) (node (node (lf 130303739125901) (lf 918839885153534016) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465225) (lf 1062977066146562152) (lf 5436465225) (lf 5436465225)) (lf 8121147447) (lf 1080969471201927232)))) (node (node (node (node (lf 1089541) (lf 112163273244748) (lf 1089541) (lf 1089541)) (node (lf 4228259879) (lf 1135012667536113728) (lf 4228259879) (lf 4228259879)) (node (lf 696403) (lf 8707655926492527198244) (lf 696403) (lf 696403)) (lf 17114816755)) (node (node (lf 94567463469188) (lf 1135007169977434140) (lf 94567463469188) (lf 94567463469188)) (node (lf 11363716797751741530132) (lf 7231916385199915925512) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7047258149) (lf 882808892466692138) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 12751995034) (lf 92365419872296) (lf 12751995034) (lf 12751995034)) (node (lf 8523358271) (lf 9003074034455920082956) (lf 8523358271) (lf 8523358271)) (node (lf 15772246187) (lf 13959299128) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 128104447402149) (lf 98964100350004) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 9003074038853966594068) (lf 15772278987) (lf 15772278987)) (lf 13577312604388730732592) (lf 138551552344092))) (node (node (node (lf 11074117765) (lf 8053850147) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567661961254) (lf 112158239785036) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 104576584825608356753915930) (lf 1062952877159186468) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548160517701820)) (node (node (lf 3288457225) (lf 8053653532) (lf 3288457225) (lf 3288457225)) (node (lf 1499191) (lf 738678309214519308) (lf 1499191) (lf 1499191)) (node (lf 15369543845) (lf 9002812845468741419056) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 9371765739143089799212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 96766553096206) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 132507057873069) (lf 15839232108) (lf 132507057873069) (lf 132507057873069)) (lf 3162479)) (node (node (lf 876587) (lf 9298023804341949300790) (lf 876587) (lf 876587)) (node (lf 121510062301381) (lf 93469226237994) (lf 121510062301381) (lf 121510062301381)) (lf 1990771) (lf 864790088797028387))) (node (node (node (lf 2751537159) (lf 92364614205468) (lf 2751537159) (lf 2751537159)) (node (lf 7583834161) (lf 139646433427540) (lf 7583834161) (lf 7583834161)) (node (lf 6241755165) (lf 8560081975002093977638) (lf 6241755165) (lf 6241755165)) (lf 3285391)) (node (node (lf 12013707411) (lf 139646433132572) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 9002749775282748817420) (lf 31339772813353) (lf 31339772813353)) (node (lf 66528037642313) (lf 8707746005082144538672) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 6912663591) (lf 1135001672419541036) (lf 6912663591) (lf 6912663591)) (node (lf 1663171) (lf 6493992585651732906004) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 129757942218856) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 59926403915789) (lf 1144014369366933558) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 11946688562) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727329169461) (lf 107215269199936))) (node (node (node (lf 13624254603) (lf 819754091852234780) (lf 13624254603) (lf 13624254603)) (node (lf 819754100241744018) (lf 720654014831771656) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1990885) (lf 792726996664057898) (lf 1990885) (lf 1990885)) (lf 3178773)) (node (node (lf 1220745) (lf 9297933724652820332584) (lf 1220745) (lf 1220745)) (node (lf 1414197356559417370) (lf 8707655913298387664908) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 131957033582760) (lf 1071960077353467954) (lf 131957033582760) (lf 131957033582760)) (lf 3391829)) (node (node (lf 31338833174537) (lf 864790089333997620) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 8707655917696434176020) (lf 57729259986953) (lf 57729259986953)) (lf 1144046262788341966) (lf 94568939094044)) (node (node (lf 103915728511117) (lf 8855365002464456196160) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 15973220462) (lf 53331750395977) (lf 53331750395977)) (lf 66528440393833) (lf 107215269593152))))))
set_option maxRecDepth 524288 in
private def p25285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36c23a1c5650b3a193470e87429d2f10f4219810e9d2b107c07585db08b6109a749c4e500ca0dd41fb838c9d0f1c7436a83408a9f11947328e210a9d1d163a3874498c3118c2a3863898ab3154599823518c12a562318638920301f457c48ff98be065c54a48fd88c618fa357c7470d5d23ee30288f99d0e1d8a47bce130d9923d623787110ee21dbc746485591ea23dc47e88fb10aa24041958e6b11fe184447c8dfe9d23175c6ff485591f623f4232885508aa11bc38887710ede17cc3098e8d864a1922745c39b089939ee18b87190e361b4c70a48f791fa23ec232885508aa399438987650ec639ec47b8e8d1cd523de47e88fb11ee119448085f30c260c647454df99ae6176c6fc4e8f81e60072746c8f51d1a0cbc4804e8d862623f447d84650be6184c745c6490ede1dc43888e6510a9398623284530c1a3982744c0eb08b6176c7014e878eca1d4a742c6910e361daa741c6110bae18a2728ce510c053a0620f85d5084d39fe26f859c9c3317cc18c8e189cfb37d419e4e7b91fe38ac47cc5d511f139e6222811e9cef17547154e7589e21d4a703c5f31c0d37fe23284531bfd1ae617d86b91ce71d943604e71883e0d8c21146b78ee21ada737ce1d0ea139b61ba87078ee21c1c21746d58dae1b5272cc7770df31d1c37c48f59cb2049c47a4e6b8c32194a47ac8fb11ee23d418d88fd10aa119447b8e650e321c6c36988f505ca0cea734c39b07d1399e18283529ccb11542374e5990aa23ec47a88fd08aa39647318e411201398e23285f70c260c8c730c6491c3e11ba72cc45508ca23d447e88f705ca396272fc32117dd39761728e5b88ca115472cc46f0e321c6c3698e57862a0cea72ac2731af1394e26f860688d7102c2354e5188520e32392c6bd08f21d043924e4588d217ec7224e4f896605426f8cdf10edd39361948e271bde042400e4e4b881a11b2724c27105a9391e18c84690e221c643b8871b0d7e1dbc36982fd0c96087419e4e45864e192231ec44b0c7937d66fa876e9c8715d41f44e41865a047c22586529c7f0f9c2bd4e3d8c42187c24a4e3b97b22eec1178bb29c73022c0884e378e361c6271ac0df04fd38ce083810e9c63093c19e4dc5899a12b46e24e2f814a024c58a4e2d84a20cfa701c41f1c0538ae30886289c5309cc67e45718ade15c424a4e278652047a712cd731c470cec710c7190e361b4a37fce050dfd387e3888e1d8ee21dba70dc4630a8e18fa18ec4690bf60c743244e0d81d6383270cc6490ede1dc4365833a9c2f15943254e1584a20cf2709c7650ec538463b38701084d383e381871b0ed618a2380c7570e01383622d8e0b883e109c704cd831ae5381e234860d1be619243b18e058eca1dca701c4270e021d5c346810e9c0313343284dff8c5211bc37dc6fb0ec537f66bf810e9bf71d943454df98c0a37de38c871b0eb137d63b886ca9be718343144df18ee21a226f7c10b023d04fe019813e9bdb01f46ce4deb8a3615e26f4c48f090a015c0b54de7807a029a6f2c07d013d071e28b807d03ee071a6e0c4cf1b81378e26885788153021422640a5814a001c0544de18a2e070a6edc1371bb5377e26781a31b6d377626685789bb7037c1568d9e9bb31a5c3af86ba9baf020c0e24dd586ae0eb41b546e18e1e1b826e9c6a10d290f2e1e5844c9ba3142c29c4dcf83d2071a6e3c5851b8d3736039809886d30d5c21083689b9704dc242848b02da003c1434dc9826e003400a816d090e0a1a6e3c5050a6537162d084fa9b8701146c2472f8e9e1cba6e0c05902d936fe19585789b7b122c2bc46598cb2000a6ddc51d089936e63a7873886e70d741e68372894f0d5c253842106d51d360988043055e055a331c44707a9190e331874c8c7718ec22186428e970d741b944f9899a13e236fc7410e95197e06d86df0cbe1a040774db780b205aa39ec16702d2003424281c88e4704c4391455d82621572333c6670e791a863ae86a09b6b04c402384bf02a91ca639a85348a2b11e433387288a27144c28a844c9b6704c425e85c502ae002414143d9833604c46d9815308f611f41ec4db3800a001c0b58485038936c628b81c486df0d7402384bf06dd36be1ae8047097e0dc2341c0ef0cc7198c34143d982d600340e243d387b211041e94dad8a7202646d5c73b0cef1c3c33b4da98e9e1b726d3c131008e12fc0a94da58e721a663a786989b47129401781429b43147c04381c69b3f17141424723897a1714142800902ad197632e872308f1367628d81c48abb09fc140800908fe055a104c2090ab3156423e855c9b37171415585ee9b3306d40d784b309ed365e043844c9b2b171425785e89b27020c28b81c89b230cfc373c7550eae1b3a280c7470dcd13fe280847b09fd363e12982491295363603e81e9013d362e28d857a9b1314740e24d759aea04946c3c10b003936161ae84bb06e50e7e1cf844d0a320fba6c1c71309e31d9437f44ef89e211cc2774089821602226c0c455021a11b46bfc68b0df71d9438946698cd21bea6bec39b079d35ee2e38284952b2a5454e8181154515fe28d81c88afb15fc242857c9af3041c17d4d778a1614ca6bac1090249153e175833a8a8315042a684948a87150c2a784949ae71194227846e9ae3114420383ae9adf01ec03f844c9adb037c1414d6b825204fa6b4c03d0141) (q (ReplayFast.packedGroup 6 0x2534227840b08da137c07d87170e8a1c4437b841b128a1c341ba856707c602fc2ce4b1790da25244a0894b0816251c4a684df1d1a250c20e80a506c6024c58c8747162d3a364a489471282252c4a7840b089e11b438a86f3129a137c38b87450e2238742318ead07363c244a885f30c06172c776860b1d193bb62268639022a148c77683ee9e13186422681151e620fba756c949128e25044a5894f0816113c23687150de6253426f86e50e22387420d894506ea3ab41c48f3512a217cc7848b9c9e6b1c4437b80b107c60f7c2af83910cae045c2264de18bf637824a7c949129e251c772894c95431b943798aa09e670e6c1f74f1f8bee37e26cac2b51b2a0af2756c6191d5a3c7a798c55f1e413cbe197811e9e273c4c3bb4f2d865e0b52795c44707ad3ca619786569e4f02c40674f258dea1a3a37ec6fd0e0a38743498647087a0432791ced308993c7e30586191e3e254274fc5cb1d3d3c86129859c9e3f158c3234f1d807600d41e94ecd8c323b343284f1b807a027a2e4c27d0b913c6621c86469e2f02cc04f47638ec61dca78ac505093213ac29a870b0e593c4e37c83e09e2318342f986469e1f121c2f44f0d81063672785c6590d293c2621086029e0f184c782c5f30c912d360588b4c9e0717cc7304f0186ea0f7a376c4e90dda1cb2550c5d509be3942386c26d0e1a2a8274bc4b50aa9360e6c184229c97387c7734e0b884a13c43a4c71308d919a633487489c0717cc6f0c60d0c91375674b86289b9f09ec07145f186ea0f8a2f6c5f108fe17b26e3c44f0baa368e2368d83084d363e268816c9b031a646b546618cc21bba3b8c4b10e951d960b182d88ebf01f4053475d89be0e3a3abc047097e055a3aac5750e9f1864328474789620db23a0c45b1c05197e147865e8e7f11946c0473d889e382a39bc4651c9504fe255813e8e6704cc6f04727826a1cf2390c4991b8d1c7e09a8de08e3704d46e7470f89463752386c24f1b1d1b5e0948da288e311942384279825e09e21b3c35706cd0dae1ab836a827b04a409e41438252050a1efc46707bd109e20f84268847107c211464988d21922325c4690c95191e234864687c7119c1f143e188ce0f820a0c129028104ee094813a8d8f1b5c36346b58dae1ad2029c71b00a51a4638d86908dd31c6c374465b8e9e196a376c75f0dd91b6e3af86da8d2f1d7c34b470b8ebe1cda37ac7470de91aae3a386aa8cf71d1c33d442f8eae10ba353c7570d4d1bce3ab87548dd71d9437546c98eca1bca354c7650d5110fe3b8843e8d7f1dc435f46ad8ee21ab2332c6c90cc91c2636487328dc71b2437146878e1e1a1a07cc70f01f119c638786708d7b1d0435e46818e821a0223cc75d08f10e663ae83988cb31d7432c46f18eba1cfa23cc71f08f11bbe39384788ddb1c8423c443f8e1610fa375c70d087d10be384842e87331bac1cc46878dde0e62335c6ed07311996378839881f31a1c07c40538cd6014a001c6650005196e32d80029dff131c0b0c12b02c111ae232846a88db11942364efd8386122c0e0801505091936234864c9c6b04dc71a44a78062129a6e0c1331b81375e09a8dd69b6f04cc6db4ded826a37b26c9c1351b25366e25e8d9a9b3f04dc6cf472385561c8a6d9c2ab1b65362609a8d889af704dc6bd457f826a15fa0abc13102ad0556098815486db0d741b6437186ba0dc20a8c13102a1054e0988152829f04c40a7416d826605b20e0c135038105ae099816a82d304cc0b441678266059a0e4c1350391070e09a81c2838b04d40e24285826e0a12143c137050d0a0e09b828284ff04dc13f4281826e0a026b6c1371ad93bee1958e6a838f04d40e34ddf8266377a6d0c1351b410f660f283d89d77100c75d4a8388422a0a737ce6f0c093be61978e789dbb114c30685f31db93bde30c8eb89deb0c9c7304ef385360a746164e118722022c1ea4db98bbe38423b1c7650ec61a2e2308e2a88df1184232868b08dd1b7629a8db90db91a2e38987650d163bc62308e329dd3177c7744e11883e11847084eef8e061daa776c55f0b313bae25984fa9c2318a40758e109dd311847014ee788ca11ba772c5d51dc13b8e17385f70c093b863088dfe9dbf0c947304edd8c0a1d4c76dc7650ec618a276cc7530c053aae1f98eaa9daf102c2ce4e4f8262393a38cc7190e361b4c76ac31706793b4e30e861b09293b46222844b0c811b963ab86e49d9b18642318ecc9d9f1c7471986938dae1a4a766c5471c3618e41858ecb8bca179c2b84e1988d2184c70c476f8ee211a43b786489ccb11947324e47820e115423286131c8e11ba764cdf70c0d3b1e3b8876f1c093b163888ec38ee21dbc70bc6131c2d39162a3863a9c2f0c942348e169c0b184c72246c18bf63b0c75b8e050d813b0e30983231ca93b0617385f70c0d3afe126815b17653af638987650d16044275dc4e500ca0d8c1c74eb9865e194a75bc6131d1b11a47464425883e109275ac09302213ace22a8eb18be623d6309846911e93abe6fd86cc9d5b17cc4a84eab86ea0e32701c0eb1c053aa61b183889d4f03ac0874ea588c6250c1b189469d470a54087466180061c3c3304d9d826a3672750c19715253a7e20f80e5084d3a76045810c9d3737ec33c47038e361c0a33ec6d70cf91bde3b886f69d3300d404f474388d217cc3a14db1826a) (ReplayFast.packedGroup 6 0xd47e4501d852e0a3460b501b883a0fa25cecb5d175e0a5c5f24573973a312414b8d1e816715cc1f4408981660222791c4631e454066258803b06e1020606e80810039405e205876ea02b2bec60d81df19a53e667cc81c28ee300ec3b8501383de00fc053501189ca2152548d011185e30240bf8a90a02340440b9818b15314046555817518d1403e3a28716897712dc25d863aa01b22f4270885aa017218c26f885aa013336462181d91629401e00480a098eb0c840ad8c74a00b0fac2bd4ff19fe2310a588cc3b03a62c42801c2bd1fdb037c1434d2d9a5a3fb457581d515b13fb60eb8fec9a5b2c4c61f81d319492c3e6968c9d03ae2c3a800c84309be204a7ffc4b902a53ff6130834a9ff73fec7fe8815080a20327fec40b07fe20727fdc83d10260fd44124ff985ea32a27fbc67d0e393fd6093811e9fe7024c06a4c2985ce30a27f8cb1503a632a27f7c4bd02a13fb60ef8c109fd700fc0a74fe984e633ea7f3ccc1199a0a3c146828b19ea2e0c7b98c228e83041c3a047499bf61d226fec131026a3052626cdfd1dcd2b7e56f8c4d03ba30827f2cc2315c207746274fe385ea2f3a7f0c1bb179d3f7e1458bae9fbb326c1458c149ebb3d743034fdb8a36070a764c06b19f301a400e4c2989c23b247734c0f834e053a5c2cb85181e32f40e68c26981f07440ea8c169713005407a4b85992231f40ed8c0e96c32e145c48c2905362d825c4c299052e2e225c2ccf9170a0a746124fd9897205427ebc03d01e918e626886389fab3b1c7734fd3837632a27e8c45108d93f3e228840508d93f360208fc89f9702fc5974fc980f202827e3c07d01413f162de83e70b6d3f0e244848d0af53b1e76387109f83114c23645438a8618fa2e3c2810b8e194a7dfc12508920faa7dec221176d3d9601f8f649f7701e405b4fb989d63ede384869e9f6b184c3b74fb3888e0f3a7d8c0830afd3ebe24585ee9f5b17ec7304fab8212047a7d4c5df0e793e9e705836681c704240714fa588c63e8e2a9863e853f3a540758273053d10661f384189f4317bc25e8f9a9f3f0e4c1f04f9d849233627cdc20d1f33085403e81c89f2f11547314f958a9218fa75ac45f1d693e4e4ee85df12f13e462fb85f3114139b62338e6c9f1f14a4308862a8aaf122c2ab4f8d8bae3b827c5c45311f53e2622c85d51c1f383c2134f87864206ec6554f858c42195a7c1c1c11ee93e0634c86749eff14bc31548fb8bae23ea7bec5d70baa265a7bdc54904293dd67ba8f7d1ef632027bec1cd03b22baa7bdc1d315f53dd660d8f7518213de60e681db19493dde0ea8cd29eeb073c56c4f7380863dc625e81569edf137c3a14f6d8a9208327b5c4331dcd387e70f846c9ed3113c21344ad895e12b27b3cd431a020a4c621476f8ede11b27b2c4b9040e055a7b1c36308493d867778df28c93175c3068e6f0c913d7e3028f5d9bee11b27adc5f30bee27527acc00703893a9603e8ea491f723ec7414f57820e11840884f55882211b27a9c10702213d462a38b188edf1dbc3884f4f8d221b127a6c4630a8e0f3a7a5c45b1d9e35ca14fc7050d6a0a7a7a4c40701261cfa7a3c5d50c093d162f98d730e223d0e70e8eb69e83133c0b64f3f9d8a35ca79ec03f013d3cee041801c8cd7197433544ad895a18ea79cc60d1b713cde03e81c49e6b104c1f64f31897a17a2793c06501a53c5e33e80d29e13113c2364ef58bf63bd2776c5df1c553b3601f81569d5b17cc75b4ea588fa0712377c6ef0dc20d9a746c60d0be6189430185850c8d39d60a9800502d539460c38ccc9c171b8c34f4dd5896e1d2a6bec10b016604725f1ce750c052aa602a80b692a310bc3ba494f88420e3a4a6c4870bd5252617d86c78d8e1db24a3ce371dcd251603c809e92870b8430249419bf6384c6ea43b388720eca436ce3708d91ec602087af89760dc23d6c44f07fe0d8c70547ab86e212dc1ea463980b205b22ffc60117c5035e2728ec080c718e44a08949128e35cc38887130e2a1c7437b8dfb0cfa10344a7894d00c6035c37983611d4a0d8c4a18547163225141ba87ad0f6217fc1eb808b1e4e0e1430185f31d9a25422ffc39101f302c41ef40d79292113c2108e3310d9018e4a38949089e25046b9871309e21c54372840d129e253436487af0f56109421185d90b9e035c1c7838900c601841ba8377128a03e44a1886d01ce024c6b8850d872e0e5433040f98c72151c231841307362c641f583d500823c5a06bc9471292113c6b9871309e22534211860101ae250c43680a501262c3206bc9471292113c4a086391ae61c4438984f10e2a1b94206894f129a108c2ff86010b9e1764212841f0a8e118c06b838b06ea2514209839b16322aa41f583d500763c5a06bc86d020e135c70e84650f5e1eb43d587b100c20dfc38380d71d9a25447318613087e03e4323850d0ddd2c662098d7c8e5311e43944b178a1210fa4a5c06509ca394231cc949128e113c4a0894b0c7203944368ecf08d518e64a489471282252c4a6844f08d61c5437286f309be18e4205810300ba0e3c1c684290c0610845ae470d81ca01740814639929225044a5840b128e113c23687110e261c5c70e84f10e8a2c5c0728425084e0d8c2e58943129a253c26f8ea50e1a0e6c78489510be6159432385990c16148c31c470d9292251c4a0894b162e))) (q (ReplayFast.packedGroup 6 0xf5c1e9839b0835329e69e8ca703a2335a8a9c4531be5454648d8e931407390c5015093826e424a8a7c39b07d945362a98640a297176c4a151498df618aa8a3c44f0845451630891438a5618aa8a0c39b08260f5279ac39b1e6944fe0a2820ca27b1b6c396513b8baa180a721c39b0826390a89cc4df203d44c6898877297c72f8c21351378c0e180c14d810ea26b186470d4ecb8c3244547658650a2670c2486451319ce60bf2897c025094a0502896c0df008603d21c6c05d071944ae02287aea253095c19e512783be2f5a892c6d3224738dc2385121881611c288fc4bf06e141ee83d8710a23b157c76bc4df1dad251e4a386d28b93010c0a745418b921504320511b95162ebc0ba8bb8a2330b94175887e9ed71b2c3698e1d1c6e3daa88bc13702660b6a88ac61918c1140628087169db7184422c8edaa22703940814fe39fc62f7a888c4df09ca245a887c3ff13c944363b58e3721f9442e2918af903ae077463f42418ace0902884c76b1c6e11aa757c33d1d5e04426f8cdf11c65441e01281409ed73dac78247ab8f560f42882c06b01e6040a862c45f012e0442358c6cb04e24312341c0db0d061ac273bc4591ced440e12a833c8cd3159c334510181220442845c68f0d261bd43b6908aa1ff0394740c4591d0123de30888f70c51388671090fd88a63b9a334c59d0cd20f8a87dce85022143e65ed8a8b030e2eba87bc333061a2fb287ac4e109be243a879cb03154e02e459f50efa1de3df44d050f188ba38aa877c2891efa176c52950ed8bce179424a50eb9c0213da874c2eb1c313aa62008ea8a1cb051487250e79b221812872c2630429438e123833ea1ab175c86a50e188060eba86fc5f705ca18127bfc45d1efd437615e84b51dd1436e2ea8628a1b300fc85a494d88f625324a4c9491c55429e09890a6a1af120424484f6a1ab17544cd50d384c20d4a868c5a30ca1433e25d836ca19b010c0aa50cb808642ea864c1450579400e80182b69a47037c142474389be1d0a68ec5891a39021e04381c88aaf11fc2ab43b582c606ba1d8c3b108620ed23a1c2530e85097612e84e10b3d346e6638d230b1e346a7e5ca8b1f962f6a863c26506a542be16b8cd1215d431635f82fa8c4b183431250c38656194a860c47d091617a2850c5f7214142fe0d89097036d42f60f4875e8c4b189470145eb8b8a17aa85dc4b902ad42e63b2801ca16f148c10850b5897a0552324c5f30c9142ce2e58271057142c6106861d1f3142be0b1801ca15b06ec64650ab86560d2a854c3250edd3dfe3088f7ea14f04d4106414b8296085229fc53f0929429630990a3880e1dba850c5f313b5427e35f81bb05fd250e2fb8942a13b00d41a482d92137068484cc05700d9360e1ff83631b0611b22f5c4bd0bd5425e02b816ca12b101c7e84faf88fa3eba849c131056942460dd82fc8293052415e508f91f2182247bc8f70679423607285cb0579422e31583b388660eca279c4f309ea38f24e0c5f70be62702844d0890bae17544c25089931a176c5065087828a06ba806c1c508fa055a805d00d09ca402a656cd191a4e0eb45864b019602108455c4c85990a07740e78cac990b337c0eb8c84a10b11f424284fc99a304dc09982d696fb334466b842116f9420e02a9081806a01b283fc7731ce60bea83ec7910f26007283dce1d20e541e615e82b50b8a0a1a821c319062a22827b1c4571ec540e60999038a04f04cc8214ffd83be409a614c5f718513e3e22e8f8e9eef0c0c7fe4da3889e368a165c29b05951a1e0e68f768ccb0d6c343439986b60e621d0c35b0cc902261d08088a02701f48094c0f8072303a83bc083038104fe094813e8e6707ac399507583d61c7a387c02d0e1d3dce1598f72a0e7184c18c8f04a0cf09c417f81b904220a8c107501f88d6102c38b87450b3d3ba615e82b50b8a17a26dcc407076a419c78447d19dd210f46dc43938726407a3e6c31706421f423e2d0730f8a17543e650738bb6175c41b4e0f8bbe383a436c86d0ed518963b98e130c49358e2ea8d62a0e30c0c1a94d519aa233842c48d52a0df17cc7da4b9196c22e441458b6698eb138c63a506d834e054a800d00110792c465888ca0a0d7099c1a95069a0d2325c0ed8c7ea0d307340ea8cc69e9b104c1ae835f1e99419e37a871696130d741af84630a8e0f5a57ccaf916120744574506586be390a831c549061218ea41cc44f1d7a3c22410c1a920a91c6e410881b06c620e217cc07d0e350bde17c843d05ed18b626685190929189e31384330c590dce02084b706e5418648c89130baa246a82fc7131e1139d6267819b096639d282eca210ad6280282dcfb709d1416609a81c5091a00727ffc03f1ffd415e03e81c0a0ab12cc829c03f02a541467438d72a09f12cc0d5904d8072054a825c8970646237a824c4d102d1411e02c8166a08b141429a5043899e40e2820c05702d540fe02b8166a07b015c81dc4cf02d540e60b58013092940de0d0903580ae13440b55033809a0582818c3c9083140be26284ea9883160c2be442d89a236da09dc02b02750b2e14b8c4085930b2c21682c8a05b00946b5502b80b20faa814c51703d6375a813c4a5204640966d285349f73131424f8fb9204538fe28884d10b4638fa811c02b1ad511ce23984770a6940863718672a03f0dd41f983de9f93) (q (ReplayFast.packedGroup 6 0x2f9c5fb8bb5025a01cc1ab84c7009a019c33686a10cb240cc06d82bf1b662f7253cc1d7178a2f1c5d8838522d60134371867300cd19be0b781cb243e2b345648a791c9e066c2518acb15820e14263804d00ce19bc33986db0e120d9c29684ea958f2fa456351f588422fca387cb55177a2efc210802d0cbe1c3a544ca8903ae2a12836c03920d9375601d8dd48bff072c7b9874d055e125c25c81cb1c9e008402185ff029e05bc0cd91f503ae2fdc5f88be7176a131c276872d0db602541b351f597922f1c5e28bb122d60e1426391f497d7024404a88ca97cf2fdc1c28bf08bff072c021922b0bfe2fa425c815303522f845f3860117d517fe3a684b3097217fa915c1cb03ae48ac5e6874d09662f1c5fdc601177d17fe5fd85ff17ed2fa65f4922b83ae2f02914d2291586073455f522983b2073c5d2522783960292912c1cb17ae029490f5223854635ea910c2b11ee12f5e5eb81dd03ae2eea5ebcbc9039e2f5a90fcac5159a0744561515f84b6457a524c8cd1492487638c8e64a4371b5490cc3171c61485e882801ca42b093c873521388aa041c0488ebd08d939260838e489c17382c09f521180b202da7cac3071f29483e797844b1e510f8e1ba83f707c54836309864aa41715ac8e7d1cf1e11191e1fd856b0c8e19342198e1e886317cc21c84310edd06660ad81989ed7093c1728f6b067d4826127920785ca4816892833ea143388419e4ecf864a47b2742c00d0141276e083843e93af3b3c23649cf8e2637ec0838eb4937737ec3898ee69137226c4e748f59d0a044a44dc9d7113611544dd89db214223d2886c039020527663098eb713970c943b98e7323d926ee90289bb235627644e789d7221a272a902d2050e33093c38c5205913639944e752039cca0bbc7434ff79fee11b2900c3610b96451a4e5c89b0d1617544e551ff87863f328b4c3e70af90ace25e82b2995f12748b44c79995e08b463c51fd9a8232a48fdc22f18e5441e3068e7d1e09440e18b9102987f0a2c6824669816219a23e2c7c5187d42268448ba6981b075c60650899776074c5624f79a112287c50585df131512a62549106987f20d43e585df10a1306e7b5833c982314747ed86508d0f30447bc86871901304660d8c3f03a23042777c5d50d163bbc74051a9812246a28fccd11188605cc63951f782160472779c0a508c635ba687cd430c0234ea5c6cb8d1de6343a727c1a91c9d3a9e22d8ea6a3eb44f42764dd3804a40cc6e98d6aa3e707e46074f13894a077c81146478ad602c47898646a3e317cc235514388c2450a7bfc3ff1efe1bee37d8fd09dbf17cc76f507f8c260c8c139907f1c0947be1958d30a3db041c84851eb8b4a1d3a8f4c6112121479e3088d78a3cb34541a18ccc86730bdc19c82c8a3c70b7419d51e18e3a1b5472b51df928e0cf28eec68b01ca09c42e582ba9e173c2c09d4339842e0ce272bc2e51cad45c61729170a3b7385c3bd86d523a9476608382fca3af06e41074f8b8bee3e2a8eac2511da9474e1868d10a3a31b548b849498c2225228e7cf190e2147367259072a39734fc62181d51951472604d809d00391bbe1ab86eea38f133c6db51c5874e0e0c1b351c3839607028e0c5b309fd3ef62a583d297b347045ec8fbd165947068e0822904762eca8e0cb2904462c928dfc09f237b01ec08e51bb801a001c03651b983e2413a8dbc589208946d62c39044973700bc0198b9a81df036c07751b38b8209e28d8c49f02812fbe5f68bef06862f6a8d7c657235b112c09251ab865a39aa8d4cf4f0225469e02a8fbaa34b042408e51a386523fd408491a185b236dc8cfc2d5090e0a127f1cfe317dd190e0ea8dd08bc7036c21085c101de190c2f14b8b97160a5c1488cfa97172e4c1458b8aa33b036c076519b85222f7a8cccc4317320a446805197955e0e1469a4d6d855a35b28cac00f002a02da8c9c63909a23f0c2be857b1d7211f471e4d658b1a164c6b25191875a3ff28c7c44f08a21154462518d841a190430e81c89fef3fdc068497d8be617dc4be4e41824e3902235c4df08d637dc301518b8ed638dc78451898072461e2598154a30b33ac3008cf4a02f184c1929016a307124414282d4a19b1714140474988ba024c3a48f5685670acc86651818932131c1c3859109d545fe04181c8a02b001c05b4ad9a02a2b62515c3fb145541ee83d84709c931c4435f8e4905f53c6637b8e1d1e3145f6194834ca2f70a8c0f6916d050a0054806517983da07028bbc189204545d660c8c2f02fa30125b1cb63052a30ca80ad175202a0764589517583be076c57d4ad9987e2b6480a451d8a3a070a8b9ce7d20e52e8e5d18d29052e314a8b8c31b1c593c661f183e108523c628b7c1c90a3a19428b6c009000e07b40e2848b050945ae0108499075a45a61c283669e6334f44f3840f1421145e28b8dd69e4f3cc415c433785ba0cda6e5c25b1e4d147e2299144810f147c0434dc985a237246e581c89fcf0a247f34a2b88221034515516788a61cda6f5c4d11bd54596206847095b3077456c4e0f88a6383a8b1c71108d94586306862aa2bf0b8c19f515d88a6113c52e515b8c2e19823aec3630eb9456612680d2a2af15042f284950bce150279ac5751e69448e89187789e633cc415a5155882211c24f1c3fb13c534f6206841113d1166626f859899af) (ReplayFast.packedGroup 6 0x251c90c478f88360f523bece3722c91db622d808f01d2043226ac4d510891c6e0a28d948c9b02440684647863e3c0a2c0c56b063e19322bbcf1922c5033e38e867d019d13562ea882e86ab0d5400b8013024e135405b8355024e1e3c24680170912004c09181c90b020ca4058816d164a2c9c1178b2c89ab005c00984d48ac70cb47fa44d5865a208a218c4310c8d10562ea87ea87e717dc172831521cd0f7e18a8eae8727118477886930eda38aa1aac3df06aa3fec20a839307e6435c1ae84d5102a20f4418881d089e0d8c6c18d490c02345a26ac3df06aa0e4c1f9878f09aa159c7fd841521ae158c26f8fc31aa5158e7fd8415102620444068f090e221bdc3c78f9f091a005c2448013039215ec18b8c791a8e0cbc0b644d59ff610543c7835d091a12242bb8d5b1a96158c38d435587be0d54231835d00160d7c00b841b0fc10fce3c78843109a20d41fc8e7b1e110d561ef90d70f1e0d541f9881910861df440b915d10a220d41fc8fc10c222d6c38987cb1bf6384c715862b228a17742e885250f6e213c27184d50b0a1ea423c81450d2a04f47e18c50909f0d746a684211de21e7240cc49109020f7c2f490d7103240044228d63105d20663c783df07e6435c1fc884f1032137c20d8d54909f1e3c1c983df07e60fe4229881b9cf611b21f9c815109a20f4427883107e63c243e9c5d51db61c4a3bdd21b0ef50f7e1c983df0f16204c40b8455239a206c732871d0daa395c3e98ef7065e206430883171c910f7e3c7839307be0fcc59cc71908e1203e6548cd903a234fa3d3c31721210f7e421878f06ea0e4c1fb80b124321b2c36786bf0dee387437283df07c641cc749843b0872212c3d3855f091a005c2448013039202dc18b824f21221ed4407826302da2ce41178c5491f317547a388f90d152d8e4048b618be62c2630990a8901f0cbc8d747eb8c52384c76c439387261e3c3fc83fd091a005c2448013016e15ec40747e187a20f3c2a9809e87271fcc3c783fb16c21f7c3f588070f12041c23687110e261bdc6fd80b107261f8471c8b088fd71ffc77287ea96c311543c44b4d865e46b475c482b81624562414c0911d79209e5c88b61051e0a4c5b148259c3e3812407c567101d208e05b8122901f106c5a6478f8f1e20923f1cf470baa3b6c3a947d59d8e35ca3c7c827101e1f8c3c78e650e221c7470e86d520e620ac72b87d510463b9477b8828901f1e3c5e68829104e2f1c3ea85f710461754345876b0ece38dc38186f3104a3c248a386030702203a5e6c825178e1f5441391ab1056398c22a878e978f20945e388291df6208c4158f45104d2f1e41288271dca208a5c8cb6117220a341488c32978b06ac8c44bc18a0a12942998da5205914fe2a2853e89530a642544bbf83da0a8c8064bbd869604641a94bb583ca41b25d2c0bb16952d6e229918b1dd92d5620892128cd70dd41bb866a9597137c89d4ac981ea001480a47639c0617543b14ac78c26392c7824ac38d7e479a560c713151337ec7ab4a85835e3d040db4a7982da36624b9c4631d1519b6128866c92df05cc6624967849e1ae24abc56512ad257e182917c92af0c7c49ec6130cd921ee00381568f7321ec03187b9127a259c4af8d730e2238747028e4112e524c6208855f09be3c8243dc95f0f76259a3dcc95f12ce1ee403187bb8e3235ca3dcc96712be113c3dd87b9024e0ca4091887b12ae02ac206873712de1c4c38e82d909e219f402c8e951c9a24c4079810300ba034c12283508e1f17fc84a46e381563fda36dc331023d1ae618c91728ce717ec326466d9cfa192a32fc32f0ca917fe6bf8eb48bc7069481e456f88c63d42290c5c51ad90a7e2ed82e1053d13be0138cae89db15bc29044a798d2062462c42c98d720b221b4d0490e9d0ce68238122855f121c27e412d87563ff2033c3151c51012e75386891bf61adc35f86cd0671011e28885a51d2d008e0118066803f06ec0238ba5003e36bc5e2401f8096011c5d285e303522f1c0cd8bb1098e04b424c816f0a462f045428385004e0d845df81cb055e007c5e681030c02010c2ff84ed15861cb436d84a6855f0abc1588b55179a13bc1b445e3808e2e940e585e30086053c1578bc08bc704b408144ef85622f3421082a3177a197c5df404b825a011c5d2852303962f5c90f803f1782012c0a782af0205012e0e58047174a148c5eb921f007e2eec5e09221179a04b4542816f00961d3415784b3097e2f1c5e283850b26129c370873117f613ba253c027195e0e8c07a80151bcd012e0238ba50a462f5c90f803f025a2a145aa804b223e2f12025c02302de072c0238ba50a462f5c90f803f178248845e68421094e1b8c3398bbf0cbe012c5de838505462f1c2598ecc894f008c0e58047174a148c5eb921f007e2f049108bcd09420da425383850a5e2f1c259815705120a8c2f18bbc825b011c5d28523039600e43368bd71776487c5e0870f033a2ec4110812c8e1f072c01c9221179a369c0a78bc505460abc5de8b55177e00c4210865f094e0e8c912466d808e2e940e580390a46303c83681a7097a12fc5e68bc50cda2b1c56182a3055e1c3a337c00d013d19b68dd809e8097019c025812d928a2c9a023c1d5179d007e0e58fef1ee612f47b88ecd02de007c02380390cde2f5c5448e4f033629e45e48b5b17e2)))) (q (q (ReplayFast.packedGroup 6 0x2fb26d2c2d91b33483c21681228b3f10442cf4d8380aa02dc0858ff49af700548034d559aaa35b61a18bec9ac7112c2228fa29ab7121c6de4d5988c64532436c41110d93556130834d03ce354c7d5827f1fc5252608389489aa73eac8d081229a93019c8614d47888e193c1f74d2f8aa634ae2318cd68e5312843944d178e7214d2681ce7323cd1a1629a86670d092b268ca8ac899130d848a34c1f9d92040a58bc7150de61c4c2789147070a180a4a7c4e5129e252a3aec60f162e18aa067c0cf1e111c36386875c95ff2b7460f8c8903a62bfa67fc24f063e441a67ecdfb0d9a4862669cb071856074c64a4ccf93a235cc4e64ca785160a3c6294c9d868639aa63cc85705de2272610cc79193a32fc1458c20993b0a641478c1698f3332c60c8293197531a62ed873c928311844a04bd580aa0f9c5434b2b855642d2594c58520892ac62c28f14950f020c05b4a7f94fe2ac459580bf17a929fe54380c3019629fa543ca8701822ca2622c49f031e35aa61bc46307a92fbe00f8acd1792074c5d64b5b896606a427d4b1b88c60f424d5c63f08c602824d3c19f08591d3625c82050e9926567e48aae841334e46ac820916350bd617a8fdc92f74794622828b1a0525be083846121f61a2a485cd311ff2340230fc61f0ae21952482c945000a3eea16fc2fd0116475a164c2df04e60b223e4ccd91696153e1108c7280cf153c03342c98642056c16446fb986a0a3461546ed880a1bec7c745c197de08745ff450f82ca0b62033c60b0c32019c28785c11ef21bb477089868ddb1d045038e9114151a0e8a4846c8b83112c2b185c08c4310345ad45c180ce220428788af0bae18641868c688a1f186428780671162153e22585628a1f112c2b1850f00ce18640838a1f1d122832287c0670c32112c4c68ff50c32019c196898c825f115439b40678c32019c097888d06660c34310844b062e093c28789a10a9e333c092917f193a06ec3dc8263120a480c4d5454f8c32019c097888d13420cbc4bd8e5d1355143e033812f0c320c5c44689a71342115419bc96f1c610a068f090fc825f329c033861906660c346698461062e0cdc30f82810c42112c305868319fa34bc2a78125025e31e4667917f18da242c64e8dc1208e1b342878d2b02de066c70984c51a2230dc314862b0c02127c2e085850f921bb2341c3170d062fb419b844702322d2c05883ef1329334e30c8333061a019c18b88870d07388448540db81b600a434191b292170cec485833c995f35045a58c97847631ca602c28d1731019e033861906660c3460285df18d1301664b831700ce1864199830d11b6344430c8c0518d317b46a14c0585360a3c5a3cef11e9e479a47ac461020e23d43454b418c7231ca4a6c043230d242e3108335066e350410e822918d232a22a7cd2f043a08a45a343378c9e34c2033c62100ce0cbc225812522fe445c30c8333061a187c2a782d905aa05946bd8d23002a002400d84950bda0b2c0a3819b066e1ee22a7c61f0c320b6416a805902d635ec691847b001205544a682ca866f072c04f8f750972301457d4067995e18645a080670626193c2a7861f05020ccc1868273066e33fa2a7c61913a6153c4ee4067995e1864199830d0c3e0a0403386210c32112c09289d308aa45fc18b824f193a33f46858ccf03760a3417487b91c66242c1318dfb11361c4c7aa4b418c3243da19bc31504e633f408c8b41045208d419b82f7198b1afc3654caf8c32325c4774ca78c320c5c1978333061a34c264bc2eb0c32320619991d298f308ec1178b47968e45fc64e4c698392020c5a546d7894a409436b41f583ea1c7a62fc4d102d63166006857e98ab1b8439d873108e613aa61fd13d09d530ce24f8177098e13aa617c5a7083130762d285110af5304e0d0903c981f06b41374c0983960744575874d156d2bee6698afb03ae320257cd10b15f2073c64b4af1a216331a56ecadd03b207740e78c1295bb2b4456e81cd15e12b460e881db15a130162f68ca704aa3de2601c299187d2e5e1cd87aa971b11ec23e8578945310342088a28944f10242088a2685972e341658b6505322e5a580c38110792bf65808afc97f711c4229914897ef48a48444bf188a6387c788464d84b219325f4c07907ce48425f3c5ab08312f7609991928e93101c3a4475d88021d725ebcb271d9520f6019883c89db18842764bcd894647125e5c2e11f15190e2528642978f07648bb4bbf88a2360a1b5c4ab06d512a60c584a8976f2efc5d8c2a322d920860fd88209723081c7ff4b2da0ca0d52593cf4d06a92c96127824900c52afe23191568a83118c2a04aab88a236e21b5c03306d52a8e72c83e2953b16748078f089533049c1a8496f8da638dc7aa48ff806a2512427c0351bc920f62558fa7027d20c62528d6a90470a9c0708d9e903b30bc0c18c048327076c0ee8abe82f705ec40e88ff0326064454c481d82f62a5c62c819518d105ee40e882302f605f45554823903a2a740c18cc4903b05e40c0817f1545129e253881d22ea05e40c08c1c894f208c2538185031a317a411cc051806064c604481d82e205dc4b74819955a05d461a481588c60c42409c151029e11f47ac4121a0ee0482408c4a52059203684285b68243048408581c08fd7376417847e18fc22edc10e8bb08fc3088c10b8bca8f97) (q (ReplayFast.packedGroup 6 0x198407b837b0e0d20ce22a8c29122617dc3bd87150de61c4c6fd8107021e03944198985226627942e5846a906717dc1708e5313c91dee22a8f5485bf0e346658107118a1dec16f8833062a39745174255812209547574833820e332c3bd8a0d00c60c848f486c51c6e399216fc38d118a1dec665854b1066397452e8611194a39744cc8315020e11544909219049e098c0a286cb1d5e1afc16f4833918a0e340e5877b0b06332c0838455141a18445058bcb1cca3b8438887130ba61afc6fd8e131de20444315802906421a1617e82fb0a161a14077477b9996250c72e877b12ba44d4185883317ad257672e810712ba39ec52f477b9996250c72e8ca50ef625844cc477b9996250c72e8a5f063b184c3bd831c9287332c083894300c61f9c73d8a0f226a2f5c1854943999611545058e631cca283c38a911512c21bcc2e58943130931865048b5500c528c638e86d5220528be4ae8d0914b927364c28a0d1f1a282a4cdc2bf020e28343088e650e221c4c35f8dfb1c26419c06d831305a925861849134871b39041c6462981ca307a1c6c629024e10a452d841116aa258452f8e650e2a1b9437987131bf6296c22a8d551462137c1c69071133510a622a8eb108aa295c208846d0e223874710438d820e38cc89b80e508520e340814629918a115409386290c260d3c4e68eb113760ca488b81270246041c41a8a5d145e0b54206812f05b2484c5fd871100b2257429186bf1c9a099404e9066939b049c19491171bde3eac083845505b2460c8cf8ee70e2637ec08780e50206307c82049bb824e389c22583291f56257c6308d9f05a918a622a8a5f1cca1c4438986bf1bf6396c4b08265126e382c5308dff0c52435249bc265024e399c722434f88aa0d3c73e84551cc60c8c7d68a5c869f11544dd89cd158e39941898713069e37ec72d89369377115473186c1133226ec6ee8e5b12b939f675889cc9cf717ec5b74e71860e2fb25d3c1bb174d39162a3846304ca3e54183861d0c363e8472246298606384c6fd86110c51290629285148c533bc43148db3020e290417f4e5b820e4402728c7110e261afc6fd8e1301b5388670b8eb70be6295a705c6130c2229826fbca0f158e282a6eec26520e11b1e3638cfa948306e45204d09a3d233148814cfb864247b2665d21d136d0d3e1328307069d331e26f88b89977459445c457189ea13cc2b88656996b37bc90b414b813a052a0d7c06b035d2c266fb90de928f0754678492188aa3974490831b128e457a521d009038e3f4a1f7c3ef06a929066fd8e13022218ac04590b6947f112c75c4a3d824e043c0828e26944b440421e914293e30f0c10a475ba3a21d6a462ca25118a290c51f85f3147a463c4e1c40d1611231651e8a3f1c8227c44628e5d138632d477b8a40996b28f472089f1147e231473287131c2637ec38886bf1cba329e18b80da994b0b7472d4c9d81222c5264cc25f1d0d036e08391e708c21a2c7788f571d46036a325c31f0c952a5e0bb8a9699273b0c3b0436b9c160daa647c85519172abc621818f1a75315e58a8d3f03ae32a2613cc9b045a2d125bdcb7b19960a5465d4c03984a3f5a56fc5f71eb92b5656f8ad503b6300a56fc28b051e2b7a60bcc5719f630ac14c8d0895ab2b5460b81dd184d31de16886fa855f11fc1574c05980a340214ecbaf17be433471a8c01053a2d7262bcca7186a0a4c6944b1f963e0a5458240a7800a00340534b13a30a333210fccd9162632a210cc21f18ee086462b421f842e087c6554aa7843632a20c8caa7186a308c0c88a92954f322c5568185154d322e0c58e5087d30d7c1f4835498fb0c144c9892e88af115c7384b13839e2c5257dc44701663b4a575cafb15d631f40e78b1298fb3294575c1dd03a22baa612c0150012029a606cc8d03b632da5e4cc15039a308a566cc9d15992eb6007800501e9100665d8c2503b633da1d8c40106c60ec25d3c01f17912b360938307060a303438f887b158b415c0c9cac503262eb40ec8acc958b2e9c8938ac4981b06ec0938bce95bb00d447f91be95a72b745694993824e0c1c60689929833041c5ba4c0d868606ec7108bc3838241dc5c5c08502392dd62f98b6f8c2606ec19291311d6d264e093811f020a46ac18281bb1326268c4cf8613064a44c47824993824e0c148d58def060e07040dd8993064a2f0a4c9c88f132610349094b6d83ba31f257ccaf916de326414a8c8e95f32be45ba828d19252be614d828f16d92ade5b581dd156d2bce6458af303ba32d255dc29b16192ae655c81cf03ae2dfa55ccab903a22aea43dc1c3038211f443d4af195f22bc20e6c1cd03a2313a57fc1cd03b22bd2572ce7b1845168628885a11bb92b4e57f8ad303be3032569cad303aa2b92480ccc720d2077c48081c08df72e2c37d8b6896bf024442a429196be30645bd82911975306614b828b16f12d7e60c901d16bd30c600a8c309cf732340e98b029cb333c4727c1df16052e260038b889c972b8461181cf182930c6004809e974707746184b9397462e4c14c829b16d12e4e5c9829d1869392625e8ecc9c73368405481c09c633f9c64d81cd03a2073c61a8d271eca2c32714c039029d38861248c8c9c3f208c2264de7848a3f940ed81d91641376623d8f0e9b7b2ff41a38cf09b7317dc2354db381ca42ca6aacd550606) (ReplayFast.packedGroup 6 0xde4029482f86822504366482d81d63ea240dc26f19b108fe11f82c105ed166e2a98a94880b10142cd47699afa02d400e46c7a3ce477477840db81b60824504921d149d03be2b380b107c5036e06d8a5108aa082450580ef080a206a06dc6c70412036c3b48e650e3a1b548b885fe8ed3036c36389c90bee0b9418d8e2d0d9e1bcc7298a2c81b7036c383c0ef1cca115404987131bf63d4a06dc6c704be0afc90c83170d721b2c3668a550d7e37ec709832f01b6294c30c8f290abe041c90c825f0da21d1436586bf0d5a0c5c16c82d502b209c412182fb08663abc05e8e7f14590f7e08383de8d8f082450380ef139e3f3a1f0c56707fa02c42cd83e101a2148c70845ff9996272222ec45f012633f4088420984121b1c46288db0bfe117446e91ab069e235c46f904b1f221144852445d8412236c36388c508ba184438388970bee235c72088df2096428a383c6c7118a11742ff820911b6049c19488d711720ffc7bf8fc110e61c4c1328e1306923a0c18188848bff082446d86c7118a23642ff88dd2356235c46f8451080a2d822ffc20911b21b1c462845d11ae270c45c420984121b1c4628093024e2b3c73880a488530c1c863434f824e0ca44af825d86a2099c6a94209885209741048e41024e1b1c4628093212a0d3c3898a8914c110a636388c508be390412e8093020e294c52a89c9064617ec3608e0516de265c3b9895b1bf639cc70983030226479c6d9868a84bb390412e86c7118a0ca409381230156117c1a882450126101c7fb425d8652294c52a8a51064a0b5470182711a061dca104c20904ba46ac52d8429149d09761048a4f0412296436387491189082636388c504120974214870714a109768d58093020e117c52a8ebd0ef5082636388c504ba1b1c4628409012610a45298529083a082212ec10704ba17fc3bd425d8812024c083812708be2954529882d105e158c2948f8f14a20424085908b0ed2044c3a280e5183e097448f49c3a2123e3a4ddc0051d09266e08390c49333118408391a923d125764a287aa926f104c2b784bb15f51f962b580b115451b1e36383a301de235c52787e5126d250e15c821101ca3a7249bc12706a609944ad81bb012232a4490d057162923ee7a187608fcb0e8c0778a51074603bc46b8e4114aa041c2f98eb716de1dcc4ad8e13060e0c0c52990ef0d151d0e19483488c3f187c32946c78e860e8c07787e50d8e256c183830314a2272446b899714a611842fb883385c223ea363c3a301de1f944e488d70e8620cc3638a549067072c30986c112411b1e3a18acd074603bc3f289c90d8e235a3f2c3a301de235c3a187e512b60c1c52984610606265c5288e830ec238744198e1714a920ce1818d488fcb0e8c0778a51074603bc46b810710660e8c07788d7020e1f92490ce0518fa1dcc5298e13228520ce5ba8a548fd33a6c06a479399b20d1469847438e860e8c077895b11ae29443c98a5514a21fa44e491ab0d8f294c30886c722851e4e3f4879313911fa60838c1914aa1f961958efb05aa294c13886112286427c3b04793820e39ea3c7c6131396385a334c37504a619a23a1c3a301de1d0c4e4812714a2434c68882e7123d1d0e1d180ef14a2049c3838a55065635541a4470784a60c94516840f1edd1a0e20787428cff34445cc8c050536367c6a1428188a6184434140ef918a023c07788d90cfe225c14088a90e0e236a3adccc521211c1e2fb82e50eb6331c303459988a60cda140c67f112e0a0407788d923560cb40938ff50246237422588db08a617dc5e588850cae22e42af8fb108163f0426f87130e2e3d74709874505ce45142ce859910be21cc1228523060644fa33fc67f115203bc46c8411167119fe140832b0f221e4c0938ff505b2483c77c8d991f56048c6f784490eca307c83e80b7196a3f5c02283e707a10e3666388da8503237c07788d91172236c20583250e8503be07788a905020e3477b88dd0a4f1c6487e438d81de22a446f88db20e61de471b8cba850303bc4548897062a0e3446d82e50bee149c14088dc8a4f44542e59214871b225c07788a9062a237c7b588da81df03bc72088de81df03bc46e88db1172114c16fc5f3138503be4dd812711b624dc44b887317863e1c0dd8249191a0d0c1338d1105ce217a047c8c5071a023c07782de886f331417d42dfa43a0b7c5048455141a184421b877b0e2637ec7098f570c56022c291832f0cbe3ae4221844708961e3c1ea83e70249149651f8f2e886f283450482bf141e1dec1928e5085bf0b7c30c8f290abe282c5048e650e2e1d1420882530b3a137c4f242df9412283c0afcec50ef503be047838d01de487422a806302be283487e8d7f1cb5057e0838ef7141e2dbc2f98a0a81df4874462838d011e152c0e58583020e11543f287e901de0cbc77b8a0d1416273430890fd1dc2173416a87110e260b6413886bf1bf6384c17f8f570c56142c04587291336130c13186531b6e46b2077ca0f064a11546fb408f871a115466582df011e03bc630408f85be0e346658455011e03be18a8e5d066e295a047cccb020e11543f287e914121dec38887130d5a1afc6fd8e13086e2834088810f0c2218ac047808d0a4e1494308832104a6479c72a827704ea03bc33f84790cb215840af80af048510de5048ccb1066282a1bdc4370c2e))) (q (q (ReplayFast.packedGroup 6 0x13d202fc09103960ccc02f8ef7061e0cbc0e586530896049458a80a51c86241202fc27500be0b943eb8107062e0da44e98bd708be09521b4c3171a110c6e02580910666072c1858b1520ae3f4a166c04b062e041c52a845b04a909d618b90e30eb61b342198274835f0ce4636404ba43a012a0aec4630aa6172c6448cd6815f05140ae90868097012c0d78ef700be0ccc4b4884710920c5c083831b14ce09448ea86cd1bf60b344d18a550612116c5f68d3119b234447578e33023209bc17780e901ce2d2c0a2808d015e3c2c621431b8636295422d8107049e3abc184854900be022c0498a4908c6450452680b106d20bbc872892886d3342c5f0811916850c6e4d18107059b017c7448a54835f012c0d7832f05aa09c475c860b049e1acc76a41af857e29b41669218809706bc025831b1272041c90c86cd059a37ec27889d31d6a18644e28369061227246ac845b0b963d4c211808b06c234ba1b4d2190d9a13c402f833312ee3a542ff431b80960da42e9805f05ca17dc127831b067e206c36786f300be258c72989529037017c17280db049e0c6c19f86cd1bf6295c2e5845b06660c2471980e52266206a2e9c333049e250402f82e50bee174a4a0c26d061e33622e9c24f06821b3c379805f0ba625045328e531469174e1278333149d0da6127805f05ca0d042fb86cf0de60da44ce8e53132106fe30b81bf05f90da602f82e506821b3c379914b01b5012e02f804b0ba60b941b445d39272041c90c86cd059a37ec4e98eb512c227121b4c04b0512160c02f85f70ba61ecc18d810713421b2c36686bf1bf6384c75a895906d22f5c3dc45d38096174c83185cb00be0c6c1278a568ba7012c1278a5f0636017c2fb8e570d961b3c37986cd1c2637ec35f82890b06041c75a8369124e035c51a4369820e017c23086110fc6174a025c05f14c20da449c892f0636012c4ad4a6185d60b944bb436980be0ccc1b48977020e3a242ff43699902344418d824f06d2297e1318ccc86d30da468a8be5199a31ac08c81e7184d06be1998331062e017c4ea82e51a2905760d78cf881ef057407b4a5d8a5a078a518ca311cc91a161d68d3e859b017c36586cd0d7e37ec7098e77194d03de07b82cc8ba73bc47ab868b0c5600a42e986848563022c0dc82b088bf116c22f88c494b717542134a599c2639da52bc2e51b22437a529c40f154129460ba8dd2949712645944a47865e369251fc1dd15a1060e0c19180945f009462245eb855617aa013c0271799282624f8bc69153082445449ab8036460a335c35b0cd5268672b805e92bf1314558494992ce017a49ec0bb150123de36089d080bf23dc02f8a5091ef017c3834825881a2092420c6c51c6e1cda2bbc3fb0ad615da3adc1070eb6438a41fc32f222e15c2417c73b0a690fbe1af83ee905b0c5c19f47e9837625923ddc46112910ac610882b1041d1d06387808e8daf0c7c41646b3862e33146bc465d8b5634e232dce5121f918f61168ca88a5308b463944058a52101221bc1351fa509e6289855480bf10dc02f8279133e184c18c80eb08b638cc34486bf1af237ec366833b051e1d022fccd59240215ba2b4c4450c7903e61fd80f8863b1b5c15b427980be0a2418e82bf063209e218ec31d086f391c02f431d80be0c744e8405f80be1eec53543a1848e477a13cc24f0c26041c234845b083e1fa490c8437127a3abc2fc86cb0d9a15a42b58093011a10fc6fd83a11c661acc0738278885f100c0328ff286fb196c32e80f706fa10ba416c24f21411fa690c8df51d6d1f2e3f48e5a886f041c3098319086d1b5e74f82b48da3476c53646b18d822682213cf61084d19b62b2831f0cd911760758f4a809709cc08382dd0095017e18b805f01d6117422d8e331bf61b3438991e31dee333a02fc05f0f76267a22ec05f00ce3ae402f845d0d620b74368882d0dae3892368c0eb14d2177c127882e8d63017c22d8a2f133d15060338eb888bb3e4c4bc8e0d13a1017e02f87bb020e1174523405f8f76017c66886b117ae186422d8843141237ec72d8f5312ca022c19789cf0cbe0c242a982d509a2150455f8d9b0a36084a358c05f08b61f2c0838a690c220cbc18b92190d620b5221bc43706791b1e1848fa48d4f37ec73986c687c31524184814504c63db47bd8f9b00fa26ac242800502da06ba1efc407012620e202fc95f13a21a9c02f8a690612186422d824f020e0f7c76a808b0d961b3436886f71bf613c433d87451d6a291c23189610aa619042e583e107360f5c1b0842287c3298c525841b07c11a9e22d895f0d4d1b5e18d89dc8d4f27444b2831b09eb091c19e86cd04eb37ec72d419988f613d485f405f862e0a24199845b147e072c127833d0d961b3436786d30d7e37ec70986a71c6e35cc6678841107e0f7c083861111ee479c17e8e330c56177413a850b037a03a40498941124a0b8c52785830dae14d40cc873500be1962527c26f199925060a28940947f0c5c127833d0d961b4c35f8e371ae6333c4b2861119f50cd669883351a2128be18d8a2d849e477a4a0c3171281282636687131ae6475453149cf865e0b624e6c035237602824e5c57f1f622e2a1dcc3b9078e11324e1c20d21b208424cbcac30e21257e22d87ca92833b5436586cd0d7e37ec363ce130d8d247e1608bd080a703dc0ae80af00c2) (ReplayFast.packedGroup 6 0x102405281e90a6227d44e64531814a07ec0f48ca903962abc2988d3917c61d6c5a582351a8216ac20e475b814a072c0fd8c4310221a7c38484a51f9a34d45e8841c866b0cd47e48b4b006a1d6c66c433599b20cd4809803f18fa32a2644c5df085a10f24d3c9a70ebd10f621e8cd898fb31f40504335955e34fc66c8c4303b6061c408869f0e121a7437080a5041a01f4050803d00822e6469a80271a720cd46a08c891a76164c8cb8c33017e31cc5f48b4a991330bc640c0bf16950cd655781db030e204434f87090d361af434084a5044608a46398b4b066a34ec8cb8be0866b061c0128dc1057e344414b82f1233a0cd46e48d008ebf085c63941f799b200d40fb875f014632a463ec0790bbd07de0fb8ca9043a35042d184190bbd31b68078fce98c337b46a04c59817e072c7e9851716952d0e66c80bf16962d0c6a0821d038e32a24e1c18d1a2114a601a90bd195210744e1908300da2d2c02b8528938700d485e8ca90342098c63980a3045a270a622c5b3083930a61d3883c9453101c5144c2788f605aa1cfc39f089a351c2bc4be398862ca45574be18b0a40ba5e8c5830b6616ac69d8d41070a40ba298cc43155e2f4469a8b290082129455788110d3e199c2038411217a14c429a4bd198862abc1c183a7165220f25e6c21b042e2d2c639819d08592f1e05c8b4a974705dc6198fb71e252d068dc8b4119512e2e25c81fd20d92dd60f28f0c9687168c20c4b41842e31cc10d84cf033e2ce66db8b4a949b02e45a58be720522fb46a08ca902322932594c18b1a212bee05c8ddf16952b461c08366827f310c09f81851a212b3658a8cd9019224e2561ccd9082e2e9401c80551f8a06ac0364abf833a40d2405c4cd03563baa36ccb15018a3362298c50b1951139e2c18aaf018e34e42d985ab1a82139c1edc3db082d139e2828d3b098a1264557840909ce34d41b78c431916077c4088ffd0d2a1a7c22886f10e1215b45b084e889cf1414262849900420eb41c2916b10161b6437086ef0de21cec398856d0a6213ac27385f308a6065c2e68f5e956305fc6884aa3883a2a860638d38950308a46a043a987560ea469f8dd51a6923462d78d3a87bb0f744684a61846a350252fc43d1951296e08c8a57844e34c2527c233195129361198d30946b05dc69d434584de0d146aa4a319a822f545a549f59952069c0d0821318e63f244e4c22d1695271611b8b4a858b0b1477f49c380f22d2a4d5c3e71b1524164f98a0706c6279a204c40919b224145f681191a62093c19083251156226485588e6920b102466c8b4b017e02ec5578b15006a1d6e050807d154d10263ad840904ca22ac18b8d3104c6241419788e7048a0cf43658e1d20e6238a4d0c11917d9265662c8d8e9323088c639496198e6256e11d8d4092b302c44534949862e0c84448481b862e206a4a0d1971a751a1669a86851629102647088c7081224e620e8d38925f087465446b38376018a061c0c90186032c3594905913221840ad8c732092411c3938d41169623de11a8ca891eb04645a54849846a2d2a423d03718e50da610b821b043a0da240dc32511651d6e43a88c7014a025458a470d915e175445447058baa423a37fc1a318e51ace5a589951629021e0438dba8d27344462191f9031640dc557443d843a350220ac5f30c1a1052089c45b1d021c1438086930ece044c21e90da8d1b072c3208d890d0d17fe0e5826c83b307645d145d39c52053c021810289eb1e4c5f642cd85c23442150c5d30d6613d415082cd0396049c1a783291c4e3eac091919f020a41dc10482d5050a11fc27b85ff1322264c4cf899d09be06ec65145ff88b6024407581130d1a1c0474a85ff14c51ace15082cd18321aca27ac2a1059a13d460c8a6889eb0a8416684f51832267a27ac2cd0122174c10480eb09e9174e166804b130e281c07581cb01220c2c58a85d317311ad606f8fd68d6327a41b189f48ba730c47eb42a193460b340258a17020e049c0e58a6b0412116c07585d30bb63a5477783290e0a29b40918fab233e0b5451b86b50d260d3c83b8271050a367c150811314ce11fc0e984df09ee32c2314c70d1ec5177e10d8b4a8a9331cc110821704462d2c654845f9f623502166c45f0d62049c104845b059a0d3c2a48969125e25944b189530be618a22a4c329060e0d241308d52859b082409386b3059a174c7ad82090bbe0c9475b81070c261dcc73982fd037215244ce868313211526183854904ca434c4e1863a859b25a408382cc8d6729ac47b899e8d63012c4c38a13020e3a24503462981d6176c26f8be28bbf3adc37f8e9488bf012c22f80630f7211844b48127020e0b341948d531f5637bc2ef89648ba7268c4ea829f14d5117e22f85d3024e0ca46a9826106a1177e88b8209135618a452d45d3809628544c38a171e72281a22fc5d30bbe274c4bb832508be27422ffcdf11c2d177e2e986b10d82267c23085fb1d6e1dcc7098f7d1be5174e53689a313aa09cc19087bb0bae29aa27ac5df11e9117e2eb84611c0d0da66a08b4116950c6e2fb82e50c0d012e4a4804a859b24e483f892e815f0514184854904c608547b6807d015d058e078827b01c502be0a280af05a2058c74782b484eb172c6ac405f8baa25ba025c04b1462017a12ac10b0249017e166804b0636017c06d845b062e)) (q (ReplayFast.packedGroup 6 0x66c1ec8da7195207ec58a8073004202620b8cd4101860e8c525873b0cee1ce434c8057188628bc5578171195208d45a585bb162a153c8fd45bb805637322a7c1a1210505c606183a314961ce434c8c43145e2abc2c2850500ae05c463981771e2608ec58a8b4b03d223fa0b8cc43145e2abc02b80c3074606846f482f9162a270c7fe40bb9a82015c05d84b3035205c45578bb5195240f48fd417180ae35040b881a907b207946398ab110a902ee06180571a8202ec5578c1318e603b40d6805500da470478e41f7806a363205dcc431a8202ec58a854f03ee31ca2a7c23b047211ce5a58335934234c20fbcafb00ad02ee6a08057017605c665491fd027f377c42440bb80ae07a405d80d998e6032611d88b48177015c0f481a31652215202bccd90176036402b8335019212e401c81f11e1a04fa064cbcd195102ee02b8a43188633640b88d3b031202ec69c805701860e8c06440d980ae0cd466c8d4101b2072c5218039097207da06cccd91a8224bc05d8d4101b211cc2dd80571a7233642c781f110ed11ce02b83351682336206cc0bb1a72015c66c80c30746310c06c8d3b031203260648b15079a0dae5808d3481b3336406c8b4b06d6153a06cccd91a82264406c833481db08ec5a540bb80ae02ec19a8cd901da35042d18abf18e608845a581a587ce106a09fc153169606742a740bb80ae030c1e483c11a6a3364804813f01da350402b80c30792402458a83c11a6a00b419a8cd9074602ec04c8b4b00e62f5465440ed80ae030c1e48b151016336206cc1a5238d015e66c80571a7211cc66c80d9066a269c076454991fe2d2a076cd3f1a82015c2a485bd19b234ec2c9833501b203b44c8805500721a0202bccd901b20cd402b8d41157e23446394057866a036402b8cd8907b20f466c89a7957e31cc10b8ca912bf07bc6f6483d99b2350402bc9910072015c340c19d00d9152666c833501b206ac01c909918e614263ad83dd80aa01b206cccd901b234e41ee847381922c521eecc4319b205c406c85bd1a7e34e42ca81db07ba11cc106887688e7146c7cd8dec87bb336469d81891a7216540ed84a501860e8c6a091b512be131439c83810d321cbc69a883109d234440178d0f22562e620b8ccd906d61522076cd411a72030c5a5914f07b9036669f8cd91886076c06183a301b22c5410a802b01da31cc1b58d3b0b2606245048ffd0d3a141428586771a8232a404c806f1b3903b60158cd903b6129419a80c3074605c4418869f0cce085c076436b8bc60cd2076c0bb236e28c465440d99a7e336462181db094a0cd406183a314ea29dc1e18d35006620f469d8593031220c41b5869b0d3e1a04333870908e614ec29a84e90c46116428385090baa436c6a187610ed617b421f870305123a0406c80ec907b310c0198d3f19b2076c252883d18e605c4418869f0cce46dc6a088d18ebe23265ea875a907b015c0d29080866b0cd45578cd90a06030c1e483aa866b2abc66c8335075510261108fb116950cd669f833519b210240e5880f155e20f428148b5a0ee2d2a41ec0c30786318469a84a3155e030c1d1883d1a76065442ed19709de44f45f0483da0aa067c4c8440999b22abc2048503819634e2204cd3f066a2abc66c80c307460f0c69a84a30a06102469d8593032a465c62a84ee8813336469f84091a8241540cf8c731bda1d7e10b8ca88a07030c1e18d3509460cd45578cd9074607bc654850b0a0634ec2c986dd09dd140e19a81ef1952030c66c8aaf0812350466c8335155e02fc4d38b4a88130f0c69a84a3074646dc39c8da9044613bc6398d3b099e067c82a81ef1952086c59c4335955e3364061833507563364621818707460f241e68d391a6a0e0c62c883c866b2abc66c83ab01860e8c66c8d3f188612940ed8aaf004a061c418869f0cce0cd469c85950a6a140c2858f9919510cd606183a319b234fc62184a503b62abc012818710621a7c33391b71a820cd42048b4b043637b4654440999b23c345f483a98ebe32a219ac0c30746336469f8c43094a076c012818710621a7c33391b71a821a7437083c31a6a13bc69d84cd066a08344d58c80866b160c2d385350a0a3502061c85d018634e2094cd3b093e270c81140c382520cd40618417162a10246ea83a91a6a22d4205838111a2232242ec0c3025216c420e41f782a606744c840c399b207dc061413f8cea1a6409f41f7866a04a40fb8b1519b22b342d18d41101702ec390cb4b09cf296c5f64335955e139c69c83350b9b031c58a4335866a105c09444e7955e0cd40948417149a2c5220bc20101490cd65578cd9066a0eae0628b14866b336409480c316862aba094c3351a7e2c540948d390756102420688b48253105c19a8b151a7e139c6228d3b0252310c0d3803906de34d41d6885d00da015c639835983023442094c409082e139c19a8b151a7e311469d83f1083a160c2d58d411386131428281df0252126402e8f131f723ff48c886950d3e34d433387091fa200ec6c2872109d21c546a186e50b9a0e2c1ac84788ee3065c68844e7882e0cd458a8d3f09ce10723adc22116951b662d3880a882f336420b80c3818634e220bc6d9155e0cd458a8417042a2b0c20e44178db22abc19a8b151a7e33640ee886f01760eb45a58d35083a105c3b88fc48db31b6419ac3351a7e) (ReplayFast.packedGroup 6 0x16ac8fe465d809624641328b5e8c1f160c010804b03be3c4c25288550d3e0994333891501263ff429d860f0c4641846ff435983ca32a45f6826f04561e4a02bc67518e62ac455791f906b212cc02b865c8ceb47e46398ab1155e198c1acc3591a75198e2d484b30cbb2ed48fe449d8886198a06cc4431e5500ae01580d903d209aa0bbc9170096218a0baca110096238206cc02b18e632a41358345093900ae0158c7306d6350469f807d03d2029479e809f0746310c0208035094a2abc0ba81711a7616cc69c80c1116900ae01581fb007e251406c8c72805747f42d485ab1a7e31cc6548c431a7634e40ea8177000200ac1168d351f9a2d2a1e5c3bb0795146620d8f33083913e627c84d1085a41241958653088e146480244f9971a13e2327cb7116ca07545ca45bb881e289a2a4c39b20550ede1db85491a1a05cc61e454f80b23eea166c2cd1a6515262a483b683d707ac69b4549830205dc61644e982d2059c23d800502a5127e263849f09d23edc81144a9893e063c82d8a2e876f31bc603818d18c90b3661c81d5193d07ae65081d5187504f61dc80a08187093c12688588177072c0e14057896613e2015c3811851009625290251021008602b80bb004200940fe8b8b155e169409e8c7320ea32a4122822b09ea09b2012c0bb00ae1a4c62180210176015c06183a3004a2abc0f58ca9059a2c5401581d30b7619d434c8d6b093e34ec0d68dc4859b40dc63989c9040223fa0f5c02120ea015a012c05d004a31cc0f58ca903ef08b42628b4a83d7008402b9029038e07aa012cc43004a017405d802100ae030c2688c1d07360b34815816b034634ec6888733195207dc0e98b150a9e1b8434e91b109520a5c1458d431732376c68042cd804202ec06183c91c7e07ae58a81eb1695046e29a8dab0e75036631e8b4a80df32a41188d30804301bc0618057017634fc06c8d3b000200845579037034e00e4639811b07a612fc5da8ca9045a0f745a5411ba06e31cc0d385ab02362d2c31e81e504d5046e2d583e722d209bc1968d828043030c02b80bb1a7e036469d8001162a2a841668c7300ae02ec0378021169608b465481e51fb5008602b80bb0b56030c69f80d91a76000458a802100de0e8c8b48b7519521cec33a8da909de08ac69a8d31076e0efc08d864f08990b360618057017634fc06c8d3b00022c54037819b085a2f1a037c0d91a7602ec02b8c4300de322c0bb884680df030c02b80bb1a7e036469d8001162a00ac0ef83a31e261a7433b85bb013232a4037857e8003000462181fb06d632a41668aaf206e31cc1168548859b000462181fb007e04f4639836b195208b44a28b4a827b066c2168b4b01821974135400186d632a428583a303aa202c557903718e605dc81b8c73098e0dac65481d50a1612641168b4b00aa3eec1f38d390b2214d439a87390d421a643978831027a13a400082cd1dfd202e24c83a3145e1a7434f86e10cce13bc29a8d350b220f0c69c40d98176015c2d484cd16b6036402b86930175036602b80bb099a16a406c8b5b18851cee03981d70131036606180570176036463986ff162a13342d48d3f0746077c0158f130d3a19dc2dd8099195201c46c58b4b07ce34e41e980c720322aba37fc36b195227241b58ca9098b2fb408c849d845634c21b5c51b05f1036605d84cd00ae16a406181a302d613ec23e857b0736470481540bb80ae350405d80d918e608ec5a5902923f903b62628aaf07460f241e68d391a6a465c2c5849d187e13ba06cc057017603645c58aaf03fa066c5c88b15018e34e42d8826a81b302ec6a080570186310c06c80ed1a760dac63986ff169640a465481d3162a0f241e6854f1a7234d4370858b07021cc461946ff86d625822a7c49f07460f241e68d391a6a00cc568436b9a8203b469d84c51886127c06c80bb00ae030c1d1836b1952074c58a83c9079a34e469a858b00660e041b386e10e6208d42758b4b0a9e322a1b5c0bb0e66015a0f5c0b9155d03b605d805703d647f402b80bb03d631cc6a0902901d907ae6a08ddf169604a639988f681b3310c05d80c3074604a469d849f03d632a406c8c7302ee0dac58a86818b763e04811436b87460f241e6836b1a71036605d81f7155e036402b81a1138621520fbc0c3074628bc34e86770dc216ec27781f683d7310c09480d903d602ea0fbcd35079a2c520f5cc431a76127c06183a3038e36c458a806f0056026433a8699138635aa094c129195247f402b813f1a8104a602b80bb1a8240a45a581291826325a094c0bb1886036402b902916963504557812902ea1ccc639412990aa08ec37f40d98176350402b80c30746072c10081eb162a32a42dd86750d3208d48fe8b4b1bbe04a205dcd4100ae34fc05d80d903ee32a40eb81d5162a310c01f81a7213247f20fbc1cb03ee41b41ec847d18e6375c07641f79a7e310c0ef81f71629036605d81cb1a8234fc02b80c307462abc34080d91952075c58a88211a76126439d877102e11cee6d3819b23f5036602b83d901b11a0669f80bb1886075465481df039624820b8caaf10ba34d205dcd3f00ae02ec69d81710d022abc39d8c7323fa069c0f2835910a91cee01c81a721311a060b88d4101860e8c525873b0cee1ce46d4805709de34d43408c73047647f45a581e520ed1a0602b80c30746))))) (q (q (q (ReplayFast.packedGroup 6 0x840d08261155e00941d18e2e82e305c46548027191233620b8c187066a32a469f802702e205f42689037085a05ac55783a9169634ec05381eb03f610f605c8b1483d707ac42a40a78396075c58a8001014d05f60138d3f19520cd40c381711a8205f421e81eb9a220ea469d819703d62aba1d4c4b303ed05f66a08d3f1952072c0eb8b15007e251442441718a1609946d38e7502fa05c469a8d3b155e2c548b584a303ae0eb436e41879a7e32a40138c4303aa0ea466c820d10aa061c0c48aaf0bc634ea1d4cca918860cd422f8d410d260cd46548d3f1886075422f8d41004e40dc23a8aaf0a16215449180250752084a23ac5a904ca323a22fcd3f03aa009c1ac843d848a2154204cd55075708cc3c943599a22062c0c68358866b32a4010804b004e0cd41d5819b033a33644078aaf00c606a41088b4b087a2fa428143ab866a34fc654850b0042012c0138c4303aa018c109820d034606841318d3b155e28444058530866b32a4013833519b20eac21685de87570cd452f8cd886b334ec81e8aae866b0cd4013835909a240dc2168b4b1a222abc010804b07ca245c77583aa87cb2abc2d580c11a710d661ac8ca88757065c69d43599a822fb4119823511ea34c219acd3f1952142c010804b004e310c0ea80630426083419a84d1206e05ac557869307550cd6010804b195234fc62181d500c6083410984a50a16009c19a8535074634441ac826e875700941d189ba87530e8c29843598042012c69f8027137640ec69d85b5031a14a42988914866b350469f81d50e721a6411a8b4b1bbe34ec8418a2f155d08de1928a1683ef133c27d41eb807242620bec19b20da11ec820417183d6414c0068c26809f068c2d491c109f100ae0d1903b000a19ba013cc73004e33641ac802707523362013c02718e634fc0158245009e34ec0648ca902e216146a08fb1169608dc27a417182de09840b08b1504ce09140b88c4302fa2dd46a0823909e905f65a5823b1fb635020b8c02103be3c4c5d189630d3e103404986671a722fb4525841b0f2635041f389c482c312646f680a51b1a35041d18041006a05c2064c0c918e504ae00080a48193091411584f4809f009c015826118e606b455781f71952013c58a80b91169013e6f680c91a81009e010804b18e634fc0138cd9009e2c540ee806306b20842027c17d004f34fc0138d3b093231cc263812b0042012c015816f066a2c541d581a7188634440ef8f1300c61a5434d869f04c6084c35086df07ca16142c88d411a722f545a5804f02c20afc1608d010afe005413f8287051216fc2e28d431a1e1ff452085e087cb3c4c34f866703be126424f81750c02024c7fe853b0a0e37fa1d5c335162a31cc55783ab0042012c0fb8ca903ca024403143ab866a2c540138d3b0042012c69f802b02de310c0ef8f1300c61a7c109866701722d2c7d88d410126292a19ac0271a7600840258d3f00560cd40d380351b1a310c65481d500c627d400091fc866b31cc0d981fb007e25141d541a9954e3362013c021009634fc015802719b206a458a81dd00c608540d580c5155d06a6013817d98e6169c69f8c7319b208845a580210096310c0ed8063041a3ec433b402798e600840258d3f005606a40d68c43155e009c58a81df00c6098c10980b91696031c69c817d1a8208e419a4027804e160c1f28ca903d209b21f2cc73098a0eae1d58b4a804f022c639802b035a2abc02682450042012c1f28b4b004e05d422a8f311fed009e03c81ad155e06a4010804b1a7e05bc13185b300c6251478d90770082009a1f2cc7307571bfc4ad439f8a6e11d429d438380fa07bc79e43458c323e92166c8111f6e060a0f5c1fb1e7905f626689aa82f3045c20d841d07ca0f1c1cf402783d60b343278383004e4084011402b805631cc66c81791a760d140be80390a1105f666c817d1a7e310c0ed8855041a0d66110822308be2d2a1a2ccd902fa131c1a2835910aa088c6a0840902fa183a1acccd91a7e072c40781dd162a3a948294345955e34fc66c859309d6140a0bcc02b18e60d1466c8d3f0042012c0bc83ab155e0d6432e8917177a1d6a32ec5950b1234e436c8d4086b30eac5578d3f19b20d640bc88550cba08521d5c34519b234fc33a83ab06b205e4307c60f10a919d669f8cd906b205e433a88548cef088c6a0467599b2083411180bf1a82032c5a584cd135634e2331c95f0755102620482108cbb420c3ad434599b234fc1a28d3b0b7a16dc0be865d0cc620f458a81dd10aa2324108466399b205f469f8c4303b62154464820c8cbb160c1a28d3b0b7a131c66c817d09d62abc1d585a7807e33641108b4b0c1e2512275caaf1a7e126466c8c4303b628bc42a869f042a02fc3848b4b09d647fc8cb434599b20d142d38aaf1a7e33641ac885504422d2c1ee9083007208522d3c2231a82169c281460f83de1d7a1acc1cb03ba076c58a905518850d1666c817982f23442169c1cb013d015e03289ec8057015c01582d3068a2c546398021048a0d645af434598e6015c0158b151a7e310c0ef885505a609bc1a28d551a6208dc5a581151fe90b4e69f802b162a015c3078c430042197433a8663007200840258c731a22343c25e8b2b20da2ed4680826519520b041168bed120e2d2c08c82d28ceb2c5455780210122031c42a8d3903ca) (q (ReplayFast.packedGroup 6 0xa6197876505aa09f42b88263036e083c833806b0c1635d47d88f28800711cc72084090f720c842fb88b1020e115440088051dce1c3c38887130e2a27e435b86bf1bf61bcc0df810f022200a4045808d141a039c001891b05ce3b8c76080f70b9e176426c86608007107c07283210d7e06fc37286f30d6e17dc4008805028a27b420680030586286c23584df08420e24215805085871afc2a58263041e06e417b82c31cda280a001c5f701ee181c30280030936135c2e7851488e7149c720845f0c221c346ff445f9dca1c1a21dc42d0cbd109e50a804b11c9106622880951fed105e4719165117d10260e58e41061d0f6620689ea876302ac79a8a008757039477782088657118419543a988a621b428f43599bfe1754104434b88c20cd64148e6485f3024417c432b8ef61c4c6fd8e1314490be656090fc85c7226c4d884df13790b3e058898284d3072c18742258bb634a210ecc7905c60b9443241fd88763c020fbc61113b507c679283b083d724f453e41a996ba47d4600419f91de012c50f41959436012c47541878cbe2d345ee89ce82fb27dc4f58457141505e630982fc82e3137c449416d90363c1a0b0c0910f9505264c082e1136501462fb85cb0bb2173c15d8271059e0bec02884cb22b504a644688ef05c2227a076c7050041032e52c86cc8193012c88c40a7854a0b52037ccd100cf1da408e40478baa1164213402188b2436a000c02b0042012c053806f1a76011c0008aaf00ce2d2c8148ca9005600840258187162a0244049806317da07f408c8c431a6228bc34e86e109de34d41e0841904663502037c04700560084025806f014f3cc469c406f955e019c5a58ddf18e600048148ca9045e35041f381a880cf05b4000404799b22abc0008171018a032c58a8d3917da40c408c8a571a8100ae5578001019200ac02385a50b62099c2d782651a8234e469d806710aa01bc814817d1952310c0e980ed162901be0608b4a80cf00ac00080470b5e34ec3b88aae808f00ac12280c90002011c83a8ca900ce10b46a0840904d5019e000802b20ea32a45a58a61008e0324000851118be029c0374047805609140648aaf000204a48148ca9008e35041d58bec808f098400085111c7e18e40b081791a723bec06380470aaa194c58a806700f23c6c0a4416d818202e469c8187162904a65a580c9005600040b681291a8105b65a5802b0192098455780010a2213440b0857b182232a40ca819f0a9208c48f7816c832b00040c3843c805700ac6a081f702e100ae0158cd9155e00042d1850282e32abc09fcb4b017e3362015ccd9155e00ac69d8195019200040f581f11a82163409f8d39070e0874654851702e2071c0e58c431f722c5209fc00119b22abc062813f162907c60bc834a83d733645a58a8119b22d2c06480010a221344112821b0af207ac698402b819207c401541f789ce33620f8ccd900020d2c2d0832b132a0da465441eb99520cac4ca41a9899a30720c3c3c9082d03b607680a48193061c0d480012052032465441a9830e31cc66c8001042e364c654419f9a722abc05285cc830f31cc3e48b4b000241d431e417d833636dc24284b903fa054c003842d00b205f42aa855b0b6239a405b417d833607f4274834f04d505e628884d10af20cac31c417183e2145a0b0c5111bc504fe1e4841c814f13446df9048801b00343ca40279432012c474400d80961fba000c027000200341ec8cd9014e06745578663001a009c6a0800107b2336409f8720814f009c0008c5f004e00340008d41014e2d2c6db848522fd04fe6a080a787b208a466c400d80020034053851b1f31029e006802b99b23504113822908e50036621800d000200ac1b58b15004e06845578fb1178d00ae01381a31a7605bc0008d3f1a8214142c2802b02fa098409f402b804e068c69d8d3f1a82161428281a1155e05bc000802b02e22c547fe83a3154500ae0b780210096098c0b0812b00c50036013800118be00046218d3f00423504282800d03d600ac69d8585014e05c60f48160827f0584095402b804e000469f8ddf18262d2c557802b03ee11f417c843c8057099401588550257077c58a400d9a82009c0008c430042012c69f81eb025616142b28d3b123a40ec006916e825734fc6a085050042012c027806303d2029e58a80931ff9013e0e58268800334fc01381710b0600040278cd90b2634ec0cf83a8809f00040b88583195234fc01382450336013c6a084d1206e10b455783a902d62d2c69d812b014e1dc442a8d5504621e4a095c19b04dd013e0cd85830b0a0ea469d400182e2160c6548021009634fc0138c4303aa000466c820d0b2a164c2c480631a7234ec6a0834b03522d2c6e0832b22d100060b885831a7e009c00081a3034234ec55785850b22350469c804f04c204ac58a80b916960f9c5ee404f9886009c0008ca91a7e07540d18d3b02e216146a084d10b2234e42c180210096018c1098be9169608c4698817917d900061228ca91a7e310c0ea8027030e04fc42a8d5504261e4c5278d4109a2013c0b58d3b000226ea0f5cc4306b2009a0c3c1710b0609ba09fc13f0d26350209fcca91a7e05c40138585027e34ea0b8c027066a05c40c3819b06a60d2c0d488f4830f009c69f8ca90a160cd40b88c4303aa05f466c8353069604642ef417d82de) (ReplayFast.packedGroup 6 0xc0c3dc805f020e276473d85f313b9029e02480a711623acc0cf40a78092057c18181270652389c3dc80a717860b6473c8def024604142248add057602cc0dd832516de2bb42f98bea80bf0a9c47740498562000c02482810562000c0248a1711ce0c0c4b48a6b0122017c52a42b180920cdc15888e319fe22aa158c3370092012c19282b0866f0c0c02481270412116419b87b30f6a21d44b283ab082a1d8c1898fab1bde254c60f9010866f0124104860d066e238c2f988fb00410cde02483031832049c5e181070fd20c9473d8091133227440728329020637bc74c8aec854b1e5c02587f280c326e402588988093149c152800300c2012203bc10707be11bc77080e70ba201da030c6d7054a0184001833680c3041c18782a502be160c0304075820e018622984650e82107c6b98ee51dc211bc38887130e2a1ff43fd89eb0ba2177421080e701d207dc6fd8e130dca1d24206811122c21d7429a80750cd61cd41c580610cb10cde457881b1e050a96181830f000608241528ee512e10a9618182a5066e3bd449d43378412184401087610ed6387471b8e051e12103449a430f83960c3c09381cb17863f82195cfe51bce393c6de42f983960bdc38f8de71cb23f92053c0a702050bde5728aff1c950b0e56e8f1b020502ce20980b31b6e44144ae42bb816e016416c423f83962eec38f8ac482bf08fc0af8003057628543688a648577057c11f88e506061ee453280030f1e29b211fc00302be08fc15d86110006057c11f8a67060625a44738a6b22860eac3b38a67024e040c51b8a5500ba294a15dca170503012c473423f82be0a040ba815f05020c0c4b1823f11c10a06140815f1c2e0c943b98e130c1a0ac402588d70042238a158c8ab140e1d8c509428182be0c0c10484590c1a324c8a290db12c908fe60c8a6282bf000c11f828102be0656511804b11e5057e11f8281032a0a0411f815f0c2619b4458423f85020c0c3dc8003047e23cc5aa8a70847f0a0418187b9047e23ac60c8a6e847f0c0c09387b903760c9411f8bc3065232aa153c5f3064a2dbc21a8ac6847f385c2b281bb04960c943c787730eee479444f8e730d5e08fa151ca191a7a2d82140c2a70546114c1408ee70e2238741584281854a0a02158cead004d0a9e151860d0cda0a0415882a586060ca40939117024641dc1048fe3054a0a9c08181a900aa0d7401d8e4c85630a8c76f8f3f14150a8e151800311da000c151804b143a041c181834b12d90a8e00182a30c22012c4788dff0baa237a151c00305620a8c18742b186060122140c00305020ac415d83330c8e009a15dc28100060ac418c85988563012c476804b08a6410c19b428185020ac4181889b0c220d6449d8b5511390ac64de8ee5136d0a0600182810606114c15882bb1c0a1dcc6fd8e6308a625ac72d88e8857725b417c88ec85630c0c308845305460c8c2fd84110edd0a8e308835911e20cac4b8428188a6000c14080271cc62872140c003009238143bc8e3708223f02024ca2108be22ca014c43508661e9a001c0290096000c38c8416805339040018a1300920a04001840900c622bc08387ff19a23cb41518a0b13d61c3c6b9840d13ee1c4441c82f70a961afc045802912310a0600188af0812018c00189bd143e012419082bb05020ac448c82c313d60bde126812f081a019438e867d01a620ac1d842b1820e1844229826313d604bc3a487110e2627dc35f8dfb0a960bf4158811085770f640654281937a0c8415d82f703f20a0217bc919049a26f40ad82f7207e05a40b3847b000a27ac1b88a0b00ca2a7c5418aa485ef26f41908bb318ba046459980b114023cd4161c74913ed0aee0a28281857627ac1388997025d032e0728ef1141637ec82f4077883e0c84083861108a611947738ee10e221c4c38a80cb0bba1afc0fb8dfb1c2611dc2fe82fd00ee1db4315837d1a2d061e5bf8cdf084233ba024c049000627ac5098a1f1432197c457840b0dda3ae45a68187020e1d0414089f707ce20e4291808b093909de09a8f3b1ae903de38388a88093000c5098409143e018c4578a0b009226f448c8a190dda107c1908611020e114c23287fb1ae63b8438887130e2a17742e886bf03ee37ec37282fd037e01dc778842101ee27aa024c9bd064205140244233a21e023a07bc40b09c619ac1c440cb8642041c30887110e261afc70991e7037e38ac31582770e5102261fc8567153901266b986a70e25000e00180490096239418b824f067a032c46b4053865e058c3b28cb4809339040018a150812018c45581070c2211843f987ef00a60cbc0b182d5014e09c415189e7140e1754010896f0f761d843b587670116024c35f86f70dd21c0c37989f305fe108c0dc823104660d841f189fd0112012448a894b07e23ef479840498eca0074035804880a726e42fb8053122a0b9c3f18a0680a726e419085f71156041c30887ed0fe205143538753140e1754777802112de1eec30180e901ce1d843b5808d04ee1afc4f381bf09ba135c02986608007000c2398057862e012c12791df089e2372028c2e51c49000e2398e411162000c4df8e41065e27b420684090f72041c40382d5141a0f7c4fc82a308aa200c77387110e261c5438b86bf1bf61bcc3728745021e044404580510a9600a448d8057129d014650d89310cbd))) (q (q (ReplayFast.packedGroup 6 0xa40b4c12717d9059e4bc89dd08ba196a086c10300da003c1d8904d08fe0a1c00140d382461da46c140cd824e03346b6816900ba1154069816708e63b9c3888e1d021a108a0b3c0d302ce049c0b4806b00ae425c23d848701fe08241b885ef035105a60b381270206033402b80d3175a2e245428a790086121407a81c9021204740b481b5099a11da0b4c639062617045e740d3824e00a41a940cd82ce049c09180ab15320914130816900ba033433d87171cc9033606680d301221044206895482d3049c7fa810508aa040c0728c4c82cf049c23a816900ae049c22a837b020638d427f8bad02ce05ea0b4c12708ea015c22a8127041205a41bdd03f00ba11cc44d8ebf07b105a60938475024e13fc08180e51ae61cf438985cb09e205a4154837b02f705ec23783d9113511be208825308de2f4c48f8bb286f74124823851914fd05a608180f101e60ac41eb8137090e122c2488d5b02d20dec8bf84778fc238ea239c1270ef61044129871d08e63c5a23acd5504d511ce0558bb317b208b44e58bba80db01b40048039076111be4848b611219119e2c28ce486f7047402d8d8685b304dc2418131092617a415b425d890e37641eb4057824e389c22590c300ad043622e820880af049c194810d00ae097216ad183183d043622a810d041235cc3898dfb05aa039451e42d5824e0ca40918fab1bde445c16a82850922307c8d1410d824e0d3419481231c4e04146f78fab222e1154014837b08ce082416c8d7301ca0aec389873d0ed237ec2e58489091a0434768857901220fa41f8841d0aa61ef45b087b680af049c02b4467824e0ca46f781231c4e00a41bd80f305b3112408182d9213a015481b81a1057601b4135901b007634ba1a6c32902463eac02b8351069a467c16c831104c236da22fc2671531116672d893288573f544bc4423884626a2213c40b09be3d72211cead13490ebe025819f1d5a288a1bcca1b1c2e288a1bbc4550f5a0d8c1ff8bbf06ee0de407383af0b9e1764286427d84fa0b5220cc02908fa05342a28f9a882f343c6884415849a333204bc611012e3c12204c4951c7a195c28d851104190f9e2e583df81ca0af21ecc92b1cc624b20fbc46103ed0a9e1538e1a8503077414043d78052400a1d8c02920f10e8601482a0871712645f04389805243221bdc0290e850d660148814857300a415c42bd80520af215bc029056d0ad601482b4862300a4188430b80520c2a186c02906190d2e01491f2867b00a4849433788ce0dea19ac1cb1c610c76144867e853b0a2414e4309848a2b52182cfab19690c0e014871a856300a418e42a7964e24da140cc09147d000e0018f2684af00a486e42418006365211fc0031dd10876207866883e3118488041c3809608720b0c02908de4234770415f8052154c85886c68167094c2cf40978ee637ec7398e13012b1834014810723ce37cc8b082fd04e2172c29181b91285015e8be80298166000c02b802911c6025c463830910ea0c144558ef700c20b940dd80a5012a30445744097800600a4182800d012e2f5c059c0030052015c473830511560c2443a82470d72238a04bc003060a00a402b88ab061221d40ba825708c60c5c0dd809711ce1864136815f01660cbc44c40b380ae000c014830511560c2443a809711ce238c30c81bb04ae0b9471c8c7e80bf118c6d0871f00bd025e12b895680af00a40018309060a012c03180570096281c22d8e5b0d1e1bd434486bf0122041c0dd80b3142e3bdc4dc8cfb087227cc4f3890521c1015e00183050612012c0318029140e116c72d86890d7e015c083800d0376025c059c32502f1025e5eb8a1680af00a40258003060a015c0ba8a0708b60c24031828913ce025c4f9809104b23cc472d81610d1e19ec355864d13ce0194031817504b209b40dd80b103c607844fe8523027244bc480823f0d361af417883210501025e04b899b0a5a07c202fc1c30382415c1eb847d000e0dc202bc003060a00a40ba804b0612018c3c78a168053000c184805700be02cc182804b129209040148ee723be1c7436a8e57048e21aa014c0290006015c025844f231e1e445eb4241809621e446d844f074102ce02f8ef70005029e47888db0faa227202fc057049e015c02580a7067a1b4c71b8d7311be306c46d40298006015c0258309014e00a446c844f00be477a014c0a700ae385402b804b00060c2436586d30d7e38dc6b9887300523b9a053c31700ad017e025824704a221da02bc05f0006015c18287870612018c12480a717ae2294203841901621d5445340a780060c1402b88a9089e22cc40d8ac7115d017e001830500ae22b405388a9089e104423687130d521c44356830900c6096413686b300be02cc4a48241114e0a04452809514b90a0630c846302be045c7454241816209020afce39190502ce001830500ae22bc30c88a9089e104423687170e8a0c2403182591e52157c76b88a2814f000c02b88a9089e0c14456841108da1c4470e8e171165017e3598bc3179d015e083800308aa0c14184833500c501262af865e8007015c02484270092000c02b8a6d0c26239418187b91d9e1b143488e5b08b6082202bc0570092000c0ca80570092000c18187b911e6115472d8dfb0e261cdc51d405780be012402b405f8092029c02f88b1137e3e5c0cf405f8092) (ReplayFast.packedGroup 6 0xd846d787b107be1092057c0570096044422a805b1dca3b9c38a86e50e2613c46fd87111c3a1bdc35f8107075e396c2a3806300eb2d8401489ef140a0dd474980b101f224741f18439028a098c158820d042a09c40dc808b0602089c7fb405380a60e8c047805b015e0e6c209807502320faa03ac05b0096015c22a8ee70e2637ec72d80630a96104c15f83a30512160c059840d14420c9403a8d131a8a188c179839f0e161aea03ac04b1442115477387111c3a01d41d740b3809627aa057c057009602ca029c3a3011e015c025802900b6014c05780b5226a3b944f6840d00ae012c02d8029226a0e8c0478ee5137e115423687130e2a13c4379921300c6152c06b891b028a098c0cc82b11f3608fc2458fec819737bc5548122816b02bc02980570096115406580cf0662048c7d580b50ed20c14036c0f300d9052e02589ef1f2e26c2036c06d0205033e0258057015e014c22a83a3011e00a4088846d0e22387406741498052052a067c0571dca0cc41d78def023e048c2b480b70b960154889873c815f016c057832f241e15d40b240af82c6014c1d1808f00ae012c02d8455019605ec07280f31dde02bc1cd8413019d02be025845500ae016c0658163022205940b38149062601949098ac700c624740578a2282f7012c22a805700b6014c06581630746023c081805d02ce0e6c20983eb0ed200e401d8f1d0ade095a0b3c04b08aa015c065811108da1c4438e8e1d0cfa058c02d805708aa012c9098ee500c60ebc0b28313015e2b1c48e882b140905966f782bb02450526025845500ae05065b089ee822310344f140cb8fbe10345b140538746023c02b804b0052016c065913500a601de02d858300ae012c3fd87fd13d626f40cf840d242601da029c7ff00a6291a065c3a30196023a074c455009627ac51088251379032e02b804b019602ca067c76907d5032e02d841300ae012c4f5840d17e902ce4f58a211402417420680b1239d01be22a804b04662d84507405b80ae012c02d806f1312117406d40ad8096260c14f89b480df036c06580ad0166137c22a804b00ae34f423687150dca1bcc38984f10d9237ec02d81071d2a1f0c3df89750eda17dc729806f0292024c1bb8ea880df032c05680b308aa016c02b804b1a7a11b438984f11d2a25d42fb846b0bb23b945aa87bf0f86107c26f87170e8a37ec08383a300de0442059c4550196012c02b8d3d08da1c4c278805b016625fa056c4550196012c02b8d3d08da1c4c278805b015a02ce74a80da815b25fc38b87450e22387470b8253131e447432f408d96c2247202dc05b01ca115402580571a7a275a037c08d0165016e065810700ae1154232804b00b634f423687110e261c546fd84f10de601bc19e81410c32036c20f80e90fea1fdc4f487f924261db403181450712172c7b4914701ce0d84358836508c634bc045809b013a057444d83b10bee04243018b171d16113426b80cf13fe0e4405686eb0c2a0cda0aec32f02c642e2074c0cb0282036c20f805b0c3201bc0b784550096015c69e846d0e2a1bcc38984f10d921c440148289020e11940b2815d0b963da48a380e92426018c0a283b1002a00240848167087e0e4422684631271059e1ab804b0c2a185c0b384d309be136c3ed84790dde1a541d18093076620c420e80a115b5059e1ab86090c0617dc2fa87cf13620bc41b2872482bb036c037804b00ae00a41c482bd1b5e018c136815c82cb050477b805a82bb092c5be414180de1154065804b00ae34f423687131c26016c014814102ba286c9098e2b00c6172c1c4415d80ae11540258b5500c60e242e5868b13da36e44df41418a4a0404000406f8196012c02b802902b9016e02b84550096016c1518a1c80b7015c0658455009634f423687150de600a40b3805b1382484c03183890b96180c23582e31cc627ba02dc057019600a40258d3d08aa11b40b3816f0e2613c46fd87111c3a0a2408382bf067a484c03181450712172c77083790bce036c3b6914706c201bc20e805b101247c43ef406f9892347c25587eb0281016e0b180290d8e154c6b184631a5e111c76983cf013602740b2850f08360074037811900d2016a0b3c04b02bb13fc69d90f5222227a2065c0570096032c4c5845d1415032e01481670096015c50c8b5500c61044083815d01ca032c7a48a0b033e27dc6d1861904e9057602b804b0052059c50c8b5500c6041c0bd86191416012c50c877b0e2613c46fd84550e1e04444fb808b02ba35620bdc057009628643bd87131c2637ec38886bf16aa018c0838455033e18443158e2b1eae148c2e5808b05720e24137906682cf015c0258a190ef61c4470e8e17144102ce2328253043a02cc2ce85050a72158439a839908f21854375410f820e1154025810f08ba1d02087c98f1faa25d202bce4100ad034e01c80d2819b3f7c5ef4057824e0334087842917ca05ec02b8455020e059c73287131bf63ac40d482e10222024449f41a988aa11620b3c05702f6043c0938167135a277c1398bed17be0a74183855c82cf015c066817b021e041c093845508561b043878bed138e0c1c2a38bc3174e24ea087c10702f611540b381a91cca1c4c6fd810f041203ac77289ae8353015c0bd845514e626b44ef83210c2239544208a3882cf1154758805708aa0c947ea816682f7)) (q (ReplayFast.packedGroup 6 0x2040b0417d93e6012c463417b930e0bb448a41738fde059e029878682cb1f04025878082c7058c6708ce70b0e33a20b1c1630b22162c676416388ce338a0b0cd510b1e16546ae40818b1a165c6ab405785d20bac4324045865201140b0845f00ae0824227808111d20b7c45e40818822082478487111c3a385c022c0d302c20ca422f911700ae3bec023887d0f4623b47fa8127088a042c084812311e208244618259183e0b0c22784df203e1d9404080450a4614b466b88cc82c3034c1a78329008e049c135835082b70a64600414d83ae32320a5cad91bca1a1a0a0cbaf17fa077c567412f98a6359c0ef8b228253085c635410f88c6154c853810e823f1e8c029884a8223223c02989a2808f049c023410f9da6150a082c9d500ae2282023ce71008d03e67d781c881cf28a42dd8a3308062912067c45707ce1eb205fd0f303d602fc0628ab4815f31ac54d818b181501be1d38624808f011c057806e808f011c037826106522a62023c0cf008e03a4477888d025208242f68224810f021c0e44047808e039c03781451eee0c4c08280e501f104165a3839304e2172c15b40f9856a0af42e582710f75039e0238e4101d1011e0378047015f09840939070808f033c03780af11ce238c44380e711320ca40938def1f56041410480e5008d039e47182e101cd02be09380af0652033c0378def1f56082407c860d020a03947078f891115041688b82d481f3223c31088c2815f033c09380af08a603e41898f03113a209445f40f9815e114c087811f020a03e2087c88b10fe25f44418323081a3ed207cc0f920fe227207cc5d71dba454c170876b112638dc8b340d7857a037c15b40d3824e0d32067c32d00de098454c406f824e01ba053c1731525025e6258d2103162aca037c34d00dd02561d08bec80df01bc6aa80ad012a014c49384611aaa0d44189832d012e24a204ac86110ce114c1a8832d10d22d84206885a80df01bc029809513a627440538313065a27543b18208814f1f5c3ec8fab04123bbc3e880e512ee040c06983b0812b01bc02980a714d2041c30884610642056c164899f005206bc1968a6b1c0a1dcc6fd8e731c2602541328001207e31ca053c2e700de029c189824d23ca3442053c2e70bee014c10488f9019e056c07c406f80de226444f889d08a6224c2068b611c822282037c06f11c6035c19680a681af0c8419c80d704ca13fc4748c75117d01be173806f04ca13fc8058d2081f30ce46334097812e0a82079cb45166e05cc59840e980a60a8206bc16f01ad039e191864881af09340ad8c5d0e4e41248238c8319b608d459e40cf8642274a05ac449088a0f4410383ce81670f044f840af9142223c5e588f0815b24940298864811b0a0c7b3407797520a345d540758bee2b2a037c2e70829016e058857680a7012c02b806f1cca1c4437b807700a6016c0878075011a10344c28ee5131a012c3aa874f015a0b3c2af85f080ef01bc0298057009602344c280771dca3bdc4c6408d9cca1c4c27881071d2a1d0203bc05700de014c025845500ea10345b0898e80eb012c4f2845d12fd01be08387410096015c029845d1315014e02b84550096014c09b81310fba04bc38984f105621f9a029c05b00ae1154025805300ea01bc0578ee70e261c546fd86f31cb6018c046874900ee27944db8a0d01ae18641f0891280ef1d24025805708aa3b9c3898dfb1cb6018c38a86f309e2016c2c1810700ee186483183e10b96115c4d88ee3121d01de7a484551dce1c4c6fd8057009627b44df85f700ed0236025805700b6115477387131bf6396c03187150de627844d9808d01ae18641f08910815f01bc03a805300ae012c02d84551dee3b9c38987151bf61b9472d8063011a1d2450689ed100e3aec057891a811b012c0478ee513f101de04980e50096015c03184551dce1c5437287130d92119420f876d06c62efc75d80e71ae22aac2e585cf0bb20d6c1ca83970a660e2439c89070f4a0df2037c05700ea01bc03a804b00ae115477387131bf6396c03187150dca041c03b8f4901ca101c0a08bbf1d76172c1c4808c80ef012c02b845500a601d44f082df13f501d608387410096015c22a8ee70e2637ec72d80630e3a19f4278805313d627dc0be87ad0b9603941c48919049a10ba029c057009600a402d810708aa0e8c0478ee70e261c546fd86f300a644d403a80771dca27b44df840d1cb6035c031891b0a960514131825d042a022c39f80e5060642fa03bc07500b600a489a807680eb016c014913508aa3b9c38a86e50e2637ec1d18057009601d4772880713da396c0319151015f0cbc13e8029028a098c2878419081101d67968271065e09f44e7805b08aa3b9c3898e131bf61c4435f841f0b06041c02b846500961fec3fe89eb033e10343088bfb1bfe17440fb81f10eba058417f85230e520e440318145029a06e426184ed2071014e02b804b08aa3b9c38984f11bf60e8c047802900b6014c72d80630a9603a4772814b081a02bc23180750ade17e48a084131b5e187404583311f363efc12286e280eb015c02584551dce1c4402d87131bf6396c03187150dca13c437b86bf00e902be02589bf1f2e288a03ac14b081a041c22a804b00e9014e02b84551dce1c4c27887111c3a0e8c047805b00a63b94057839b08260ebc2a3856f186e) (ReplayFast.packedGroup 6 0x11c6128d9f18062e4a009c0ab0025029605580470092047c05281f115a5029602380a4823f048c0238da1023e070404283110c6e1132091c0470a39047e413804700522e240e0411398420c2420081d916160a4c56b40ab808e15640938049132618d40898c17008e156409381130c6a01242ab8993005202aa089c0290e9a443485d40ab9a462e4a044cc8515dd01b603680ab02ce0222073cbcf175e074c56740ab80da059405580e7009643a43d0410599324552073c0ab011201b40b2804b014606643c140ab80961e6a051c133026e0cbc16d409f9ac60122047c5b103510226036800c80df0834343804880db01b403780470092264c09a8131026e305c31a8089048a0d0c4bd808f185632540ea8d06811f04d409882f4811301bc03680470092264c0988137182e18d409a83351fce2e1414581cd1bf901be0e2806d808e10dc024406b933a014c444406788863eca02ecccd193607446934045808e415a00dc9870096221a00bc01b024e011c0248017008a23c41d491ab11dd006e093801a808b005c022889d0036005c70287791c6e22fc2058f090411006e47480178412006c2f9844f002e0174191841120dd017600d85f3089e005c45e8323081a41ba00dc045003639047c8810511da230c02e888f05c2109c227820880bb0014882806c803701140238049003639047c8810511da230c44782e104e6394c2138751086a10cc84f401b8016011402380490052082400d91ab065a158c16c8def024604847d58349088a11244a2876904d6106c5158c1f0f5603942ac8dc7161e0c8444f401b801608242278029008a011c0248f91020a23b43d088c309be109c23582e70b961754434824b011223cc89c88d50036148c0788ed100cd006e8d58045008e0124081805d00d62b74104844f00de3c2438887130e2a387427886f30dca027c047801b11da230c12c84df0c5244e41c788cd0a460d84695409f913a3814478408f808a3e4404781052296223a047c44f1c0a005a037c3f101ce28ac2318b968037049c2f9802920d6398c00bc0451136405c4494013808e012410383470281002e051815303ee012c04f879f0156023c0a9800b1dca2312005c04b001606e40a981b507d20fc423687131c2643c2005c00b06aa15d404f855f0156012c0a981b5092212042f4835d03721e8c6a78bf1063e01ba005c1530096023c005855f00261e343cc825118da1012009c04b023d002e025809f0f3e054c0da80ab0096002c00d8017002641f41f483f10fa611b2055c08f02a6027c428881f01561bb442640ab82a620d4047881f013e214424884810bd2044c20390fd0e221c7470e867d025e0fbc0558817177e1eb46e587c501ca0e243d4412f86aa157c2ba88530c1a192a089c08f103e027c428848d090201242ad852f025e044a0dac09f089e114c41b408f874606d40dc81530146027c025808f100e17543ff41b9813e002c00d801700261e7c3ce85d520f906d6051809f092212042f4830d1a85054e05182a48227027c24884810bd2359a051c1130f2e044c02380490372028c0a9852b0f31054e023848d0902027c05185550922120404f85e91ace04be3e280291a7d028e0dc8113008e01242488481013e17a41aa800b091a006c00b80130422390c59680a30ab641640f5826702a606d40ef812e842301143d18ef50f09077e01487c48373044c08fc09f0f3d044e0238049013e014c422884309aa082424884810bd2002c00d811f005203d43e381571d2a03ac3808b6702261d9c0ef8626823f027c029884309aa124424085e91a85027e0dc800b002e08440238209023e027c10980530742011c64e80488427011c0058017013e1e5c022878504263b1c784421386ba0d7c1f8840716361e32108c2a50372002c00d80170026014c3d1907d089e014c3ce91cd0f1106e6005801b002e004c0dc91ab0f3a41f43cb87891ae61c7438b86d50e8a08445968ef707e21e143e6920884231e243cb879d0f3208442af82511dae1e2a108c7990f121e7432f91710f0906e68d581b8840f011c195804883ef014c3c441f1868e2fba0dac0171f0616c40da41eb808e01240058481035e2b4c0148156838b011c18841b980a60a920dac48d002e07140d441af95d6084402441a9842634b4024419f873a144c1e740cb862a09cc065833a83330c5472b827301971b2c36986bf1c6e032c7734095961243f2031ce2321f9012604a80490096390403140958092012c03181270092014c04a418b8652048a065c43508660bea024c87910ea062c6b987131c26012473b87b88093012443580cb1dee21f2024c8750092062c6b9871d0daa395c0cf4049819621f4024819910d62f0c43a8e5f179e0cb43598b2517b606a413687550f710666065852510f9032e2f9887500921dfc065886b008a018c1858319239a41ec730845108221ee443782a710ed032e70287791c6e21d46b9818a809321d443883fb0162066443e8879019611c412781af0e220b94356886b139e056418b80490485066643880b10ad621d41fd8f190e2211c2065c87100c6049c43a83fb008a21ac2fb8321036a21f48d5832d0f72032c7e0871309e2066487f8102836b0fec21841af86662c941fd9125105906a618990a0833f049c03141998412018a0c5c20900c6012c4394081848a)))) (q (q (ReplayFast.packedGroup 6 0x2b4874886880d7011403540439bce034c12281dd039e34fc65b801b0282359c0ab804317620a520abc1dd1a7e00a412281411ace006c0e78cb702ae11fc8bd8d07051e349a069cde7048a0b6c58a80290036050459180d302ae11fc8bd8b07051e2c32069c01b00862ec4069416182c2012c15d428d86060a6c1468cbe86072e041478b7885b3020c03c82d8860302146cb42ff922a012c43042fb8b960a72148c2910212036217ac131026a01ba15ad199056a011206bc5c30bdd023606b808d008908fe11f85ec83f307e448a42959a0e0a545d041818302065c54642f385be146c288806e859711942fd832712a2378206bc2cb01ae037c7b3804485970af4165804484db022413891ca811f023c08640a983f608cc05491c282230ba44404045808a0444023801b1fa50116088804704260bcc0888045008e099c136801b01110116022811085e70444023801b1f390bc62d985ad028d04461748111130d0ba602588830096221c0a9c71922c904ce0998152837311f40dc41d383a61a0216fcf9900dd0b7617582dc858b060416242d995a604ba036c33d00d908963468224821b087c086414795b2051a052c0a513d5095e0a8814500d20ed20a9d19502a507e6029885882a701e402c801c82830c3c0a98257000e00a4140801b040a18d40fc91790281054e16f852305b200a4140801b040a12f40fc815285bb012c16e889c85c722bc0298a1285bf095c0038bb705b200a4140820500360b8c0ee82de85c7082c00d42df960e0a3455e42db95ea074459042d985b218d418742d984ae001c8e1802905022bc216ac2eb05c20b3e4dc805311210b260b7826e850f2a5414340cd819a2f92161c6fb003507d60ad81f5003618d45c980fd015d0afe60a8c51045e302a15dc41107fa27f202bc04b00ad032687488e6814b012c45f401b80520324052801a81930294064411180a62202064c053019200a444040c9819200a4025888a8193032401482bb1c32044215dc0c9009600a415c887f062a389444242b980521502064c04b005203244b38541111d058e2518dd082c3058446783f51175058620583f9116d02060b180810b2605820dcc485073a06e215bc04b00a62852069cb07157a0a5459140779c12451a00bc07701a6005c05540d381a6072e03b88ac81a702ac069804b11d2236422791cc8093072c79b400b801601220a5c1cb029502d605a8048841b0834024414982920122059c0b30091011e023804882bf057c024405f8396017a152c1cb1d310a8e1a280488543072c78d429d8712012213cc1cb04f10a4e2cd804885233e9402442878396300a141c1cb1de50a060e58e4884ff072c79e4277839621ea13ac1cb11fd09ce0e58c3084e3072c82b426d8396204a135c1cb06b10996181804884c7072c4274261a10e01220efc1df009109760e5851684af072c910424f839641b2125c1cb0ead090e0e58ecc8467072c28e4225a31a012210ec1cb217508560e590ca8427072c38f4211a0c60122107c1cb209d082e0e58fe68413072c83b420583963dca101c1cb1df908060e58dec83ff072c6d341fb839636820fcc1cb0e4507d6102804882af072c0ab41f383f201220f8c203009107be0f7804883db07cc02441e983f601220f3c1ff009107961008048813b0274024419383da01220c5c1e50091061e0f4804882eb079c024409b813601220a2c145009105461318048829f152c0244147842a0122097c20f0091048e2a880488243051c024410f8a8a0122086c20b0091042e0e5830a8213154c02440d3943a012c47640ab91c201de0298175008e0124093807707422f0c7e9407780a605d4093883b0ac60cb47358a63021604240698a65113611842fb8077106601aa03bc047075607c4086403da3ee007200fc0db071a2362004c1270012011c0148077068600f47f58049003e264a03bc0090052011c09380770092264c61880471fd6012413f803d04920a4203bc1270052468c0c5401f821e01da004c127008e00241a181210012049c0148343021e011c024801f132602ac31a8c168157049c023804917de007e09380470052174a004c0470092264c01480ab1b4e3f640a8814f0b923fbc409847f00120824142801f030e04bc0918b1f052a073c57940ab824e02ac023804903ea064a055c127015500f601e8f1b128a46f2087cfab1aa609fa070c0e1076209fa005c00b021d0576005815c841b002c8e44207801609da0fbc00b107d07c60058c1e83d7002c30f41df801614fa0ecc00b21d9075e00590ae83ab002c27941c1801618b20dcc00b1e4506d60058ed282ff002c71e4167801635d200ec00b0039025e04b8167031a063c55641679d4230d2055c0470155059660b8e35172501de0b2919b00ed05965ab8b5905162d4a0adc1c5061904ae6118ccd05163302057cbe502b62eba055cbf70091029e057881902fe029a044cc43025634fa00fc01f15e602242108ab6803f07440eb8afc8027004c023802910f6049c0238049003e02aa0a9c15302ca0a341408b6a82cb2db45734153957207440eb828d15ed0506578812f051a048a08fc11f028233dc14a8d248283047c14d828d1a0904be65e8b05039e3242055c12701562ff2091cab916e5047e5cf8b87051e2e3a009c013014b011c02489930621004e00980a50052) (q (ReplayFast.packedGroup 6 0x56c0168acf00262a2c085803101722cba018c62300262a2c0168acf006207cc0628bda806307d45fe8013151600245e7802d159e01145d7803117fe00dc1d186430e721a64789816f085a446a01bc013151600b45678be7018e2fd2018c22f1772377c5fc818f0b0a2f02016c013001200b401b80310216056c0f381f50c462f3c5458baf17b643e45fe8811094a1a7c333821b1aee190c59785930b1216541d18bf917fe30bc5fa4037821607c2018c039005a00a4021854100ae00c40f380130036148401b812b055e06dc06140438062079c0168013003600a40748037032206dc0564039806200e404e809b00ae07d40f3802d0026002400d80290bda1bec01b81910c62208c0db813d03f20b6c17f810502ed00e602b801b005235ec07e8d9f0df500c6085802d824e011c13980291fae011c004801b00522e9c7b28b9c802703fc00d80391726010c0fa802d03ce00240098c9b186a3334693850b02b618c402e818905763482009c04303ea00e400d8013189e0a5c5d04013802601ac186803916d200b402181e70012305400d8b930df6208c0fa80350c4618dc3188e1f052a02841d183b9077615cc62380310946058c39c8da906ce0e0415d8c4a80d700e400d8b93005a010c0f38009052e2e0c5bb81850a16056c318805d894a006c01c86fb1726010c0fa802d03ce00d431186371c3e0a5405083a3077614e45cd818c8087004c0854039805a002401481f106963d9402e802d03e200a47b2834b050202bc00d829b00d600e4014802d1eca0d2c0f882810026006c5c18043041501ae00d802d03e200a47b2834b050202bc14d828f00262e84683804384d2037c91182868073006c01681f100523d941a58281015e0a6c147800903a22ddc08f8c94805b00b4004802915ea01cc1a580391606085c571819d216a2c8c021806a80e700b4586801b15c20a5c55e804381f62b3a009c02d001200a400d804700862c340098ae105320a5c1458b23157a334c06f8d9e8027010c023834b0072004a021c0470012006c014804305020d2c7b2824308fe09fc1398b89050a01ca057c0091972359c0e88cf4808702bc004804700860d1c5d340af815e015e00d8b9300ae305a057c6350389010e0048bc900863032022c00905ee0112016c02d003602bc37d80fb019902be08080af005a0952057c02d00362e4c07d80ae810b011c137404583ea04ba016c10101d60d2c0148bc5011600e400981f501a636d40aa8497008a2f6c5fe8bf917e6142c2c9802d075a046a022c0d301160d2c01c8013008e00a4022808481d70024014803901a642d465c834b0116006c5e780fb16ee0a6c04240d38012034c0808bce81a70d2c0ce80d318c608b459f822b19ba04645ed40138052087400940d3842e0674004821b04322cdc08c8bb8810b00240148ccd1936073c0fa812f007202140aa847b042e41046354085833a04a2035c01b15762af2021c009179207344a340138012010c678814d1605002607580d3010a01ac004819302ea00dc2539035002503ae06980850012064c0ba819081a700240c9803701a601ac004819303da05d40098fb10362134484b80be81a701ac004819303ea07b40ba801b006e06c400981b7139637ac07d8c77046d0216004804700d6006c01480d280d701ac0048193057203aa035c00902b601ac2bf8619032607d40ba8637052901ae3a7815a802700240fa81750b6e005c0358d611abe16246754009822607ec08591c30466021400982670011004e009826b0899044e109815b005202ec101823304ee3ebc00d882700520a1c08940eb803600a40b2406b9aca33c42c2859319e50116022801b00960b8c03582ed01d501ae00d804b05c60bb40bd8c69122501160258d11008a01ac1598d4305362e644a68d3b082e24640cb8aaf01f62fb2159c2b31b363012035c04b1a2201146218297060a2e62022c04500d6240c4c584e109fe34ea182cc431a22012c02983051a860a644c343059a22376c680828b02f6267a181c1090c750c061098ff085c3010c66c417182e2226a16ac85905ce2242161d1eb0c75095600d8ddb173904f6097813d0b7908de09785b70afe3ec412a40eb81d6244a08fc2a9225901ce039811e83bb07242bf8f84831b360439c4181952206340c0416d82da22ca0e9c02901d222a20ccc04b11c623c422783191459055e025801b0282225c0cc88d681f3006c45488ab1e3e224206ec317046d01ce0ab81d115f1015e01486b4801300240ad40378586015c0ad80370c6e18c40148d6f1fae037407e811d1fae03746b489731591015e02b82c3006e00a45c480f880af00dc25781f5025e015c26781a309f9015e014801b008e056c16180371bb60abc31181f503a601cc16d805705da0b8a039cd2719362c34039850b03ba44ac68c42af809603a402982e31e5a018416a8fe883a707d40b782c3006e011c1578c351a4e326c58684a503a60e8c6e18cac855f376c00d82d7051900de16181f5003600a460b80df1a4611fc243848b17121ad407a8037039204bc07e82ae85b7006c02b81f8855f0abc0a884f68587006c5c982bb858612bc01485c50bdd0abe08182af1a450a566b78301025d0a3616e88af05c222420eec02d09460eb46d64157851a2dea0a0c8db0096282a06dc0db112d034e07480ad83f2) (ReplayFast.packedGroup 6 0x65e1b1811e832712d40ab419185ca039a0c7c0a7056e22c2035c0a700d5063605381ca811b0f5c04640c5805603140814189814e215c0258906830b029c452805302f906060a38213003504c60988135005d02f605e80f3805603cc066417b815a03fc2c2801882eb084c0a3416d889a18bc13c400980120b0a047c009011d05a600482f4811b0024046416580120a420b1c009076d058600482f0813f002404f415b801223f20acc0091281002e004800a829700240a540b3801202ca0abc009082d055600482a2829b00241b441478012087a0a1c00906390506004890a827f00240d7413d80120892099c009028d04be0049134825b0024867412b80122c42094c00905bd049e00484ac823f002469a411d8012190208dc0090c7d044e00481a880df0024037410d80122e62082c00914e9040e0048b1481ff002469d40fd8012350a07cc0091a0103d60048b4a81e7076c05640e780123442053c00902d102860048cd9174a2c52036c2e309be01ae4f380531145011e025805313f90036004800d0a8e472a01cc009021a0f24037402f80d60032007c0091fe100360048109001e003403780470746188c01c801112162e640568c43026e190c01782a700d900e60048463021218fc007800d074632a40048623010a18ec0d48b99015a310c2528643005e1ce434c82311062050c5a582890a9e31cc01c84ad01ad02160048d3080db1ce434c82c91061003e004810900de06a4006800f01420274036909b000101b6004800d008e0a8c0848085066201b40d4800f014218ec04f84630c7e029c034820d1b9e035c5c680df801247f2053c00900da186c0d98103095a070408c8f32810b0024084806f001a003c04280a1801201b4153400f8012118c084863f0c760a8c0d4806f001e15f42d587b100cd003e004804705460cc408481a9001e0f0c006809d0746188c0088019046a08bc004806f0352029c05082bf02662cc2050cb9b0141029e63d813316a102860048047094a190c39c86991062050c0b7919904de0b442d980e701e500660048d4080230024654400f8012118c084863f0c361874151806f008e019c25d807302c2005c0a885b5204e47f2006c009001a04240d4800f013a03d2006c01900120ab408481a9013a003c2e5801100de054489a80e50136022c023800d01a6037c02980a10012004402381090352026c04e80e5001e172c00680d3013e03f408e854f234e029a073c54f234e004a06fc2ff01be012c47388cf11c617cc2c082ef1cdd037e1718a17140e22ac4fe85f308b615ac37e82b080230024007810900de06a400c82a301bd0036008800d00a61cf483e40df8012011c04f809d055a026c13780fd03ae1b6a00cc0090605003e00482a30012003c08481a90136006405b80fd234900660048047021201bc00c82a701be09bc0738fab066200040d082d68003002400040e7801203ec00040d380120a9a064c5cb0e7a050205ec00914850176004830080ab25240258321059d00ae0048cd8804b002402a802501862d2c557802b00ba02f46a08009009e08d46548187087902f600483e480bb002402a8aaf004a04fa02ac055018601740048c73206e40fc32a82d101fe0ad202ec00900aa009406180d300ba2cd405e8c5a80bb002402e40bd801208a4638805d9bd20b7a02ac009004a0154069805d0476088466a405d80122d241118b3a80ab00240ac8025169603242d58d39017a2c541b5863c8073002402a4025804a00e4004815923f1015651a8c428073002406180e701860172012c0c300aa00e4012805d801231cc32f9046804b002402a86450b0602b402e81051886350455785051022009434a83a30de20f6c07c410580aa04142c180ad0012310c6a08d390a0a08bc0968ca9030e2c5207cc50501f1042e00484a51e2640b453d405d8012310c00480550186160c05690831a822c542828ffd0d0a00ec1ee40558012041406180ad0aea16a42d5842d1886017469d8d3918e60b3455791a700aa2a1c0d4410580120bcc00482d900de0724061880c81f313242b640eb801231ca073c42d18e5034e00482f2819b002462140c9801232ba061c00901120bcc004808905ea030c0ea8650818716dc044c08902a209c400491cb02a1022600481470112054205cc04b117502be2d98c0e815b002469f40a18e7a217a039c0091a7101ae0048fd280bb00248e582010111015e004880e808b002431d404380122fb201cc00904d900de00491ca80630024557402d80120222014c00918ad006e00482e0802706045488013152e2a3a009c18f103900260048127005200c4074801b002622ac06488e2802700a401880e9002600b417181d31166113c40d8ac6805b00a4074801b05d6066446d4013806e00a401880e905c600b40098b0d155a031c891816c806f00a401880e9005a004c01c803720a100e646f8e19028100c6018802d021607cc00980bf0012046401485410b8e00c4016810b03e6004c00d82af051a333401bcb0d018a2ab2018c0290a82006c018804b00a60b8c167829f140d00c60168045048a00a42a0801b051a00c445588e300c20d0436786f32296235a018c0290a8200b4022824500360a3401880f905c500c6828815680130024016801b0052056c0188047174e039c31a821517ca300414d8b5c8063))) (q (q (ReplayFast.packedGroup 6 0x340e38011006a000c02e92270a8e00bc2a683bd041e0b4c03d828302da186405c801704b22c4a02ac0030301012608d861d0092015a006c1750007013c026819900060174006823301090036006922700a902ae08a811702cd0246061804b1f210216109811a800701e403583f7081e103402e80ab0a8e000c58c802480bb118c02e807980d6103420180c880bb01740458079005a0214047c011034e013a042c05d00f2022c00d407980e601740458633002201e4107808880f30be42d8819880bb040c2319226809b069c008400f801e012c0c7402382ee039417d400f80d6001c065800f01722394206907a803305440a281288023004400c8023009e068c0808198802301e4011804f009a0174016816f0336004203cc023244e000c0cc40118022039a026c04d00bb0664011404d86e6008c2d8808e804b024402588ce80470924015401f836a2a5200cc15900d50046080801101fe00c407580730182031c1c3804d008603d4081811900f2021416286a30d4a19c438480230306043405682a103c9004608085b10b5603fc01880eb015a006402684c7003e05440d98025071608bc395873100221a84338903300460b0408680f90552080a012c15900060dba00fc0ad0932131c01881050b06013c00f837f0216033401284a91782294417282c7017a0b2c02e410b831608bc008401f809e0e2c117872d00221a5c0c3801f02160332080c0eb0b52006411d80f50086046411c808481ef139405c40dd809e07a201ed1a50079029e05380dc81df029c16a40ed814e303a070c0a712b1037e05382ce819f029c08840cb814e0652064c0a702f9018605380608187029c4e040bd814e2452027c0a7009d02ee05389fa815f029c4f94091814e27f2031c0a7140d0176053891c8053029c455400f814e22c2001c003001e010403d82d2801f003c00184450051003e1e6853d0b4a02ec00781ff0336037a007c0bb001d000e03180031b5e0172031c06300060efc014c0a90051018e0018063097e006c127808f820600c4063807280c700b4001c06307060f3402b80631042000c044c1570171000e03181ff04960f2c10285c30556000c09780a703360b5c198801101d608ac0424063879a01040a583cd0082363401b4055811e04aa028c0a702e5009e05388b300a6285a00fc0a7009e062a004c441088e046a003c0a700d6001c02881770112009c2728009003e0182004c0a700120224025802700a205dc17780070122227c02a806281230224013805102ee01ac2728ec10efa1d62044c0a700a205dc003800900d6063c167808908a602e427282e7081a2b7a044c0b9014e00240c7861100d6001c167805102ee139417380ed140d01460038051001201ac0578313017a05440dd80c3011203240134089814e05440c78611011222ac7bf9167081a06143888f350d7e1bdc4ac804703fa0bf2044c151048a476404886c30d56078c0f0852302720222064c0a7048a0c4c064819100c1032602590a1113e103490340c380a202f40a880af041204647f040bd817a02bc07a8119008502f6003802b029a08a411080110032265407540af814e001c02a8084800f0144004832f0172150405e80af000d02f619786530896049421d89ce800f0cbc05189cf0a1e001c329819b02fe064c06140079e5a001c2f58156800f028c197827d0a1e1d94796827b000e02f40a8814503be01ba05cc0a7004e0b8a057c27d03ed0146000805102021492028c051004e00040c8804b113605c407f825109fe06b401540a58a023aaa036c0a704dd017e129802a80a3029c0c682531e62029c0c6806d000201cc07f80af0055007e18d86e71cad002605380a50c46007c004818d04a601440c2815500be17fc8564051814e3cc403583a3025a10740648d4a803f186475c80a500d6032c02580b909be05c400f80ab062a014205cc0b901fd032e05280b90c3201ac0c684df0196056c084805f037632ca065c0a700d604b40c28d4d019324141b180f68173186409390ea814b029c31180a500120b8a052cef7025e04b403580a500a6047c05c88a90322225a05cc0a700a63bdc02a812f06c606140288894814b029c035812f025a0294482811e814b029c097817d0096065c46b4047814e011c453402780d6012c0a988e28013012c471804b11de3bdc44e800905d20b740654009814e01ac77b83170c320024013840b2242094438e92050daa070c89481450149002630c804b025e232c46d83ff177e172c0228211001243440dd82470426321a052c0a7009601ac01380a52242232c3888713005e1bdc278805f0526032446d80ef01ca113c15888d301c225ca052c45107fe11b438984f10096033c46d4007840e001c0ee406b814e0294035804b0172062446040b9814e01ac025819d11723bdc44982e51292389405c419d8342067403541a1814e01ac05280b9009641cc3bc8e371ae622e20cec04b118502e605380b913cd066605385fe8313012c45c85d500963b8445d41778332012c43280a70332012c0bb886905fe3ac4227885e82ef029c0cc818902ee0944137802a8313029c0cc804b10ca067477b81890bee070c42f82ff025e463c7738df90e2a1c7417486f30daa39ac86f83130b960cfc1238210833b029c17f8199009621944338ee10baa217a0ccc0a703f1) (ReplayFast.packedGroup 6 0x403940038002118c0298003008a00241ea400380260054000800300a6052400280110016133426780b9009605145958177001a0b5c01040138006000402980130136118c09e811d1b5e019a005c0110006000402980130136118c098800b027a12cc00f400b802a1794020800a8023014c0008081002200040298463002a0e6c1e78daf009500460028049188100160018015000a09340bb81450095001600280030002014c00980b90146022c00a814908c604c40088daf028a02d41e7802d033e01340ec85cb1656133c03582d7006e0062008c04b0029001600080530159000600b8177000209340154001800200440f4801702ee027400d9099003a00140b1401d802e013a00dc001002207a400b8177009e001404b40178086006c00b80fb0069006e00b8001002200941e4809d01360fc400780b9003a006c057401d8172003c0a2829d0b96099411f801d005201ec229846d0e221c4c38a8e1d1c261bcc74680270046037c03a806a803b0a742e5801d004600bc0bd401d84be02e400e83f300c1007605c845308da02543898a590065005e00b8025015e003c05c801b8bae17b407e40178022027c0a2803900020f240b483c7013a026c00d801700d202ac04340178002004404e83c9013e05a404d8145004a06dc12080f1003a00c40a280170916430401d401b8022027c00083c902d2006c04e809b013e00f48d380b700b2098201ec03d00d23f2a012c011002a051400080450095006600c8091007e0094031403fa2ca1c5438e86f30cfa180c86f80d5070a01dc03f4019813200a403d80472416009a00bc019002d00ee04680168067160c06d403184ae005a017c583171900b658c80168037104c00b40058b66005a000c03b00020044016812308fa0014090917f022500160088017005a048c0bb802f096603fc27080b8800300440168123006204cc01d800501da0002002c06b00220014018802d024613040428133007601b40b78017074602e42f684df0512312c58e8b4f1a9a04ec019801a807700440168123006204cc00283f1082601ac02a8177010a0194007803f01ee00ea020c5e7002900c601684bd09660222016c043005a00c402f801680630044002802d00da0214018800101f608fc05d4031834e0002016c02d00220014209806b029e02140078041006204fc0a8803f80ae05da018c03f02a202840628083006100fe0bb803f00af02e42d984e505de3482020c029008e009c229805a807f096c015402d805a046402e865503d60692016c011005a00fc20d806b017213940bb8151014100fe0358413002e137c05c402d805a104c020803f01fd01060168413000100fe07680a0805b0044002841b029e036407f85b31c0202fc27e81ab035a04ca00dc0710125004600d81990b6200fc008802c807f023c00dc05700de00fc0a3806f007e010400d406f81e60f2417c405780ae010403e801a808301041e4825d017d01060208057828e0f2402b404180820f14054404184c6006a01dc047005202947e0401387a636bc09940059b5e00ec00280b106e201bc2588013000100166d780050166010401d800102c2004e0a8809702ed00160208005007636bc20e874706da11ec0878055002500ee01d8daf008603ec3d780bb97260af4057401382ee05ac009406f9b5e02cc03740b1896e02c2037c13300de01047e3408381062aa2049cf8101250086177802080fb01f416940a7a31e4732010c02101dd026601080e08127008404c407f8042225a03dc0211151018e01088e680bb04dc09a814080ab05440908132806f0fdc01b4025804a01540304045800601ea006cd1b001a3474661402f80da04ca00ac021008a033c053802f002a118c029800300c6017437d912b01b2026c0434045800600bc0f780850042033c00a804501c6050a022d12b014d00be0298045005e12f405d4015814e018c0498d9f002a02ec25e807e8177035c02e407f839200ba03dc18703d200ba027c58300d901362208447023900de20680248023004491383c904e2013c0268036802309c405d8017002201ec152827500d601cc01b807f081a0fdc2d283ed004902ee2c1819881630f043a54029804200a2057c021019d02b62de8016810302042dc801680ab1f9402a40a780a60112051c12f002d027e0a88017800e005a02ac32700a9007e029801e8127123c0dc40858006059203dc1a701b9018e001809e80bb056c029c0030211014652480ba8097000c0af402381460572005c0030015008600380210006012c028805d00a60094013807b017217cc0748eb70ee61dd427886e500c601ac06980af1ec6115c75d802280f7012c0c6802700a6029c035868301710086025807b000e009c05c800f031a1594788860d00421dca03dc00f009601740298025000e009c30680b900f60fc420980af0126021433c87731e0a3c4411e822701a10216544800e80f7017402980070172003c02580270c1a11a42c1846100f61dcc7398e13014e041c8f6868b22c205e40df8073020a1bac25081bd074a1994417407b8c1a001c0538f048043384c02580530042018a02ec0070096009c2b580530162029c02e920c804302e4010800e80bb1ddc37c83e300d501562b586728093000c0aa40358b060002006c5950b0e3322001c003001a01740248054801b)) (q (ReplayFast.packedGroup 1 0x1c0138b610171000e05c8003000e259c031400381720004003800300a21c6484a4003814e000605c8003001e01ac000840d005233fc00380628003) (ReplayFast.packedGroup 0 0x6000403c40038002000c0c2802908a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25285 : (runProg 6 (evenMask 217) (s25285,get4 s25285 0) p25285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h76 h78 h79 h87 h92 h93 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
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
  have good : Claims4 f s25285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4581,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,(R Z5771 u124 124),Z1137,Z1137⟩,⟨Z2061,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2061,Z2061⟩,Z3067⟩,⟨⟨(R u65 Z231 65),(R Z5117 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1302 u93 93),(R (R Z6747 u64 64) u128 128),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u113 Z2509 113),(R Z7569 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3417⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z5326,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u29 Z1492 29),Z6980,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R (R Z2680 u100 100) u124 124),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,Z3710⟩,⟨⟨Z998,Z5609,Z998,Z998⟩,⟨Z1849,Z7236,Z1849,Z1849⟩,(R Z2839 u87 87),(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4648,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1154 23),(R Z5787 u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2175,Z7432,Z2175,Z2175⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5137 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1332 u30 30),Z6823,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u49 Z2527 49),(R Z7599 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R (R Z5405 u106 106) u124 124),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z7033 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨Z2731,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2731,Z2731⟩,Z3767⟩,⟨⟨Z1021,(R Z5645 u112 112),Z1021,Z1021⟩,⟨(R u109 Z1931 109),(R (R Z7289 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2867,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4699 u112 112) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1172 23),(R Z5826 u106 106),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 Z2315 109),(R Z7459 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209⟩,⟨⟨(R u8 Z360 8),(R (R Z5163 u78 78) u100 100),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1362,(R Z6918 u16 16),Z1362,Z1362⟩,⟨Z2574,(R (R Z7642 u64 64) u128 128),Z2574,Z2574⟩,Z3591⟩,⟨⟨Z907,(R Z5464 u100 100),Z907,Z907⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7119 u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2768,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2768,Z2768⟩,Z3823⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5671,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1981,(R (R Z7323 u16 16) u30 30),Z1981,Z1981⟩,(R u49 Z2902 49),Z4430⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z5083 u78 78) u112 112),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1238,(R Z5862 u106 106),Z1238,Z1238⟩,⟨(R u45 Z2339 45),Z7509,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3325⟩,⟨⟨(R u65 Z449 65),(R (R Z5183 u78 78) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1417,(R (R Z6945 u64 64) u128 128),Z1417,Z1417⟩,⟨Z2646,Z7673,Z2646,Z2646⟩,Z3639⟩,⟨⟨Z960,(R Z5498 u106 106),Z960,Z960⟩,⟨Z1731,Z7191,Z1731,Z1731⟩,⟨(R u23 Z2794 23),(R (R Z7847 u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩,Z3873⟩,⟨⟨(R Z1116 u30 30),(R Z5753 u100 100),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2020,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2020,Z2020⟩,Z2968,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4588,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,(R Z5775 u106 106),Z1141,Z1141⟩,⟨(R u8 Z2065 8),Z7406,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z244,(R Z5123 u78 78),Z244,Z244⟩,⟨Z1307,(R Z6775 u16 16),Z1307,Z1307⟩,⟨(R u113 Z2513 113),Z7574,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3451⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z5360 u124 124),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1563,(R Z6997 u92 92),Z1563,Z1563⟩,⟨(R u49 Z2687 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3719⟩,⟨⟨Z1002,Z5613,Z1002,Z1002⟩,⟨(R Z1858 u44 44),Z7246,(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z2844,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1158 23),(R Z5792 u100 100),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2222 43),Z7442,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5151 u78 78) u106 106),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1341,(R Z6842 u92 92),Z1341,Z1341⟩,⟨(R u49 Z2531 49),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5411 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u79 Z1604 79),(R Z7056 u16 16),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨Z2748,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2748,Z2748⟩,Z3774⟩,⟨⟨Z1028,Z5649,Z1028,Z1028⟩,⟨Z1956,(R Z7296 u16 16),Z1956,Z1956⟩,Z2873,(R Z4304 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z4707 u112 112),Z87,Z87⟩,⟨(R u23 (R u8 Z1204 8) 23),(R Z5831 u112 112),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u109 Z2326 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u8 Z369 8),(R Z5168 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1381,(R Z6925 u16 16),Z1381,Z1381⟩,⟨(R u49 Z2588 49),(R Z7649 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨Z924,(R Z5468 u112 112),Z924,Z924⟩,⟨(R Z1672 u92 92),(R Z7142 u30 30),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2775,Z7818,Z2775,Z2775⟩,Z3831⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5693 u106 106) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1985,(R Z7328 u16 16),Z1985,Z1985⟩,(R (R Z2942 u105 105) u123 123),(R Z4459 u124 124)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5087 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5866 u112 112) u124 124),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7526 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3337⟩,⟨⟨Z477,(R (R Z5187 u78 78) u124 124),Z477,Z477⟩,⟨Z1424,(R Z6961 u92 92),Z1424,Z1424⟩,⟨Z2650,Z7679,Z2650,Z2650⟩,Z3658⟩,⟨⟨(R Z984 u87 87),(R Z5502 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,(R (R Z7201 u64 64) u128 128),Z1755,Z1755⟩,(R u23 Z2802 23),Z3877⟩,⟨⟨Z1124,(R Z5757 u100 100),Z1124,Z1124⟩,⟨(R (R Z2043 u99 99) u111 111),(R (R Z7366 u16 16) u30 30),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,(R (R Z2993 u106 106) u124 124),(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4600 u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,(R Z5779 u112 112),Z1145,Z1145⟩,⟨(R u8 Z2069 8),(R Z7414 u30 30),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z261 8),(R Z5128 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1315,Z6788,Z1315,Z1315⟩,⟨(R u113 Z2518 113),Z7584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5374,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z7003 u30 30),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩,⟨⟨Z1006,(R (R Z5620 u100 100) u112 112),Z1006,Z1006⟩,⟨Z1890,(R Z7255 u92 92),Z1890,Z1890⟩,Z2852,(R (R Z4166 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4680 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1162 23),(R (R Z5806 u100 100) u106 106),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 Z2299 45),(R Z7449 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3191⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z5155 u78 78),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1351,(R (R Z6873 u64 64) u128 128),Z1351,Z1351⟩,⟨(R u113 Z2551 113),Z7625,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3560⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5441,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z7081 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2755,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2755,Z2755⟩,Z3799⟩,⟨⟨(R Z1037 u92 92),(R Z5663 u100 100),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1966,(R Z7307 u16 16),Z1966,Z1966⟩,Z2882,Z4332⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4724 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1210 23),(R (R (R Z5854 u106 106) u112 112) u124 124),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u45 Z2331 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5174 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1397,Z6933,Z1397,Z1397⟩,⟨(R u113 Z2614 113),(R Z7653 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3617⟩,⟨⟨Z931,Z5472,Z931,Z931⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z7169 u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2779,Z7833,Z2779,Z2779⟩,Z3858⟩,⟨⟨Z1099,(R (R Z5699 u112 112) u124 124),Z1099,Z1099⟩,⟨Z1991,(R Z7332 u16 16),Z1991,Z1991⟩,Z2952,Z4476⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5095 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5871,Z1254,Z1254⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7536 u30 30),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3357⟩,⟨⟨(R u76 Z488 76),(R (R Z5191 u78 78) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1434 u12 12),Z6967,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2654,(R (R Z7684 u64 64) u128 128),Z2654,Z2654⟩,Z3670⟩,⟨⟨Z990,(R Z5507 u124 124),Z990,Z990⟩,⟨(R (R Z1781 u100 100) u106 106),(R Z7218 u30 30),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z2818,Z3881⟩,⟨⟨Z1128,(R Z5762 u106 106),Z1128,Z1128⟩,⟨Z2049,(R Z7379 u16 16),Z2049,Z2049⟩,(R (R Z2998 u106 106) u124 124),(R Z4571 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4616 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1150 23),(R Z5783 u124 124),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z7424 u92 92),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R u109 Z3134 109)⟩,⟨⟨Z272,(R (R Z5133 u78 78) u112 112),Z272,Z272⟩,⟨Z1322,Z6801,Z1322,Z1322⟩,⟨(R u49 Z2523 49),(R Z7595 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨(R u79 Z758 79),(R Z5379 u124 124),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u29 Z1576 29),Z7022,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2718 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3762⟩,⟨⟨Z1010,(R (R Z5640 u106 106) u124 124),Z1010,Z1010⟩,⟨Z1913,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1913,Z1913⟩,(R Z2861 u64 64),(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4692 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1166 23),(R (R Z5815 u100 100) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 Z2309 45),(R Z7454 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u8 Z354 8),(R (R (R Z5159 u78 78) u100 100) u106 106),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1356 u92 92),Z6905,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2555 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3574⟩,⟨⟨Z883,(R Z5449 u112 112),Z883,Z883⟩,⟨(R (R Z1647 u30 30) u64 64),Z7095,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2759,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2759,Z2759⟩,Z3813⟩,⟨⟨Z1042,(R Z5667 u112 112),Z1042,Z1042⟩,⟨Z1973,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1973,Z1973⟩,Z2889,Z4362⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5078 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1217 8),(R Z5858 u106 106),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 Z2335 45),(R Z7502 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3317⟩,⟨⟨(R u1 Z411 1),(R (R Z5179 u78 78) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z6937 u30 30),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,⟨Z2637,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2637,Z2637⟩,Z3632⟩,⟨⟨Z936,(R Z5483 u112 112),Z936,Z936⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7178 u16 16) u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2784,(R (R Z7839 u64 64) u128 128),Z2784,Z2784⟩,Z3863⟩,⟨⟨Z1107,Z5703,Z1107,Z1107⟩,⟨Z1995,(R Z7340 u16 16),Z1995,Z1995⟩,Z2960,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5099 u78 78) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,(R Z6715 u16 16),Z1278,Z1278⟩,⟨(R u49 Z2505 49),Z7554,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3393⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z5321 u106 106),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z6972 u92 92),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R Z2676 u124 124),(R Z7695 u92 92),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3684⟩,⟨⟨Z994,(R Z5595 u124 124),Z994,Z994⟩,⟨(R u43 Z1793 43),Z7227,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2835 u87 87),Z3885⟩,⟨⟨Z1132,Z5766,Z1132,Z1132⟩,⟨Z2057,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R u43 Z3011 43),Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1138,Z5772,Z1138,Z1138⟩,⟨(R u8 Z2062 8),Z7399,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z5118 u78 78) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z6752,Z1304,Z1304⟩,⟨(R u113 Z2510 113),Z7570,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3418⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z5342,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨Z1556,(R (R Z6981 u64 64) u128 128),Z1556,Z1556⟩,⟨Z2681,(R (R Z7711 u64 64) u128 128),Z2681,Z2681⟩,Z3713⟩,⟨⟨Z999,Z5610,Z999,Z999⟩,⟨Z1850,(R (R Z7237 u64 64) u128 128),Z1850,Z1850⟩,Z2840,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4652 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1155 23),Z5788,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2176 u44 44),(R (R Z7433 u64 64) u128 128),(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3158⟩,⟨⟨(R Z296 u72 72),(R (R Z5148 u78 78) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1338,Z6824,Z1338,Z1338⟩,⟨(R u49 Z2528 49),(R Z7600 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R Z5408 u112 112),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨(R u29 Z1585 29),(R (R Z7036 u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2734,(R Z7763 u92 92),Z2734,Z2734⟩,Z3769⟩,⟨⟨Z1022,(R Z5646 u112 112),Z1022,Z1022⟩,⟨Z1943,(R (R Z7292 u64 64) u128 128),Z1943,Z1943⟩,Z2869,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4700 u112 112) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1173 23),(R Z5827 u106 106),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 Z2316 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u8 Z363 8),(R (R Z5164 u78 78) u100 100),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1363,(R Z6919 u16 16),Z1363,Z1363⟩,⟨Z2575,(R Z7646 u92 92),Z2575,Z2575⟩,Z3594⟩,⟨⟨Z908,Z5465,Z908,Z908⟩,⟨Z1653,(R (R Z7128 u30 30) u92 92),Z1653,Z1653⟩,⟨Z2769,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2769,Z2769⟩,Z3826⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5681 u106 106),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1982,(R Z7324 u16 16),Z1982,Z1982⟩,(R u113 Z2924 113),Z4431⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z5084 u78 78),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1240,(R (R Z5863 u112 112) u124 124),Z1240,Z1240⟩,⟨(R u109 Z2363 109),(R (R Z7511 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3326⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R (R Z5184 u78 78) u112 112) u124 124),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1418,(R (R Z6958 u64 64) u128 128),Z1418,Z1418⟩,⟨Z2647,Z7674,Z2647,Z2647⟩,Z3641⟩,⟨⟨Z970,(R Z5499 u112 112),Z970,Z970⟩,⟨Z1742,(R Z7192 u92 92),Z1742,Z1742⟩,⟨Z2795,(R (R Z7848 u64 64) u128 128),Z2795,Z2795⟩,Z3874⟩,⟨⟨(R Z1119 u30 30),(R Z5754 u100 100),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2021,(R (R Z7358 u16 16) u92 92),Z2021,Z2021⟩,Z2971,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4589 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R (R Z5776 u106 106) u124 124),Z1142,Z1142⟩,⟨Z2066,(R (R Z7410 u64 64) u128 128),Z2066,Z2066⟩,Z3105⟩,⟨⟨Z247,(R (R Z5124 u78 78) u124 124),Z247,Z247⟩,⟨Z1309,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1309,Z1309⟩,⟨(R u113 Z2515 113),Z7576,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z5361,(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z6999 u92 92),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2688 49),(R (R Z7733 u30 30) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3733⟩,⟨⟨Z1003,(R Z5614 u124 124),Z1003,Z1003⟩,⟨(R Z1859 u44 44),(R (R Z7247 u64 64) u128 128),(R Z1859 u44 44),(R Z1859 u44 44)⟩,Z2846,(R (R Z4156 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1159 23),(R Z5798 u100 100),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2223 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z300,(R (R Z5152 u78 78) u112 112),Z300,Z300⟩,⟨Z1342,(R Z6843 u92 92),Z1342,Z1342⟩,⟨(R u49 Z2532 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5412 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,(R Z7062 u16 16),Z1605,Z1605⟩,⟨Z2749,(R Z7771 u30 30),Z2749,Z2749⟩,Z3793⟩,⟨⟨Z1031,(R Z5650 u124 124),Z1031,Z1031⟩,⟨Z1959,(R (R Z7297 u16 16) u92 92),Z1959,Z1959⟩,Z2876,Z4329⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4708 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1205 23),(R (R Z5844 u112 112) u124 124),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 Z2327 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u8 Z372 8),(R (R Z5169 u78 78) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1382,(R Z6927 u16 16),Z1382,Z1382⟩,⟨(R u49 Z2591 49),(R Z7650 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3614⟩,⟨⟨Z926,Z5469,Z926,Z926⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2776,(R (R Z7822 u64 64) u128 128),Z2776,Z2776⟩,Z3847⟩,⟨⟨Z1095,(R Z5694 u106 106),Z1095,Z1095⟩,⟨Z1987,(R Z7329 u16 16),Z1987,Z1987⟩,Z2946,(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5090 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5867 u112 112) u124 124),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7530 u64 64) u92 92) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3347⟩,⟨⟨Z478,(R Z5188 u78 78),Z478,Z478⟩,⟨Z1426,(R Z6962 u30 30),Z1426,Z1426⟩,⟨Z2651,(R (R Z7681 u64 64) u128 128),Z2651,Z2651⟩,Z3661⟩,⟨⟨(R Z985 u87 87),(R Z5503 u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1756,Z7215,Z1756,Z1756⟩,(R u23 Z2807 23),Z3878⟩,⟨⟨Z1125,(R (R Z5758 u100 100) u124 124),Z1125,Z1125⟩,⟨(R (R Z2044 u99 99) u111 111),(R (R Z7368 u16 16) u30 30),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,(R Z2994 u124 124),(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4604 u100 100) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R (R Z5780 u112 112) u124 124),Z1146,Z1146⟩,⟨Z2078,Z7419,Z2078,Z2078⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u8 Z262 8),(R (R Z5129 u78 78) u100 100),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1316,(R (R Z6792 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u113 Z2519 113),Z7586,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨(R Z696 u30 30),(R Z5376 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1572,(R Z7005 u30 30),Z1572,Z1572⟩,⟨(R u113 Z2712 113),(R Z7742 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3759⟩,⟨⟨Z1007,(R Z5624 u100 100),Z1007,Z1007⟩,⟨(R u45 Z1892 45),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2853,(R (R Z4168 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4682 u106 106) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1163 23),(R (R Z5807 u100 100) u112 112),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u45 Z2300 45),(R Z7451 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3201⟩,⟨⟨(R u79 Z341 79),(R Z5156 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1353,(R (R Z6877 u64 64) u128 128),Z1353,Z1353⟩,⟨(R u113 Z2552 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,Z7083,Z1625,Z1625⟩,⟨Z2756,(R Z7778 u30 30),Z2756,Z2756⟩,Z3800⟩,⟨⟨(R Z1039 u92 92),Z5664,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1967,(R Z7308 u16 16),Z1967,Z1967⟩,Z2885,(R Z4350 u112 112)⟩⟩,⟨⟨⟨Z113,(R Z4728 u124 124),Z113,Z113⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R Z5855 u106 106) u112 112),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u45 Z2332 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5175 u78 78) u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1407 u75 75) u92 92),Z6934,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2633,(R Z7656 u30 30),Z2633,Z2633⟩,Z3618⟩,⟨⟨Z932,(R (R Z5476 u100 100) u112 112),Z932,Z932⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7173 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2780,Z7834,Z2780,Z2780⟩,Z3859⟩,⟨⟨Z1101,(R Z5700 u112 112),Z1101,Z1101⟩,⟨Z1992,(R (R Z7333 u16 16) u92 92),Z1992,Z1992⟩,Z2957,(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5096 u78 78) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1255 29),(R Z5872 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨(R u76 Z499 76),(R Z5192 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1436 u12 12),Z6969,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2661,(R (R Z7686 u64 64) u128 128),Z2661,Z2661⟩,Z3672⟩,⟨⟨Z991,Z5508,Z991,Z991⟩,⟨(R Z1782 u106 106),Z7223,(R Z1782 u106 106),(R Z1782 u106 106)⟩,Z2819,Z3882⟩,⟨⟨Z1129,(R Z5763 u112 112),Z1129,Z1129⟩,⟨Z2054,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2054,Z2054⟩,(R u43 Z3005 43),(R Z4572 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4620 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1151 23),Z5784,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R (R (R Z2100 u72 72) u100 100) u112 112),(R Z7425 u30 30),(R (R (R Z2100 u72 72) u100 100) u112 112),(R (R (R Z2100 u72 72) u100 100) u112 112)⟩,(R u109 Z3137 109)⟩,⟨⟨Z283,(R Z5134 u78 78),Z283,Z283⟩,⟨Z1323,(R (R Z6805 u64 64) u128 128),Z1323,Z1323⟩,⟨(R u49 Z2524 49),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R u79 Z764 79),Z5380,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u23 Z1577 23),(R (R Z7026 u64 64) u128 128),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2720 113),(R Z7755 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩,⟨⟨Z1016,(R Z5642 u106 106),Z1016,Z1016⟩,⟨(R u109 Z1918 109),(R (R Z7277 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2864 u64 64),(R (R Z4178 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4694 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1167 23),(R Z5816 u100 100),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 Z2310 45),(R Z7455 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u8 Z356 8),(R (R (R Z5160 u78 78) u100 100) u112 112),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1357 u92 92),Z6913,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2556 113),(R Z7633 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3582⟩,⟨⟨Z904,(R Z5451 u124 124),Z904,Z904⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7109 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2760,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2760,Z2760⟩,Z3816⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5668,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1976,(R Z7320 u16 16),Z1976,Z1976⟩,(R Z2891 u128 128),Z4364⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R Z5079 u78 78) u100 100),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨(R u8 Z1218 8),(R Z5859 u106 106),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 Z2336 45),(R Z7503 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3321⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5180 u78 78) u106 106) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1412 u75 75) u123 123),Z6940,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨Z2639,Z7664,Z2639,Z2639⟩,Z3633⟩,⟨⟨(R u23 Z941 23),(R (R Z5494 u106 106) u112 112),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7184 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2785,(R (R Z7841 u64 64) u128 128),Z2785,Z2785⟩,Z3864⟩,⟨⟨Z1108,Z5704,Z1108,Z1108⟩,⟨Z1996,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1996,Z1996⟩,Z2962,(R Z4553 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5100 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,(R Z6722 u30 30),Z1283,Z1283⟩,⟨(R u113 Z2506 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩,⟨⟨(R u76 Z602 76),(R Z5322 u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z6973 u30 30),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R Z2677 u100 100),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3686⟩,⟨⟨Z995,Z5596,Z995,Z995⟩,⟨(R u43 Z1802 43),(R Z7228 u92 92),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2836 u87 87),Z3886⟩,⟨⟨Z1133,Z5767,Z1133,Z1133⟩,⟨(R u8 Z2058 8),(R Z7393 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u43 Z3018 43),(R Z4577 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4583,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z5773,Z1139,Z1139⟩,⟨Z2063,(R Z7401 u92 92),Z2063,Z2063⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z5121 u78 78) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1305 u93 93),(R Z6766 u16 16),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u113 Z2511 113),Z7571,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3420⟩,⟨⟨Z618,Z5350,Z618,Z618⟩,⟨Z1558,Z6988,Z1558,Z1558⟩,⟨(R u49 Z2682 49),Z7728,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3715⟩,⟨⟨Z1000,(R Z5611 u106 106),Z1000,Z1000⟩,⟨Z1853,(R Z7238 u92 92),Z1853,Z1853⟩,Z2841,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4656 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1156 23),(R (R Z5790 u100 100) u106 106),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z2177 u44 44),(R Z7434 u92 92),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5149 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1339,Z6827,Z1339,Z1339⟩,⟨(R u49 Z2529 49),(R Z7601 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R Z5409 u112 112) u124 124),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z7054 u16 16),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨Z2736,(R Z7764 u92 92),Z2736,Z2736⟩,Z3771⟩,⟨⟨Z1025,(R Z5647 u124 124),Z1025,Z1025⟩,⟨Z1946,(R Z7294 u16 16),Z1946,Z1946⟩,Z2870,Z4273⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4704 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R Z5828 u112 112),Z1201,Z1201⟩,⟨(R u109 Z2317 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨(R u8 Z365 8),(R (R Z5166 u78 78) u106 106),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1365,(R Z6920 u16 16),Z1365,Z1365⟩,⟨(R u49 Z2576 49),(R Z7647 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3595⟩,⟨⟨Z920,Z5466,Z920,Z920⟩,⟨Z1659,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1659,Z1659⟩,⟨Z2773,Z7804,Z2773,Z2773⟩,Z3829⟩,⟨⟨(R Z1091 u87 87),(R Z5682 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1983,(R Z7325 u16 16),Z1983,Z1983⟩,(R u113 Z2928 113),(R Z4448 u106 106)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5085 u78 78) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1242,(R Z5864 u112 112),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7522 u30 30) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3327⟩,⟨⟨Z459,(R (R Z5185 u78 78) u112 112),Z459,Z459⟩,⟨Z1420,Z6959,Z1420,Z1420⟩,⟨Z2648,Z7675,Z2648,Z2648⟩,Z3654⟩,⟨⟨Z971,(R (R Z5500 u112 112) u124 124),Z971,Z971⟩,⟨Z1745,(R Z7193 u30 30),Z1745,Z1745⟩,⟨(R u23 Z2796 23),(R (R Z7850 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3875⟩,⟨⟨Z1122,(R (R Z5755 u100 100) u106 106),Z1122,Z1122⟩,⟨Z2025,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2025,Z2025⟩,Z2979,(R Z4565 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4592 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,(R Z5777 u106 106),Z1143,Z1143⟩,⟨(R u8 Z2067 8),Z7411,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u8 Z249 8),(R Z5125 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1310,Z6779,Z1310,Z1310⟩,⟨(R u113 Z2516 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩,⟨⟨(R Z693 u16 16),Z5362,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2693 49),(R (R Z7736 u30 30) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3735⟩,⟨⟨Z1004,Z5615,Z1004,Z1004⟩,⟨(R Z1862 u44 44),(R (R Z7248 u30 30) u92 92),(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z2847,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4674 u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1160 23),(R (R (R Z5802 u100 100) u106 106) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2224 43),(R (R Z7444 u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u8 Z304 8),(R Z5153 u78 78),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1343,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1343,Z1343⟩,⟨(R u113 Z2549 113),Z7614,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5414,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u79 Z1608 79),(R Z7065 u16 16),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨Z2750,(R Z7772 u30 30),Z2750,Z2750⟩,Z3794⟩,⟨⟨Z1034,(R Z5651 u124 124),Z1034,Z1034⟩,⟨Z1962,(R Z7303 u16 16),Z1962,Z1962⟩,Z2878,Z4330⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4712 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5846 u112 112),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7484,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z5171 u78 78),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1385,(R Z6928 u16 16),Z1385,Z1385⟩,⟨(R u113 Z2602 113),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3615⟩,⟨⟨Z927,(R Z5470 u124 124),Z927,Z927⟩,⟨(R (R Z1674 u92 92) u128 128),Z7160,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2777,(R (R Z7826 u64 64) u128 128),Z2777,Z2777⟩,Z3848⟩,⟨⟨Z1096,(R (R Z5695 u106 106) u124 124),Z1096,Z1096⟩,⟨Z1988,(R Z7330 u16 16),Z1988,Z1988⟩,Z2947,Z4464⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z5092 u78 78),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5868 u112 112),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7531 u30 30),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3351⟩,⟨⟨(R Z480 u12 12),(R Z5189 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1428,Z6963,Z1428,Z1428⟩,⟨Z2652,Z7682,Z2652,Z2652⟩,Z3665⟩,⟨⟨(R Z988 u87 87),Z5505,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1778 u100 100) u106 106),Z7216,(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,Z2808,Z3879⟩,⟨⟨Z1126,(R Z5759 u100 100),Z1126,Z1126⟩,⟨(R Z2046 u111 111),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z2995 u106 106) u124 124),(R Z4569 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4608 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,(R Z5781 u112 112),Z1147,Z1147⟩,⟨(R (R Z2096 u100 100) u112 112),(R (R Z7422 u64 64) u128 128),(R (R Z2096 u100 100) u112 112),(R (R Z2096 u100 100) u112 112)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u8 Z263 8),(R Z5130 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1317,Z6794,Z1317,Z1317⟩,⟨(R u113 Z2521 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R u79 Z752 79),(R Z5377 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u29 Z1573 29),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2713 113),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3760⟩,⟨⟨Z1008,(R Z5633 u112 112),Z1008,Z1008⟩,⟨(R u45 Z1898 45),(R Z7261 u30 30),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2856,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4684 u106 106) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1164 23),(R (R Z5809 u100 100) u112 112),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 Z2301 45),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3202⟩,⟨⟨(R u79 Z344 79),(R (R Z5157 u78 78) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1354 u92 92),(R (R Z6900 u64 64) u128 128),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2553 113),Z7628,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3570⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5445 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,(R Z7086 u30 30),Z1630,Z1630⟩,⟨Z2757,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2757,Z2757⟩,Z3810⟩,⟨⟨(R Z1040 u92 92),Z5665,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1969,(R Z7316 u16 16),Z1969,Z1969⟩,(R Z2887 u128 128),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5073 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),(R (R Z5856 u106 106) u112 112),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2333 45),Z7489,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5177 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),Z6935,(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,⟨Z2634,(R Z7657 u30 30),Z2634,Z2634⟩,Z3619⟩,⟨⟨Z933,(R Z5477 u100 100),Z933,Z933⟩,⟨Z1678,(R Z7175 u16 16),Z1678,Z1678⟩,⟨Z2782,(R (R Z7836 u64 64) u128 128),Z2782,Z2782⟩,Z3860⟩,⟨⟨Z1102,(R Z5701 u112 112),Z1102,Z1102⟩,⟨Z1993,(R Z7337 u16 16),Z1993,Z1993⟩,Z2958,Z4488⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5097 u78 78) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1266 29),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u49 Z2491 49),Z7541,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3375⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5315,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1477 29),(R (R Z6970 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2667,(R (R Z7687 u64 64) u128 128),Z2667,Z2667⟩,Z3675⟩,⟨⟨Z992,Z5588,Z992,Z992⟩,⟨(R u43 Z1789 43),Z7225,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2821,Z3883⟩,⟨⟨Z1130,Z5764,Z1130,Z1130⟩,⟨Z2055,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2055,Z2055⟩,(R u43 Z3007 43),Z4573⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4636,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1152 23),Z5785,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R (R (R Z2101 u72 72) u100 100) u112 112),Z7429,(R (R (R Z2101 u72 72) u100 100) u112 112),(R (R (R Z2101 u72 72) u100 100) u112 112)⟩,(R u109 Z3139 109)⟩,⟨⟨Z292,(R (R Z5135 u78 78) u124 124),Z292,Z292⟩,⟨Z1327,(R Z6819 u92 92),Z1327,Z1327⟩,⟨(R u49 Z2525 49),(R Z7597 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),Z5381,(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨Z1579,(R (R Z7030 u64 64) u128 128),Z1579,Z1579⟩,⟨(R u113 Z2725 113),(R Z7756 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3764⟩,⟨⟨Z1018,(R Z5643 u112 112),Z1018,Z1018⟩,⟨(R u109 Z1924 109),(R (R Z7282 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2865 u64 64),(R (R Z4180 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4696 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1168 23),(R (R Z5823 u106 106) u112 112),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 Z2311 45),(R Z7456 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u8 Z357 8),(R (R Z5161 u78 78) u100 100),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1359 u92 92),(R (R Z6916 u64 64) u128 128),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2557 113),Z7639,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3585⟩,⟨⟨Z905,Z5452,Z905,Z905⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7110,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2763,(R Z7792 u30 30),Z2763,Z2763⟩,Z3817⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R Z5669 u124 124),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1979,(R Z7321 u16 16),Z1979,Z1979⟩,(R Z2892 u128 128),Z4368⟩⟩,⟨⟨⟨Z141,(R Z5080 u78 78),Z141,Z141⟩,⟨(R u8 Z1220 8),(R (R Z5860 u106 106) u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 Z2337 45),Z7504,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3322⟩,⟨⟨(R u65 Z437 65),(R (R Z5181 u78 78) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,Z6942,Z1414,Z1414⟩,⟨Z2642,(R (R Z7666 u64 64) u128 128),Z2642,Z2642⟩,Z3635⟩,⟨⟨(R u23 Z953 23),(R (R Z5496 u106 106) u124 124),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2786,Z7843,Z2786,Z2786⟩,Z3866⟩,⟨⟨Z1111,(R Z5705 u124 124),Z1111,Z1111⟩,⟨Z2006,(R Z7349 u16 16),Z2006,Z2006⟩,Z2963,(R Z4554 u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5101 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1284,(R (R Z6730 u64 64) u128 128),Z1284,Z1284⟩,⟨(R u113 Z2507 113),Z7567,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3399⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5324 u124 124),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R (R u29 Z1490 29) u30 30),Z6975,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7697 u30 30),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3707⟩,⟨⟨Z996,Z5597,Z996,Z996⟩,⟨(R u43 Z1804 43),(R Z7229 u30 30),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R Z2837 u87 87),(R Z3962 u124 124)⟩,⟨⟨Z1134,(R Z5769 u112 112),Z1134,Z1134⟩,⟨(R u8 Z2059 8),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u43 Z3019 43),(R Z4579 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4584,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z5774 u106 106) u112 112),Z1140,Z1140⟩,⟨(R u8 Z2064 8),(R Z7402 u30 30),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z5122 u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1306 u93 93),(R Z6767 u16 16),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u113 Z2512 113),Z7572,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3428⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5353,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1560,(R (R Z6991 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u49 Z2686 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3716⟩,⟨⟨Z1001,(R Z5612 u112 112),Z1001,Z1001⟩,⟨Z1856,Z7244,Z1856,Z1856⟩,Z2843,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4664 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1157 23),(R (R Z5791 u100 100) u112 112),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z2178 u44 44),Z7440,(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z5150 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1340,(R (R Z6828 u64 64) u128 128),Z1340,Z1340⟩,⟨(R u49 Z2530 49),(R Z7603 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3510⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R Z5410 u112 112),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨(R u23 Z1590 23),(R Z7055 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨Z2745,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2745,Z2745⟩,Z3773⟩,⟨⟨Z1027,Z5648,Z1027,Z1027⟩,⟨Z1955,(R Z7295 u16 16),Z1955,Z1955⟩,Z2872,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4705 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1203 23),(R (R Z5829 u112 112) u124 124),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z2325 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u8 Z366 8),(R (R Z5167 u78 78) u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1368,(R (R Z6923 u16 16) u30 30),Z1368,Z1368⟩,⟨(R u49 Z2579 49),(R Z7648 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3596⟩,⟨⟨Z922,(R Z5467 u106 106),Z922,Z922⟩,⟨Z1665,(R Z7137 u30 30),Z1665,Z1665⟩,⟨Z2774,Z7805,Z2774,Z2774⟩,Z3830⟩,⟨⟨(R Z1093 u93 93),(R Z5684 u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1984,(R Z7327 u16 16),Z1984,Z1984⟩,(R u113 Z2937 113),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5086 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1245,(R Z5865 u112 112),Z1245,Z1245⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7523 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3328⟩,⟨⟨Z466,(R (R Z5186 u78 78) u112 112),Z466,Z466⟩,⟨Z1422,Z6960,Z1422,Z1422⟩,⟨Z2649,Z7678,Z2649,Z2649⟩,Z3656⟩,⟨⟨(R Z983 u87 87),(R Z5501 u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1754,Z7200,Z1754,Z1754⟩,⟨(R u23 Z2797 23),(R (R Z7851 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3876⟩,⟨⟨Z1123,(R (R Z5756 u100 100) u112 112),Z1123,Z1123⟩,⟨Z2032,(R (R Z7365 u16 16) u30 30),Z2032,Z2032⟩,Z2990,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4596 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,(R Z5778 u106 106),Z1144,Z1144⟩,⟨(R u8 Z2068 8),Z7412,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u8 Z258 8),(R Z5126 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1311,(R Z6783 u92 92),Z1311,Z1311⟩,⟨(R u113 Z2517 113),(R Z7578 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5373 u100 100),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z7001 u30 30),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2694 49),(R (R Z7739 u30 30) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3756⟩,⟨⟨Z1005,Z5616,Z1005,Z1005⟩,⟨(R Z1863 u44 44),(R Z7253 u92 92),(R Z1863 u44 44),(R Z1863 u44 44)⟩,Z2850,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4676 u106 106) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1161 23),(R (R (R Z5804 u100 100) u106 106) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z7448 u92 92),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z3189⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R (R Z5154 u78 78) u124 124),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1350,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1350,Z1350⟩,⟨(R u113 Z2550 113),Z7620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5438 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u79 Z1617 79),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨Z2754,(R Z7773 u30 30),Z2754,Z2754⟩,Z3795⟩,⟨⟨(R Z1036 u92 92),Z5652,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1965,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1965,Z1965⟩,Z2879,Z4331⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R (R Z5853 u106 106) u112 112),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u45 Z2330 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3252⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5173 u78 78) u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1386,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1386,Z1386⟩,⟨(R u113 Z2605 113),(R Z7652 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩,⟨⟨Z930,Z5471,Z930,Z930⟩,⟨(R Z1675 u128 128),(R (R Z7166 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2778,(R (R Z7832 u64 64) u128 128),Z2778,Z2778⟩,Z3854⟩,⟨⟨Z1098,(R Z5698 u112 112),Z1098,Z1098⟩,⟨Z1990,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1990,Z1990⟩,Z2949,Z4473⟩⟩,⟨⟨⟨Z194,(R Z5094 u78 78),Z194,Z194⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5869 u124 124),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7534 u30 30),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3352⟩,⟨⟨(R Z483 u12 12),(R (R Z5190 u78 78) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1431,Z6964,Z1431,Z1431⟩,⟨Z2653,Z7683,Z2653,Z2653⟩,Z3668⟩,⟨⟨Z989,(R Z5506 u124 124),Z989,Z989⟩,⟨(R Z1780 u100 100),(R Z7217 u92 92),(R Z1780 u100 100),(R Z1780 u100 100)⟩,Z2815,Z3880⟩,⟨⟨Z1127,(R Z5760 u100 100),Z1127,Z1127⟩,⟨(R (R Z2048 u99 99) u111 111),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,(R (R Z2996 u106 106) u124 124),(R Z4570 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4612 u100 100) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1149 23),(R Z5782 u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R (R (R Z2097 u72 72) u100 100) u112 112),Z7423,(R (R (R Z2097 u72 72) u100 100) u112 112),(R (R (R Z2097 u72 72) u100 100) u112 112)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z267,(R (R Z5132 u78 78) u106 106),Z267,Z267⟩,⟨Z1321,(R Z6796 u92 92),Z1321,Z1321⟩,⟨Z2522,(R Z7593 u92 92),Z2522,Z2522⟩,Z3489⟩,⟨⟨(R u79 Z753 79),Z5378,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z7016,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u113 Z2714 113),(R Z7748 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3761⟩,⟨⟨Z1009,(R (R Z5638 u106 106) u112 112),Z1009,Z1009⟩,⟨(R u45 Z1899 45),(R Z7263 u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2859,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4688 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1165 23),(R (R Z5810 u100 100) u112 112),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 Z2307 45),(R Z7453 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3203⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5158 u78 78) u100 100),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1355 u92 92),Z6904,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2554 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5448 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z7094 u64 64) u128 128),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2758,(R Z7783 u30 30),Z2758,Z2758⟩,Z3811⟩,⟨⟨(R Z1041 u92 92),(R Z5666 u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1970,(R Z7317 u16 16),Z1970,Z1970⟩,(R Z2888 u128 128),(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5076 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,(R (R Z5857 u106 106) u124 124),Z1216,Z1216⟩,⟨(R u45 Z2334 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5178 u78 78) u106 106) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R Z6936 u92 92),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,⟨Z2636,(R Z7658 u30 30),Z2636,Z2636⟩,Z3620⟩,⟨⟨Z934,(R Z5479 u100 100),Z934,Z934⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7177 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2783,Z7837,Z2783,Z2783⟩,Z3861⟩,⟨⟨Z1105,(R Z5702 u124 124),Z1105,Z1105⟩,⟨Z1994,(R Z7339 u16 16),Z1994,Z1994⟩,Z2959,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5098 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1267 29),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u49 Z2495 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3378⟩,⟨⟨(R u43 Z532 43),Z5317,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R u29 Z1487 29) u30 30),Z6971,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7693 u92 92),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3680⟩,⟨⟨Z993,(R Z5593 u112 112),Z993,Z993⟩,⟨(R u43 Z1792 43),(R (R Z7226 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2834,Z3884⟩,⟨⟨Z1131,(R Z5765 u124 124),Z1131,Z1131⟩,⟨(R u8 Z2056 8),(R Z7388 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u43 Z3009 43),Z4575⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4640 u124 124),Z35,Z35⟩,⟨(R u23 Z1153 23),(R Z5786 u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7430,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5136 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1330 u30 30),Z6822,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u49 Z2526 49),(R Z7598 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R Z5403 u106 106) u112 112),(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R u79 (R Z773 u75 75) 79) u111 111)⟩,⟨(R u23 Z1581 23),Z7032,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2726 113),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3765⟩,⟨⟨Z1019,(R (R Z5644 u112 112) u124 124),Z1019,Z1019⟩,⟨(R u109 Z1930 109),Z7288,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2866 u64 64),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4697 u112 112) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1170 23),(R (R Z5825 u106 106) u124 124),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u45 Z2312 45),(R Z7457 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u8 Z359 8),(R (R (R Z5162 u78 78) u100 100) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1360,(R Z6917 u16 16),Z1360,Z1360⟩,⟨(R u113 Z2558 113),Z7641,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩,⟨⟨Z906,Z5453,Z906,Z906⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2764,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2764,Z2764⟩,Z3818⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z5670,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1980,(R (R Z7322 u16 16) u92 92),Z1980,Z1980⟩,Z2893,Z4429⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R Z5082 u78 78) u106 106),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u8 Z1221 8),(R (R Z5861 u106 106) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 Z2338 45),Z7507,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3324⟩,⟨⟨(R u65 Z440 65),(R (R Z5182 u78 78) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1415,Z6944,Z1415,Z1415⟩,⟨Z2645,Z7669,Z2645,Z2645⟩,Z3637⟩,⟨⟨(R u23 Z954 23),(R Z5497 u106 106),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7190,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2787,(R (R Z7845 u64 64) u128 128),Z2787,Z2787⟩,Z3868⟩,⟨⟨Z1114,(R Z5706 u124 124),Z1114,Z1114⟩,⟨Z2018,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2018,Z2018⟩,Z2965,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5115 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1301 u93 93),(R Z6732 u16 16),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u113 Z2508 113),(R Z7568 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3412⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5325,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R (R u29 Z1491 29) u30 30),Z6978,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z7702 u30 30),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,Z3708⟩,⟨⟨Z997,(R Z5608 u100 100),Z997,Z997⟩,⟨Z1847,Z7234,Z1847,Z1847⟩,(R Z2838 u87 87),(R Z4130 u78 78)⟩,⟨⟨Z1135,Z5770,Z1135,Z1135⟩,⟨Z2060,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2060,Z2060⟩,Z3054,(R Z4580 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25285 ok25285)
