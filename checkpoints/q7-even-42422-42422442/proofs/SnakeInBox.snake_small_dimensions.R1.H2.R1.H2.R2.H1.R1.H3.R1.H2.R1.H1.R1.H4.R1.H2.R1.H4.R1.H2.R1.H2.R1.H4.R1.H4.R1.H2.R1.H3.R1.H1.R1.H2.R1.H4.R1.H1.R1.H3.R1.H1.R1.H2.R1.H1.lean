import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 61027123585067) (lf 7822257240352062128152) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717255) (lf 9150593983432754987092) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 855771899660582926) (lf 16040943787) (lf 16040943787))) (node (node (lf 109961364447366) (lf 3490145) (lf 109961364447366) (lf 109961364447366)) (node (lf 7010591510958326464662) (lf 113261912113206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 116012436684880) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 127555161292904) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910035) (lf 10201096216) (lf 1677910035) (lf 1677910035)) (node (lf 105565935583414) (lf 918834384642424872) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810525) (lf 134154580000884) (lf 1810525) (lf 1810525)) (node (lf 1117028513516142774) (lf 7674728330355460833316) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1400995) (lf 1116999922857476160) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1135020364117164078) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 738665109706276872) (lf 7852564517) (lf 7852564517)) (node (lf 210014640652350) (lf 140749836877880) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1204363) (lf 3195197) (lf 1204363) (lf 1204363)) (node (lf 12550856883) (lf 9298077831044803428376) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192783) (lf 116007604027400) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 140749300678670) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1679499) (lf 3244397) (lf 1679499) (lf 1679499)) (node (lf 66524279021593) (lf 112163071557696) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827015) (lf 122606552842276) (lf 1827015) (lf 1827015)) (node (lf 9445818463007429755056) (lf 104464342564924) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84628054252196339615170568) (lf 1597486) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 141300197744801) (lf 1117002666804314152) (lf 141300197744801) (lf 141300197744801)) (node (lf 2072797) (lf 950373883335802942) (lf 2072797) (lf 2072797)) (node (lf 141303956283625) (lf 8560226090190170095654) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811120682653817520134) (lf 1135023667417153620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 8855337977568157040698) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 7010528434717234380808) (lf 7449927751) (lf 7449927751)) (node (lf 1157561459784024256) (lf 140753863868476) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1220741) (lf 3293509) (lf 1220741) (lf 1220741)) (node (lf 16443187365) (lf 14227767336) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573321) (lf 1004393985898496014) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211023) (lf 801730904363253796) (lf 7584211023) (lf 7584211023))) (node (node (lf 18253725704) (lf 3391859) (lf 18253725704) (lf 18253725704)) (node (lf 34638710399019) (lf 123158993305676) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 950357389318963242) (lf 5973286937) (lf 5973286937)) (node (lf 68727329300565) (lf 1062963872007028816) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7969714099905612644488) (lf 13826023502) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 1116992774689718326) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 1071986468652433516) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8389615731) (lf 1044936280431722552) (lf 8389615731) (lf 8389615731))) (node (node (lf 57727112224777) (lf 113259898847256) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 9298077853035035983936) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 7231952413996934955016) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 1153051260938453072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 16912842876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 122607358869524) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 1071947981517602854) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243039678253408260) (lf 3187075) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 173727132655674) (lf 136355548954736) (lf 173727132655674) (lf 173727132655674)) (node (lf 12765696388744587329562) (lf 116010423550002) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 139104664461525) (lf 747687702123823140) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269909) (lf 136352529055784) (lf 1269909) (lf 1269909)) (node (lf 5302198343) (lf 1008906378532012078) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 765699906710355976) (lf 1892515) (lf 1892515)) (node (lf 68726792364093) (lf 1062963873080770640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1053944578863022218) (lf 900814493675225112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027432133) (lf 9150593976835685220424) (lf 14027432133) (lf 14027432133)) (node (lf 1117024664621465828) (lf 8560172030501967134728) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490073)))) (node (node (node (node (lf 155659) (lf 3162419) (lf 155659) (lf 155659)) (node (lf 61027123585039) (lf 8265006119719660945432) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297862) (lf 1004380791356112904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 1062937482520002574) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3195235) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651826838) (lf 136351656640566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 129757338665068) (lf 974919) (lf 974919)) (node (lf 141303419347153) (lf 17181311136) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893319) (lf 837753098071392280) (lf 10268893319) (lf 10268893319)) (node (lf 12819316918) (lf 900822184887795752) (lf 12819316918) (lf 12819316918)) (node (lf 6241820749) (lf 1004403883919212594) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164312) (lf 1153049058962374692) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1315106069458231330) (lf 1080973872671359048) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 99135754527527676485877768) (lf 1117015860944044078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477)) (node (lf 141304224751809) (lf 1153049060304551992) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308986035) (lf 9150539907251877609496) (lf 16308986035) (lf 16308986035)) (node (lf 62127843418185) (lf 1004417075240370184) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 8781587005880947834894) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 131954281152576) (lf 12416639129) (lf 12416639129)) (node (lf 1630359) (lf 1071979317867429924) (lf 1630359) (lf 1630359)) (node (lf 111830139851395719213236274) (lf 134151156957244) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88520954929289) (lf 13087719478) (lf 88520954929289) (lf 88520954929289)) (node (lf 141300197630113) (lf 1080976068271767592) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401323098192) (lf 1099000917376532542) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956185305) (lf 140749300908074) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 126456052375714) (lf 1117024662070427760) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107132035209) (lf 9150503897146556252218) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 882802293115224072) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8560226103384309628990) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (node (lf 134152768077988) (lf 16912449576) (lf 134152768077988) (lf 134152768077988)) (node (lf 132506252353741) (lf 122607358820366) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 1044925284241702948) (lf 7449731119) (lf 7449731119))) (node (node (lf 18254266376) (lf 3228021) (lf 18254266376) (lf 18254266376)) (node (lf 105015911276715) (lf 116562057658446) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 950363986388828202) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250566740) (lf 1062977066146562152) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7969822190145161560200) (lf 16107462768) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115941660810297348) (lf 927853684967718988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 140753864745076) (lf 876647) (lf 876647)) (node (lf 1007675) (lf 104465416306748) (lf 1007675) (lf 1007675))) (node (node (lf 10920940896786378424328) (lf 136349643374616) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 59928551710789) (lf 9298113881832055013440) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 8781478916191355863048) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375377) (lf 1153055660864077932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 13422362670) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 140752454844436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 93469226270762) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 173731159212093) (lf 100059182383144) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056413) (lf 14161412156) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 1153012775078117412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120957017735316) (lf 123158389948512) (lf 120957017735316) (lf 120957017735316)) (node (lf 13893181639) (lf 954868679756480558) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 855771899257929736) (lf 1990851) (lf 1990851)) (node (lf 141304224768237) (lf 1071984266475061352) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11611234469) (lf 864774695634190360) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 8265069198701746569292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621449416) (lf 8781587002582412951560) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 16107577516) (lf 7527172385566955733016) (lf 16107577516) (lf 16107577516)) (node (lf 8781650092016033906830) (lf 950352988990685192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 7010528438015769264142) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269899) (lf 3342691) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 112162668904506) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 17181597856) (lf 1777875) (lf 1777875)) (node (lf 141303419314353) (lf 140749435043890) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 819738705199775878) (lf 1008913529116033048) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1441187619047702584) (lf 900825483422728232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 1071979319209607224) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543862660726840) (lf 936845490657034278) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15369347237) (lf 1008918477656555596) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 6789149491433807593480) (lf 15906676901) (lf 15906676901)) (node (lf 141303956250849) (lf 936856480001851452) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 1409064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965261) (lf 1062972116733624328) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 1044923084413141012) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593105863866925062) (lf 3375473) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136901614297241) (lf 113263120072776) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288981) (lf 1004396186532397094) (lf 6510288981) (lf 6510288981)) (node (lf 16577880243) (lf 1044939577892864062) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715631349909) (lf 12885426211) (lf 101715631349909) (lf 101715631349909)) (node (lf 1153027620231053472) (lf 1135020364117164072) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 193520556769360) (lf 140751649931332) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445854497302812360920) (lf 140748897353770) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31338833174565) (lf 10200875032) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560226109437932765320) (lf 9298276008120105762874) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1098975075229401096) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 1153051259730493502) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 12886310976) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670284) (lf 1044957718626762766) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1080995317913796814) (lf 140748495519780) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 138552290541646) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272217) (lf 1044951123436044330) (lf 15101272217) (lf 15101272217)) (node (lf 16980549875) (lf 1071986464424575084) (lf 16980549875) (lf 16980549875))) (node (node (lf 1270046982567772170) (lf 16643981379) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 117111478853765) (lf 1135020367338766414) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 6789041405042750504968) (lf 1892581) (lf 1892581)) (node (lf 16846315707) (lf 882809992380973118) (lf 16846315707) (lf 16846315707))) (node (node (lf 10994736874783047434250) (lf 837753097467265048) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249052440094493458500) (lf 7600977402648716738632) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803303) (lf 936823494652952584) (lf 136905372803303) (lf 136905372803303)) (lf 3522833))) (node (node (node (lf 4899282953) (lf 3359067) (lf 4899282953) (lf 4899282953)) (node (lf 101717107859607) (lf 15033172014) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 116009886548010) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 1071950180540858410) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 3383707) (lf 10268876933) (lf 10268876933)) (node (lf 4362592315) (lf 112155286683688) (lf 4362592315) (lf 4362592315)) (node (lf 1826971) (lf 122608701276228) (lf 1826971) (lf 1826971)) (node (lf 974963) (lf 936845490522816548) (lf 974963) (lf 974963))) (node (node (lf 123708011454617) (lf 123158389325870) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893165191) (lf 1117002666804314158) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 1062937482117349384) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609606975724) (lf 140753461706862) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 130304007577765) (lf 7084369463003828371480) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322785372643846045710) (lf 8855446073854818779212) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8255299691) (lf 9003056017858387312648) (lf 8255299691) (lf 8255299691)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 9150485864056349065240) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1004400582565707784) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788191944845590604) (lf 855780695753605134) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 3260777) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136281) (lf 131953878499386) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 116010289233956) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014896) (lf 1044936279357980728) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 31337759285257) (lf 1409091) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691389089) (lf 1116998268757737512) (lf 106115691389089) (lf 106115691389089)) (node (lf 16980353237) (lf 130856849883196) (lf 16980353237) (lf 16980353237)) (node (lf 136905775554745) (lf 1044926379994873894) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 56628540203047) (lf 1135019269370642508) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013061) (lf 8265069186607118663734) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 8707610875103090622472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157563659344281824) (lf 140751447654460) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 12013838485) (lf 12885426216) (lf 12013838485) (lf 12013838485)) (node (lf 7584096337) (lf 140751649439752) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007367613317292) (lf 7674728321559367811092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13825597578) (lf 3482023) (lf 13825597578) (lf 13825597578)) (node (lf 136902151184537) (lf 136352864600136) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510288969) (lf 140751649685542) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 140750240350270) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 119307817394313) (lf 13423370312) (lf 119307817394313) (lf 119307817394313)) (node (lf 1614019) (lf 100067101294638) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 1062977070374420584) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302006923448) (lf 855781797546934322) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57728185999399) (lf 102264782405656) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 7600977398250670227520) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 7674647250169005228040) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 31339772698647) (lf 14228488276) (lf 31339772698647) (lf 31339772698647)) (node (lf 942163) (lf 1099000914155307022) (lf 942163) (lf 942163)) (node (lf 131957436235982) (lf 855775199403425830) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078618) (lf 138552693194836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9150593986187708924056) (lf 1071979318270083114) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980582645) (lf 140753461575790) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 102265520603176) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 1080987067414872160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 6789068426640514777096) (lf 1876131) (lf 1876131)) (node (lf 68727732084845) (lf 140750240481342) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 837764100167843978) (lf 1008889885857480728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027432139) (lf 9150512912042392404040) (lf 14027432139) (lf 14027432139)) (node (lf 132506789388489) (lf 7674701293364533772296) (lf 132506789388489) (lf 132506789388489)) (lf 3293461))) (node (node (node (lf 110511187370117) (lf 3375457) (lf 110511187370117) (lf 110511187370117)) (node (lf 135802505322675) (lf 102266795671606) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 14161281084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 11812470844) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 3506559) (lf 14295408773) (lf 14295408773)) (node (lf 4228341815) (lf 136347495284776) (lf 4228341815) (lf 4228341815)) (node (lf 2056395) (lf 127558315540584) (lf 2056395) (lf 2056395)) (node (lf 16712130791) (lf 1153022670682914852) (lf 16712130791) (lf 16712130791))) (node (node (lf 352291) (lf 900827140743299136) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 1117004865827602478) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609204256988) (lf 1153025970157371442) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 34637770743847) (lf 9297978751853001097240) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 8265096221399022469198) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 1153055654153191432) (lf 15906726091) (lf 15906726091)) (lf 3326247))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 90117) (lf 90117)) (node (lf 61026049810447) (lf 9150422813661565763608) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 9298276022413756923988) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 882793497424855054) (lf 16846250155) (lf 16846250155))) (node (node (lf 109961364447364) (lf 3514795) (lf 109961364447364) (lf 109961364447364)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 122609506451536) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 129754184548460) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910023) (lf 13087473688) (lf 1677910023) (lf 1677910023)) (node (lf 105565935583414) (lf 1008906378532012072) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321749) (lf 134155385307252) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 8560226089090658467876) (lf 2039929) (lf 2039929))) (node (node (lf 1466531) (lf 1135014321366990912) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 1008922871206674478) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 7674584199774221926408) (lf 6778560549) (lf 6778560549)) (node (lf 1720442135784570942) (lf 7674701319752812838968) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 1335435) (lf 3244349) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 9150512885654113337368) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 1004407179635572744) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 7674674275065304383502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1417349) (lf 3260781) (lf 1417349) (lf 1417349)) (node (lf 11511056563710617518104) (lf 113262583201856) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023647) (lf 1004407181514620964) (lf 2023647) (lf 2023647)) (node (lf 1990771) (lf 107762877497404) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988168) (lf 12214255651) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288670369) (lf 1135017065582231592) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843423) (lf 1044957721847988286) (lf 1843423) (lf 1843423)) (node (lf 141303956283577) (lf 1153035864956862502) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88859811120685952352403462) (lf 1080987068958376032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 9150485882748046737466) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 7674611221371986198536) (lf 7449927719) (lf 7449927719)) (node (lf 9482761497348356702400) (lf 7674728344649111994430) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (node (lf 16443187349) (lf 15033172008) (lf 16443187349) (lf 16443187349)) (node (lf 132505178595529) (lf 950352989393338382) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210991) (lf 828752502127525924) (lf 7584210991) (lf 7584210991))) (node (node (lf 149538950201352) (lf 3506547) (lf 149538950201352) (lf 149538950201352)) (node (lf 34638710399003) (lf 131955086458956) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901657) (lf 950360687853895722) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250681444) (lf 1071971071261786192) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7969822190145161576596) (lf 14228676692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042086981) (lf 864793394579767354) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397715736690848) (lf 1099008066416705644) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8389615675) (lf 1062950678941237304) (lf 8389615675) (lf 8389615675))) (node (node (lf 57728185999369) (lf 116558433779736) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 8265069192104676802624) (lf 15772246155) (lf 15772246155)) (node (lf 66527500509225) (lf 7674674271766769500168) (lf 66527500509225) (lf 66527500509225)) (node (lf 3383707) (lf 1153052360450097232) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091763) (lf 12214255662) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 1004407180440879124) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 140748629737510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (node (lf 1423205656265465914) (lf 138554572243056) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827037) (lf 122607493316658) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 7674593222366639472676) (lf 16980549861) (lf 16980549861))) (node (node (lf 1319061) (lf 138549404860456) (lf 1319061) (lf 1319061)) (node (lf 6912860231) (lf 900822184887795758) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 96767761776648) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 1071971072335528016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 97318390292645) (lf 954857689203769368) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513101) (lf 9298167929425630068808) (lf 15906513101) (lf 15906513101)) (node (lf 1080992019110461640) (lf 1153029265873731592) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522841)))) (node (node (node (node (lf 548875) (lf 3195187) (lf 548875) (lf 548875)) (node (lf 11142328850567594852390) (lf 8855301930079440338968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191291231262545068174) (lf 116009215262728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722712141) (lf 1071944681774759950) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885902347) (lf 3228003) (lf 2885902347) (lf 2885902347)) (node (lf 9076653868811560468630) (lf 138550679928886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 130856044986478) (lf 581655) (lf 581655)) (node (lf 141303419347121) (lf 97867272781874) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282175639) (lf 878307490654584856) (lf 12282175639) (lf 12282175639)) (node (lf 1581121) (lf 954865381221548072) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 1044957721042681906) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164280) (lf 828759099599945766) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773348921001831055364) (lf 1080973874818842696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485861384) (lf 1135030259721961518) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445)) (node (lf 141304224686305) (lf 1153051259327840312) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 16308920467) (lf 8855446045267516456984) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1044951121154342920) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091565) (lf 1153052356020912142) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154239499) (lf 3244399) (lf 3154239499) (lf 3154239499)) (node (lf 16711622839) (lf 136352327729216) (lf 16711622839) (lf 16711622839)) (node (lf 2023575) (lf 140751649669156) (lf 2023575) (lf 2023575)) (node (lf 16577896691) (lf 17181179964) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715631349911) (lf 12482723875) (lf 101715631349911) (lf 101715631349911)) (node (lf 869299194036617376) (lf 1117004865827602472) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401323098192) (lf 140751649882174) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956185273) (lf 1153019372550635562) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 126455045701766) (lf 1135039060579942512) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668906121) (lf 9150539925943575281722) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 936845488643768328) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 8707800055974254477374) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 134152768077972) (lf 1409070) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353737) (lf 1004403881503293454) (lf 132506252353737) (lf 132506252353737)) (node (lf 110620845065368920025317422) (lf 1062939682751217700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 123159127523406) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 1004407181917274154) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 1071984265401319528) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 1008918478260535372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 720654014831771656) (lf 942183) (lf 942183)) (node (lf 16980599027) (lf 114361021104188) (lf 16980599027) (lf 16980599027))) (node (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 9150593972437638709312) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 9002839845076273135624) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408145))) (node (node (node (lf 1677795333) (lf 3424599) (lf 1677795333) (lf 1677795333)) (node (lf 105015777091751) (lf 13690830894) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 116009483894820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 855777398426681386) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10268876933) (lf 3506557) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 102258474074152) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 14966718524) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 828759099465728036) (lf 2023543) (lf 2023543))) (node (node (lf 12953329817) (lf 136352529481848) (lf 12953329817) (lf 12953329817)) (node (lf 15503794375) (lf 1008911876090232878) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 882793497022201864) (lf 1990819) (lf 1990819)) (node (lf 139105067245805) (lf 140753059053672) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 130303739125925) (lf 900803493190025240) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8855365009061525962828) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 9002947931467330224136) (lf 1925227) (lf 1925227)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 131954281685164) (lf 7822320290746845429784) (lf 131954281685164) (lf 131954281685164)) (node (lf 1712209) (lf 1004396184519131144) (lf 1712209) (lf 1712209)) (node (lf 68726792429645) (lf 801737500225060878) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1400971) (lf 3178857) (lf 1400971) (lf 1400971)) (node (lf 66524816023607) (lf 113262180548666) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827033) (lf 17181696160) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 101165807665208) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 1597480) (lf 1253401) (lf 1253401)) (node (lf 175926223028284) (lf 918839882200645672) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980386013) (lf 140752455139384) (lf 16980386013) (lf 16980386013)) (node (lf 13872496542763149099064) (lf 1044931881714122790) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1026915284114751620) (lf 1008918479804039244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 9150449851752004452406) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 747672308961034248) (lf 16443547845) (lf 16443547845)) (node (lf 141303956250817) (lf 1044942872669356092) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 12416606373) (lf 376872) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192777) (lf 1071979315988381704) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 140748226986004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9597698182) (lf 3408241) (lf 9597698182) (lf 9597698182)) (node (lf 12953526425) (lf 116561655005256) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 122607359016998) (lf 5973385289) (lf 5973385289)) (node (lf 16846315699) (lf 1062953976402378814) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 12886237248) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027619828400288) (lf 1117009263874179112) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345441489) (lf 1062965524495695952) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445854497302812360888) (lf 7674701312056231444522) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 22542605918217) (lf 11543969816) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 7822320312737077985344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 140749300629512) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 1153052359242137662) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 34638441930803) (lf 13423181896) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080987069898670280) (lf 1062972117136277518) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 131957436268774) (lf 96768164626470) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 123159530176596) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885001) (lf 1044957720505810986) (lf 16711885001) (lf 16711885001)) (node (lf 16443662549) (lf 1099008062188847212) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269907) (lf 16644595832) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 1008922876307046484) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349)) (node (lf 16846250171) (lf 936853187909517374) (lf 16846250171) (lf 16846250171))) (node (node (lf 10994736881380117200906) (lf 864774695634141208) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124497688531386436) (lf 8265060189303468556360) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 1044909887320457224) (lf 132506789404873) (lf 132506789404873)) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669479) (lf 16107044910) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 14161412256) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 140748898172970) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211759) (lf 113254932529192) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728715) (lf 116012436815952) (lf 1728715) (lf 1728715)) (node (lf 974951) (lf 1044931881579905060) (lf 974951) (lf 974951))) (node (node (lf 123158188531864) (lf 136352529055790) (lf 123158188531864) (lf 123158188531864)) (node (lf 15503777927) (lf 1135017065582231598) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 1071944681372106760) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975708) (lf 140753864360052) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15906250925) (lf 7379517368183718068248) (lf 15906250925) (lf 15906250925)) (node (lf 12322920481182758551566) (lf 9150593979034708475980) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449960491) (lf 1153049057083326472) (lf 7449960491) (lf 7449960491)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 11289668611578869858322) (lf 8265060162915189489688) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436465229) (lf 828737103797354504) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091627) (lf 936845489046421518) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 35737953443865) (lf 136351925076026) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 122607359000612) (lf 1728711) (lf 1728711)) (node (lf 8892402629997261095088) (lf 1062950677867495480) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330428896601853558792) (lf 1597612) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197744825) (lf 1135012667535654952) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810645) (lf 17181597756) (lf 1810645) (lf 1810645)) (node (lf 141303956300009) (lf 140748628918310) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88858040197222780681601030) (lf 1117005968225271886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 9150593966940080570422) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 9002758780282980319240) (lf 1892455) (lf 1892455)) (node (lf 1157563659344281792) (lf 140753058463804) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 16443138213) (lf 13422362664) (lf 16443138213) (lf 16443138213)) (node (lf 114912858317001) (lf 140752454746120) (lf 114912858317001) (lf 114912858317001)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999))) (node (node (lf 13825597574) (lf 3506545) (lf 13825597574) (lf 13825597574)) (node (lf 1116998273120780440) (lf 138551887888456) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8120967257) (lf 140752454991910) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 936856485370658884) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119309428072601) (lf 13691543628) (lf 119309428072601) (lf 119309428072601)) (node (lf 1630403) (lf 837769597792239670) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 1071984269629177960) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445854496202495295672) (lf 140749435174962) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727112241161) (lf 105563317338136) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 8265060184905422045248) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 8560090965708674318344) (lf 66527500738633) (lf 66527500738633)) (node (lf 3449251) (lf 1153051260133146692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508519) (lf 15033794656) (lf 65424767508519) (lf 65424767508519)) (node (lf 679955) (lf 140752454795278) (lf 679955) (lf 679955)) (node (lf 131407344877774) (lf 936839992696242214) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46730922074117) (lf 3473785) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004372998013082) (lf 131956428636256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 1098994318964588586) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 140753864228980) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 105564055535656) (lf 12550627467) (lf 12550627467)) (node (lf 8412670170696942895236) (lf 864791188308672558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 7674512142180183867400) (lf 1925351) (lf 1925351)) (node (lf 68727732084797) (lf 936856486444400708) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1053944578930204834) (lf 1080947480969150488) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886871749) (lf 8265096218100487585864) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 8560145008904202862600) (lf 136904835899593) (lf 136904835899593)) (lf 3375385))) (node (node (node (lf 83572078723204) (lf 3408225) (lf 83572078723204) (lf 83572078723204)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 9002984002601856041108) (lf 14966587452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 104465417109566) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1745045) (lf 3539327) (lf 1745045) (lf 1745045)) (node (lf 4228341807) (lf 138546786975784) (lf 4228341807) (lf 4228341807)) (node (lf 1663131) (lf 129756533489772) (lf 1663131) (lf 1663131)) (node (lf 16712130743) (lf 1044925280483246116) (lf 16712130743) (lf 16712130743))) (node (node (lf 417827) (lf 918841539252813888) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 1135019264605519918) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 6272631650169745866760) (lf 7315693637) (lf 7315693637)) (node (lf 210014909153390) (lf 1153055656971763762) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 25841409253391) (lf 7084387477402337886232) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 8855392031758801862734) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 747685508603494414) (lf 15906726059) (lf 15906726059)) (lf 3424553))))) (node (node (node (node (node (lf 90119) (lf 3326251) (lf 90119) (lf 90119)) (node (lf 61027123585063) (lf 9297996766251510611992) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717199) (lf 9298276029010826690656) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 936836692953399310) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680007) (lf 127557510103144) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 130853696176238) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691192343) (lf 107212584583192) (lf 3691192343) (lf 3691192343)) (node (lf 12886466746) (lf 1116992771199516712) (lf 12886466746) (lf 12886466746)) (node (lf 6510321741) (lf 17181597872) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393833) (lf 1153035864822644772) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1080980466318344238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751857) (lf 1153025970560024632) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1597579) (lf 3277117) (lf 1597579) (lf 1597579)) (node (lf 16308953267) (lf 8265096191712208519192) (lf 16308953267) (lf 16308953267)) (node (lf 7583965263) (lf 936823494854443016) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823949) (lf 140747018305550) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1679533) (lf 3309933) (lf 1679533) (lf 1679533)) (node (lf 11511308769138242404392) (lf 116561118134336) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826967) (lf 1044957720103157796) (lf 1826967) (lf 1826967)) (node (lf 8255348851) (lf 114359947362364) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330573028832560971784) (lf 12215148598) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197695665) (lf 927853678659469352) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 1062972120357503038) (lf 1827023) (lf 1827023)) (node (lf 136905641238713) (lf 1153049059096592422) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005875298439) (lf 1117015865977405536) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668971721) (lf 9298059835337991585850) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 828759097586679816) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 8560172060188781084734) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 16443023509) (lf 16107044904) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353743) (lf 1004396184921784334) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856700463) (lf 855774099891798052) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 18254266382) (lf 3178869) (lf 18254266382) (lf 18254266382)) (node (lf 33539064487979) (lf 136353133035596) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 1004403883382341674) (lf 15101272277) (lf 15101272277)) (node (lf 13724918087124272316500) (lf 1098992669026058320) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7969822186296669536392) (lf 15033720928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 918844286689706056) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 140753327874156) (lf 843877) (lf 843877)) (node (lf 1007731) (lf 1071957878195994680) (lf 1007731) (lf 1007731))) (node (node (lf 10920724715757726105608) (lf 123155503644696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634004080183119200394) (lf 9150512907644345892928) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820872) (lf 8560117987306438590472) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293449) (lf 1153055658985029712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 12482723886) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1062972117538930708) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 96768433061930) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268876947) (lf 3375485) (lf 10268876947) (lf 10268876947)) (node (lf 1423205656265465914) (lf 138555109113976) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810643) (lf 116010826203192) (lf 1810643) (lf 1810643)) (node (lf 16980549845) (lf 8560036937906308562980) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832378005) (lf 109964250415176) (lf 14832378005) (lf 14832378005)) (node (lf 5302181895) (lf 918839882200645678) (lf 5302181895) (lf 5302181895)) (node (lf 1925315) (lf 828750301493657608) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675216444) (lf 140751448440912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11879686315) (lf 1008900884732313624) (lf 11879686315) (lf 11879686315)) (node (lf 15906480325) (lf 9150666034429723279432) (lf 15906480325) (lf 15906480325)) (node (lf 1117020816129425608) (lf 8560226073697495678984) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607917) (lf 9150449835259330035736) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297806) (lf 122606285029384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792478797) (lf 140748226936846) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033517067) (lf 3260771) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 130856850292846) (lf 974871) (lf 974871)) (node (lf 132507057660081) (lf 855781796473192498) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159251) (lf 900809545872900120) (lf 12282159251) (lf 12282159251)) (node (lf 35738356260921) (lf 1080966172666970152) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369933) (lf 140752455090226) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466033208) (lf 96768163807270) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1315106069256880132) (lf 1117002671837872200) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455614661) (lf 7084387493895012302902) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 6272640657369000624136) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686273) (lf 936853181466918972) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 133603213631667) (lf 9150593950447406153752) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192781) (lf 1044957718224109576) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 96767761874964) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154239495) (lf 3285391) (lf 3154239495) (lf 3154239495)) (node (lf 106115288719513) (lf 138551351017536) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002143725928598) (lf 140752454975524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332147) (lf 882809991307231294) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094462601) (lf 12482797626) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231119024) (lf 1080977167783411752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 193520556802136) (lf 140752455188542) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303956054201) (lf 7010591503803715354666) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1035927981061849222) (lf 1135043456478969976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769540) (lf 9298113878533520130106) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1044931879700856840) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 8781587032269226901566) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 134152365310100) (lf 12215222326) (lf 134152365310100) (lf 134152365310100)) (node (lf 1008921229322191048) (lf 122605076447246) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192090831) (lf 1071946882005975076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812111379) (lf 3309941) (lf 1812111379) (lf 1812111379)) (node (lf 138001528610995) (lf 131955220676686) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272265) (lf 950367284923760682) (lf 15101272265) (lf 15101272265)) (node (lf 16712114419) (lf 1099005863165591656) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959644179) (lf 16643981347) (lf 3959644179) (lf 3959644179)) (node (lf 117111747322053) (lf 1080977171810222158) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 6051171642093026263048) (lf 942187) (lf 942187)) (node (lf 16980599019) (lf 127555160834108) (lf 16980599019) (lf 16980599019))) (node (node (lf 10994520702000933650442) (lf 83565971046424) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59929625468997) (lf 9298167925027583557696) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205487591464) (lf 1153022668803866632) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457297))) (node (node (node (lf 2751668233) (lf 3473751) (lf 2751668233) (lf 2751668233)) (node (lf 105015777091735) (lf 13825065006) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 122606553661476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921232) (lf 936842191719497770) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1253525) (lf 3539325) (lf 1253525) (lf 1253525)) (node (lf 35738356244535) (lf 105557411610664) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 122608298623038) (lf 1827019) (lf 1827019)) (node (lf 991351) (lf 96768029589540) (lf 991351) (lf 991351))) (node (node (lf 15100813465) (lf 107215269134382) (lf 15100813465) (lf 15100813465)) (node (lf 13490512007) (lf 1116998268757737518) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 936836692550746120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719085) (lf 1071986465498316908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15906218155) (lf 918817891967942680) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 9150512914241415659596) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939)) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 16107700401) (lf 8265042148516679974936) (lf 16107700401) (lf 16107700401)) (node (lf 44535523156041) (lf 116010289004552) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314408036) (lf 828759097989333006) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1663115) (lf 3211625) (lf 1663115) (lf 1663115)) (node (lf 31339772715033) (lf 116560715481146) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 950352990869733412) (lf 1777863) (lf 1777863)) (node (lf 141303419117745) (lf 855785095008075832) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31337759301653) (lf 1409059) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223028280) (lf 954868679756480552) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 116011227922492) (lf 1843421) (lf 1843421)) (node (lf 141303956300021) (lf 140749300875302) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368103) (lf 1080976073842098252) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 7600977392753112088630) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 7674593206973476683784) (lf 16443547813) (lf 16443547813)) (node (lf 141303956119745) (lf 140750642249788) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 12416606357) (lf 12214255656) (lf 12416606357) (lf 12416606357)) (node (lf 6510223433) (lf 1098994316682887176) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368015970476) (lf 140749300727828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113259295359110) (lf 3441009) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711688377) (lf 123158724870216) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 1004407181648838694) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056519836713138) (lf 1071961175657136190) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280490633) (lf 12885450816) (lf 119307280490633) (lf 119307280490633)) (node (lf 565315) (lf 1117015860944044072) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 140751650029648) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445854497302812229816) (lf 1153025969620500522) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112241189) (lf 10200924184) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 9150485886046581620800) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 6789203534629336137736) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 8707800059272789360708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 13691617356) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898653896) (lf 1071972719321268238) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796814) (lf 801732003874881574) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 131955623329876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 1062965521945559082) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028069) (lf 140753327358060) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 8412670172896167502018) (lf 1117009267364134996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 8559928836122088685576) (lf 1990885) (lf 1990885)) (node (lf 1135045111048913082) (lf 1044939578966605886) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 102815948431499) (lf 918817891967893528) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285802504266) (lf 8855355999663247949896) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835915977) (lf 140746615652360) (lf 136904835915977) (lf 136904835915977)) (lf 3227925))) (node (node (node (lf 79791760605869319544422404) (lf 3473755) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015642841255) (lf 16643981358) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 14966718624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 97868347342898) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295441557) (lf 3441023) (lf 14295441557) (lf 14295441557)) (node (lf 4362592311) (lf 123151745138728) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 122609506582608) (lf 2056403) (lf 2056403)) (node (lf 974903) (lf 140749300858916) (lf 974903) (lf 974903))) (node (node (lf 303139) (lf 1135014320695902262) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 927853678659469358) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1098966279136378888) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609606910172) (lf 7010591508201761865778) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15906218149) (lf 8264961083723387158552) (lf 15906218149) (lf 15906218149)) (node (lf 12322920481182758518798) (lf 9298239989218691383372) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040960235) (lf 1153051256106614792) (lf 16040960235) (lf 16040960235)) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 11289920815357227327522) (lf 8855355973274968883224) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750412361) (lf 950360685572194312) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 1044931880103510030) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023593) (lf 138550948364346) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023635) (lf 1004400584444756004) (lf 2023635) (lf 2023635)) (node (lf 9445818464107209818288) (lf 1071957877122252856) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10330573011789929414664) (lf 376867) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691323553) (lf 1008916274136809512) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353229) (lf 17181696060) (lf 16980353229) (lf 16980353229)) (node (lf 141303956299961) (lf 7674701309857208188966) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88859811120685952419553314) (lf 1008922877850550356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912455598217) (lf 9298023806540972556346) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1153012773199069192) (lf 7449944167) (lf 7449944167)) (node (lf 1157563659344150720) (lf 140753326932028) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 16443138197) (lf 13690830888) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573325) (lf 122606285078542) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211051) (lf 765702107344224292) (lf 7584211051) (lf 7584211051))) (node (node (lf 113259295359110) (lf 3539313) (lf 113259295359110) (lf 113259295359110)) (node (lf 1531963) (lf 113263388508236) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 116010289283114) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867093) (lf 140750643003460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119309428007049) (lf 13691805772) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 900819992575541302) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 140753059340392) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2056315) (lf 855785096081817656) (lf 2056315) (lf 2056315))) (node (node (lf 31338833158153) (lf 109961363914776) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 8855355995265201438784) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 828737102253850632) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 1153055658179723332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 16107536496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 950352989795991572) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 1044926383753330726) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 3506553) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126002723126591642) (lf 136354475212896) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007709) (lf 140751649718314) (lf 1007709) (lf 1007709)) (node (lf 16712114405) (lf 792724804888477732) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797013) (lf 116553870016547) (lf 10805797013) (lf 10805797013)) (node (lf 8412670172895966150788) (lf 900819985864507438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 738678308946083848) (lf 1990887) (lf 1990887)) (node (lf 68727732019261) (lf 140750643134532) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1053936882281627786) (lf 1116976278524985368) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906480331) (lf 8855392028460266979400) (lf 15906480331) (lf 15906480331)) (node (lf 136905372803273) (lf 1153025967338799112) (lf 136905372803273) (lf 136905372803273)) (lf 3408153))) (node (node (node (lf 900803497552822404) (lf 3440993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135801968418983) (lf 109963377180726) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 116011228725310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 107763951992900) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295408773) (lf 10200834072) (lf 14295408773) (lf 14295408773)) (node (lf 4228309039) (lf 864791188308672552) (lf 4228309039) (lf 4228309039)) (node (lf 2056347) (lf 129757338796140) (lf 2056347) (lf 2056347)) (node (lf 16577880247) (lf 140748494700580) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 954870336271843392) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 954876376337989678) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 792723703497785352) (lf 7315693605) (lf 7315693605)) (node (lf 210014909153342) (lf 855785088431390776) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 61026049810471) (lf 7379535382582227583000) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 9150593980134220103758) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846282987) (lf 765699907113009166) (lf 16846282987) (lf 16846282987)) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 61026049777679) (lf 7379562404179991855128) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 9298276037806919712880) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 1044923084010487822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812062219) (lf 3162467) (lf 1812062219) (lf 1812062219)) (node (lf 9076626847213796245654) (lf 131953610063926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679959) (lf 129756533358700) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 134152231059572) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893331) (lf 837753097467224088) (lf 10268893331) (lf 10268893331)) (node (lf 12886466742) (lf 1135007169977434152) (lf 12886466742) (lf 12886466742)) (node (lf 8389402717) (lf 17181696176) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 8707908128071660404772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315073083908046852) (lf 1008916280780783688) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 99135164195684672269221896) (lf 1117009263874179118) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 8707601867903835865096) (lf 16443580645) (lf 16443580645)) (node (lf 141304224751841) (lf 1153035866164822072) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1597587) (lf 3326269) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 8855392002071987912728) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 950373879711924232) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 7674701296663068655630) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112161729888388) (lf 3342701) (lf 112161729888388) (lf 112161729888388)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 1062972118612672548) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 130852622024764) (lf 7852679219) (lf 7852679219))) (node (node (lf 84122774184073) (lf 12214362166) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197695649) (lf 1008918473160097832) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 1071979319612260414) (lf 1843297) (lf 1843297)) (node (lf 136905641107641) (lf 936845490925469738) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100066766635142) (lf 1135030264486920288) (lf 100066766635142) (lf 100066766635142)) (node (lf 119311039013001) (lf 8855355991966666555450) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 96766150541320) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 1153029269497610302) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (node (lf 101167016476820) (lf 16643981352) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085556937) (lf 116010289053710) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449960495) (lf 936838893184614436) (lf 7449960495) (lf 7449960495))) (node (node (lf 149538950201352) (lf 3195253) (lf 149538950201352) (lf 149538950201352)) (node (lf 34638576115755) (lf 138552156323916) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 116009885728810) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781798484) (lf 140751448309840) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7969822190145161576584) (lf 15033983072) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681079912863791333380) (lf 954873083708735560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 140753462091886) (lf 876645) (lf 876645)) (node (lf 1007723) (lf 140749837828152) (lf 1007723) (lf 1007723))) (node (node (lf 10920940896786378440712) (lf 131951596797976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 9298086860234290741312) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 8707691939896383438856) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162383) (lf 9003083092232709718120) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 12885426222) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 140751649538068) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 801734202898137130) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220755) (lf 3391869) (lf 1220755) (lf 1220755)) (node (lf 173731159187514) (lf 105564659515432) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810635) (lf 122607895969848) (lf 1810635) (lf 1810635)) (node (lf 16443547861) (lf 8707610890496253411364) (lf 16443547861) (lf 16443547861))) (node (node (lf 1810593) (lf 123156846370912) (lf 1810593) (lf 1810593)) (node (lf 98531217785703672605851654) (lf 927847081589604398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 87970057519112) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 1062977067220303976) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 130304007577771) (lf 1116987275789402136) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906611405) (lf 9298276015816687157320) (lf 15906611405) (lf 15906611405)) (node (lf 1117024664621465800) (lf 8707800026287440527368) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1106053) (lf 1106053)) (node (lf 12886352044) (lf 9298023787849274884120) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125265038) (lf 1004392885984198664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722662989) (lf 792727002435371022) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1171595) (lf 3309923) (lf 1171595) (lf 1171595)) (node (lf 35737953558569) (lf 109963645616186) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104419557378146326) (lf 17181179987) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303419314385) (lf 1044932980823097394) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 900827138058944536) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 1135009369000722472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 1004407182856798264) (lf 15101305045) (lf 15101305045)) (node (lf 113643491687329514818043960) (lf 855780697364217894) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11611185285) (lf 1135017070347386952) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147973) (lf 7379535399074901999670) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 792724803009429512) (lf 15906676933) (lf 15906676933)) (node (lf 141304224555201) (lf 140750239547452) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 133603213598867) (lf 9298275989428408090648) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223437) (lf 1062965519663857672) (lf 6510223437) (lf 6510223437)) (node (lf 139104127393965) (lf 855771900063236116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5301985295) (lf 3342703) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184567) (lf 112163608428616) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 950352991003951142) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 936853186835775550) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954912905) (lf 13087752250) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027620231119008) (lf 1117005965339246632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 193520556802128) (lf 1062972120760156228) (lf 193520556802128) (lf 193520556802128)) (node (lf 136904835801273) (lf 1153022671085568042) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1035927981061849222) (lf 1135043458626453624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 9150593969139103825978) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1062946278210371592) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 1153035866567475262) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 1006706695) (lf 1006706695)) (node (lf 134152767963284) (lf 12483657786) (lf 134152767963284) (lf 134152767963284)) (node (lf 1080978823360118984) (lf 1004407180038225934) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192058063) (lf 1098968479770247204) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 3342709) (lf 3422724115) (lf 3422724115)) (node (lf 105015911211163) (lf 136353267253326) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 950373881993625642) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576213) (lf 140753058922600) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959644171) (lf 16644333688) (lf 3959644171) (lf 3959644171)) (node (lf 125908377215173) (lf 1117005968829251662) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 6124958618387998687240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980598971) (lf 17181311036) (lf 16980598971) (lf 16980598971))) (node (node (lf 10994736881380318601250) (lf 819738698689347608) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100344827939109294114947140) (lf 9150666030031676768320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 882780298319200264) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490065))) (node (node (node (lf 4899151881) (lf 3539287) (lf 4899151881) (lf 4899151881)) (node (lf 135802505339063) (lf 14227767342) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 116009618112550) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 1044928582776586282) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295441557) (lf 3359103) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244527) (lf 109955994992680) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056415) (lf 116011631509572) (lf 2056415) (lf 2056415)) (node (lf 8121147447) (lf 855780697230000164) (lf 8121147447) (lf 8121147447))) (node (node (lf 15101075617) (lf 109962102112302) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 1135012667535654958) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 1044923083607834632) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 140753327489132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11879686309) (lf 1008889885857529880) (lf 11879686309) (lf 11879686309)) (node (lf 12322920481182758551622) (lf 9298086866831360507980) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315742763) (lf 8707908112678497615880) (lf 7315742763) (lf 7315742763)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 131954281685164) (lf 8855337958876459368472) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750412365) (lf 122607358771208) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 96766553194510) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10403045515) (lf 3228009) (lf 10403045515) (lf 10403045515)) (node (lf 66524279136297) (lf 123157785346106) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 1004396186398179364) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014928) (lf 936849888300892216) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759301641) (lf 1409187) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115691389105) (lf 1008911876090232872) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 122608297689148) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 8560118003799113007142) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724216359) (lf 1117004870861127756) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 8265060179407863906358) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845)) (node (lf 141303419248833) (lf 1044949469739221052) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 16443187379) (lf 12482723880) (lf 16443187379) (lf 16443187379)) (node (lf 7583965257) (lf 140746615840776) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 140747420958740) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113259295359110) (lf 3457393) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622809) (lf 131954818023496) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1071979318001647654) (lf 5973385241) (lf 5973385241)) (node (lf 2007157) (lf 1098982773421408318) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 13087801408) (lf 101715631349897) (lf 101715631349897)) (node (lf 581699) (lf 1135043453861691432) (lf 581699) (lf 581699)) (node (lf 141302345441441) (lf 140752455336016) (lf 141302345441441) (lf 141302345441441)) (node (lf 9187586568371679461560) (lf 7674728333653995716650) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 31338833174537) (lf 100065759117336) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 9298059838636526469184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 7231925392399170682888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 8781587035567761784900) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 34638441930791) (lf 13825835086) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 1071979316391034894) (lf 696403) (lf 696403)) (node (lf 131957436268750) (lf 828753601639153702) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 136353669906516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711884953) (lf 1071972721200316458) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028053) (lf 1099009161700474990) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1532059) (lf 16913031292) (lf 1532059) (lf 1532059)) (node (lf 7822338331541218279556) (lf 1135023665873649748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1152999579059339272) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 1062953977476120638) (lf 2072701) (lf 2072701))) (node (node (lf 129205167038635) (lf 954846689523728408) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124504285802504260) (lf 8855365006862502707272) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136905372803301) (lf 7231979435594699227144) (lf 136905372803301) (lf 136905372803301)) (lf 3277077))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015642841239) (lf 16912449582) (lf 105015642841239) (lf 105015642841239)) (node (lf 8117540287063797563540) (lf 116010826072120) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 101166882226232) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 4362592303) (lf 131948911902760) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 127557510234216) (lf 1728667) (lf 1728667)) (node (lf 16712130803) (lf 8560118002699601379364) (lf 16712130803) (lf 16712130803))) (node (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 1008918473160097838) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 140748226887688) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703836) (lf 140749434224690) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1062946280693907620) (lf 9150404799263056248856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967755) (lf 9298276018015710412876) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 1153052355618258952) (lf 16846266603) (lf 16846266603)) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 11289920815357025861650) (lf 9150503878454858579992) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436465225) (lf 1004403881100640264) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873069) (lf 1071953477867782158) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1417355) (lf 3195245) (lf 1417355) (lf 1417355)) (node (lf 66524816023577) (lf 109964048269376) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 1004403882979688484) (lf 1728663) (lf 1728663)) (node (lf 9445818464106941382832) (lf 140749837697080) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330573028832560988180) (lf 548910) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197744817) (lf 1080973869248479272) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810637) (lf 1004410481794383934) (lf 1810637) (lf 1810637)) (node (lf 136905775456441) (lf 1153025969352065062) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811084653856798556166) (lf 1117009268907638868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906181) (lf 7822320309438543102010) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 6789167505832317108232) (lf 7047274535) (lf 7047274535)) (node (lf 1157563658807279808) (lf 140753461166140) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 12416491669) (lf 13825065000) (lf 12416491669) (lf 12416491669)) (node (lf 132505178595533) (lf 1004392886386851854) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 96768030408740) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435940873) (lf 3359091) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399027) (lf 116561923440716) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 122607359049770) (lf 8120901705) (lf 8120901705)) (node (lf 66528306045013) (lf 1044949473497514064) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 6789122479188201341064) (lf 13825761358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 927841590339813430) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 140753059438696) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1024123) (lf 936849889374634040) (lf 1024123) (lf 1024123))) (node (node (lf 57728185999397) (lf 112160387203096) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 9150503900445091135552) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 7010591485112017682440) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 1153049061915164752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 93696104703966975552176150) (lf 16644407416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 116010289102868) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 1062940782262845478) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678052057092) (lf 3539321) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 138553498501216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007691) (lf 140752455024682) (lf 1007691) (lf 1007691)) (node (lf 16712114389) (lf 6789149506826970382372) (lf 16712114389) (lf 16712114389))) (node (node (lf 1319067) (lf 123158389325864) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 918834384642424878) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 747685508200841224) (lf 1892547) (lf 1892547)) (node (lf 68727329366077) (lf 1044949474571255888) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8633913990596238000266) (lf 1134990677302902808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 8855446071655795523656) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 7674728314962298044424) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424537))) (node (node (node (lf 109960357789828) (lf 3473761) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802505322663) (lf 112162400469046) (lf 135802505322663) (lf 135802505322663)) (node (lf 729159) (lf 122608298491966) (lf 729159) (lf 729159)) (node (lf 141303419363505) (lf 114361021759568) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 106115691405495) (lf 900819985864507432) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 130856850423918) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781943) (lf 1153025969217847332) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1008919572671741998) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 6789140484234552836104) (lf 7852564549) (lf 7852564549)) (node (lf 210014909087806) (lf 936849882932019256) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 34637770743823) (lf 7527109335172172431384) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 9298167932724164952142) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 96767761825806) (lf 16040943819) (lf 16040943819)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p32877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131c25641ad8b5605fc12c8d8302ea309c614818d0ade15f42c085831bce37ac6ef86af067215b430f85e10bc61c5c807827b00c606b2802c57d0c29233e03281ac8f730124802473b8f72233a399c733092e1cea44bc8d1112d418e0ad8159005141860bc87f30ffa067c00281d08f4f1ff43d3881f05d1417e40087ad01751eee3dd87fca0bb158c32947a58f4a003282dc5a50cee194a82cc17704aa087282bc6af1bd541564688822a0a7180c27f48cd91a22282404c33906bb0f941ae434b866a15fc233834a8fc7238440447c182461ed63e087e28d8f1b1c06f87b5119941462f6859d0c2a153c44e88e1110d1dc63b884e90ef1413e19c835c8f63228c3d8882505d141362d285e0a09720fc465c8ad119541260448d532087017c0d5503d834e06a400c855b03c140ee0d490338b56379212cc2591b55229e3dc88a6984b23843f947f78b4a1c842f047ad8f5a1fda448c54f0f7222425aac65d0ca5231e31888998bee17e427f47d98bea194a172c56d005206942b680290dfe043c144425983de05f4820903d1ab616546f581ef04b240c42c583b1118e40cc6e18de50e0e15bc2a881931b46410c6ef8035066a05f40d481ab009a017c6a9808905ca1f646ec82751b72033c353800d0d8a22643d242e584a240f46ad85951bd607bc12c90310b160ec446390331b863794383856f20860b946ec827516a9064e0be8c25032615442a9903aa08707bc0be817902f6368c6dc8c25032615442a981a90442076a612c00f002206ac2ad81dc8fb30b046e842e5a07a07bc8188ddf0fb237ac8198dc302fa010c0c9858b0b2237946f3870705ca37425aacdb90d4e1a9436288091133238446242e59ab6119c2bf8dc3061a1d7c36488c90f5a208c17247d9a07a356c0f790331b8608ec6dc8dd1019e0afc129830d04361f0e40487bb8f4e207c17047a98bf60772352c0cf043511ee0ab82d886ff05f40c9425984b237ac12dc59503de05f482042599b2a07bc0be87d904b2410c6f2425983de40cc6e182571bb2374412c875f1bce37b418f889884b307bc8198dc30372167c3838573207a356c3d485cb06ea231c36488c50f4e07bc8198dc30e0e15cc81e8d5b0372167c3d485cb06ea231c36488cb0f6220fc2e3825b04b2095c35b9049079a0dfc6ef43cd8672012c2cb835886ff40f46ad8375118e07bc8198dc30e0e15cc35b8c25184e0cd419f803506fe0ddc1a5848f10d221ac3e187bb10f223d423d8b550d4a379c1e6852916ae37b43c38b528d4b221c32e859f0ae605dc2c886330bd6153c352877c96ab07bc5aa447b88fa11ec28085190a1e13242958c04a09340f46ad83c72092377c19a8035069541260f790331b86095c6ec903d184e0ce4025859706b6145c23c84c9098a19746f6831f0f41231e23284671bbe208619c804b0b2e0d6a3d4c1ef2066370c3838573207a356c44a87a91042227c46386c90d861194233854d1bbe0ce4025859706ba0f1c82486191bcd41266e882e9061637b444cc68b04251f666ca81ef2066370c8188ddf0afe411c6f287071b8606e42cf82110cba171c44c87b1103a0a94185820e8f6b1ed43ec504783de41160be90438b1641060218192a07f23843fe480b8fea238c405503d82c635b281dc1ab0032077281cc4c7206f146c23c503591a220f2819c17d2062377c81980110056011c6ad8233048236e46f58dd102f6033c353846701be1f4c3d38809043e0af416281d91b4540ce8188ddf02fa064c11f82330482154c2b785911ab636e46f58dd11bce033c233817b0d4e1d7c36388c50f4e202410f82bd058a076c6d1503182fa012c2cb8192a05f084c816c31d1ad940ae450902991a21faa813c05f01652fae2be80330319222e3d6888b0a9d2f5e3fe88e1113918e628784c50a7918d631a85530c7102ee0bc805303f6067a05cc0b9003202ea5e8cbeb17a22f5420d8bd697a310c42128bd0a04b0a74149829f139d27c614b82a113e12fae21b842b083e2faa811c0510b3e067a810c18f01ee093a80fc09d09fd40762d885f50cb5405e3768711109b0c5446b88d9105d1efe80b8a3b157216fc55b47bd91b623743de87bf109a1f841c4848b0241406e45c884ca03326f44e385bd1391405e80b8a470b7a291280bc5c10b862b822f4c68f0bcf17a42a885e6a02b1a5410a50138a46133c3c8853ea023148c21e83bd08153fbe2928feea01f0e7c1c784ac99e333c467784aca01b180c0ee500b860e328a804c5fd0ca1401e16e83b78ea61d442b643b1876e12541d85005867211cc2c9835c8bfb17fc2fe84fea0070efc27f85fd0821400626a81449fff26d405789c09ffb054c0aa80289ff713540a34ff990f6173e47488628b9b173c2a285cc9fef23a443d4ff587760f4242fc7bf10bd3fce246877c9fe3148c2208fef86d2103a7f6c3690a4611042054feb8e9e1dda7f4c3bd07d13f9e15c8a469fcb363c6d281b91b59196630081e08caf19642ad865685af0ac426b8146829307640ee81570c06181427f413f8292126409f42d585ae13f416a4fe38bde18527f0c59d0be6192a7efc6210c5a15b27eec4c305321c327edc4b10a0614b27ecc505085e14ba7ebc505085e0f427eac4391fa712f42984fd18a0a10bc7e7c4bd0a510246048809509fd3f360bc82010582073a7e5c1750315) (ReplayFast.packedGroup 6 0x88416a50cb8e860b7c3b250c984420b62863c4d702854316321877ea187135c82a50c182da14540b45061896e115c8305041a082091a40bc837102d42fe7ed8311217b220485dc883106542e626985dd0e7141e683c8862a16f041c08480288f2b148c2678794a16b21e4859c8f111dd42c611082ab050942be37a82f50ef942b60768168a1570cc4391832aa15303bc0b4479582de1e52853c4bd0a5942963be90a391de23c44158310a143141c1e1908711ce1204474909f90f614b2071c0eb01c600a2817c523205d427629185150a7d426e1b483b4a13323a447347958a2a1e5429f50978716425643188e91091424e22b84b108da42367fc8fdaa10f1cfc1e190838efa239c83cc8e911e54186236811f0fbb218c47487dca05f133c81750578eca14b47fbcff711cd41560858142a077088414250338d961b542b6502f8a261e1c29f4fed8e1a3f36440888311b937ae478882a87871cfc3b2415b82b60f0c27f46398a4618e20c5c0370315368e263851b08ed365628b834d08ed356e14f84c30245354e39f877e98530f047f64c278b6a16cc25648cf8c02194a3fec17f0b6a233a3f5c5670ab601640d547e191ba0f7644187e086bb1f8c3f342cb8b0a17820efc5870bc1076e2c28632831b010401440858bf6024c0f681de805736ac0c1818d059641e46d18dd1010a379c6ad802b0fce23841ee81db1bd217cc830835d1b29076e0ed818d0cea40ba1eec0851bce356c165802b0fce23843fe81db031a060c12c8d8302ea30a46a980890fe6365413a8fcd033a37a42d88675035e195400d80650462102c2aa83dd0c6502166ad802b0fce23843fe81db030609646c181750bde1fac00c8085011e40ec0e847eb831a1fac82a87eb0bde356c01587e711c21ff40ed818d030609646c1817501121fcc0e88d95040609d46f485b1035e003c05347eb8bde09646c1857d1ab600ac3f588d11142076c0c68c268597356c0ed818d04b2360c0ba82bd0592368c01587e70fd6238446887fd11420b2c6f3857d0bde074c04280891aa640cc613c3c70c2e197481742cb83b60b246d182591b060af46ad802b0fce23843fe82cb059a06340ba8c2718520f9c6f581cd010a022482ad0331aa5356e0ed8d5b1b8609646c181b1037e36540d68de49bd730a461381db059a0b2c1f382c91b4606340c18deb0032023c81dcd53040607ec6f48d950b6209d40d74deba066354c1018deb0bea37a2819d083014d37ae10181fb1bd236542d886750ca52d0e82a87ea95cf134c25641db831a076c5188d5b1b86060c12c8d83036206fc81d8d9483b708846ec8dd103b635b41948dec83b7356c6e1830d031a060c5a182c11b4609646c18ae70362076c6ca855b1bd540b625581449bd7076400c81aa835b060c13a85ab035106762f98203011207420c6c1e51b4606746ca818d00be06b46e8435d80be06b2010c021016506b60d6802b0fce23843fe81830356069c2d8827506b91ffe2d59042835b356c6e1818304b2360c0df9033035506360ce8d9503ca368c6a9818d03fe080c3ff8dd8831b07946d18089033a365412c8d8302ea37440c681ad00561f9c47087fd03a217cc3ffcde90b624232015c2591b0605d401541ad84b2360c0ba8dd90582073440088d10fd606242be81f31bcd06366ad8dc304b2360c6e8819d1b2a06340f28da3030605d40df8de50b5642346ec830d0582073440087fd11a223843f5881f035a0b8c01b81f31bbe379c19c85890ebe415c2b6419d83ca368c6ad8dc3033a37aa3f9c05303f605d43f9819f0a8a15240c49085211d1fce0ba87f30fea238447187e70ffe06242a3908e9bd709646c181b102ea376412b8dd1210e23843f3802b831241ac0c3857d1bd600ac6f3419da05a07946d1819d1bd241dc6f6419d9ab6370c12c8d83036205d42f981fd0b4641840ce88e10fea1f9c47187ff03a2000c0d6502da05a094418350918136100c824c0b3104b017425645eb915a20920c6c1e51b46356c6e182591b0605d42f581f31bce37442be818d1b2a06c40c487e711c21fcc3fe90491bb241846f4902d184e30a418282cb1ada059c2fe508f811207ec0e8506183fa168c83050778cfe0c7c10a504984ae41da0c6cd5b1b8609646c18dd103e6379c2be85eb0ab607946d1817520920634001908d1bb20c3416087bb03a542360c18275035141266e885eb04b2360c0ba87e711c21ff482481d3057a3f32824c55b030641227e6c5eb04b2360c0ba81d30582376413a8fcc835b356c6e182591b0605d40c681870aee06c46f281ad1b29422e3eb88ad0fd9422604c81dca10f1fcc3fe9076a10b40fc3f35083801e02ca420c8771081420661287e6a0ff05d40c643e787ba0f9c27f507d836a365283dc59f0b9541e604981d8a0ef07e416081cf039a152400281a2a0eb169c2b65071862e0852834c65f20d1356e6d582351ab6374411b8deb04b2360c0ba8581006606343f588d1114237b483a865d0cfe1a2c83850759b5637b41928214a0a3197c828507386da00a2838cde91bce1d7c834506f866a119c1a4506d89aa17927e6c1830ab6158c0d7801b04610d766f48dd90be63f32015c58d04b2360c01580370066377c6ad833908e60d72835c1750b020622834c5ed0c29419e3f588d110460b82832c65d0c61403e32e85e084f7)) (q (ReplayFast.packedGroup 6 0x21b241dc8e310751fa647187e8911b238c44f4855917221523e6c8b90f991ede46c87b68ff723643fd488991b2235a439c8e910e52116474884490a723a4429487591e221d2435c8f110d520a641488ae90ef20a444d48439052210a3e2c8770f8905464568150903b22b440e47d7915a1f5a438c8e110e10d9e47083668f4b23843d2488791c222a23e3c8e10f8d1aa646186a890eb22fc354487391821aa22a7c88d0a9d21c6443854e90df223c2a7486d9112153a270c87509c121ae43884e0908b21cc270448f90da123a3f2c86f091d1ede435848e86cf21141b341518fca0542006c7b700191ebe3d7800c8f571eac00651cf8b3e06860bb81a0a1bf131c28b90de9fbb1bbc7ee519589ae46528a2c16d2289430e15890c29b4711746d1510f8a46443a1a5c035069506760bc819ca1130604844504382fe410a806c181201919660c0865886ab0ce41aa435b86720d6a35ac4610d69035623180d4835f05fc0d741d9830207622a0c5230a8114fe291853e8a7b148c29e453b8a4614ea0d5c17f035506a60bf81a8834f05fc0d3447d88ba11f223bc45d08ed0f1619e83c486af0ce41ab435986720d62205c5250815150e291854283c306040f041dd83020772206c525081910262928408881f149420744118a4a10426dcc02b1b7108c60c1823085af042c16b51b3899a46ca042c18101091ffe0bf87fe8327078c0c951cd8052038c0838140a31710ac8c54d8384b2360a8e5c5070a591dbe29086d90ede1cca23cc4c90a36117407d8478a3930d041c351c7885a18447e044798dbe11e28e2c105238712f409190ef1f9d470625e8fdb0f831f0444247798f0a148436c91690ee61de48d351bfa24e1c328dec03900f546ee2c386e90aba1782440c881110623743768710a28f146c22e80fb228d1de631186e30ef146e62928369095946de1cb84aca36b119c68051b38a461444223853c919b185c41ec8cd1079215e4418856906f20dc47550f98a4643e28c3c10b0289429e0cb8f1a8fbf429c440887d1106236446e87df230d1c3e89b870ea30f130c15080730b86461a8d8c2970dde1c328c1c41d230546be36c8734a35b43b409151ab9bd60c528d4c0d721c1469e3a6874b0ad9469627591a389fa1dda425c8d910954686877811a8c37188c30d519f8982048a8bbc51322ed461e8c381228c37186c2b6519d8a46144c3c5853ea3371c4446988ef91e223bc3be480d91a220328cccfcd0e21020e37d86d90105465e3a482f90dea1df28cac6fb05621ce28c9c6d9056e1cca8c8c297231f1bbc388518d8c121dd28c5c5c300e20d041c550d78996435a423c859108d11ae22b846a88eb11d486f834f0c6546260388db2a30f12343885185853a0c528c1c3610711460642c87c8a2ff19b445ac8d711b222d2879c4c921e51ece00688770f65435e37290d6a2fb01b4091517b8386362a8bcc45701ae11b28b6c4a90281219e388864122da236a41bc88310cd1f4641b87d090b323c442c51758e9e1b643b949e180da01c44f047a98dda45d2092c1810f51046e0928483023545de3c59120a2bf0bf48af51758c8619ac3c09173a16622c28b8c811105543ce22e90f2a2df120c2408260a1bf117486f4d9588ba36528b6c66b116f22e445b516b893212ac39a51698df2174439851678b7e1c428b2c2f7062943ce36b90f2a2c720ac18a50d788ba146486b4fe59e26070c7f2516185ee292a8afc19704c145762218fee900f22e440348e7820a097c0dd812285070a0c473515ba13220b28a6c4c32299456689b870c81d303f407451578952129c1425155849e099412651538e9e4322891c45d0a36448a889c5070e7e444a8a8c525229f02e46245041a082092c2ca824690c7142c431514d823e1f84386428391d22352140c28109560a0a431c73f0dda115c25a86bd10c543fe87f8708a29703bc08584cb0285452622b86bd08d9451e3728478a28b13448a1c10b055243f28a0cdeb062544fe37687490ef944f6376870ca2770884154824a90c711b4431886711d2220c46a88f311d644e6384877b0cbe1d8a89bc5cf11a944d63769086a26712ec82bc50720ad40e622e9038a263115c1a08468a25f00e4053481191e22042896c8d50e1942a628d90a8a25703b4894c1572235449e85988d290d323c4434848ea06f117481b512588ba448e07784cb08f14486291844b099a14ea88fc157060520d641b8834a177220416f90baa23b03b488dc52102d1446647b885d9172217288bc2b3027d4456377874905f2444e3be9111a16a14b2887c78f0a2614fa886c4bf0b7a1c42885c2ff065514a625c84330a51442623084fea20f16ac2f15105812200a2881c65719191dbe2e8876f22031d2c3b950ff89120e2287ec0ed028543ee37d8734a1f31444224853a8edf175c3b7856ca1ef122c08e476f8c361d343b750f5897210d429550f38a3211e2409c8d9102543c608f90ef90fa43b646c87dea1d718447e450e98df21bdc2b650e78a2a4382074c0e90051439629090e2a17742ec18850e38e9e1dca851c2f5214642ba6f5cdeb11dd2326361882311a22322870c45d08f1437e1a68474a1bb117423a50db8a421dca86cc8831101435e077847881070aac39a40818102003c04150d58a261dca869c2910629434631d866aa19f1b3436e856ca19b) (ReplayFast.packedGroup 6 0x46f248cc6870e651a163c486d9056a1ccc3b885dd0d0a18a4518808113c2474c217843516892456290917490e700fc827486d867a13fa3eec9e325321f7495589b314b6296453089151232297c22b85030d7a47cc376873f1fb644cc889887910f621f485985cf213222243bd846d0ec61c3438480d70af617b415081150b3a4b0c4348a4f06ee0afc2e4887310d94b0e528815705fe0a9c11082d90496091c3a892c18b2a1ba2955c9b314b61f744f1929914b2298452f8a4d0a060414457850308ae3f6c43c887b10fa42cc52f909911121af48f986ed0e7e1dec1e188690e1a1c242d082e1054215d41bb85c9112e208a87ad1c51f9a3f6a3eec7dd136523a603880c68fbb29444f19299255623a452d8a5914c2245c5298a5d0a061cfc21a806f21ea1e4c43c887d2166212c3ee8a4f25820bac18e91130efe292c244863b0c920e1c1c48a57068216e452a843f0d3d4b060408a4b05f637723eec6fb055e0bfc11087dd01fe0a12957c0811b651f7637d82af255e40ec06b87350d6e1f7295fc8850fa2031a474ca5b14b2294c281843511d14aae528929925560abc37d8a5d257b1e4c85c52ab93c6296c5308a4d0dea4aac88952bb8a0614aa95cc49508114a66528816f25314ade290878922e94ad62dc866aa5671f7c51852b185f64312957c2af04424102956c73f0dea1df4955c2fd14954aa615085bf00da071a81dc499092e0bfc81d52a78aa60772952c77d05f6292a951c15722a54a860ab82ff22a54a7e11b82d8a5334a6452c529d850209240c982d4a53326cc94c8a5aa5370f7409151398e7e1bb489c52999fb622143e8843914622d4e03680c891d328c403688e9149927968cb8a4c93c727944f184bd16a5279625b84b113c94a5e03688e8a52b41fc949c8430fe14a467ae84671c694a3e2c7835890af215c47c5137a26e1c22946c88b10454a2e2c98354a51343642965287821201fa942c4a707694a0e1b48408a503137c1ea527f9112212c8c552438c22490c1e7527da1b214ba93dc3bb10d549e624b84ab028149de0228356a4eb12ac0a152738b260d6a642c361207931be6358c6f036a3212938c5030962109c1a091eaa13f427c236526f8a42468e8d1911aa4db170c8c8526b8a3e49a67fe8168a4cf170c5184fe9887e3fa287fc0710b8643fa932c6f523c9434605490d10821498e35b90e4a4c3165c827525f9d7e396c0da8e46a4bb217443f525b882e40f292bc0ed24ad496608491cca4af0adc09f5097867e1adc86e446b8682142484b846aa4ab45642365253808a0d62928c469106e1d8a90bd21711ed493e1f791190ef5493624691c2a497110c905524988961454266853c8fbb1f7423652478912212c1c350f787160e2423390f6a48b0f54921c4df0ec549061218168a423130435b847d067e0e2c9088386a47f149c0b9523d889605ca91dc03f00f948be0ab874f245d48e636c8732a46f015403e52358e7e489e3769226a46723d408287b6a46302bc7104fbb88ca0d048fe8fbaa45f1dd43b984ff0b1a17e431951798d6e45e2916c60907ad48ae39f877aa453123438652278c821dea912c6fd044a1ad2911c4df0ef5488604880a6a43f13148a348d9898a236290ec56d24370efc3268408a43317b42b885c90c2e22364468894a42f21741f95215a3fa3ee2909c73f0dda1dea3f0d2050fc2463a84ac03b00f9088e1c5909508d104360868222a423122c3838122a41f00e4053801900f94836376877ca3531adc8d444058bfa10141e2518f8532463a905c369081548262639146a2d345a48d38772a40f1cfc3b15205820a0a6409152038dda444a900c36107e147fe2e3886d90da22528fec03f06ad47ee2de90fe91af043c46b51f9899e1e4429d51f7899e1e1c29d51f5a09e163c2c98776a3e7140c35e8fdb1ff33fe423451f188d6427e2e7909ea3df44641f751ed87ea44643bf51eb88d6173c43d852a90bf217c45d51e981f61ba28f3c6ed23cb1cfc3be51e38c2219a28f0c5b90e6d088e11180d4a3bf164c1ac512d877a1022830c4b70d7a142c23690610b9e123489651dd899e476e28a853ca3b30eec1f851d78aee3f2a8eac5b1035d21be23e83cd049d1ece3d9886ea3a700ac12c824886f30de443451d18b120d623eec7dd0239462e8c58708a2bf16f41c55069911241a48af833f0d6e11f28e2c6bd1fb9445609190ed2229462e2448384a2bf16f4389511590fa14c2849c8790a61423e3a782d8a0d3212c44485bd070a1224388503d87760fba811c2210501400e32182fd0f012fae2c4835493e31bec39b48f186d20eb2474c2952389239e01d803f08ed238e08788e180b612b246cc50f0a75235e086802891a30f3c1f7885910a1230e14a88e688eb117423a476f8f0a1dba3dec4c10f7905260c08148918312cc8c548bf8dea457a45cc503212522be25d9114915b1494801418b8b06062a454c1812079227e2b89068913705dc84746a5853a27c20bdc17b0d49223e0dd9022910705d45f5419b82ee066a10ec17b0439087e0bd821e843705ec10d419f82ee067a0d1c177034507460bc81d0839b05e40e641d382f2074a0e7c179039d0d1e19a834686930cd41a4418982ea0622236c45708d911a622b8468830f05d40c347cf91061f3a427c883109d1eae46887aa8fab23443ea486d91c6))) (q (q (ReplayFast.packedGroup 6 0x337e2ce85c89863017c99040bd817a07946184ca180a6081c9d74c31994202f461887e7207e4ed42928cdf1996402c693819d0172313a805c52519e3195c33f8d2c99bf328461887e7207e14943f9820d063a0c7c05c910319be067462d47f3a0160c1a05ecca1274214949dc81f7197e33c43f38c25207e1fcc67f819d1892023c05e805f009a32cc0fe93ae8fe7149480e8cb30fe6453a9dcd3b5194207b467e857d03121f9c3f18ced2772341c9db8a38a7730c2c183830504a20af41648ce302f631840b18c74a76f0c8463a53b589e213bc1758d3905b24ece1108d4394660bf451a4d39946e34be17d8a329a070be451a4cf182ea128425184a50926062c0c3906b19e200cc68183e50f723182632c20d0f3130c60ba818b030e062401780330aee16042be8d3903e630c46328d431a5e11cc9b44d3983e634e29d7c5a3033d4eae292866f0cad402e9ce830499434e849d593b3192e14949d78ca10172402c61f939d060a328c16081ff14c94ece29193b302e631b2805c4f109de402c18382db260d4ece6368c9b065232b29d8c65d26e14ebe076816b27214eae9d093aaa75b14949cc53ab83ca326a9ccc60127314ea629286010b4a196a9d3c67d0cad4e9604c8658a74307a49d053a385561e729d0c1f503de33f4675939309de138c9d0823b0eee340c3af8a48a74333ac27884ef05ba338c1628a36a73b13c4277939ca73f1ce439a85d1219d4aee25892baa73b088416e539b8dea12c488953998b62196a9cbc52501714e5643b87f8a72707a40f78cbea72313c42718168a71f197432b538d8b62410a9c5c5250132017c05e5385a70a339a9c4c4d10a7d4e1e26b8738a70b33e40df8c9aa7070bec5275381838236929bfc02f1f954df6032805f081542262fd81e721114dee8158616a6f319243bf537786c210741f853758c8a10841f9537389a205c40a153718bea18c29b7c4c90a321b5c86e536d8c9e0dbc204536b86be18ec20853698746162401f835aa6cf05b49245365897214c2828c57120a14ac63a492b0a4ff12fc2de927e87df1084320847f0ef61204244852b24ba0fba23fc8f711f2217486c83ef08fe14aa997c09303c1416635390589e2f00fc2c483a306b13b96376932e9b2f03bc23b4d859b2e3bdc77281b71b09365e78b81b1037a365a78bcdc503663c5a76ec8b710fd3a3e2c785930ee1363e74781c1036a363a747cedd1af939566b78e5d03663922720ce411caa06d47475363849e4d860688230a6bf07e40e74eed836a3bb204bc09701654d760b58684a6b726942de8986825f04bc03d53598b220dfa9abc1b51ddd3cd61628f34a6ab1f44442535382e2443a975d2eb0e213b760dd8edca6a312ec2df91990a594d3e28784c50a7d4d362d38700a69710bc21c8a1ca69312ec29653478a0a14aa9a2c505085a14aa9a1c4bd086a01bc29890ef24094d0643e8fd0a67f1a841ff8698a353157c2b28654a29b146c86e50df911243b48d44d95898e437c6ca86b701ae453299ec51b26114cee283852aa673130c08f51a9898646a47ee50978a1a425a99bc4df07dd46a68d4811ea12f1cfc30884c50a1e18e420983bb246a23cc4299099079e425c3b14857877619041ea88570ef54536377914ca66b3f7c3ba533389d213ac16d53318e7e4cbe38691270ef54cb61e08028a657131c6ca53298bf20f12993c4c707694c9606a8028a3df010402284768f0719241b083bb23de1e0a991c7430ec94c8604780b6a63f1d24966531d9cea39e41628e64a6371bd4889509f8a06427a98cd293068d3fb67f6852ca62f0ffc228531587760fca989c62b0ee94c463208780a61f041454451598d7a4562971c51125c5123e80d848e8e1f12d4387846ca61b18443a18766a61713342258542a2b34564234530982ae05a2972c6ef25c94c1e9838a6305f629e2983c2fd05f22992982c5bd0f51289625d8a24a60701248275301a24e1c4297fc4dd0a594bf63c092fba16a14aa97cc1051391289625a84c314494bde284846c87270e941c984aca5eb16a42d384ac9803140c2364a29945212f460052998b0e4a625a1c18916860ba2966d2cd0a5543c68788fd0a5e7041408f52f18dda4b926a4cd450ebe352241bc83707854bbe39f91bf0ef94bb638692eb9f9a14aa806c2d9201a0b52974c4450a8104960f68124a54f024c95352e783ae15b240bc81711f54b9625a92558d7a142c92a514d820a4532971c4490a814b86266853ea5bf3f7496ed127232d4b6e1c08ebca5b301bc1a08dd6a5af1bbc8df9196a5ab10e429740f986a203e46d152d3892a14ea968c87307594b3e3718770a57b229c30b42af855e1bec95e52cd91de21e2965c2a100da046a964c51d0c520fa2963c6bd0e194b1626985dd07594b0e008807c90870abc87d400d90860032955c6430f014a96321866aa53316143b8496990e220e2342ca5102de1a124b3c68d0a751f76273853a8d0b4a6452886850fb924663a482fb0ef922be3c686d9065a1dbe48c87708d0b22bc3428a5b14b24a8452f8a4f0dda1d247ed887921664a92342c6850edd22be4578a5a8edf259c5ac8969056a1dba457c9b314b2140c34292ab14be29344578a4ea2fb0a848be52ab94be293452e878d1fb6439443e86b711123f725a2c09303b91a163428a5c8fb720443ed49e380b2) (ReplayFast.packedGroup 6 0x7bc5e3c205035a02f4675938503d233c2102c1ad017a13c42778bc719d6304c1838ced19e2200c16c823327ae33fc10293f4982706b45e387bb017a13bc29184e30556304c3d0879d0cba18ac3bb8cfd0482090c9eb8c9b18c233fc2be88830bda30663f888a70c29304e0d68d07178f1eec05e852509de138c5e386570cea19ec33f877518260c1c3f9826b03c64fba609c52318260aa46a28173100631fa609c28d0f62304c6918cb50376402a609d3dd14ed2f1e5e38c131a4e200c9ee8c5298272f1c10a8c130d2234ec05e83070fe609ac0f18cb7036a32a2609cd47178f13c42778c1303ca1fcc16d88031a592dbe5b78649178d304e2928215017219743dd868b0d22079427884ef0fe60b6c4018d251996348c62785711fc630265eb819c970319045c0480398b231a4171c2fb14cd06b629281ad05c6200c10683232205200e17181ad054e02f427884ef19fe4f5c1198d0706364eda3d8c5b103510b8e0d682e30f4f31d41938d0685c714941068317064602e461e8c57041231fa0d6c1ad19d634741948c7a835b4e5c18587bb017a31040d68c49270a339c3d38cff100633e40e18c1700b2069c1718cbf03d633f43d8889e900706b43d38cff017a4e149cb8c4918820c2c3dd85ab03524e4c171c19d100617ac17182c1058a33b413a8ce28f4f06b46738c410f7602f42928657275a16c465f81a903564e7402c8c17038633e49ef93d3065a09d467182c5153906b662093970a4a083432b81ad0f4e07bc65447a7a72e31040d680bd0f76079418581ef192e1e9c60441ad817a1eec0f28525041a195c1858185181230cc0d68c13037e06f466993e304064e746868a651a460b149f48d0a982733143d3c7a7033906b605e8525041a195c61985ab035206ac9ce8059182606f466282031a1a299468782c5035a3422609cc13040634345328c23058a06b460c4c339a2206fc0de8d3b27b630ca604cc4b187e06fc0de8c5127b63022620d397017a1494659820d0cae310462281e318ae33d2622c0bd0a4a083432b8c410f76311462bc52514e619045364c458616315c65b8cd919ea07c46a085ef1136200c2f582e3191a0b0418e8d26988332ec6208c57196e07ec66c4c419882081c0fe8c44988331041018cb09977078c67a8d191882082465a831f197534661038c4b036230fa67accb71a2206c46544cb3a72e02f46248ce7196606e467c8cf5040e07ec67f93a9197d33d667380bd196606e467c87bb0a4a148c68c8cff0cae4f7c33c93d319ea2e042118b8a9a334e5c6248cb300a6339c05e938506161eec2d18d19033a07a465f4d199002200c3d685eb03460b8c1288257057a0c246764cf199da13c42778cbf05b60b04634ca8d18b30bdc68c4c4d9966305c0d98c9a8f7731343dd915098a735149fa4c4d8f761d5c05e85250946148c2528c69041a02e462681f318a61d7c62c8c5b0f3a1a443918c511896070c0df81b9181230fc620805903c608ec0d387f3050931a63dd82150a4a02e461e832918b51eee63487bb219233c4696832918fd33c66788c692192345c3dd84f109de079416d8a6505be299a678cc6921921eec29281e51996080c6788d26a72317b430b50c98f7631a4292939104124f74106865721914f7617b82fb05fa2a346a28a7aa7231eec63493dd1a8a4e449faca6727e70bd453153918a4a4e429eec5251a32299c9c8c20d0cae29b453986412193351c1948c8c9a330bc45324d0d8a4a0834532865714da29cc3208d19058233623ddcc6909e213bc86482db272233b46758cbf260e0b040448d0d039a4f343dd4d0d8eae148c15382ab0f3a34329d1c3ed1fc14e4667681ff197d432668387570a4643249c882a727454e469c880bca19302f4864939183d24e12864cd0718d21d5c29190c90f3a0c9c9ee9390a7db4f8c65a53dd98d213c42778235276f0b649838ceca19302f427884ef056a0adc39590c9047e08d49ea82d9115143269c88d498a4605ca686c2a71a8a34345324d4589e213bc8644d0d94ce0b7c68e4c698eae148c9db830727da0aac3ce8d07276e1fcc18393ed0eae148c155879d27ba0c1411082bd04a2079c6a48cad048634346a28c6911060d740bd53ef997632b40da8d3ea7db4edc3f98305060e08849f693ef048e078c63a53ef860e0c1411084a509460a1c3f981d7017a4fbc616c1e52709303e60781c3037a3292607cc2d037e303a9f8c03b00fd4fbe0c0875709de128c291849303224f74122879d244a4f9c39b53eda78a4fae0f48246a7d309d49f153e78b564f0a9efc5250cee195a9dbd3df063e4eda9c2cc9b19ce06c40de938519664f6c60b53e580b206aa9f1c1a9034e16ac02c8c2ca7c301640d353df9a0e0c7464953dd83c6341a9edc05927b316ac0d54d499a9234729ebd3d703ee4ea49d693d4a7af14949d5901d27ab326c67c81b519654f4e27784e326254f46321864115e52bde57b864916594f3e8408ca0a79b33ac1868ce6a7970b241824205840a33b29e4c2f505e229e29e3c79d19594f1629180ed02e54f0e0d5801f0ad94f060d28286a7170be4546420584120814624938b19654efe39b879ca77b01649ddc5b103554ee60ff808903a14ed602881a0a75f0e0c2e453a189de148c271879f0f421b643bb514f85660202805c52318fe308c687813702e5)) (q (ReplayFast.packedGroup 6 0x4f5473b5171862a45c412e4f7f9efe3a4a9f1ce830a723d82940c8b1116642cc429877d09ba4a029efc2f12356470a9eece7927af3d3c29c8f4aa7ab3cfc29c8f469e2714542628f12a79b130c14f87109eff3dfc29c8f8085070a0c3b1535b99b2132c8ef935aa4b3126492c53c9844e4f229e5c5530ab617929e4c10701a94f1e248849f028549d624b9274a78b042403353c3830605fc14353bf8a424ede27e8168a2db12548b653ad876a0ebc9d5c589209d4ea602a803900fd4e8666c851b09964d6c2c991ef06b14e760a98183046215a47fe539788ae14244224867a62a217c33547138dda219a385c70b09021c4a9c9c4290b7a11aa9c5c7812233446498a5385849e091c3578230925324944948028a70325544ab8028a6ef042403b8140a15b055c856535b81de40da916d22d24dd4cde17882df266d063688d80e703194d6628d815726a703ec0b4524f8dda1d24320924ea66f1bb428486bd210d4cc626684410a794cbe3088a5ca65b14341a09158a61b1adc96ec515098a03ec87052c982fe4f0a962c17f27cd48163769330a2fb130c8be47e189861f82202c4e7080911ae259846a8fef161c3fb412f807604ba8f9c1bf2701400e37a90029453289451448af856a22ba8c7c4b123e521d6261918e8d53130c902445988b221d21b3c4590d510cde19b8366a54f1cfc857503b854e40ea0c5c175031547ae258850323d531a62628c6898c705b463151f789a24d4a8f1c51323ed470e3a482f12419468e156810b26e5454632093370efd440e207840d06e24cb287ec87f116e19b213dc45d04f5432627f840581361012468c3bb11a1410612782470d5e1ba2805c339200b146c789c0fb08ed365e1dd937687df1d241f74d8f85be4c326a4ce7b061a39da6a2c78f269d35063c48d3b8db21dc2696c793066534a624b82869a4f13248a64d2585660caa691c0ed2185347e84c876290af106442b4cd98a36336268cc4c50a1e437268bc33919b1344e3aa84fe9a1f148407d86e5234534362928cf09a171bb498f4d098ca6104267fd35b134533f628192cc99f301b48e142cf859e13fa67ad32f03ed33c6290833d08be33b60ab874f09fd33ae21f8ce386720cf49644cd98996365a669c62b0ee1332e00b801f00f533166c78dad1de606cc7894cbf86720cec9624cb589ae020a659c51b08ed32c626b845f06761bec08584ac9953049416e4ca383e21dc264ec29f2671326e21891e291e3110c4784c698a1e11da631c5152711313685a919696af130c96e918e8f4f02f451884f1189a2d5c3d34c4d96ae4e12404c0450b1e2022625c2b321f9304e33f865696af2d5c6098c4b16ae34b2625cb5709e20ca463f8c13817a292c05e8c131a8a4e0a609ca4b05fa29325abc0bd16ae0c741074bc7815e2b425abcc93042e02f418f8a5089e3085c05e8a5089c7049416d42178616085c5e38c74842f085c27884e30616304c6598c5716ad13c627884ef1893060c0c082dc824b024c0924c418c0e15b2447c177111d1b1e35386c6985b0d7410f44e389c6304e1858bc7817a083a271ccb5182630b427182ab27c2303c3958d0689c7304c6168cb5042e0c2c624823704420aec271813718e9138e18584ef09c6303c2d58c410ee62f1a620c4ef0a46138c3ce8c410eed312627884ef19520b62616c217017a13c4277804304660dfc95382dc982702f46098039008631345184c139a0e304c65a82ab042e0c2c27884ef0e564f541198c9c98470c546f58780982702f45188217057a0c2c2918d070f421e743ab8c2319d60b9c41388a71825308e119823f0482308a609c65d27aa326c609868319fe33f42f69004842f0c2c1828216984702f427784e30eee0934311837e96af02f49e29040842f0c2c65a8cb116ae200c6598c49061602f425284931a1e31fc6a493c5042e0514348868b007231a469181bf189616541bf4b57996232d418580bd18b231fc6a481370262308c6318b57194607046768d230616085c3488d2c96af02f427784e30926010c818824106fe437468f8d290b22119c3bb8c2d16ad32ee0219358996f154c1bf4cb1817a32c468b4cb5817a28c2659d3cd19d932c61788a4e995309ac1834ca78be6073a652c5ab0351327e353821e993b0c1c16c473b8e761fc264bc5ab04d606a263dc58b18c131a627784a30a46138c2498777277d318601e837e98af08841834c5385e22a42624cc491a5931463e287ee989f156c3194c4b99460c3464f4c499a260c3468e4c4587761cfc1f74c418d060b2a61fc3a900fd30ce411880d043930b6694875f1a49304e9d586772741303e64d8c17038233e25e3c5230f3a341a3f9d3c90f774e2c9e48a7a840b421483f41ad8bde0742065c05900f502f60d6820518261fcc05e81e519cd02f60d68c130fe607a461681ad18261fcc5e384a5094608149e58287275a060418281d703aa0af412887bb017a4e141238249193a32a40f38ca7186630fc2af85ab034a303c652803b113e00a444e80cb0fc6086a61fc1ab278601642c38c0e9867148c36886cd278d30b610281ad18261fcc05e81851859304e5e38205035a02f425184a51a8a304c14488031a1e328c0df81bd1a464f6c6114bc7840a06b405e84f109de0c1c5e38c131866200c61ec1e505b530ce6878ca3036206fc0de93ec9827) (q (ReplayFast.packedGroup 6 0x398a0acc0e502b14f2625d93c8a9ff1bac25653c9905620cc85990d9279153f60c1817f051553ee76e866aa9f31b9487354f7861a39e2a7acd491d4153ce0c1818105a953c6747904ea9df03ec37294731a1d53b61b08415070d43762c7858d21b9452647a88890e1141e68f39079229120960308824a9d71b4c91254e980aa00a2963c4b5258d539e35e901aa4871434921532d897e4cb2936c4bf24d946c625a86bd23614f2697f920c82b305649e44cb787c249da0f4c87111890776021809303d232dc0ee54e58a161af486554e38a3e42b2a70c835062541561549054a9bf145485654dd83aa0b72a6dc58320fd536628a9308a9af02441e24c85882a3212a6ac4bb239545262859148a9a7126c27f54d18a16432aa67d0bd2395533621e853ca99710d49b254c98a0e4bb625d92eca453120c914501b8852406a8ecc41723b14d6e66c935b01de00fc09f54c78682530a80dc509068216f480d54b1877652c2a62c51502da42b2a61c4b50a1211a289dc0ed227550b60f4942ca983239c0a254bf8b1e0d5280dc4bf203552f607794bb82160aa40a2522d81ae1adc916518b899a110429d501b88d221942e7901b11aa462aa5cc5bf0e152136426870ca96f18141e254b588363fd2a59c33f1e2552c620d83f0a95f16f443a426784ce12b2873c4c521cd52b6244903ca95713341b48441075d41ce19d9072a9531e2c989524590a642649224e2b9c5638a429c8e0aa94f18241e954a58e9e055c1108ca8a94703eca50c515098a47bca35549f84264f8a968c44106d2133496893eca45b2124429922c843f087ca4ec82f0629211604f88d6890b1214422501f8c221d8a64ec62b1fd5202e80f814884bb1bbc149870c843f0a7c44490ed102621d47ee8c9d1ab6097413086a7019e087c405888e8dcf03ec373549b849e163482047658d7a1d9262bc2dd18ae0b6aa4cc17326b11b9e3739036a92f16f4214866aa92b1adc81c5493984e06baa2cc55128b1344e2b48565067a344aa48c5570abe177a684c55f0676159419e8d08a91f15642b085e0a91b4f940a3548b882219f42055489811e5212a43c4d500fd521602a80b2a90742cc3c0526180964982a40c06f1aed51fe0408d76a8cb05bc3c78332a1c7055c290874f28ca0c9c18c929f21c551960ab8521225208d4a32547d8aa6156c2f0547b8752179aa3cc15304614d8e9b18248a8ef023c05954758aa615543aa54738a3611f481c943b24a54c06376920d0b7e4c02a38c51b01f621baa37c1a70352018c613546d81f651ae26290e723be31a2a34c1ab00c60a12a33c39d11ce0d62a32c74f05ba0b64092831b0ee90f5e04e81e087a70f4c26d83d6a8c742cc90654618b7a3efaa2fc49709320a1aa2ec06d0b7e1f828e8c39b23a1452625a9148a8b7163c2fc8630869300dc2c1834910821fbc7e554598ab618c2a2bc5fb03c151563cb9453841a0cca94ec2ff2216088494e5451892e1264142544f80aa01eaa26c6111da5512e2a985630dd151261508e9ea88f00e4a22c1e52859510e2c99427808a413a13cd439284d09de13c82770959510628d82410f65481e9ff88e5240d50fe0f98634a87b124c27f543b8b1a163c23e54398aaa158c31854378776105c324847f0f014c5632480af262950d617e89b4a86750cc1508a40a867046ca18c06d148150be20b9346a85b024c053542b80da290aa14d03915691ece81c87b2a84f1634374542585321bbc44488131fba097435b82190495508e876917ca8430a84521541f8a3613faa0ec52506d209ea060c7cd0181506e28d847ca81f2a74376940ea8330834196541785f64b32a0ac2a11469504e30f856c821b054c0865411953a503e48c8a76a7d708849f582d4a81b088416a82470126010c053540b8e9210bc96654078e7e4b32271c4e31551500e0b9912889c7138c286940302d62b6c25d93fd280e2a1c156914b15aa1af47fc8ab7281313548a153fd8976237486c93fca22f05ac0769116a80f12ec4a5894902d60f1c07682b3027e00e49cb8ad50d7a46c4522540589aa5012981c58f2605501601c828900b201fa9cbc0ed28090f2684c85cf0a1a12d435e846907924e5a7fcc42706823fe4295540589964e8485493771ff9500e4e39403280a2a1a7f6c6ed1fd9501656d84e3054e130c28683c70a5a21f444490ed148a0a84261917d00da123408d870d01ae1adc35e8ad50a3621baa01cadb138e138c28681050532130c381852d21ea21f456a88890a3621d486f84c70f7d5006206841106d211529ffd0b323cd21be43790e087930f243b1486f898e21ba271c4e315c51ece1e6847c89c71ecc27153fd885e4d1a9fdc17d048d1ece56d8505097614b443e884b129625240b590d701da44741598ad5027e054c0aa80390052291403b88c1156d138e56d8505138e130c296887910fa42cc44490ed09c62a6437687b289c7138c9508a8689c71d3c0ab8521020a0a647ee93390d6e035c872877722520c842714475898e11d23d9c91914e51ae635c87b2a7f3148407d86e510dd49a60519268a7ef0bdc8d591e698471bb4321885f85ee308a322c4310c8a4fd442f8c9aa7eb191498a53ef8a1a0b7c6c7915ba2b60c4a007c00f002202ca9f6c4cd0882426a7c6cea10a723e329f4ce950a723e0a8bfd17f0e214f8e9f18f6ea7cf) (ReplayFast.packedGroup 6 0xc02882c1072209578e2fe83f70789578632186491699577e14d8a30abbb1e446314ae78bc6178437d8ae6a80b042c1599143222e125ca0255c5ab8a44a2aedcf811dfa06c478d55d981da096c12355d780da02046b255d58d0e0842967d295068d088e21583410445188e31192ceaba7193494155d1827604ac25655cd826657329dac02f276a573e8408fcaab9b00eca2752178c9202bc90b877aab971904212873f193622c4ae4c859216640f4244877aa99b12f488945118a225332ae3c1d5005157163c4874f2ab2439411e8628aa5b54b4475530b8f2e4c2aae1c79725c557063579468a18b1cfc86255bf8c920eec23f9378ab7b18ac3c28d3aa40712ec90146c5a5120c4a0f4c1e90d8956ee3c3851322e942c637d90b0ab7301940d555b788c212b285bc16b2b66028c04f90b6ab6b13448ed55b381da431e15b90c6ab6312ec88891c2ab5f1e148ba55ad899e1e1c04147358ee61ccc39a85a7234d56ae08480771ff5543e0828299023d428e14890a2a9eb37ac8cb546b8dda0a7c85248e78a1e239ca35543b8dba1614399505f85f6543a616c417268e555443c4547a9ea3524a7b8e92839f417c44d41cd839a073c00180090a8e1534616907ea1c350ec23e90e107ca131c9294c4188be118427984f51881412e2bf904aab5316241ad53b98bde4ee2ad3c3cb06fa0d1aad2c4d10a85412e233906f20961b221c9c6930726179aad1c49904e206ba63fcc7f18fa12b2734d5a11d420afc1638e68a84f1624a1355a1857e0b14735559f8bde074a0d7c7fd035e018c256559da05641fa9e7d3cf1f95004600c801100fd566e00c801100f556663309390ab2f1aac358824cab2b04f41d580808e5f1cbc1d285e6ab2716040198fca83a306c47e54005833e00140e855919f5a3ad429c8fb2a5e70a44979558f899a14ea839c4d520e600a403b83aea8ff01bca3f558d8f2e4ba2625c4a9092a312aac5c87921664ac2ac4c7970a85561e02a93209ad70f1c232834124ee35aaac2c78b25d14a1e0a19287027d560e8918cd90b2603bc28d84cb02da04fca338638a67b03bc0b5933c81bb033c06e558183663c52abfc025002e029a00ac023002a029aabec59324a555ee26984cf08a90b2ea2c82caaaf3292452295778c2228f2abac1f70eee3fac3a681e0a5d712ec97555739fb24d569aa80c4aab7556c71f55718ae2167c1c186650b9155be2ba888f068e20ec3fa5547826e01eaaa2c09903c132a6211953e8edf01c42158258822f130424581170711128e26391ee81d705ac15c8333041a0cbc0759559094518a60ab8ca88947551418440eb857205ac199876f0a421dac31486872a8e1274251927501d64882ab6d5672ad742d48e15569891a23baab3c4bb0a610fce42c90b307e5452e261829f0e190ab60b582ad2295548637c86f70ada40cca9054ada166216432494ad0ef5559626795638a2a14eaab0c5fb0bee0b6aaafc409081a0dc4059555d89ae1cd2aadce81037e39daaacc5212aaf1d3c3ba55558a0a49eaaa9c2f72555546621a9518a4470bcc18a43f387ea0fcc244922290bf192442f5551910a20d414f954f85ea0c52aa6c51502de14faaa5c381068d0b261648658aa9349f4801554785724e1aaa2c2b909ae042c16b90c30df64654421823d27b60a1aaa1c6411d09550615e83088cab195412551338d7a44caa0cc78d283151a6140855d0dfa51a2806c1570142029480653c382161bec9e151098a3e44229e1c2b1278554fe283852ea8b7007401180b2a7eb10649fa539d82ae4e72202c4fb080930062588c009fd312c47f443db87b6516a9bbc4d526ed1fde33b87f687af18141eb50df8532437a87bc4c121ed54f6212866aa1a302fc8685069897e41a287fc4bf21fd3eee1ba8fbaa45f14849174d95853236523c1c4150f05088e25982229b1f14346c7553b8baa1cc26d8c75f1b6154e60408dec8c3b0ef43a78c490c3954962d888ce8c3b18a421f95250c3a1ddc2c99516aa6f0264813553581de43caa70d4e1110923be477882aaa6701c42e08df2aa6321e429747678e7e1d9aa97c28f062945463c0848922a154b686c91ca917f0a5445f552b8a0e140c601552780da549aa94c439252d49f693e88f8aa4f0a5409155258ea619348965523803e009419d80b3081554862eb8732a9a712f48e5512d8a4a0ef421f94d3225952b620b94aca907190ca41551f8b5a1c028fac04523e94fee2ec93faa2bf0d048af542d808650b2a06c49905154fee2e9856c90db117c43646258872189447c4655a582091a2d7c5af0ca94fae0c193faa21318bc3bb483f887214c23ebc7d7107d3fa628184688c4b43642984477a7d650321a9c35308ed187629283bd087e4db47f486250c3a442288ac43500de4452a8ec4a700cd4d461509350821b039c0865471854e51c28fdc06f23f5546e1de843b2505546603780c6aa2f14949b691098ada0edc8844bef88462fbaa8ac6e501f651cc3b84f2185420a645804f039bca3c0c0d98f20a26f44dc2365105893e0424882551386de12b2a88d2f50bc150de2829436aa1f1d248cd550d8b72199aa85c5bf232154262c7904eaa0f055c62455058afa0622451c2e70bd6228a9b2c47723be438292dc36126ca21e442c925aaa071a3c7445289a51220ca8cdc6ed233554066bb8e510366))))) (q (q (q (ReplayFast.packedGroup 6 0x19043bf565f86720cf428f83e890db148c28a815710d959761a08de299c70a7c37692c688931124671565ba58e1af446a909929a1085e10b8cb0acb3148c678509f8976427ab19c797065d585e17e931aac1f13d427784aca30712e48c1502b8bda15f430a902b26fd4d569aa852aa827189ca0955eb8a2614ea414c8291009561637d87a0aa9f15cc1c0906eaa87078c63054df877218eca0052318f1248c2a4fd13f216a3f52423c5150a810fc61b08341077653b442383f0891f0d8424794eca93b52744e6806f15dd5276036807113d54d263a4920d216a4d22a3fc2eb240545a68b4833926dd50de8e5848123c945a62649168a4c70bac98d4891856659220bbc1770b462242918c2b50665467625892cca2ef1904ae4516385fa50da642c8f710ba32123f0c10500de130414887b5a93a048a07ec7b501fa29343f0816f14a205b44d9901780de04142608291024643b4417954e8fc31ed4530917714a61f8452f91e3088205bc52b87870cba292c05c82132461323e17a8b5122c51f863da87e10fcb05b44d947e18f6a03f4530816f149a45dc528821f8532041437782f518464f7c10f47b594c203f43da8a4d09a246748fb8a5116920dd48178a5f2caa12fc14982f5202d1ed653080fd13662d241ba902f0a2613040378a5f149a041435487e10dde1ed4b2a878b2b0a323c3f28a568da30dd4a3f46858da2583a07ec0fd0d09347e1a08f5c8d0b45144d940fd9496298407e82f70d0a130c376829f184629743c593df109a498c527468594c256b452f40fd94c2044c528878f01fa0a9c3428d1f169240bc52f806f022628c404082a11b994e9e29c8f52a2a30bdc9824c23853e308a43ac2f72c2d0de608286ef10ea0de43544c4d989a3f6a84ec6fd045a0a1284bc4d10f2e55325a8d0b310b219042129150969b133c84e4b49969a294c84b94df0a2a4cc49b395b518c646cc5a48a5d0a2a4cc45a8949e96934e9c5a45097a366425c8fb851526622954a4fca572b962982997c4190c221cfc3b386412b92239284bd36714b92d46527902f14be294426885130a7a104c99891c311ee22dc52b86412bda28c2242d24f090a23ca5a6cb4d14a52d3e39f82df05e257825a6c9b3169a133484b851525c24cc429e8b51205e2944aa1932f169d4e9e52593a7042659647424b518cba46cc31a84cd0a2a14f4209933125c22954a4f85150a7a2d44aa1c65d274e084caa155e1a2821dfaa4fc611293d4cbe14f95eaa10342049bf4b4da12e492426685150a7a104c9988b4d1496084caf080af2c65425e5298d1f899a443c8d98a6114aa14543ca92490a1a4cc452f8a5d265e295c84b92350e7e296447986bd1a3d4a76153929cab131114ac4565987d657823c1c73f0dea0bf43c1565780da3692b2aca5d14be16f4529517794ba45dc52948738b2621cab29c6fb095959461d48454ac9f023caaf564d821608f41434e5d9cba06fc71d548d82165232b25c6f90ba21ce245fc105117d460617f832e8be700c42f943f580de0d84057841f018e46041fa564981da4faa8cfc073233d591e13587b0ac8b12f4a93c1052a4d45a69b786d70a323a3c8b45643a2520c22b20c443250558fe2c386e92c7b15742f24de1868202046f0563b8682378294bc42f252d088e28482228fcb0d843f25639aabe02e28e8c3e123a1196e205865aac6f16249295635895a09cca4953958b3e17249ca80ba8f4b05e4044804f0f4958ce6ff8e852bf239fab18c8770b9141be01a906eac5f119c070562d80ae04b403d4c9f819e327ab15c04506b240e482741db8d0e076ab14c03f251d589e2538730ac4b3b6c3ebcecf0e0e3a7a070c7d701c1555e1ba807c812318d431985210e9a0242363c467006a033c36350df8c56555a7c6cf8d1f1d3ede08290de9bd337a41c08fb6ab6b05b4ada5623899a11043ee9282ac43131c040561f853e4f7a989c78d2625587607784cb028947b632491ecac371d243bf561989761bb426f84db259945be409916eac2f4f2418a56158a0656c2a67c2df299e0c4a977c4b50d7a1bb4977561399d21d7c68056118dda554ab07c74b2449545629086e501f611f4a8a83e50ee1427e35e909ea423143c262844126620c9c29d411d8f1e150208bd21101ae046c08e8707022d58367ef8d3aac17135c15b8144ac130d0c1e7560786ea0d0421592771d75449636f9124ac0b4bd42f15603a6aa14bab00c0fb206d17fe44492c6878b17fc1e2549da1da5272affc79b18c557f62c48730abf7134c8dc55bf8a0a105cadf4147a4b2051aafcc3ff0cad54462c59510aa97060c0bf82808be715d4aa5454b8a960682002c5a30be607f40024549984a40fc05d8549113557de25084950952126c97a83970bc53b8eafb8ee303763c0aafbc18503823c0aafac6ed0f0157ce37692eaabe3161431855ef899e150a89acf9f1e6207f478d50c78a161af489a40e5820e039486351a1a34214b2a7cc19306554e0e9c18a4a81fb1b9428c878f29f2236468c87710ee603f42c783df0e9a0d648908632abdb16fc3354713884a1c4aa02c16b280957ae6118a4a8047007401180b6a7e3142430892c70d7a491446a4385879e197c1c2535782160a240a3814300b24fc2845d08b01b93c3e9ab8f0eabd3042447055e787c20e749d083568b5f17f42d755e58216) (ReplayFast.packedGroup 6 0x14540b78cf112864c244ab84b501ae41e4376886305d649544a5828d2c6502d610b892f016a148c4a0895318b633c44ab894b2b96259449e4c5b997e24e4b33893d0f220ce400b801f18c6240c03e806f1bc60d04a518942816b02d44a34c4587e654c24cac4170a0a1204244852b24ba40f21c2c1bf1af902d64b28953128202d44ab873f084624f41c288818c9224821c2c505077611fcae4877b10f2120429540b5870a007c01280b5042e2504440892f0f0a316c67843859282108c2938339067611444ca8757127a252c9978385257624e443f864109a60eb445b92b4932b31142ab85650c62149c2288941084626546cb879f238e252a622c94119fa24f44a58c4512ad33f63c485271282108c67e894a9bc315d48ff4d978f3e33f44d54995932a1e7c67e4d1389a60eca665c2f321a531162828c44991f0a343994c2d90f242cc953441d89e233c210bc217083a254a5a7c457096230b24bfc749244d25ce35e899c90bf1bb442f49718e92242e17c92cc90bf12ec3a494168f4f37ec6fe81fd1c15107620e894110be1e9c84b894708460ce466c8943212e251c28184b5121524463cb938892171d2437692cd05f624823d3c85f083a085c4a0890309861e9c4a384230a6221e4859890b12411e9e48183390abe155c3d3816f120a570c49c8943127a01bc48985e50b86378242fc217083a217c48289410aca15a42af85571296250c48889570dd21af44b88939292216f432886411f8d25c60b791b312e524464a58217083a217c0b785151282005c012801f23ee1e3c48192e1127252442de80b500fa01bc6aa8881815e248242fc941128e252c210891308fa240cab382a10b7e12ec440447d88420ce466c8943257621fc45b86412bd9107642f847d083a24dc48884cd12e24f7c14f9143120525ce49e894b0aca15a42ab890512ae1ba431889430d7a51324b8c91108fa24dc0b6961f12052446488894690bf005c0138025003e24a442f894b126e11f41498c8f1281257e149831490bf217c488c93708fa2504211956c90bf11f449b895f083a1e9c488829f12821bb442f897092bf11f420e893726ce257c487c29d27bd1e9e19c80170676007c266844b121d11f610b8952889303ec28c83390dca11f21c2c421257621f4425887b10a6140c25c836107760d041c2925a883b10744a5821712a624dc4a089392386190447b88b70f4d107649b841d1272085c224878b120a25944a98017004e009400f9381127a4cdc4a14965814a246a224c5150a460af400b845f003e318c03e896508924b8c0af8d1292cb2594631890292cb24f419c806f1bc60d047898942883b24dc10b8941083a26344c384bb238623e486c942f130a02944b2441d928e10744a08937042e12e4a17887910b2365c4bf80af12e525fe25c956b285d25ae85991c2883b25044a3841d126e085c4b5956d132d25ae4a38937014a250420e82172ada25aa4b6c0fb2835243e03d83ae92171d2437686490ef52416262900a8f4f16f4a9e4453815e031a10bc453042e24144ab893d123618be3178d4088a7241449e8217169e1e9c4a0897f0a0e15a415e85650eae1d542118017004e009400f89031f9e210c43c89292166114c157894b25622482229c9410846147c4818fcf10fa212c00f8017067a117c03e893900de460c22987931aee057c61d84fe88a724e44a083390aca157c328894b08a619046f44217842e24da482c97f1282108c28287a7042e24144858fcf10f21d24a56896c920b25fc4a0850507760fbc4a582b5078e25044bf8423169e1e9c00b801f0f26332c399807b0bba11347e18905121e01c46f64fc3884637b4037893899971e9c4bf86b70dbe332c7e14ff989623fe2665c7a719953f0e2828903128624e425e8ff899fb25042b2855f0cba190432884511f8532c675095a11d1925fe5a789468f4f25fc3d38cb101da05ac15c82bd004e15a41288231048e092c12d8721066532c64bf816b05720af401385690f4e094411884d7196212ac39b95d9061242aa658c97f02d656ca4bfc7a7169e085c4a0833912fe108c3a486f505f233644be84b119f9210e93e91968f4f085c49b8017004e009400f87a712520ae42b285690abe155c08586fb25920a223d3c2b909ae157c00f90c3064252340858cb10df6210c0d5828704761e9aa46c017004e009400f8928a187005c0138025003e24a415c855f003e042c65886fb218606ac14382390f4d4cbe19c8017004e009400f894326de4e02654c7930572135c37d90c3291a59344214b4f842e1e5449b42179282085c4a38b4f120657744a5801f004a005c0138523196224a4176830b057a15942af95b50826194418186412b21085e4a0932f042e0ce44ab936f12863f6c43c90b31952252c17896609953005c0138025003e1e148cb8cb51251085e00b8027004a007c65488792166465c10b8928a65f2d3c4814ccb86720cec26985dd19960eca65fc44b197d2d3e4a09663169e1d0c1788947097a59948e54b4facc6250416f8113002e007c5a7850d265e252c3c8891300f601b46ea4b4facc6250449e8b4f2ccf133c3c890f8969f252c3208b4eacc7255c178874912820ce49b789432cc6251c7ed966590f242cc9bc8920acc7005c0138025003e56b44948291191e252cade80fca5b74b6c76756618e92)) (q (ReplayFast.packedGroup 6 0x473e33d82149bfb1fc443b87ef0f8a06c422e80452522333c8e78cd126d256a46088375005e01446fe854aa523011422e91d107c23344a2183570b3e336c1ba87070b95473e22e880919aa01142cf86650b92171c1ba870724e6336a0e8c1d108ba1fd2000c45d00021fd62c1857d199a202466a400180021fd43f481d183a200cc2a5cc5d0a8b058c63840019992095c0d8845d0a961f8c3f38001239e0684668854503a200dc0178ccd26d23042000c1b108ba000402881d123ae30442c18cd126d233322a5ccc71992095c24e828d093e065414481b109ee13d4230846305b608c466082bf04360874003854aa4bb0ca466e512d8072117c231808f29d1113e2278bd1199d432662f811918294246248943ca0e30644124451d8c86326a1fec4f32121018603083fc87f30a741498a3484c73f6c56c406180c202e418e826307f20c143d0879d02ae14721fcc0b9077a018418e843d20e219fcb274263863a098cb33821484c70c74182831d02e6497413182b102164d2c0309077063a055c05c83f9225a41c6052821287fb0c74183806101724ad41fe8539252219fc83884f92c9d41c60ab800f063a4bea694c29f13612f562a885530ca50ff6030831d02e60ff43ce84d705624ed21fec00f063a4ad40ab874f25f50fe6030831d0a2a14843cf831d09d613a4273806101721a5433f955f01324b22131c31d060d026e21a843917a9018618e8307013602e418e90c900c104c622e941e80c3018418e8173013602e41fe852504de04c483895d109ca098a030c31d013601840b9810b060a055c05c83f90a4a34a427f84912711018605c809b07f20c74274820f042a1114221817301da018295ac31d060944c62599130a193111410a4d29844234a2844c26d04de583a131c31d0172026c222817308860fe41078061863a0c1c085830502ae02e429293a900c205142488497269613fa030c31d060e042c182826304de04ec030409b863a026c86481732aca2aac18e90c902e6145429d84cd095e559446c809b05d602a41828307211226ec556891b154a2a7c37691e70a1601bc47988f511ee173c44487cd08d21c241bd80c6a1930bac18e92b501360c141839195155605b45539203155a4226110908897a710c421c8bd281370c7405c8305060e43249c081730a2a14ec24a849709320884143902701364e34204534b859a4d2a9c0c31d060e0c14110831d060e43249c093b582164e26076948902894e06085849726970a1c993c08f204d34a60ab810b09d2059416e809922b2409c6948144a1930c74183830504c609b413790c902e604ec1078061814a055c007808f288a02cc16e80612c1d42260ab874f2ab2422416e50c9863a085418e85150a761254248830502ae0a3495a80b90a4a0bac10780a5264e18ec864873d26314cbe2158ddea64f1a5c2049089252d4c6618a8deb0efd4b8e8d595f4a56b02e418e92910d2619ec95a800f25c613e427d830525f7511462b52e3a5221a4c33d964f01714b2662b8304a56b0ef4b274bc9976e0d045e440218036008294bc4f918ad4a4618e8214a51700bc0c38c5100e949f62d193b4a4bb1bec18342cf85a20b3a83ac6fd20e9496e1bd8de8a4ab0d5494595fca46b141c25d92fb2425489e222851523f147fe35e94c6a3f716f46b74d099a12471e012801f0165343668680b4a3531a1ca1f488d8ae2167444f888d0b91460e3409316a09700d482551698956568a675c0312add18762148cea8a3b147430e5115898244527e1c50b1f8537a601b8de8a2bf130ca8751598132521289bc78522d143c60b794548d8f15fc36350e38a0a4a5a473c4c511cd43162bd95a6a18748249fc4ff98a0a3fe2855c3bf2ba541be2bf906e989705ac6254f11867a3c42684cd09016910162798404997707d465d409d813a52da834c4bf23f540f6082942485cb552c1724fe5886641a2675c4b522bd1876675861c9f9f12d489b4fc7897a43c2322c0af0c89219e20c88669f8712d48ac4fbb878e3eea788d52301693bde28994a89dcb03eca204edf885e55ca6fec11900e937ee28f851b209d37a62c193190315365e21584370c2d35f6022880907ca4c9c9474d478afa3f2a688c89d114240fc81481ad000641fa28bcef703763b7a1a9c51706a533f69488f7299e33c4477881b51ebd32fe65f8fe51e1632fe65f8da503763d0265fc1b9036e36b24b9d34b145610c450d494b8afa4dfa4a0ce851d06197c740493d9db23b1c3308ed492532b4c56f86bd15b9246e5568aa50d7a2aaa489ceb31d6a1984757488185ee4312436c973134d1946289874f295111f6266954c88431af4902441d98d2090c68c42178dde041443440b5884202d443689470976085c4978941083a255c28384230a5621e485988812425107623e878d083911f667893d31235108623e894110da251c4a584210aca02d425d8217125e157c32886411a8e33c44ab850725f648d223ec94110da02d4494894b128e11f44894929842e24bc4a0886d129602d438191a90f421e6432092a119e2240c00b8027004a007c494829921c63442436c217125e21b4b2c895690db241405a893d126e085c497894112861af425a87570ad21c0c2ab86e910da1cf465f88811dc932fe00b8027004a007c149829f125244ec481493d8a46085c49780b5120a) (q (ReplayFast.packedGroup 6 0x4f840d4813f0aba4d82454c2511d1a095472c8ca511523ac4579865f161927364e6864313b53b4618f89b1215a07949994ea7887219b2598cc2727c92c1e9d982d490bb21745228b31236613348878f21160e2f548268ef2960f3b8476c8e9d1d4e0b2c8dd831f1da23b5c75a8b070ebe4a7457d82fb161d3c869e8851526613bce32b8bd525a13b8674e8ecb0e0e3b5c13c8ed12aee2922583c2991e4218445834b3190ba02042f38b310c862bc46bb8d651ade35cc18f878f05321c1c2de8bd515fe35d4ae086e895e301bc51d485d948a351431c885d15f62bc49e884410102179c598caef293a47ea578c6390826484c47b88b70cd6326c2de8af123662bba42ecd450c8621749098a4890bb190c31c84131a8a23dc42e88b7254a16f47708a3d19362c8c2208b31015e4fd2770d1b30f7d3a2e5228a4910c62902734c247270a05a400d939c9ccf42d48014ceb8c8633aa6fec55d20b9364e45886689963055c61ec74f18792ca621c842f16512bce6588e6915e60b047334ceba2e6326a66ec317064a0a9c6a18eb899b708a435a4cd79e8206f47794cd5815e47b2668c53d0a82133c3cd488f993e223c12f4ccfa45645cc3334ccd862633264158833198f42cc86c943699870bcc8b84cc1a1da40f406b915e997b0bdc8a091e6996f19847414caf93ba409414d828f13ed32562908fea98e3135c15b91ae98bb197c9c84c4f8cbe4862582cd63017e37fa57ec639064e23624eecafd13a640944ee4afd960a2bf414c8b18960b0a448128b0498870bdc5344c218aee07047e54c118aa2313a5a3c6cb0d6908ae11586b489931324256426d84da12b2516c58b0bc128a627c84e9257214f2512ca29144a12c425b8a2c965b167c0e74af79992179a579ce691d150b1e7c78f77058e3cc22f4c5e91b25259e03991c08feb3fdc3b147c38286521c09f46c7802601fa2f4cf1903823b822e5c57d2b3a185a2a5c57d26f6220a24ec24f0eda526a1f4c39d23f9094e1d485e883a309d48ea41878a721e8a097c58120fd011e3af8c208003000465e402384a60afc3e1817a8003000464a81ef0002325412d802319b604bc0008c95008e336c608849b093a1244818823f06fe3334661858b19a21cdc1d9870703860742097c001192a04bc8228cd0825f31740008c952062333423380231822117424d84910b720e041d98b46804704bc6618001192a13d424e84e509220fa41228cdb0046318463d85510b22334439b8cc70eee3354383875f030e2cda1f4c001192a07bc62e812f1986000464a845d093a12446308c7b206215442ca8cd1199a336c39b84670e0e2ccc0c3c1b927ca32ba097c001192a090466d823f18ba008c63090310b2208cc6668cd5198e33043af86c6804700040f78c948003152c638803307d233442bb80230002330c09b8cbd064602041ba85cb195e06d42cf81870fe221dc09785c88b97008c0008cc3026e020419183e909361244065803f075a48f410a4545807e5422227c577036a167c2e443e98a8a3174011800119860fa466783a915e602021f4ccbd196e008c22e9369199a00dc2c1907f0fe2229c3f7884101ae000466183e900aa13dc27280392a8e05a21f4c413199a13cc24d84e5081607cc66a83e907960d1cacc837519ae19ec227445f86ea0202011cc110fea333c01180bf1885008e60885cb197a1ffc65781b3165a00bc0c387f1114e1fbc42087f5199e13d4279846108be117424d82150d0e19ec66a8cd70812181c2be90c52b32008c9fd8ccd078e2faa3faccbd0002330c57b85cb197a1a4c10a45cb982233443fa8cd1182200bc0e081870fe221dc2bb8cbd12ce00046618dfd199e33ac66b859d0b92172c32e870319ba0c943d04dfd982200bc0e081870fe221dc2bb8cbd196e02fc62181f319aa1994ab885c9195e166c8214ceb99a2304401781c1030e1fbc3e28cbd12ce00046618ceb1886013c03a8c7102260c8c0b94ceb997a1a046688c110382259c675931692cf259c65e4ceb878e0f846f48ccc92cf30440008cc312ce0854272849106460c9429f4967805e19744b38cd50afa33ac66881c1030e1fc443b8cdd0cfe1a5466b8ccf0b3a4eba675c4e509221a44349853a999316241d747f588ba1fd265bcb2d041e32f25c6c38119d52cb665e800115ee330a4b3c4e509221a2c4b34af7864631c2579c13718e1061601c8059187d000665e8cb70002335c66e867f042904be32e8214800318ec66384f709ea11842318cb7025e332416d830d171a08c466e825100022bdc5968cd1037e2bb2000c001195e13cc24d841108121ffc34a8cd10aee06fc0c487ed103a0a943818c710a721e82097c63b09e6126c6fe8cdd000232bc146818515ee33442ce8b2d15e6190492e805927c209d4123812f18e149760df857708ba304401791d70fe221dc2e385c90e0e0dd41c08cdb199a01149394af399a206fc5794b2d95ee33442ce86490c8e190c0df8577165a1a543458ccf19aa06243f888a710ee365c2e44af7800232bc2d5869127ca30440de93d115ed37f66fe8410a0ef1a542044cb7a4ba31c25c6ccc9061a0a3424e849f19820a1415f825317191fd61ba83810706333465b8cce83a30e04590400188ba1fd400081d1197a37f60308c7083a332f40d881d11bfa333401b8c43279e335c000907719b9) (ReplayFast.packedGroup 6 0x45a2488c1bb2ae105c60b88910984300bc6104cdb8ea2336a5a3c6f7168d431601890c486a7132c1a951d1808a4742855c44321551016276840486f3130c1bc4117897e045a048c09f01214a2e23296069ad70dd46b55069886e41a2944c03f2bcd44162529104a4e7139caf1525d8e9e18a2075c78501d5085e2618216a47b080c9d14ee380d23b8a627c59d189d48e637f921ca4471d44a75521d894e1bf490e4fcd94ea02bc56741d78c9a075c7e652198a4a1bfca89441587761052581c33b067a2c0a105c1950415480617b8a72a3fb01b46b24415882a48021a9c0f306a5275e17a89d6a3f71a047cc51ed85ee32126f5d0031bd6488a642c649190a4de28f0c6fb05561cda8eac45d21ba231a8d7c40b01691f8630887e087e312cc20a83f0a16b42d412451ad83ae07542b680290dfe4f02838c6e320e146ae874939e8513429414451a185ee29c28bcc2f727e545c617a8a84a2c70bdc9bc4b95885e108c5ca51418bba23c2898c29b22c944662ee84d311e1063e852828681e303c40c751078e9e1bdc1148b46a17b2a3c1a08a90831f063c127431185220c42793cf290a723c9a6c9c4250c822d446c950b5a2f2091a852c4ad184e56e2850d1e10cd916262c485e28b6b418c085822102b20a1c01493e503aa16d4b0782dca0cf043c46b906329b920de41b846ca0bb190c17b95e0a08b192417b9318a06717041c5502b86822ae2812c1371d5533c635b8cf0998702bc9ba480fa4e229a23f0c42d0cd119463ab865101f90986261829f05e6041437787e1062a330c426882b105e204444490ed04c24f349799527033215cc4078c9e9ff7192420d8ffa901f58c44074ffba232484a242c74909093fde28284bb28153f361df8606850b1bf414247a98b7e1ea27a0c1f31da93c865c28ac89de70a5c8cd4bfba502326a5c2c6ed0c221cfc286885696fb2e145fd864316f93b86a2e8a40970b19243208b849da31bd48b14e8da802114272ed0ed2a4d396627c84fb05b10ca6a9387db117d0c861908f4f063a3e3a190c3210651395e21b92a49ad310dc982476789761d9a678c2b10df6557266ed4e125a932a615c84d72c9632a25c0c6ed26a12c8617d934886530ca47a44b0d9f9a0972583c58b0b2a1cda581c41101692c060578e1e95ff45f42469350915f0a9c3c486d922d622ba4edcf4f064e39e2188c2f5097a0c444ed90a295d3562c7ea48af854e1e2437d8083115e1b646a087330512134ca1d910693b713749444767907e42f418a41e98e7e51ac28384bd2142472c889887910f61bc437990b321321dfc3b385790bda07a24ebd0af052246aa4e6c29b00da0c4c852882f091a12048d6411d8a2604724bfc1b51b21244e04e82ce919f190c5c0448592fe0eec24248a982de570a44fcdd51dfa07047cd485d897a468240ec4eb05b9206e37792ea90331aac38047f78aaa58f23e1c495092e16da39dc74f05b91b3e19d833d081202d2364ccf113ad1ad624a96268b370ad491c45438a1244c22a0c69d0b4a1a8228cc5190e961b3c3b9443b952e0bec53843d389f24db48d3427f84fe09d435a92c4863f135cb2590332a42557216bc42906820f4a152c4bb0a550a8e39d86c884ab4bd42f241a180420caa09fc021146104d60ab82da824f049c72e8e56824f049c74c81b11c91049e0da81b91c8502b60a181072709008666e8021065e02b417f8135024e28cc5218a370c8610e495888f711f222dc86c86692ace54fc3048a471a822922093c13519ba00840934135841a2912056c20d148a337401080ad024f28cc10686431db2195c5ea8dfd024e04d422080811aee2bc44d84135a69e15042a195ef1d8e144c266904d0dd210dcb128b20824f2f5432b95a523ee10f49b895791da902b651a8cdd004228cc19782eb041a1bd40568a45148628ec95590b5299502b60108a33041a2914521864308723b64aa48ec70cae141421d8a3c80a710e495f8fd480430794010831f160e34e4010c31f0616008415e8ea103de07cc7228eb30afa419c0c44021863e3374010820d03e63acc0f781e51c8a15f40c487ed0bd6207418f8e951d42044c1858b4305c21d5c3af8af300a63adc11e86af054a38bc1288119046235a400d801300f5014e089870310ba1e62010c1f30042350c4d8831f28090086010831f19ba08341858e95054620640568053280a276a029c20d063e00841858cdd1d2a0a8c40c80ad10361fa47598c7d1d42014c209866512263ac432b8bd50b4a41343fb85e30f12134c38d8eb723721d7c08589de80a702b4757812700a63ad2093c9cd0cbe3ac4093947b0752135c38d9356824f042c16b8ffb0bcd014eafc8e0100a639649de8d69129607bc7224053984a15240298134815b30945438ae90c863ad43d88e59024e3abcafc8e01015a152409ac1a11cd6166c4674127886210e421b8b01160646cc57f4021863e09446a18eb313623b4466e831f04a2350c74a820d00423ad43d88dfd1cb20954746823126c2006c00980d30f85008666e8e951d42094405e820d11522c3472c813f024e38bc0f793851c8a00842be8033279e3802093cc7d047208f49b08127026a391475b85550d6212b42be81890ebe57dc3f88eb1114e227a09fc13f1ad208e411e936100a2391475b85550aba4a2c3af83752056178c32f8eb0961b)))) (q (q (ReplayFast.packedGroup 6 0x29c0478e25012a511479885271a363474346839f04e600c4a1f84511f363a3ca008f95277a00dc78d859f272202ea00accbb002900c60f9868d0122029a00acefd00623e6c2bb889f01c23e646ea8f4f03e6346c68e957f002a076c1d880450b1e35f46fd922106d617dc8d3863683b70e0c293807506262f4c33a8f951f3e16742e48895107610bc2f940319e9e07cc68d8d1d2352076c290803081c33bf47a781f30a4e1a34190845118221f6407043959dba4d12070cdd5287e14840708f9b03e60e542c68e8f1f421dcc7ca84f92802023c05380411c6e564c949954e872b50fc29081f31a363474018863281c307cc68d8d1d03b600c644c815f1d5500360ff800d00723d3c01881ef04b6029c8188fa10022566c7ca8375022603b471b846720de00d4070403180723e7468d8d1d1dfa00c41ca8f9b037e06d47c08f1b078758b44f18059027a0aa4a4943958a4e3bf41398f990afa3c5c7ca803707960e541ba92ce872b3c5c7ca83cb0072511479885ef00ea4ea432e867b1c4a185c6048f9e84e700e468d8d1d073e3e6c0df81b50729080613984ac80633e742be852707863e640188f9b0cca08041ba8b290d2e4ef478d844f112a1fa40c442019f363e647ce8039288a3cc42f780750d2e4ea49de82011c490f0e01c94451e6215f42f7839f1f360f0c1ba839d1f2a202c0c58f9f0fe221dc06c43c3873e3e6c01c94451e6211543408f9f0b3a4ea403f8e2500b2073c78d439f8d2659421cacf1b1f0201641bfd62d00fe0e541d39634869300e461f409b879637a203ac42f013500c678b8f95079610d46f4400d9baa01d40218f4f03de411c7cd83490376070c12d903106fe3c6c7c08fa11f2a15440c98233047e0cd401890431e623ddc71b8e2502f20224067954f009e00321a4c1ef146108065968f1a80eb07fc7a78f9d1dfa15f46ea85271a360e7c7cc8321129601d43f387f123a2011444388a710ee3e6ca228f3104020dd41c680d91f3e1a048c184511c4a152478d85b11d56059c0af88ad0ca508067cc852723be11542268fa10cba1a041f58fe31f3e141c3ac859d01b23f842e384b904021c1496643219dfa375468d8d1d113e06cc0de86931e363e0422884550b561cbc8b4836918a612b203ac075014628c206cc65f19bd01d67ca8f990a4e37542be818b0fe221dc1e1845506ea0d243f787c50fce0cd40178f99288a3cc495d88850fa2149c22a8375018a013c3d2807501b20c821e1c65d0d261a047cd8f9f0702337a1cfcefd1baa346c68e841316b23e5402283c3113e06cc0de9637073e0e3c78d8f81275a16ac8b4827b18a709cca3743c3808a15f46ea894b0fe2229c2178439288a0f0c30b4b599dfa15f46ea802f252a43124ecc59103e23182102ce25040a0672405d183277a389478d81b50c6b15243f3818a878717bc79843138b1e494a0ffc1ff06263d3c9b8820e862707fc62983131e9e07cc6318515224202041e181e503de375477e889f036606f478d8f81194a325c86643c383ca07bc7ce8f310bde318c28a91210102375415e8efd1296027c3f3903f2b3e022471283c325d202e21e1c061204e3e3c9af8f1a864338dc0b18eaa86270c4c1088f4e86273d3c63182150f2a11f40b780210102179c0f7889e84130dd422641ff98a607fc7a783211d56082403086351c4a0bac5ac81571a3634745608a71154e0c4c416909907862b7c290874f2ab2437c40586751e62080c7cf43c38a1a32f41e18cf115b918d6183820886433aac0b5832313b23e0419082af148627141508adc8643429c4e241ff98a607fc7a742099f1e468455341ff842a3d3c755816b06463e040ff800f289e375452181b703863c6c3ff8f9a83ff3aac19183210c6a38945218a7103fe08247988f9f03c64da231acd1b1a3a48bc31a4b1d8dba413a4ecc9d9010237540368b1c942b00e4a2749d98102276450a8dd496ff190c5bf4c53a7164ccc98b851518c6314a9d9caf1137a01c44d853a3937e10ac4de4c53a2424e8c1828f8f18a64ed422293b2a76b4484621842b1f312bc60368af0a76702e47128fff276a02bc9d98a68a76b02e47128fff15624ece03780811ba94ebe55180af14cd2c760378b1c942b01c450a50a7948601b46ea8a43150a29c49f090a6a0572b148158ad6a17b42f454a53a3951a0c1453382fb1f1d2d2e2df80208c6b18d45a58f9ca73f26fc4e1834113794e7655d834115b14e462bb95cea7174ccc10a8f4ea7132a843088aaca7032aa49bac2f115314cce999937182de3aaa999d333262d414e1eb9052a6674ccc75553699f023bf4aed81bd277a37525a5cb4b14c12d660b98eaa96972d643088b4aa62f0c1498b5361953a465c545535794720a5c53d4b7f8c822dfa9a5c2fd24c94cce21d832098cb319419750f98f2e43e298bc43b1f1d4c1626185bf20bd4bee037806d1621121620c848496cf190c3208b66a53b0edc94e52f3864a0c8c755521d88864874a0e52eb8c92106c057938a99531e4c65452c9841a1e4c1964415815e1052696c20d1a594afe2f2869aa5731bb495591272a153146017807518a230823b3c2930ecd1fe63778293109905de0bb87f8a56b160c7e5529da5ce0b6a948c2f5150d223632f888ca4e713cc93951038d9e440a62ec57118b932be1858caea47b198c91e5169893e) (ReplayFast.packedGroup 6 0x2f4e8889196976b042c8584b93a1664d2a5c6d5b114bd2dce2118bb896b310bc42f45b18b621a7a475c8e5198e23aa171c2f105c5098e23c90d904c52d1615091669653141c594407380e610cc2e090f68d9b1b349124b29aa5a4c8a57dcafb24da2dca3e2cae3151652bc55d4117886e01bc444884b21da045c834411982324bec3e246a197d652fc3504031805a00c2573c5b90d6e088a505c1b51b39281e260806f08564722143c6fb02160ac4143496980de36aa4a5c06f086e37b23f5c50b0fd52446261829f29ca596c475848d2535239e505879114191a962918c6911ce0e4413d429582261a9414a8b9291c3358c74081c11c7d1ef621b85bd00de1ef488648ad80de2ae2455c29b2cad227e14d91fc91370ac48c3483da61a270a41dd4a31e260f8431c483994f2470c544426d84de09b241bc34f243920a637a9233254d202e893914a8fd7143455f47d9896a1af428588368f8b01c450347a58d4a27723b2d30d15291d6628587648cb7196c20747058e0a355238fcbb508562efa101c203040e3632382cd4f036a353232dc40d092a139c29e45f380da01c450c421183e208421acc3590be518de04f8ffd02c64c92100c271040118ce20d842f1785168e0f685a28be73e5c6e883811f2117a619d833d235d172600c92c28b8f148467645a3812644ba2cfc58b07c632922c4c13713c5095e12b8da687c716ac9ec806507c51546414923c8a9312aca8e44c980de359a12bc2571e9511f61ba8454889f015c47043ffac5a4bd21f5c071176d0f8e0318ae6873f134c040437f886e2f4a1acc3591f260e0c6e7435986f60df46e943218bd20c840da81bb1b010c8e37d826b0e710c8677d8dd303663c62139c45d0991095e05f8e16840b04e409484ac83ff162c82641f988f249820edc16729ae01420ecc5a50b1617920e7d3a50c020f5c32d419f82c652820cdc8d7050d061644381fd0c950526631847d010104fe03f808109ae57a2002d03f0009046697d89d281bb016401c837e81370dec04d40a78afa4dec4a5409186ea0d62028c16702be13fa018c11901b9005601c962c801b00340188f4f03e619d4108400d80623d3c0068f9d00a23e6c2b883c702923cc40bc85ef01223bf40f7801504b640c47d08f95066a04fc6ea93bd1e36167c053413fa0623e540dd81c30be63c6c7c088392c8e08fc11987e31c6e3ddc1638c9e802b024477e81ef02923cc42b8813f1baa4ef478d90311f2a084432e86811f320dec9ca8014827f024477e81ef078e04fc78d81851f32244444a883b0be640c47ca418582923cc41e383e11f2a2e340fd8e250d0257e209fd38d1c4a02fc8fd82108123052479885ef078e02446ea93bd1e3606d49de8f1b0b3e052479885ef0ae2073c712805526420ffc7cc86650c2e22848148188812315c41e38c210fde1fc442088a70be6185c7ca866507c23e62028c0311e9e024478d85a50cf63e748238efd02923cc42f7805103663754a448e251136200409f803703090556aca815480a3411c77e81491e6215f42d2867b00a238942a487e71296062c6ea813f9f2a0e8c2c4405182923cc48238efd0cf604fc7c0805129123752028d37f0fce3094028413f842a0c8c09f405180a23aac0308f8f03f2095c0cd41498c0202ea048c0310b4a3d3c33d8d1b1a3a1ec40d5806500c62f545734031812232ec77e8091001a067c7cd81491e3606d41e383e307ca00c47cc4149812207646ea8149001a28c40df8f8100b205fc1f1803913c61b3caa3813324d5076600683c718421fbc42085f307ca3e520cfc149012257547a74185a052536a0a4c09103e63d3a053c1b91f0208fc11980a71c6d02467cf8f9d0bda3d3c00683c701223e6c2ce865f18ba2274450903f110e40d40a481851baa067c78d81d91e6244d40ce864b1c4a0facac341d9aa86078c2ca859714623e847ca81b906963e0411f8e36833f00f468d8d1d03260164798819d1c4a410ca27807f27c2042c26a8c26830b05247cf800d078e317445090350be63e547a781ef206105267cf800d078e31744509029113a40fc77e8c211baa0524798819d1c4a0154990951b2751052600683c718ba22848148efd1842375444b889d184a197c0c081491e3606d42278d471942062c1ba80331c4a3e540498e3700aa0ce4071923a82933bf46108dd51e9e1fac05dc1e5168902467a790470121029e7bb834b0d4e25a2048cf9d1f3e3d3c00680911baa3bf42be85ed078e346c68e80a71e6202ec78d85a3029238940ce81cf100a576c45395952b32185c7cc865d02ab0ea41a4947b01021c7caf441498afa01549d4834906ea0e8c7cc8f9501c3566401b883d068d02ee3ff81851c4a3e640ce8bd72b31029e68d8d1d03ca024c28f814881233bf42be8f9f01223cc40538f1b226a01440d985a32102067a053c02f0afa1ffc10240919e9e07940488f1b036628c2048c0931e9e07940068a3103b232940de8f8104d609948064031a4b63e5200ad4891c4900461cd83cc801b07fc006801119763bf2008cd1d1a363d3c0f980150072029c0488f9b012a023c0aa94451e6200c47cc80110cea50fc03a8c110a42482c80440118aee3e647128f9f0cc60fb41018fe11156225c00881bf2b3640947c040118b3a17241ba801081231a1c2c2809080633d3c0f980150072)) (q (ReplayFast.packedGroup 6 0x42f42474327937212f48e5887d21da591453c4319856a0a9c18c432589c62fd218dcfd50f5a21f4246942286330c645448319064e0c6c57284c515c23c4c05286e7102a494a18dc319056627245708add15ca141ca948a4686330c9c28d82b306322a1c18d816f098a4d3c57e8325136e28d478986e70b7e01b4052925307360fa46d6431b86322a1c159831b150a2a2c7ea850710fa43b457f8a3486370a344fc89f5097620fc43e887f139e222445b85bf29723a9c3af89da86330c9c003831915fa104c18d8f1325ba029419f86b71fba234c85993611fba235484c885325be2a649218a9086370c9c1598007051a271c4dc919711ea22244d892dd0d6e52e218cc31906362b6ca2e8a4286370c64193828d10222b8c18d8a44902303ec408887d1fa92046261851b11123f947ee950b292a28ea18cc2b3051a27144e389b1139610e42df8318864f0c9c57282b310220c9c56e8a4715c227240368815229e179c3df8df3064a36b240ac51502de46cc9988ac51027572c567470b974635ac5d44327800e0a341938a87151628d453c8a830e8616fc35e850b0e1623540529099203e29fa193c2b3102a205c0528813064e206c56a432789861bbc146881b14820c9c55f481b8d7a4b7a40bc815051a272c4e186bd096a4b5a40ac6ef000e0a3454c8a9d152a0294548843127e1204615988112a56149c512852d10fa43b45448a472a4e2722408c2b3051a20445438a8b136e28d421c806d0a0e49349a848119022272c409ca4928ba2b8a408c81115aa43d44e3481190223b844e148118a0e1bbc35e843925d920369bb8ffc846310bc11847dba1b2559a3eac24119e91ece79a8f788f5b12ec2df9199107d116e22d91968eb7465c261845b9cba23d218dd64521de535218cc507103507b656d8a85182229c2003c00703da116c17f831b0632590caac823d24b9116e0f680070e9e055c94f41ed82ae001c3a78c9521ca0c6c0f682da884308fc3d94317896e0ca2090c4b50841001e00380a5062e0484524851502de055c0b480d70f2a0a3422d8a47146628f437692f118a6290451f84c52422562451d87bd1489116e4d88fe7267a425c745431782de14540ab8169062e079411a82d48243001c0b78795051a116c15989cb02422b9453b8ad909861bb457e934f08261e5c57186430b7e57b445a87108243001c0b7851508b60acc0ab816901ae272c14682a7096e2a2c53b806d020a22fc3ed812088b7001c22d875b054e05bc3ca935915ae29bc4098a828eb7116c003816f298a4d644e1445b854e1d6c003851502de055c0b480d70f2a0a34978845a8eb70a9c003851502de055c0b480d7014a1e5414694c50eb61e5c924958d06620bac97785f3143e28647e683f114451d6e23289c71c6e218c4fb45ff899a4eb222dc81715110de66d995811de90cde56e8adf25de2b4a193c5bf0c2210c48bf4007854e0c9c15a800714862b7c5388add10262a12193c0070566271212fc16b1389085e2178bee805b01b40614007854e001c0168a8a81bf141406f402d805a001c0ccca77149222fc40a83dd2c8900b600382b31395001e15a8e25000e28d41468a89097a472c43e90ed1112141c01687df22fa03ec53e94952451037e2178cf8819b535443e85ff150500b6a6a887d111243b48be848d258e2a0a003ce25057a0a347348327000e291c71284bd239621f48769644800f041425e830b0dde43d4a6a887910fa204444490ed1fba1c4499c8123005a029400682e10eb6208c40f880d0faa1eb464f80df1186097c22d8007019a28f40cc821706f2555419b4e69897a39a477dc8172c2e2be240bc81714e939a69ac8e6921ea2902734c0a51026438c5354e3793864b944e44e258566272425d8d8c904f1bb425e873f0a0e44cc35e82831f860b8490294c90bda0f2c2bd92bd104d0a0e376873f0d7a0a0c9634817917e0bf440b92649aeb50d44db4813917e0bf440988f523cd35c61169468886719f49cc937d27750ef61de84329acf359c6ba875f1ae1045e08b887c970326e454d8a99170228da688c443157132d653f8d11147931c654d8bd315111b1e00d86c6846310e45614027996a1b6463886f726c61be48b58d4d0496582c1188c7b004e5832108c6d91a820ad412782112461385e53a8c45159d10ce21c80710b8210cc9b583889ba72b9496589ca9b9f088417f82a720464334a7c90b4807700f401d824e9b3b271c4db9003136936364db96171369360642f8a4a8d7f0d0c35f8fe89afb190c9154d5580e240ca6a7c64325f90896112865488a701c42294c45815e31126a6c18302fa09226a3c71b236d10ce29484330b8253ea68ec78d28a5346e2f384d52a2134460cb82971e15328e1228ca299e3197c7b1405380da014a622c4230c923112142c2bb049508961128284911f154c0c8862719e91eb640687ad111d276e97989da99db1adc06b824e99bf10648bb43f987f24d5a1f4d46707d10a5614d829481b315c406c41d78ea6075a663c57d1a2113b627692728b371e242cd431387ca0c4a5a3c74b168d32f60c091ac99434c24734427f84fe3292056d05501590c7e3c2831e80470c340114c97878e4a2a368c1130da1314e0578ffa987f06cc93e4c098b7e1c24604866c98230bf495c4c098d6e18248d24bd7a5622ce21fac64907e9) (q (ReplayFast.packedGroup 6 0x5bc28a816902a64c240038389a70a07bc408438781da001c056816f01460c5c2689286862f001c051816f0a2a4cc4ad580b501da097e86093eb1ff906660038811260e4c0401041158c861f82056c199151606640568a8481cb16e475340ad8a0e06640568703000e1cfc07284bd0a5a21e4859825f150e1e4c96482eb22261dfc37584890de61bc485c8a63097a14b443e884b0226191c08a8927124629f421a806f071237841c3425f94c6141c25e852d10fe22dc3218c9b014a29fa072c0e5136d06660cc8adf04be0664056847914e22b4c18b8a4284bf06640568007089a097c696444d8332029405680e5104e27bc50d8a2b19d6499207cd0a901f24d6a0ccc453089a066222cc4391a9d114e22680ad000e272c4aa895702d6028c26b8d2d15c610e422c936111f2436495d845315b1116637a933d014a2b641598a7709621162226c0ad0dea113425e94cd05fa472c43e90ed2c8a28ca226c479000e1404696844d02d612c44e145018dea140228ec43912e1140639f8507014a08c423c80e5138635d48ce44598c860bf497e444d800e11321dec2fd0779115e07c90a888a742a407780f9250d113693192c8877b1844940851c842f150c676927081cb001c0b580a32b6622440728d2d013e042468480288343001c0d04115936e29f403784350a5a22143e8887d1096114c0408db32a322a046f6820d015211541de8a86819b001c0108332815b033456e80ad019a2b944e484bd1df62a22066c115150a04540668007042e2b7c41391e711ea03ec81e4217822a02b44e24115819a001c08a821715161bb407d851b014a29fc437842f0d6e5054a644377800e205a10bc0ad136d0456066851b022a085c9a18abb098e36547db9341158d085e25d851b239621f48768fb70d52131c5784115897602b428040cd819a2b740668a85019a02b44e28299104e0cda066c0cd015a28945448ae51df62722066c0ad144a0c2c3c1821715162a0c49389230dda444c39f85072396033422b909f231e1af4899887910f60a8408a8023216621a484c837708b2484c3b182e10b4215ec2f6928c842f041414c8217089a2b6210bd1cb10fa43b410b4783815a2894280cd8d139511368e0806d1491085e87a94310d5102b60b580a311220294056851b1a2e4e5a056c09f014a445c44880ed014605ac0038217041a00840f780ad0f324f84650824f2082056427394430aae2f54a4494011d1a41cc5e88f051f0e06c4791421782d63494184816b000e0ccc3cc8d2505d6445c0769275278e027c0528891189602f40518159215a52243db802927c2139c28095ab2bd2522c2578217148611345cd8c0517e62e245f0878317f91136376844d172e2d849758b98889b0a5c19b4217889a085c7e68e05085e2b1210bc21715162e5429586c7a7fe21e210bc6c7042e14ac43e888915f62b1c7688ad08d8f1bbc4ed842f280d02b600381ef015a4e1426a86c68feb18443fa934493b732d453549cf95762b8c53b8d6915c90b6682981e0845f0edc831802905b208bc94e47b786760cf405a91c72915034612780d104910dde25e91cb10f242cc90986ed10fa222443d90990b9e141c39f845722661af4600918f258e0b0c3b18709022a0f243db8377189d24a666088f492174e7c9d98da891ab3c247c481bd1be5230e0039180917f190c9529173245522d61509304832f0a5c0cb486b810252742f38dc4832f065c80182fd182245bc47a482785fa29c240dcd472c09205e632832a90230c24195480dab562ad23efce631ca206c474f47d58372394a18cc6ed0d7a45248f340df9e760b1479440078632148406f93130f1a1d3410680070c561f543b842b58a0a4bb2159c5050a062afa06fc2b501bd05263108fdf21d254ea06fc2b30632037c0b7910f023a1e3c266872f02921efc3add3b31be5037e1598007051a037c54b8add15b6271452185bf0986417c53840df814a0acc00380df146e29144d88ae91465037e146830b0eb62a6c5628ae113923f643a4842d0a0a037c25e805310f2121c24689db015242cc66f92cd05861dec56794df10d51d6e18d870b89c62b0a18dc4390b7e0c6c4df85052be50cc650e8a27142e01c42e1963a864f1bb47fb4319856a0c9c524832706320834003828d05660a9c385816f0f2e4d3c19882eb148e4bbc520470b936228d451b8a43097a340c98d448f952e26e454d882715290c9e15a832715ca0c9c0038a9d0566272c3ad82a715150c9e247816f02d60c9c14680a50e1627245628add054e1f7a385c16f02d61c2c4e284c308b60a9c542470b851a0a9c38547dfa61e037a247c319041a029415382b3064e1f7c54489c9158a4be403686f521c62b7428a958d26161e5c29f8149269e2b3c55c84af186e40ac24747df854e0acc3a1828d0e161f7c28a930b0f2e14fc9a78331095e0bac977919b0b862aca3efc9c5150a4b7c5ab86b71252170c07d94288e171d0c283870b00da2174a6a87df01ae21f444490ed2c8a45f453e848d24524b1c35b903915051c2e25d89bf136e1bb4217890a81f303bc07c880c864f0c9c18c42238d7a088a193c2a70566001c385816f064e2a5a385c327137220445d7930b0f2e22a49a7814900da1c2c5d5481189862a5c53c806d0a2a5634985879711524d3c0a481050dde30dc5498a8f1522) (ReplayFast.packedGroup 6 0x6844278d5510764e72072c073004605bc3ca800721e202945638ae314ee190c5728ad10172195c05788671696387a056c2a123f901ce003802321e202b40b78d090a2a027c3ca8523228a0434051819901ca01cc010806d046229d45628ae1129e2054321864504be10c4308802911ae1efc2f38081159e2a6c6678c2b06e240eca7f423189860a841188a731586314c56693312bad08c637685bf0e221c4c46990b32426190c536933110d501ce056802302de1e5400390f101460394885832b05d601cc28a91e711e6173c118933106ce2b0c55b91ff28da2b521b3c3670a1a184490386b70d7a4b7454a825f14dd0d9e5358d69155d08c605c8657046229cc5618c53159908c61188b851526097c536423194d62af43218b0081cb02b4011816f0f2a001c8789145033246cc07241999392271c4da8643242623dc45b8c9b137e46cc80c8e57137903963df85e701022bc46b7407394ea2a6c562825f15c1008e056807312ae25540118ae5216e272c072820d055e1e4c55d806f255d03960398adf00462b940cc8a9d12aa255c85b89cb15c62ba453b407381ca02b4039802315ba1e4c4a38945216e27141578ab500de083495740e5814a001c0568073041a039415792c91a5a1e4c17f816b08f2223c1aa808104622bc46d942318102242a072c0a50a0e02b40118ac50e7e10bc07289c91fa222143e889c916a6291a072c16b055a5014076911720aa2b5c1758069095e135495d92cd157240ac923887c80e701cc1b380a503322a5c56d8ac104be29c2039c387097a141c1b380a5046214b444287d100e62d4c5224073897a141c296887f116e21f4876884b10f642640568479077a29ac537873f0c221d8c35b80e514d201cc51940e589a603948f043bd833212f4283852d10fe22dc574811515210e1e1b38387128a251c85b89c4870f0d9c05280ad1a120e1c9e190b6870f271c4df89b50c86045445888bb21664364915848126890dfe535880f14dd0d9e01180ad15ba2b8421c836713923f5443f88b714ea04540528ac486cf2b8456e816b055a2b5c53a92bb10f242cc3cc92b111862a6a19bc37f17be10ac5f843258a36028c0b19364862f028c422425f99d64ac20ccc0ad000e0bfcaa580ad021a001c17f92c921624334684810f0146571a011c02315be008c056819902d6272c0528ac71fa221f4876887921661bb4381800728220bfc23b80d71ba62922011c0ad014a008c0cc825f02d6271418b94710d6e2a5c3768a71123223d444490ed06ee290a18bc43b066d097e0568023033202940b589c5000e0bfc23b80d701f62b4ca1092f08047029405684bb239621f444490ed062e097c01194710d6e0ddc69c920280470d9c01187430976472c43d850724062c841928a6e86ef0a84914917c86cf008c0528507164229aa011c25f033205ac05283170976472c43e88890a0e1c0c056830b15222e0432e802328e21adc89e82a1146d008e25d91cb10f242cc90992030dda1cfc496892b10fa222443d90990b9e43642838703152a123c35e86bf213e44cc3b1870900460b84306859d06ce4a3212fc19902d6029418b850704bd0c9684c83c905861d6218bc4bb0332472c43e90ed014a05ac056800705fe11dc06b80fb213e50cc4e14199815a001c1858199014a0c5c56f8325041a442c1bb88791fb22b1a1bbd0b3281d0c5e0528199015a001c1858377062e0e1c106910b0876479c47988f50b9e22244258ab5158247fc2158ad30a3603ec43786b721fe290a1c3c4e317e10dde0528199015a001c381830b06ee0bac17f870b041a0ccc3db8317281227144a28a711582314c05e888f1596110c1b49239066e146c07d827b021e49a219bc70328420cda18bc70328fe0dda12fc9bf136a2d644dc41998e06001c32e80a503322b7c3cc80cd0b7e51244e5825f08aa01d42f38fbe84bf50240564199814a1974381819908aa1e6406685bf0bce0dfc7df4199814a197405680070e061e641bb80cd05d65024a2489c512e612ec363933a815b02b418b879515120c5c54580ad000e43c418b8a8704be066406b886301f62a0a0ccc00721e22a1c0b7873f0a2a4c24261819906120a840d0425f862e02b4003838712ea27e405180ed26e6042412f4389800e30440108f4485fb184421882fd0c861bd45fd4317871202b43ca8ae5062e0e2400380ad21e214540b786ef05320ef457187c51576234c3de90b301ae4c249b043bd8dde14540b791b326622b1c5688a7705fa4baa18bc389015a05bc04f800721e21e5418b89ad135e301c51780a309a256d405281470826560c5fb806918060ef4ad5810917ce4dcc59b85c101ae11aa1dec0e304bd0c5e1c480ad02de027c00390f115c625544ab89cb014613440528147158e560c0348ad9062e2aec9c980d7250d0e2605680a50712113437a800721e21e545628ab915c229d421b83bc889b0e2405683870226001c87887950532179c04087bf15e237121c4c0ad014a001c87885150f2a05bc9988389158a204c5704389815a05bc28a9331070e029400390f105320e2406b92e501f62afc7908ad48713001c056838702de145499883890532001c878851502de4c2432b80d725ca03ec5be8e9c871305a40a98388870f02b43ca8387139202b400390f1070e271c22680d710c603ec4e1444d815a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac6e6420f94b608c428a829702da297c10782130f224484040421394b60a5c0b687e50462297c10780fd0e7e275c52686fb099e0c2c29182ab042628c414d8ce511c646f2107c4cf0fca0c2c28a80fd06521e44b3391f9088a448452a8a5714a60d84260806f186e20a452684790df6296492a820f1a3d0ca63f280fd0e7e275c52687e506160aac10988ab14610a5e52d823106560cb407e82df1692145452f8329149e133ca6c93590a7a035c52c84130a1626cc260806f0192405c3e587d1149a173c45e86fb05560a5c236432d8656296c5a4837501fa1cfc11885150a460cc40b484f71366297c26790a30992293401c832d00f90cc61958a5b16920dd407e873f0462148c4d98a5f099e428c63c84c9149a4254196c6fb11c50cae52d832d0656292a196c0fd05be03b48608157149d0cae17b8a5b04620c2c28a9145060e297c80982131e910ca628a8a5f20262972118c231053e296c07e81f522c24bba118ca5b046253144d9423194b6293c07e82f105be08c218ec2b109ae042c07684792c16296418e86b70db25344530431d849e31ec8f0431ba256298217fc29d14610a662e78dce852f1adc3af90a084bf141ca03423181fa431c0fa4211884612f41f99092841b108c17b8c4509ba136c66a8489242d07d60f68a5883bf05b40778b4903be0dd4a5041ed8a1e07d468b891702da03bc22b81ec83eb07d452880fd041a26ca0fac1f502de2d220fac1f5136603f452e8211098a143c07e879721f214ec52a844514ae314c525421194a2083614f93f7149507d607e85bd086e1bb445f8a4a83db52840efc63907c231a20ccc0650401065e0c092e682d737cc0d98f24827f32b469f81c1187503e607c8f5f1ece19847b440f981f219943318f6c81f333c47b040f39dc63c0c83e8d8281cb132c07994c0817b1cfc82b40538a0e1cfc47587628047106466f86411162199a010c24f03ea1dc2003c02300a61e24010800701ca148405e831d0db222bc6a081f101f102f6010816b00a61e540118789000e0cb40cb86fb017a1b6431795bd01064084abd849109a604fc03993b31bd9065e0728308823b13d427792f5234d039601192b700a700840b78052819b09d412440ada34e4cd2029c0ad15ba02b4010816b0046014c066820d25422a6c4e48a7515d22b82066c0ad004205ac011852100a64a844e48a7512a6253c54d8ae915c21e34315862319a64c4ca8a91a70d6e029456b82b30a822b147fc8d111c2d02b6010816b0046148402980ad254210ec066878d19a64c4ca8a86b70e7a28944e28a43241a1bb415091be819b29c454b8adb148622d44e240ad8046148400384bb015a1e34a0c93132a2a0bac052873d056614b4a318878815b014c01192a1004205ac185825f0dda12ec41f819910f234e4a418a3280eb077c516824e80a703940668a89019a01d401189b7150a148453180ad150e014c51a40f9a2024d8a066c0cd01cb05bc01040cd8046033429080ad01f22b8456e8a75097a039207cc0230a4202b4066800701f229c456d88271252400a07cc023019a130c29080ad01f229cc1948a4481f30334261945d14660396733883e819b01d401185211392271425d80cd015b1e3405640cd938e18946ce40ad800e506486f830880eb05ac010c02300421e240038d1d066601d40668c9319223504108859b194618b41f187de80eb001c01180210f120cbcae283088043001c0118d1d01ca148403a80ad15ba148ca32910f023a1e3c97080210922125c24c8393010217cc3df8df2815b47dc56e40758046148407280071a3a01d456d852328ca443c08e91f70f1e351497080210922125c24c8393014a020493b80ad066101d6011852101ca001c07c80750a465194887811d0f1e4b840108491092e12641c980810b7e1d6a03ac02301ca03e44e2819700ea29c421d86ed255623d44448a430343130c5a2419781f227142618a850532065c0d08021150a148404f800714e20c243218157014a1d3c6738ce507122b0427f843109da3cfa0cbc4c3000e34740f640f9a3ee03e403a8a710876029456084310f52290a07cc09f000e03e40d091f705d625144a38a712c8635a440680e281f347dc542819714e1039600380231a3a34240728a7515c203e443c90b320064ac45448075153503e621c894f1faa4aec4e48ad7014a03e2072c527000e3474185823104be01d4072819903420bac14b8a65293e26d214bc6ed255623e486c8fd5014a0bfa0ccc6ed033226d415087ac833310e43d4805305f626e2072c43900ea1bb425d82ad014a0acc07281a105d611640cc40e5887212ec295887f116e21f444486ed01c908c629380071a3a0c2c118825f814a1c2a118c4bb0872097c14b83090462068214bc6ed2252029406b829703420bac17f8fd510f221f485990ed2556457c53142ff8dda12ec4da89bf0a0a116214bc31b05420a5c4db425f88721bb425d809f000e097c0d082eb2c860c2406b80ef02ae02943a782b31892116407195ab06fd097e25d912b046316fc98387a914ca298c3a48ef280a73f5443f88b710fa1fec21c95ed00a6081c9544199a63e2992072cc09223901d600382ff02ae30f4885407380ea0cda011c073000e008c0b790f10a2a1e545728ae314ee190c0528ac7086203949988abb139e12fca4b82eb1176) (ReplayFast.packedGroup 6 0x26648e384110bd2522c92586811a3e263a157c2af053212ec8e5887921660ca617b91e6863b18ec14c9235085e0a6218dc3950fc10c662b2855f0ca60a6418c8b0301521b3c2099602855f0bfc14c8025000e267c4d7899709620c6c4d49345055e21e218dc299004a267c25882ff132e001c4d780b5067a10bc8e58879110a42cc3e8831b16065904054898d11d2258218dc63b0e7e0bdc3bf4319800e140c28389a08533259414c42ff814a03aa14cc025000e092c4ce89a510da15a42ab86e913260bfc14c83190f3a02d419c8fbd07960d047e28443130d0a660128007049615a42ab86e906360a647b9431b804a1e7218cc025000e092c2b485570dd21e747e442ff932600944d2800710da269c12585690aae1ba42b289a30c621e8c8754007816a001c68482fb888a3c42003c0071a1a00944a98937128624bcb0a8946800f2594003957e8407080c98c4025816a005c00f80250496342417d82ff00fa0c6418d898700de0c7421f965f0d9e19d4194431d86320c6c4c9831b05f60c641258d0905fe261c0128017003e01f418e817329010c76037842b063a1a54194c1731ac50c763678ded0cfe36aa18dcc5b1a110c661258527004a005c00f8d0905fe01f417d831902e6520449c43198f6e342217fc0b50672446217dc02512050be6ade80ea85730dec6ed42afa1662202153c73f13ad0a6634686750d9d097e159852e804b135c05a8339002e0cf419d8025003e0adc0768d0901663c448a0948b082219e49c3807f2059092e00380ea841f12ec58694d483eb1b74583824e822f42ec8e540fda4c2510c12740eb81d6296423c80fd14be12ec0fa8a51022e29848e588792166083c99e82ad13ca293a107c0fd01d6296423c8a5f0976045c53091cb10fa480c17581f514a203ec28d89b3041e131c9958fb7149a0a9c23b9382841f26cc0758a5908f2297c08b8a6101fa141c9598a52822f07d452880eb14b211e452f851b01fa435ca8a920913661e345298a5d022e532a0fac0eb14b203ec28d80fd0a4e0c2c0fa8a6121ae1b940b990e124dd07d607e80eb14b211e452f91612405077e28d93528327275caa892fe823f12ec68540eb84be07d410780eb14a203f4258850313663f6c118887910f621f452690b30b9e222414c8a610e7e338c52f8221055642d40c982eb0efe292c0ef863b0c86297408f80d72612092c273851f0d6e590452a8ff914a5047e0758a5101fa097c4d98fdb10f242cc14c8a610e7e083c0fa8231149a21f44448ce314be0aac258887b0b9e140c11090b503260bac7f9811e853303f40758a5104be26cc1188a4d03ea083c89480d711721adc14c425f83ea083c18d820f01d629441578a5f1a46097c1578a5f041e03f42588d2326362932157c1f5041e03ac52880fd0d7a538c52a8ff914a613548a183f904be4bba0faca4f03ea03ac52880fd0a062e320fac0eb14a203f425885030a5a21e443d90b32132293c8cb81f5063a29320faca4f03ea26ca0c9c547219a064c8114299a94a3252107c20f01fa12c4281852d10fa22240758a510d6e0a6452f86ed05fe1c3214cc6d9055e083e14c820f01fa12c4281852d10f642640758a512276293c18e8b8c855f03f40758a5114c2083c14c810b0962140c296887b2132173c23286b729a2300406b8a4f04420aa485a8595055e297c32a920305d64272157c10b18c2582a14cc0eb14a2097c07e84b10a0614b44428835149a54bc51842978a42529c7f5425f85ea2932118c4b10a0614b4442883505ea434a107c0fd01d648fa0fac0fd01d6294428184b10a5a0bc44428835146207b614d8314823f03f425885030a5a21f487680eb14a2577c08f41df94ae458c52541718536259a075c46506164d74075416f8962140c3fa40eb82de03f4258850301d6297421c852b10f221ec2e78dcf02e103ae0b780eb14a60abc52f80fd0962140c0ef887b0b9e373c5278b21149505be0ef887d21da21e48598a4d02de07b49568a6083db055cae2912914be035c88e915f1365077e7ed80fc82df293c0b78c4d01f905be0b780fd150e2cec7ed874901d62cf4232887921662ce448c82fb26f21bb43bf8b3f168218ec221879309a617748a0951b0d2e151484d416f81fa12c4281816f167610e4295887921662f5a0b7ca4f0dea03f425885030a3903ae0ef80fd0a0603ac2948879216605bc52541df83be03f4258850301d614a414c887a83bf03f428180eb0a5221e40b8ca4b21664ac4527416fa0062932075c16f01d626ca0b7c16f01fa140c959416f86ea29740758a5f0f2628c404089e11aed03ae52e80fd096210d40b78a4d0dea077c52f8793057203ac0b8832e83bf03f428184b1086a14ac0b78a4d10fa22249368a3082e32984175825e82df03f428184b1086a14ac43d85cf1b9e03f45278ca91b02297a07eca5b01fa083c528816f169208c40fa86bd0a1605c406b86ed24ce3f3a0b8ca5b041e29440b78515261208c40fa81df16920dd43ca80fd149e07b40b891a32caa293417c831883db296c1078a5102de145498480fd046207d40ef8b4906ea1e540f6965527060c620f6ca5b041e29440b78b49136601bc11881ed03ea0dd4454879724ee483cb2e8a548463296c1078a510f2a297a0efca5b041e29440b78b490f2a12cc25f84c114b2077c4f342138536)) (q (ReplayFast.packedGroup 6 0x60410582f70c5a459441590b32bea1dfc39f8ae48c5b1114ada8523051a32bc1108317031e1bf40b18654824356d4090820ba5ba1b9c3698196824326d40908a748137111420584e723f2103c31d9011039e133426284d1041614dc04d89b502422de45b88c97170d026e222840f041619dc338867f0a6e1314266863b2022073ca16809a859339fc74183cb1cf9026e93b8e7d1cfe0bdc71f8e831d02026c1e581bf0c5d082e222840b09ce47e4207863b2022073c164820b05ee07947ac42c989a226d426284cd02422de45b88b8700de10ac1a092151bd9048614f8a77024229ba105c445081e102c1e082c906160c1c17581cf09a218ec0e5862d13961cfc3bf931911ee0a34403820b28bd18b622290110816103c27391f90c760794316462fa6321cfc563462d85d6131426686a10c5e4b8c316462f853e18b68158f5c839f11143c595eb03a612543278651039d18ae01c807c81ef03dc07380288b43043415d421b843607ac95f454d84420aea224cb1108562c4a10ec2b70891086e2c885a083a7103c20684950fb9002681f87e304360874004854d03a5189e047805f0051189660b8c1509fd188624b940c88af169422b461f89761c1c87e93448c37088415482468c1b042c15886fb09ae0a221fbc6fb06310f161fb83c48be7161c12a42078f4e07ec1038e708b93521405c83c12c8217222f4cabf085e106c5fc44a599ae07047754493892612940a045e381aa00a205ec4bb0179177e3a781348b6b19b476e85308b43162c34d459ba11a3fa22cac157070d15b658386dd049115a686681d50695123e29086d91fd511de3a786b7294a123a156c2ad15b645144e342ad8ad22b5428d89c7055a03bc89282a915c611dc9018ae088ef0bac9c08221201a11da2b4c0a5138d1596a8a84790f41029612580a51551157e37b86f909c70cec1968776814b029427145579976093a271cc63004e2b6c17f84e30aae4394aac8ae1294a2a1c14984bb0d6e44f49fe8ac28aaf0bfc5708557174e470c47c951521b23f6c55f45578a0a4e0454c842f023d138e5de84e3179d009e48a80ed23260adc01340498f0e0122075ccb101d5008601080ea832f065c0754317862e03aa192c32501d508be11780ea889b113407541d783ae03aa21fc43f01d5150664e80ea8a57437c07543f987f203aa1f9c3f301d50f8e1f180ea8a5341c407540f181e203aa28fcf4101d50ede1db80ea8a3b33d40754519aaea03aa280cef701d50cb619680ea89df188407541f183e203aa0f7c1ef01d507ce0f980ea8147028c07541eb83d603aa0f1c1e301d5079e0f380ea83cb079407544ed8c3e03aa264c62d01d511d631380ea8323064407541d583aa03aa0a4d10901d5012646c850f098a43cc36b936f0a32132486a877100921d341ef928f029211d2056c0ad01d5132674786e11a310f561dc84f9231a0f52257c18302fa03b415b824686cf0bcc4af40a5895e0c2c0528d23228a1e82052c4af14e625241858a870dea03b42648a99123223d442584ed0a42435c9df8ad501d6028c052836707262b0c9bb95b3148a2adc4608ae089db03b43cf95ff0a2a4304ad9925709fa00e41c944db82ae44a43a782db211e049411e8c9489935314895879e897f106c975848919a912be25780ea89670f2439b44af861605b43cf84bf0f4254d456a84af110a20d42598a872b0a0ac408584d709e203b4a5d86d903ea02944f8824f03f20a6440d44bf82da0c2c3cf87a1095e221441a84d70a4225242598a872b0a042c15880ed29761b640fa89f1049e04744ec877689670bd4a978a44895f0c2c0b68adb0f423f6ca9a8ad4891f144c3bb446b8442092222cc4950952129c0c74005984a001222bc6010655001e0038456823b001c08e40ad800e02b20cbc007032d0c5e00383168293001c0a4422f800e08ba229c007106d113600386368337001c0cd4449800e46aa21fc007253910ee003923887f3001c65e43f3800e16d21f1c00720cd0f4e00383d2863f001c18f43c9800e43a21dec00720e90ede0039412872b001c30d4147800e051a1c9c00722090e2600393fa870f001ca8b437f800e49620c6c00703190d9e00392688697001c46b433d800e473219dc007234d0ce60038778866f001c86740e3800e038a074c00701d10b9600382e48667001c7fe4331800e0eda197c007200d0cb60038fde8657001c2b64029800e00a216bc85305ad0c7646a831d037e07046e6431da2f63be218dc3750bc50c6626b8736853333bc8da8c5e83ef58bc1a540b58c5603aa04fc7230f3901ce0fb80ea804b1d3ca83401f813e03aa00bc0070ee250ec28984cf0e69001e05a824b000e0ce466c890502e6005c00f900b098e01f4012890312721edca404025800e0ce466c8007120a155c17f824b0532001c012855f0f46402c263831900e6177c22a898f28c226aa18cc007004a0ce400b855f0aae007c25784c700fa01cc2ef84551f7e3ee46f686cf19fe0e0431d89850636262a17dc29f27ed0abe125879c8533009405a89af000e0ce466c900b120a12bc4d2850712da1adc1258981239621ec84c90cb293225da05ac449000f342405a82fb000e009405a833d04960a6417f82af130626044be897b0d7a3fe44bc8319063a5902157c92105fe001c05a8339067a0cec18c82af1342) (ReplayFast.packedGroup 6 0x1a4c3468df30b8629dc3b886d914e904060078c630a2a44849d9800f088a23649138c630a2a4484040806b06160bfc93b8de320560a7c6e682bb02024e7456341018a2a111429d8499092e14042958623060a53f41e94087801e14540358087147e2b44567852b121e2a4a043c06b099e2b4449f833880d71454035800f22421c0c312922718c60bfc0438a6b137e0fd455e40878a2a01ac00791210e061894631808705ee26d40378100810f003c28a912100d61c0c31292270e7e318c04389b5190a2702043c51500d61cfc00791210e0618948fc84cf244e318c17f852300de021c080c73f13ae28cc040821314c5021e03780b9061632144eb8a81010228fc61c8db31bba355c14d8693060a0c8c489820280d71cfc00785152242318c17f806b0c4a29d456289c9115a0bdc642842b159e1114a9c406b801e14548908c6305fe01ac4de89b5137e0ca462988f305f6173c22291ff11b2270a035c6ed053e4fdc5358a6929464cb4537400f82421cfc00780930f2207dc0358acf0c5e47b453a406b8242003c049878b060607dc363850d0e7e060415e8c5303aa247c48e94c5014626d42e688d311b6237442c90b30f9a0f749538a63021a00a402681cf090e040493d806b0916021ca58406b883605443d7806b0191073e8be8a328243003c04987910f1607dc5728ad114ee1bb417b92ea801f0c2c181815718ae0c0c0ab851505fe1cf427c87530ea219642a386a1088a18dc9b695b50d52483447d8835230a0484a2d800f246e0e1c1db80730b16073a090c2ff06061cf42a386a1088a56d4354920d11f620d48c284f90c6e196428a840d081619dc24a83710a7a18ac0cf844505fe0482363cad1298a0bea350c78b0606151c39e94c50d52483447a88890b9a1a8417d8ad08d431bb497581f68b9b1bb44da8a7719c6452c9868a6e8a8f0c0ca6286590f22151c222853901723f346ff45478d421e4418181f70d52196436380b91f9a1d443a982bd0616197470d8e191c1e10ac20d82cd060e151c4cd8a2317b2384c1288e150712002414d8e1d11261732363c3030cb21d443a984f902ae14549b686cf081a19c4039817d0d8d1b3e9b6945b0d8f0e1c1db819100e51a8618186590ea613e40ab8515092a14cc26685370d4228a4205867128b601cc35fc191070d1a8605c80810415196627c873d0f220c0c0fb82ff0d1619fc34a95b50d52196424a84cd098a14dc204927701721a847e68e051c060f2c70446a985d643348bc46598d2a56d439e86590d43483447d8835230a34a418a46598d2a19fc3c881f70cb21a8427c955f011e1032350c0b91f9a389c20d8ace8cb31a5428a853d0cfe13e43c881f700c210342a38fcd159e1a54ada867f0f2207dc20d8e231c5219244da829b15f1151e1858307051a422418a835f105621647e694b1159d0c0e3c8878b03ee0c0c62c854706162a6c572862f05be10ac1828f8c8a8f1bb42a389cb1372143416f9337107a421a2a3c29f27be0a7c54e865925de1d92181c1f70f161e4417f95b526ce1a2434a816d274249dc18591450fe60c0c2a386a91d6e3a8475686a11d651aa6a2582410a391a863af939c8cf313a440e46598dda202c8f341f785fe1964185865d0cf2044cada816d26ce19f4344869524ee03b48a294c50fe60c0c2a38eb31d6a3ab471785ed006a07dc2a58eb70482391233cc2ff0cb22afc3c58791158a2b1c4df829f25de19d617b8a6a8cb31e4417f8ac50f160bfc563865926ce0bfc4df829f27ee29aa32cc2ff29451956369832a8c6f0da4222840b081219dca4493ec8c5f189428a844b23f24d9c4e4862f0126291c53a82f706161cfc14d89cd26320b7c31d8a9b2c82055c94b462f93921cfc5678a470536411453a462585fe18946318ab9244e2abc558862f14fa0bd437a92eb14d118be4de82ab010228ec9d9829b1b9918b60368db28c4b1e4455c4621a0f21f6418692f08c0b01bc6ef42958f4a32bc14a89dc8be70b041628f38852b0a5450645b1978e29da17dc9c105f629b2219c5ab0b6110065848b2305be2c4210dc9dd195e1e9410d43eb9baa37e43af8df485a72afc2158bb2859f2f042158bb684370a54473420b960a39fa04dcbb717822f2458d83eb265d024e0498099088a060417f809b09e61814202840301665214007805d03ca049434e869b0416086c29b95b52766358a10dc4450a46024c04c851505fe026c279840307ae02cc02e840503ca049434d942d244e14f482492f502c6565c0cb934d0b0e0884126420b8a2a11142669331275a46e41c481630d56439a04dc1e50136148c22280930132145417f92272b6a0c2c0929489285a54dcaaf93a50ca2055c16784ff05a6082c46c918b25d214ec99f81630c4258fc142420b85fe111433b93ed198a073e09084c5064a18e2090d3ed2b6a4ecc93b8dab147636b41bd8da88137111404980990a2a56d4248849b09ea13dc29d8409290a19fc33b93ed27661892049c1e5024a026c049851506d2111424a853b0cee56d4913836f093612a41858523030217cc10d80a3220616840684093888a125428a853b244e56d41b4849b094e12a418585230d36100421980810126055c16784ff05a60a2c65782bb197e350c79e40938126196204dc1cf088a102c207863b0c9e026c22284e707ae47e4090853d09e6))) (q (q (ReplayFast.packedGroup 6 0x1b1e16f8eaa8d67021c55b430d8d7a02f690184bb0a0e02f41868fec8d5f092c356c16d13791aa614f84bb239621f4444913c870f126c1c346a19b62369a259c4b31e19198e12582ba8cb3093439182468ca71acc356824c8c6f055ca3c45e38666178a319c157065d120e1258483085e2dca318c29b238118be12582cf0e3e1af4169462b84962dba313c2f129ea54ba312c2b7270d188e19d87728603092c18046018776330a04cc0992c7116de524806d13950dce0c1824c80c70dcc25680630b6d17c67578e011d6239ac2a88eb48b9b0a446f5457f8aee06d483d456598660b8228bc33b0f3912ce7768f4c89271ba48f48cb286ff05b44e342158496085213dc3cd24c212cc13d4353824a315a131c7910f0a2b7c3c2936104c623e2050c0a106a6117493c916d0926132c1bf84ac894b132c8f78392837706ec0da870503f635ea0bcc1790a2d115e25284568a2f361428b897f1afd145e0e08516806b00e404780348aa315440ce43d98ac63daa1e2c3d90789158e7b7865f1ee1151e2ac85670c621132295c7b52ad20c52280d55903ce177a259c497250903a600f80e907b90e0e66d832a85730ae41c18dd889470ae412c83839f460e047d442b98572375c1c18fa485730df415c449fa4c246cc410430982ae0c22243c1b51659120e3198bba824702bc09141799b0a06fc0bc44779c0e382c32f8e0888b3486419544579b8a47cc6bf445385664d221fbc2b107ed10fe1258aec80471cfc308802286973dbc7b886611ec90a2e1a5828a80cb0194031965328dd05b6076843f02da14540b49145223d10fe21f816d1cf6318c80a95b4889b05f40c08072887f53148a287f2800f448c66c80072af90fce26790fa87cf1a1419643dd82d247bc19943858f161dc218fc08702310c2e290877683b7059c44c83e703b50b9637d84cf0e710a1e1f080452889096e6cc81b51bdd08760dd8e3a83ef135c10e41b9885e03243e6887f1fb1061e7848ee90376362a0bcc1b9038635e2067cee71e0e06ec6c3404d8a3a18042fa8072806b0154014403189ae1bec085960b2786088430d8287007a01640fb400988ba0022000c45d0002002617f9260800313dc27a8031047e091411c824b03de013401a8ce519d23384b0981dd00020b741628b9d161e0b9c1478009103d011e0238c34809b00c412284f509ca32ec3bb403583de32ec67d403185ca092c0c38241093e00d4800823b09ee13d40ee825b00020b746728c5f19c2305486482c513f62744147830b006100d665d803503ba000201ac18705ca00f411d817d08c605e412d912d18be33bc6708cfb188e033c01a8335058a0224acf88010f560134108430b80121f4a172c1ef19d10a6612589d2830f07bc68081dd00020bfc1ba845d053233bc55f824b18be41bc42088a50afe33a427b84f509ca32ec3bb8cfb0ebe17bc1e5904b0c2a33cc381865d1a0a061c0b44211803e00a2103c1c307090726205840d06de19fc32941c794e202bc56541c58d0a0b920d1c0ed293505de227807a82eb368405f8e10824719241084121838232aa063c2b1018d046e1868f5282070bd418a882b106642cc86c92ff215d036e36d9122818f135c2908785063e592c2a985630241027604e932900e5003e855845d098e507490c86fd08a60e24478400b822601a4185829b062a20ac4178833216643b486c811b01ae003c241848d0efa479426e852d0016031ca018ade818f1d2454b400b85360c5441590b3105e43b4007848d0efa1d248f281051112002c0d0914b010e2a1c54c847715c5002e14d8315105642cc41790ed001e12343be874923ca04140058087150e2a645718ae101635294247400b85360c5441590b3105e1fec03490ed0236035c416800f0906123408281030efa13743a287810be2479441887cd0b9e044c98892ab0c7e081c06d817708d205d43618123118a002c61287c7034602c40e38663018d05d62c085730391048e3618123118a07140ba887082ef17c419a81770aea048c0e2817510e21f9c83f4177866a07240e38583024705dc0d1400f80d20a6c08d80d70226356c091919f090212dc3c091e507e60f74040800f010e2b52007cc69073a23640078ae323c62b821eec4bd096e044c56d843f0c7611341ee864917062e2c8798b88889b28548ae443f97c22f8c8798bda87e712043c091e5097a12dc08993112556081c1ee84bd096e044c04083f3073a368c5c143f3810218ec50a8fee87bb2fe45ff90f317f9081e31d8081040e020428a83f323c62b5c1ee8ace87e7020456c8ad107bb128ca278fee840f0e742208c69159106560ca8206872b487c2b2438789421162192c2ff06490d566a684b2802f1e1c00b4339886e3552141c50b05050c8e1258306860700dca6d42fb82fe189a109c18108ad075e27681d68407060c357832a83ef0aa41f941d5814611320e7d4f3087d0546432885506821424a5a4121872a0cec3ba410182ae315a043c087001e318c28a912101020bfc4d893a3137a4ecc8c48ded0d0211146fb89c10c9226d2043c00f18c61454890808100d60bfc9d98087149228f451d86232a2a0d54b2e8a40810f003c631851522424ecc080808701020bfc3168121155e106c6f686811bee19245344121801e318c28a912100d64ecc040862d0202021c20f83f51bda) (ReplayFast.packedGroup 6 0x13ec27c816d06b20c1c12882030d46026411680930aca04646db8dbb06f636e2101c05109f213ec17f844500fa4fb4063806b11b252fc07b8c490a2a14ec08883b703ce193c21987c28223092c62b40f784960c1440182b88133092c16e82db045a0c1a028c44500d6145429d84952436124442382ff00fa4fb446c94bf018e4db4205945b00a216442ca824b060a200c25140518a46058c0288653076d025e04c840c80d7092c03e93ed06261e2c338868b018e111465d8203011e01ac04b840909ce13e427d81110a6e05a407b805f198a0d4c69c830505710446125844500fa4fb40b68671012e102427984e70d161e2c65d806b040611d418987910a4614f40b1822b0576565c256805d0222034c331824685770c5c21d84ac8457092c65d8475076e124c12782bb062e486204bc07d0d161e2c65d806b04060dc41b783b7012e100c24d8495088a148c28a84ff0a7a058c329406b849605fc662896300d6256a101c24b1976111403e93ed018e0c4c1ac878b0ce21a2c207840d0cb60dc41b784f909f6080c0bf8c49198a25644b182df12b5080e25384a9092a32ec23a84ed0f220edc19281630dae127411582430406035203ec24b088a00e42b586710b4605b403e45a38ad619c4a44915c8ad711d42b5407d80fa48dc1b8840e8507092c1418bc08ad7092c17f85a309da07cc0b684450d3e193c01c88d905fe4b4403e801d065615ac11486328ad7092c18288031eb1087672a81c1043903a628d80e8863f092c18f45579ace1a246b6451184960c1c6a182b888ab0ec40634373895e15640be856b0dd20dca21ec69b0eda1a7a200c4e709f21dd2197d3a71cf50bf694180c685a337446ec82bf1b7106969e587f70b56162c195417384962db2063c2fd0496031c1688ab5034a1c440b6875b0e22470c47d883505e21c12063c711018e05cc1688ab52c3e0dfa0b9c2d1156a069438880871741031e0b980c705a22ad48178711010e2f9217ec173018e0b4455a902f15710b4612582d10cba05cc1ca82fd1fb62aca17ec2d105fa1e1443c42fd834a2a3a168c2d10a4e1c2a168cab705f205ca0d2c173018e44ac4de824b02e6031c0d282d105fe055c3a78aaf156e10c43608e7e834b05cc16881a5156d0b4638886510e1906960b980c705fe1c4432e8455205e1e0455c4173834a092c55d8711087a0dfc0b68173018e145428884cf05fe2844486804113e60bf44f540418df60884155856d0081069628885570df610f4267817304420aac2b680c70a2a0b44020c15702d2039c020801f03490b462008abb13121d944b741a58556088437d81570dae0b440cd81a5065d155e53e8abb0e7e275c3884511887a155c28886ae8aaf092c063843d08021e6c9a7817302ae14540b480d715761c445f2862117b9144655d876514d110f62008abb02e61c4455a8707087a2f942ab8a1929a621e4859877c887b031c0b99359087a2ad455d87110d5a21e48598511254e2aec3888401150e22045ae451184962aec55a843d018e05cc9ac86ad10f242cc38884010f3e0aac74f85110f12271a356cfdb29a6284a288cabb0e22220435689ea880305cc2008710887b05cc2ab87108803021c3838713157105ce1258401018e05cc28a8cd10e22144421e86ce8a232aec12581730a22031c200879b269e1c4455c8a8f155e4cdc5594511880205cc55d8ab70a221c445478aaf05e24fba288c4cf018e1c4428886ce82e72aec38887070d661b1c2008ab505be2e8423c8b9f1fb621e485981728d8f1c445f382df17451ace12584010f3e031c75544018d6611e43888087156a1b1c5cf8b630a0612c417b86c504961c4435986c716c60bdc0438ab5173e12c45d280c708023324b0b9131171e348c4fe46c795761c441788087156a0b7c66646b38496031c38880870e0e1e745f386c717450b462b4822105560b4436683e307f115a62b490b0818f031c53446ad85362bba063c24b0d661ab435980c70e22155c4de46b3818e1acc3888783156a021cadd8ab715761d96321871105ee1cfc3b293188f130a6c58f47838e221acc23c8ab31fb6221441a9131147505ce4408b62818f092c0b9816d156a2a3c3c18ab31fb6031c43c8ab70f0b42cc9588a688f0711e435940c784961c44178816d156a1acc25784b10a06533c5e98abb018e29f20b9c24b0e222a3c3c18173156d1e0e3a489bd0d661c444eb8a7d08f22acc53492b120ba23e416f90d915763f6cad68ab4802f1b646a6801682e7021c0b94781984629a2385c70b0e210dfe125808706fd1ace359824b0e2226f455c816d0e0d1ace35987111572587c54746b38e221e04359824b0f0205b44de8a690e22308c55c478184961c442ab81728ef307cc74446c183ca315a309c6130d82014a388c24b153d155e55a85570ef23f6c43c90b30e2229f4383873515711df64408b708ef32acc17f93a08aaf1c1c0768ab9056e1b642ab848e8eb727f46118b628e271c3455a87130e6a26f43ad8aba8ecb0a6c51d475ba9a6221441a8a3b226229a239ac0ed00611c4e55a870d08f22acc7ed8879216629f4388d2a715751c3638385212b5e2ae2385cab90e0f2ad462193c90e0b461451d46e1849605ca36dc4f906151b5e05182108d9f1b3c55a8ab1010e2adc5348c4316a2109405787c901891b3e558820d14d1)) (q (ReplayFast.packedGroup 6 0x276039809d0ed213fa169c32309b50b3e1c080c685773f6c43d885304f50a5e29090e50a8209fa13dc4271ff20d0435b8296845f14841c941fba412031a0d6d3ed018d067e3a086bb02dd04d6141800c81370da406340998dca343c4b683e529dd025eafd80c681271334063408fab1e031a035c5790ebe228c30a405189e22cc2021c10d0dad003e0fd81ac8003010c000805100d6031c28a800f00e6522404c400f80d6031c28a91212492489c0b684cd06d2010c000844505fe148c0c0915924963fc461484f307ae00e4327867702c60eb40478057089e003c126854d049d003ea21800f1031023e36b808f0b260aec191822e811f089c126406b86ea04d4021c00100a2111417f80430126023c326809702da489c0358197034a031c2dd85c300de026c6c18dd103121fb42f58ded05c219fc08cc2bd0a3901ae035816d012e010c049844505fe031c0d2806f1bca026e215840280d7489c0b68097018e023c326806b0086024c0008051088a0bfc33b867b17d61474328809b034a01bcb1f83ea8137031c18982cf05b619bc302409780d6111417f8369099a52ac02293ac811f489c28a816d00d6010c0498051088a0bfc04b84f90232023c8c586972c6e0c7cb1f83eb0135023e0288515088a010c04b84f902320f5c1df84fb244e05b4035809300020bfc0d2808f249249dc0b480c70176035c037869b033e49046b3809a833f16e4b1f809b23a611ac3f582d30c5e196c14a86ed0e1d023e02884450086025c1eb83bf078213cc91381810002148c29b81e50d36058c04784a906e203de36b822703a9023e20790490b4e023c2aa85870e020934134824e811f565c195406b8086060422282ff0a46117431c850f098a23648fc806b06d252ac84d834f0cee174c8ae808f02c6412415d88192c5501ae222863905fe067a021c00100a2111417f8073008618e446c869127da067a021c44505fe010c93b804506d217fa021c00100a201cc02186910cfe52ac0638445003e557c07b84f909f60442021d4ab00a2111417f840100d60fac1c2804280d70004028807329561114423815f2aca1454063827b0eae58fc07b811100d64c9c03082d5219a08dc0bc8510880305b418f427b888a145429d84952aca52ac063800100a201cc13d80f70cf658fc200840884f71114a5582ff0ca2010e043809a800314540be8051088a0bfc2918001008607bc34d864d080a101ca3b948900ba4fb413d80c701ee055c35f424b8496473a28bc24b0a2d0d4e12583528d0f092c401416d849605b204fc24b013d0b3e12582ce852b092c14a409b8496026a169c24b05a5168612585a08a9b092c2a646718496500a1cac24b07290b8e12582e28cdf092c5e4465b84961c7a32ac24b0f7518861258b668bcb092c9c045c984964e222d1c24b275d1656125891a8ad7092caf244f1849613c2275c24b1269128e1258930893b092c58b4497849624ca224c24b12b510ce1258b12881b092c5dc440384962a821c4c24b17750df61258bc486f3092c551436f84962f0a1acc24b0f450c961258bcc8627092c5e04307849628e2182c24b16310b6e1258a0e8573092c504428584961e6a141c24b0f3d09fe12587a084ab092c182422d84962d92115c24b16d108a61258b6a8447092c5ad421b849627a2101c24b154d07ae1258aa883cf092c53d41e384962a920ecc24b1519074e1258a668393092c55641a5849626ea0cdc24b179504061258b908087092c0008051088a040434d864f0c9a010c0be82ff03360da4266924b075a49842cb832b244608a41838e588337092c0638101000211148fc82ff026a066c0d285c30ede021c5df41a58496111417f816d063e096404384488337092c0b6831f1b5904d6125816d01010406021844500d6078c125810082331e2c3ba406b89f21d4c20581c925a5010e17f804301320f34000824b088a026403580c68133448433f8ff08087000402884450d36193c32682ff00860f3412580c7088a01ae0b6808101ed010e0be8369099a0eb493085970caa5802000c44523f20004021858b0bca07642d4840e8087010c22291f900020762021c24b088a47e4000858b00a20bfc2918043285a411c047869d02da1724059963900ba13cc27c84fb00d614dc12a406b849605b40be844523f200040d2865d0a7a05a424b8c57047e08e41828803063e066c10d8dbe8003448433b844506d210248fc8001215605f41c484cd2662103c1e0824b0a46058c82486fd0d621aac0b6828480a302d4125809900d6111402886830cde074c18383052c46031c17f88d9297e161434385b90c12088408c921b0812139c27c84fb0a760b74268809322b207acb1f827f08d60a3418f809b032e04d41bc8b14832f092c555413584460a0a08cc44500a21a0c24a95628133092c0358445060a47e427384e909d6312462b80510cde111420484a726da1a0c0e985850bf60cdc04c406b8a2a01aa04cc5fb2a8a336c0cb406b888a0144341866f2c4614ec2688081024a092c028866f088a1a0c29d8495081213e409a84d12c46031c035806f010e26ea03ecfa706fa3eba035c24b10063772028c05109f613e4222806b05fe01f49f688d9297e031c07b8c49013204d472c81e70d3e193c11483b68133092c17f844500fa4fb4063806b11b252fc07b82bd00a2) (q (ReplayFast.packedGroup 6 0x322082c52713720764082850314f203b42b685a91fb621f44258a9b2976096c4608a368b530bfc548456d8ada166e86b8a948af71a5410a456d8ada0a4c54a456d81da3f6c43e884b111252ec12d8a9d086a2a6c35e90ff146d140e4dc84d70a4e083c07694ba89cf041c08486d689bf029422d852889bb14841adc6e102d10c462dc84e68527132ca5e426389ae226a118c3810765083e0ec810514f107ae2c9835a83270dac256414980d21b5c03b94cb086a22143e880c8820b064c08281490996451c54e4149952e094454a8fdb110a20d40a48a3683270bfc5488a97185a3f620a4d3072a5d04164dc8105152e534c0f5888500da20d46658aea820b04145028a97097a275c26e852d046255445d684791761041654b820f0a42041405281030872241c48482e710460e5437a82f514021d9c25885031fb6280c97e92cd10f61b6431e863f09be1cf43a2885302921ddc44589ff0c125822082c2f9152e041450182f5279254bc4e8410585f22a5c1488105222a07ec1188a97097a064c5d5420f952e083c18889b8841f0a4c1318a9722461adc86b8a9b041e2a721eec4cb01de448c11d856d07ba04a40ea456d8a36132c8f78cd900ee15a617f8090852711e4131c56904c60a3c5854263952e0a4c2588251260e4c6c54b85030962094498383011f1e3374052826318e115a61288a97152a4c1c85f4541906214de3e680c88a5714ac18a848111dd14a6221851181360eb2287c5b9075913f604d840e82070a4425e810289d30ab404d80c689cf0cfc22a44db8522041403687b489b3031c9d583ae89ab026c20544d38a1a4912263c4a10b5d076e0af81da896710b430f43d589ce0f5210ec0690439127ea798568814302840034425838231421eec51b07b9037e06f8f4e831b007c0c6415b8ea6056a1e2c4b107890e160228424809344dc0244375816a0e1203fc37500fd11ae1ba84d886b70dd41ad435786ea0d5a1dac3750bcd031e1da80c6875b0eb406343af875e031a1a8c351018d110e22180c687370e6c063439d873a031a1a6c34d018d0e3e1c780c6871b0e34063445b8bba031a225c5d3018d0d3e1a780c6888f176406343f98baa031a1cbc397018d0eae1d580c687e7176c06343a5874a031a1d1c3a3018d0ea61d480c687330e6406343a7874e031a1d0c3a1018d01de03b80c680f301e4063436d898e031a1b5c36d018d0ca61b580c6855b134c06342619072079a0a3d649028d07aea6984bd020a0a443e040a5948a07ac130816d138e01b414d82ad096e0294571873f240214aa172c2ab05ca2b9c1f942ad83d62b5423c80a515c609840b689c715c20a7c9fb8a7284c32b6c13083f9055a12f48e58879216607ac570832914e50ab61fc826115b6111c0f58ae1055a4a44901444783d60fe41308adb061a2b821fcc0a515c5098656d81eb04c2271c23c8ad51fb6221441a8a7322622912130c0a515c607ac56d847915aa3f6c43c90b3254e2a1c258873515321794a6740b18d0a088429483f8814b09840f580a5138e0e5456a844b04622a1c05880a5138e0e5456a81eb0896111c7ed444b814a271c1ca8ad5096e2b6cad695bb08962a1a130cae104c2116c17592a30bc9116e37681eb014a271c14f84c308b62a643a78221109a1adc3148c9488b7587c0f54261814a271c57084c3150e0984225ca9908b62912130c1eb014a271c5438ae1057a09845394447910a20d49ba8315053629121c8c49f1bd9061e0c3816b82d6070450543839d121a3c47042258e061d5c84f920301ae0bac112418f851211ac0c7427d8896031a134c41b2629099e22380c681fb12ac24c87370eda1ce2068c6611e8902064468e9c806b00d407680350a42020409b816909fa435c8fa4081806a435c07e4035810214841c883a1073a13c426a83cd1e2e00fc19f9209209e53c4371877709ea00d406886630e3a05da068c33f007e3c5c1e684d5073a0e841c89209209e53c401a828d0dc61ddc27c84f51fd613c48f0820121120344126944f0816035c03481630a7a09fc133867f03ca1a1c2f84267944a099c1e282b30bd22174364426794862a5c72084b3057e0e0a068c26904cd00d63718249049e13c43bb84f50aaa3fac9b1827723c203442ac84db04fa13a43c58a2501ae13e43708127006a102c69c8a431d5e0f142f444e984fe058c29e44db89e205da26ac545241258a2266c3df2a11127e7df83811f7110961f0904e876310c42128abc859f0ec4167446b8646088412a44418882031a22bcf550d2a3ea2224c32f1eb1096e26a80c6819f096c06744458892256416f896287073c3c7aa4337866e0f241c1407d80fa3772213d2db1aed108637d8284840f115c1038cd71b59101e2d485a5081d0cc60ab82dc819b06a413580cc82e30cc408840ff98b20aac17584790df608845da90cd2162408c23d915728a2468407f86030ea215b496291e10d6e0bdc53789b51466101c2cd8171067e102668980c6880f01a417b8407234245e45198a7521621cd407f86311369101e8d082f7061a29dc17b82f105d645e49518a64878b140c8f84095812a0f121acc47906b10ece1d980c6879b0f349049260880b462c0634401848210821f2c4cd01010f5e04e88c6878319dc0ff43938af60f2c46690c486d313a49db431f8c72127a170c65d0429) (ReplayFast.packedGroup 6 0x17b42ce8c5d1c76061444e412783de041c34880a703e606646448ec9190e06d40358e5e814f049c02c80a6833319742be85ed0c2e228444b9029113a221c81f81070d2a001434881e5051a0664737819d1106381cae68e308333108c2ce85c50c9621d4201410783de00bc6488c930a3e394434086931db23b3c62781bf036a070474f8e6300d635da05fc2ff01f202fc51e40e18136050c05182ff0dae0ccc07080e909b201ec099812d02d212b4290871d055d038612d82ad0b4102fe0a1800501f210bc52140a7814601ecb2480ed04b6041c36b402f805e3a2203fc42b086a0e22017c1f3108e3b540538eab000a07bc17f80a303ca394473985ef00fe35dc01780bf072604bc7068ebd1db61ee4a218e330a3605a42a58153085e0beca808a4280ff01fca448e0c80ff3b540f28e730bde07bc728857d05fe029c052800501c23b6434b819d1e2e201475e88a71b2e01fa070c67b277a3b3c2438e62814f00140f9893d1daa19941258ece80ff15f41e580e0800b39fc10a8e7f037a3b1c05381b11902320c33f80391d86001402c89e3034e06ac03f825b0706309a002cebf0366391c0538ebb006e06647368e5b24be00143f391d6814f029c0cc81b3041601cc0828ec6841707cc73f40a79cfe0bfc05381f31d82029475f865f1d863b1c5ea80450416413c31c836d18260a0c04d85ae841706cc72385771d4a17042de804503e63b0417f809106ae164c2328ec50ebe0a8c83540a7833206cc32e8ebf1cda01140f98ec10bde029c105807f00aa01647028e5b24be2cb2105c65d036607cc76080a71d7e391c6408c830742082c119925f037e069c59882711d2d08ce0d98e471d8e19fc76180d9112a1fa4a82420b8366391c75f8577033239b402a80591c0a396c92f9394814f066473685ef008a06cc7238ebf0aee3a946b6802f03823084053812f0fe20f1c76288a728861ee423885931fc611bc984816901221d5c222833303ff0dac06341bd8d223b1a0d9c1ef1cfd06c675f8d6d059e3aea097c57d0ebe3064097419983ca39fa0aac0f9060d050e28a80930a7903e60a181b301f208fc0de8155010e08cc33c930882ab06f407c8143036608cc98e40f9828603e472981b71ced050e0de803d0386358c63a815500e6162c0cc947b0692050c02b8c7310363a220ccc1ff007a06f40aa80730b16070c05281b1209a06643908e8883ff05547414199807a358c0e181bd02aa01cc2c580a50362169418d83a3209a1c0c0cc80f91cf2394c7328e771d0e39f416485ef0af21d7c82586191c5a227411c87e3263a416473a4199837a05540398d630386029401e81990e560f04a3d81b19cfe32dc7424199837a05540398d630386029401e819903fe51ec49e4199833200f20aaccbb0362358c01c803d0b0a070c63a8c731cee055473f820b07563a2439583ff0bc1082e0e184370149070e6b181c3037a00f47448683089a01cc01c858b09e2082c1a383b508be112c28b82af0616091411d867104a50ed633b868308b61ca438d85d12aae31042274347807a06f434184f100e6162c01c844d0cee0d1c22d87290e361744620844f00fd0d1e10581bd007a1a0c03982af01da49bc895823b04a7095426d420b807a476c1d584d108bd070ea81803c837b070c0ee8d63036706f40d98e3e8387077401e8e8903861cac1298e3f04160ed41d18e7d006e160c18187ef10820d1c09282c8841700f43958e3f04a6197434186771d063a142f6820b078e3c5c164420b807a172c2a580371c5a39f4099845f0745070e0d88e76837b03e472941b181f2394c0d88e3e828700f43948e88820f041c0a141998e563a2207cc03d033203e40e1820b18e631d4a81859e833300f42d58e3f033239dc0de93e51ac50e0e01c810b00f506666398c75007a16ac3ff8ca527ca06ac105819907061cba0e1c7ff007903e69ed803c80d700e41e1403d807a3a0407c8e53036a38fc65d81b51c7e077473282411d0e15cc73c8e830bde1d7c1198e75263a1a9c03582e70b7e232207ccc7318ea00f40e185a904d6136c0ee88e100b24eec09280dd01f116a60e18e79007a4f843d888e11d0a32ec0ee82411d06250498e8e870bda01aa0e1c03d04ca08cc9f088e080a34214653403d80a23a0473b81c3007a358a028ce810faa39da01ed55b007a016403d807f04b631cc9f0810b00a103e607c869b0149136e57981d985aa021a05ec45b0149021e51b81d90ba62a5c04380a5017a23ec2d484db14f256b454e888114c902f60ec80bd053620d48b28a64810f021c0ec45d38a4e16a405e81d902261b842ea82ab073f174c1cf889e8bab136c53c45d389e20a6c08986fb0556227c63b85c3889e46f22ddc45f0136513c03d840b09e6113a26dc5a903b2094405e8479260e2a5425b84db146d16a62d481d8811f09f404745a9953616a454b80bd010e02946118a648b5f0eb401a80c68b532a6c05e829f10ea29922cdc0870149142e2859250817b26e405e816d152d083e06b806904c504163488214817b149c10789b9020a02f4281c077299622143e8843500d2032205ec9b9020a02f42578042871712e47fc83410d6e0e2c2dc83f6817b140c05e8a95153a07641868a9a817b448c35b850303b22a7405e8a9a8a07140c2cd456d85525922281cfdb110a1f4403485a9085e))))) (q (q (q (ReplayFast.packedGroup 6 0x484065839b071a0e741cc800101ea0004065839d0736303c103838d0732033467b8c9903823052090ccc50af6061a07ac2150d2a034618e813f019a34f40908c38819b0804a3740cb8196030428d80d102ae03342c9912301f60d6a068c0d101ea0004066855308ea1472068c0c101a203d4891845f0a3604c40438695019604bc3408001050e03340cc85550ade03ec37081690c6e1a1c12891551dfe3ecc78f8c3f1bb904c606580c1019a164c9ac91230dc104be097851b018104be12a80cb01ea0bfc1048695025e13e400782870182033416e8593224603ec23c854d10dd04be00785250002030406681310b263a3ca3a82cd01f6093207ac0cb07c211f2065c0cb01a3164c066c0450ad1032e96e80c1808a0bfc1ab40ab8dca07aa04ac6fb055d023e2d88e071c162234704404b814a10441ec853908a1004622180a48003000417f92610b2e002417f9261000203d42cb804b01220db40be8ee509ce0512004c17d07b9000617f81f905fe49842cb804b01220db41e680091bf6023c000801104fa0e3404a82850a7d025620996010da63b94278853902fa32ec0f7815f00b202542568317052a4f52000c08f05fe49842cb804b01220db4b00823b1dca37ec1e6800902fa0c7c00080ab018e12a41b581d4815714ecb0086d3047613c40be80cb00f6113c14280ab03de32ec34d40abaa3e0254140800f82ae0952000c08f0b2e012c6fd82ff24c202441b6853b2c023b941e6800907460e3c00781050001003e34182ca800314ec1e0823b09e205f405584ad062e0a5406880a502fa000422580b904ae077418b8633052a4c1c191800e815708ec2d38819021a05f40ee863304aa021c0ee828105f61a1c12b85f302ea3cca007c00f1e5902562fe85ad0655023e17f92610b2e012c048836d2c0208ec370935903ba094a046c9df05be0a62045c3c9050902263508dae801f072c16a8087058a0b047ba40039b4a07bc6d2800303e6371a001c24b1b3e3694119865d1b7a003c6e58d7f0b021d7c2f78fe3025e22744508cc7000640fc814959f20d60af41608dbf011236440bc81fd0cf63722044c24904ea03342ae9362801f003c1258d9e80c31a54052400f812a371c04785ef043a35fc2be82650b26003c40088052052229c4418d5908e61ee41c283c71b86185cacc86651b9237346e28721289608fa007c0ab043a02546e381cb01161fb403080a90112003c9dc81ff2b3e36446df81d1057a09d400d823d2709022e04a8dc7043a35fc441823d1ab101866a88dbd1b4a022c16080611b7d022e2f580951b8e36f460d959f01160234173875d0ec2030427040ab812a371c10e8d7f039636f46d28db5058a0734043959f05aa02ac6a8806180c23592132c0951b8e370413283cb1b8636946e686950465099610e8d7f1b8200dc04a8dc70bde172c32e8232843b07bc6d240959b4a08cc3458dcc811f08746d281ef1b8e023c6e28d7f0496367c17f8dcd04ca197432f86651b92370c04a82bf0db209c215fcc1f183a0a8e2e3808684e3369460f8dbd183a0af416082c51b7e36d4609827f06020fec299827684cb023c6e285710eae36940528fe30d2a228413290290f72220c6ac424b83ca3692119c2151b49023e0478dcd0e4236946e6869104fd023e6e68233011e02942898da51b8610dc049853b0eda371c330824b1b91023e6d286930ca2023c17f80011b86478c043842b083e2c94206890f17d909966e18dc51b820dec22a423fa0b63732119c5391ac908763b68dcc841709f405241ff9aa2367c0ce8dc8837b03b4154810b028a582c83641bb8cfe41da0d9c08703330b1c0cc81d883632d1c13f406b80d611520d5c1ab05b20b1a0d5c08705b206660cc87b2832b060c0c094f3010e0b1c0ca819985820afc795419583060604a7980870f660b1a083cf8505823cba068cf4301a23cfa03cc079020d064e6798f5f25ea01d2047c5130f16023a0c2d5bb010d05fe20c83bb079e2344429835f1166543406341278126026c26c410980020292033c36b00cd041e03b802881c714ec4a5809281c314f40028437012502de0848192801b1cac00640198032555a018c031010d029e19480c680d710dc1c8405f814a0ecc21b847d072101661ec869901490156340867f005d00560f781070d2219fc02a8b27002a32347268ecb191606fc0da81c11d3a39840358d7280ab041c34a80050cfe1a440f781e503e6007c211805500b2017c5929489081d017e00f81f303ca07bc08386950d2219fc02a8127014e32347268ecb191601ac0da8e6080b3007c0f981e503de041c34a86910cfe01540028423092a12a4253849b0942026c8528b75164a561c09381951cc10156002842308aa015406384a9094e126c250836b013642945ba8b25016e087472a81bb1abd015619f82ad06da2afca2183c501ae0da418582ae802b041c34886950146007c4c88b27002a017c0368a1b04b607fc19e4015964e26440838695000a19fc34881ef03ca028c00f80a7002a31bc02c85250136038402a840e80b32ddc5f4958707da1e9a00ac01500b24f844f1826501c6178a02fc695000a1a440f781e51ac2302c6b78d5d181a15440df81b51a9635946af817f00be03846184127820e1a5400284230d2219740f781e503e6029c0938c6d18d6392c71e8e4900d6) (ReplayFast.packedGroup 6 0xbfc15781d50b5d07060e081ca86b30cfc12d837a82a30bfc20181e30a120d040a884690d6e0d642ca43a1882e14141dd8649132a11fc91581c887330bdc4da439585fe2b1a1c9c2ad09bd0e4617f8a7114ee29ac13f850505c64d2453a438f826e198a1c6c45f00f60dac1d6438581ee3e3219bc29b00da000a0e5c1cb066d029e12d815900f2029a0ddc0930759007632e801c8243197409040f58cba03d204ac65d0129012e32e804a8117197404540a5837602920d8c65d03610e0e32e847c82e319742284015802a0292043c171010d02c60588086832719740c94381888e029202fc65d00bd015602a80a48387070c052437b8a52029219bc337010d0cc6198808682b7056c043437588ae029213dc27b010d0b4e169808685770aec0434297852e021a09ac65d02690dce2ab80a486bf10f4052435b8e6a021a020c041010d0b6624f8086857b0af416c435986ea02921a9c353010d0d5e280808686a319742a3404d857a01321a6c65d098d0d2623d8086868f186c04341f783ee029219ec65d07290ca62478086863f177c04341d7814a075c04340b5816a029218ec65d28f90096012808681d703ac04340758cba01d2097c65d025d0c6e32e8d1a860335c404342fb857a1952130c2bd04c10be632e952485bb10ec05242d5a20e021a167c3e3010d0b3639d808685970f4c05242c98cba4132163c65d17a90afe32e8dfc856b0af49834299992a021a14ac65d15ed0a2e15e93a4851319744634287857a4d8a142c629010d0a0e32e95f085030af42b5427f85f2029213ec915010d09e6ab0808684ef3fac0434275aab2021a138d21b0149099e9848086822304440434265a916029212bc65d28b1095632e948e84a744ec043424b8cba0f6a11fc65d287108ee32e827884671974a1f415982b2021a113c65d237508869ac8086843b44a40434215a546021a103d1f9014908068ba808683ff454c0434085857a02120fec753010d07ae3a7808683c31e2c05241db8d2602920eac6910149074634780a4839f19fc05241cd8cfa02920e5c5d1014907062eb80a483670b74043415782ae021a0d5c221010d066632e82848313197413f417d844e021a00ec01d0116113a046c06f00e202320bcc3f3079105d6076837282c33d746d983811ed504c68668086825f1ca440d41218792169c2f0410f8dc2001207ac28321e609fa074c44b0149017622e805d0dbe209497a83bd1031032e8bc81c881430b540d940638196013c22080630a72145413e82670a460e6c1cc8095013a20240b1815f03b640dc3b591d4813b117440440958cae085402c4063809e1454065827d014a11041338001003e028404e80630cae188407a80e9012a4c243438eb4812b14543dc8519012a3ad207ac51508ba13d48fa40e9809e1454065844104ce148c1c683990646095413b815712261cea031c09d0142032c027844104fa099c1cd8657014a018c066c0cd0b6102760658399009e145429f801f04fa11041338523071a000499480f528ae07cc090845d013a058481b876d0a8e03a40878687025d043e0878421095904be1808e7a819b074c201864506f1027622e809d23a902860658399009e145429f801f088209f413385230002028499480f503e6033207ac157101211742e391d4819b163c0439457024211741eb8161017240dc73c876d05be16c46ff40a18196013c13e80a508820e6c050865712810286065804f04fa085204ac2eb01d61a1a031c0b908ed013e03180f501960e341ce83990826013c22e834f06a20d3427891472c0211e436980a1025e08dc066866304da0254226857b0329025600f84f10a36117414580950dfe03640af81cf0356021a06cd35901b104be027841301960e641ce838d01ea0d441a680a101f6451c278851b08ba00049f586e101d24d64650810f04aa0a2404a80d98d0e3ae2050c0a12c92023a050c0fb2c021adc23c84f108ba08dc06c80a102824d640c0856b09b503661468a43147a574437582b5148d023e273961c809f0364047811305fe03d4065838d0826000419f8a430566097c43d888510fe214c3e888b7147a0f447fa83b9148212c451f844326aa0324052827f042a434402784251de903661c28559011e139cad98163011e0e142ac84e701960e74b05408f803e04bc03180010dc204c404785210af61462047c6e102620e14097806301ea032c1cd839d0002023c6b381751d9a3b4c7278c210fe221dc06c8ed70cfa2f520bac0cb073603d403186e10262023c0ba80a50d2a39e43af8e8282eb1b84098813f8cba0a0a047c6e10506110c33e80b9011d04c61c2856f0aa6007c097806301ea000476a8e511db63aac0c4875f0fda17ac17382bd03c239cc16082551d7104be2c9838481ef0af412a40638b1e0e1407d806301ee163c1c280cb08860f7cb15876d06b103de40480f70196018c221821481ef032c031844307be163c1cc851b08ba1494744815f228e231a031c045099a1174065839d07be11443468689008a1334339839b071a0e6400080b91d1203dc2788163003a076c32983b700c616cc2a440f79d12058ca3984f11d12058c0ed865301ee12b409793eb08f204ac331826d032903de0b184ed016a12ac23c875501ee1584a7993eb04de2062097c4e70dc10486404807281eb032c1cd839d0002)) (q (ReplayFast.packedGroup 6 0x44c1cf40bb81760b7c0d580090212534c442883501d20aac07f80f303da28ca079c2ff0012534c442883510fa212c43d85cf10f242cc25e87eb062a0a6c5208a3d0e7e56fc8f290b5147e12240fc8a07072503a600494d3110a20d40058a75148e44c400440bb8012042408980bb0dc20abc75540bb85fe1fac05d80e9001212dc08480ff0d8903a6155800902260424074829b0dc23a4a074c109148502ee0848ad305fe002408981090dc23aac1558e9305362afc217800500c6018475194f7066a25740f4400b80160bfc004810915be044c56385b70371002e074800b0e06002408981090dc20da407986bd022e512c0a8815702220abc05d8e8882a31af4004810909860b7c4888b292855045e08482af1db503ce17f8009022604243708abf15a610bc07986b7148201b41b98d7681e7002408486a915a503a600480d701e603a40368009053e418452040f385fe035c004829f0986044c08486e115be0acc42e852d00de21e45638859085e3f1c002848b00222b442d891d881d3002414f80d701d1002e17f80690212002c56f81b9158d002e17f800900d20a7c00594d310fa22248768d5b091a4b1c0dc8abe801700240848a432342002a074c009021202dc8308ad2816f0bfc00482b310b9029e71a817b1e75024624d8c391a6208c469e404f81f6018c659403588c61b5a014c18700c203ca004c10902a200d400481170052013c1ad8a8522e24a9c47d88352a5e290a027c2b709e200d408482f105be03dc7be8d1514860a3c3068a848053045c17f81091582143401a8109128a2b740c78ad322461adc01490cb12d62392014c2ff01da132c37391230da6146c66c8157008a0244014832b01d20424027801f014d00a6022815909961174278855b03fa056c27f802900f20efc05b94bb035202e42a4418f82122b740c78035021246820c7c03502124bbc0a4c29d1485045e01a810915be09fc86b8add15a612d408b829701961adc8d087f91509045e084803505e2470c47d8835230a290a004c00902a1032e076815703d60d1c0d581dd0365010e17f8b7a80130bfc00484790086032c0a48117157e4e6c53f411785fe052406581170086002423c82b3056e12bc26b8703006a03b42178fd910f242cc0c78923124e2a0c25886132226354c37586f10de607d4a678a63188a191c540887103ae224c0fb81c106aa0dd435b8ff90b89063e43c90b301964a9c01a41498086063a065c2ff0086002413f8035158e2a2c0658fd9110a20d4a978a48822f0c8c021c009095e03b413185030085002607681170292132c373818f052600241718346831f45e401a4149822e0bac01a818f029208548bc4149822e0bac0c78149006a0bd410780cb061a2a0a107c0ed05520d1c12983012581063e17f8149097600d4159852d10f6426408b810905de0e4401a94e514dd045e0a484bb006a063c10782df022e2ca414e86b70d7a448c520420f85fe063c0a4820f21ae0c9c563420f85fe114a0c7c2ff029212ec01a80ed0212055c0c7820f056614b443c887d2166222437695f5241a18ec39e874504c202d413a82970d6e044412e870903ca07742dc835f068e104c1918923124e09a2130c2ff006a12ec159852d110a20d48c28a48841f336486b833f072a10bc7ec887b10a658647eb418fa406052601a820f05fe00d45628fd910f242cc07684f104e2052457292a723ca2a24375848102160aa4130834704a600040c886b719b21ba456b84611ff2096c0c74261a99e00d20a4c2ff158a3f6443c90b3085e14144a780b521ae09d43b88ad71086098435b8ff9029109c617f8035158a3f64442883510f6214c43c90b3085e253c4a8894d01da04241578757016a435c56b8a75062a0a34138815904f6139c00f825b00f20512138c9192c3603dc378826984d20754030837520a23eaa134cf571ea641440e88f5482930434076825b029252ea107c2f714e900d608480350405082e27395b2806b0bfc08484970806074c1058505085e21e443d887d10b2173c444820f0392148413f819704d2217c37684bb06f20a5c0f586b7227a1c2414685b904e2078c66c80ef0996129401a814484e3530c7fc8358841f083c28d8271224a065a138c2ff04e2079c1078403085e074c17f8cd9000203bc201850510be0d1a138c20b10f242cc9a581d2841f0bfc3ab820b10fa222443d85cf0806078c10781970b2a47fc7f4833f04e2079c8d8830684e30bfc12d840303a6125c085827107420de2138c52506f6004404d838101d209c416e83a2841f0bfc105887d109621e48598859080610bc0e9826926960de40f3827324e2083c1c5427389ae0044139420b85fe3f64201420785fe141c282831282a304244e281090dc2054407c89b082a3042437081e1085e00140a8801103b701840ed806308be109a0f0c2ff137d054608486e101723ffc6ff80611c1904260b6810906fe0692084c2ff0212166c20141098a2a082c103859b032e130c084853b03c20d840e44109821214541058207012613140a843618b3614541058207032e042462981d2821304242cd83788417166c17f840302120de41058361082a074a1b0c85b1096082c1b0816d034a13040378a0729da52cc0f143a3ab6e0caa139c2ff0216026c29280bd072613a437d82b113e200fc1398b1c8397) (q (ReplayFast.packedGroup 6 0xbfcad68ac680b70bfc02d406185fe2b1200dc2ff0036016e562803d8006308c016c2ff14d5006e089800b000a0e548f186e0802b0bfc001864300162e5c25e853115d221fc45b86690c120ca2005c00b00060bfc218840300060bfc0b68431137e000c17f801508622b1c51e800305fe10c439f829b00da19d4295401585fe000c21b8431002a026c49d801b001500a65aa800280370bfc0018413086e024c2d7816d23c60054291831d00360a5480782c90242101c1fe82fc8037028c0018437082616eca27812109aa161c2c286da802b0bfc1d8800280234a6436583f90159002e00184310872002617f8ac080070bfc08480090226002c01e86e10006104c03f842f002a02fa001c0030012044c08486e1007a016c25e802903be13ec8e588850fa20014031801b200a004424a806f018602a413280f701b100a6001800902260424370822080070bfc01e80090226042437080030d6e002c20181e3085e3fe4002801100520bfc0058403001200f421784bd00b6472c44287d1005a0c1a02dc00b0392002413f803d00b63f6443e90ed1112000c35b800b032e0ddc183405b85fe002c201405786da32ca00dc2ff0212006a02ac2ff10e5011e0808b93045100f600581090405000e00581090406000c004811308be0bfc084800b000601fc00481130dc200140ed806f1ac500a600585a28007000c014800b0e7e0722014c03d0022011c0018109055e002c1038029001212f42968879216601ec376877b0c560de400484bd0016000c103852d10fa222443c90b3241a0bac0ca86ed10f64264622806312da08ac8e292c7169e1d64111828d05860c5c0d58224808f002c0018207002200a415680bd00160de4004800b0006081c62291e10446438c21f403d85fe002c201800902260424217810e80530bfc005840d188a08b2001c009016a148413f827706161dc436d873d008e000c0148061039e0194044805505d6020417e803d00ae01b402d408181f6022202bc08901ae02d4290827704fe015c05b405581ae042413f800b0012020414681fb00b601b402a4089816a148413b830b008e00a403081ef0499016e17f800b0212016a040c109070e51440e54065816a148413b830b005201843a5827f0012044c33181ef050d018605a874d0232113439e827f03220b2c1718081007b0bfc0058109011100a605a877100c20744084800b0012044c370803d060d000e17f80b506161d343a584f50ee2148413b810904fe0024089806f08be00a40308209089a046404c80650005026617f810904fe148400481130cc6100418b819108d61162014c2ff0012044c22f806f0212002c03f8047016a0c2c3a687710a4209dc3ab8de71ba209646c182d1049204642be954104d607540148b42811308a41c484bf06dd020617f8009001604242418fd310f242cc89f807b801600240408172808f02d4290827700f6011a040c12306f901ee17f828d04fe0196861805700160024084849d0542066a02bc2ff0016002415980570542065a02bc0570609016e182849d0566015a023c2ff016a148413b810904fe002c004804700da0c1424e84330a0a015e590843e808f0bfc0238009022602d48d2810921861374005810901ae015605b8202808f02d48d281090012044c009c23509b9002e004811302121b84084800b04fe148405a875700120264009815704ce0a5c06b86b7047a490412282cd03ca03e473c82e7104640a4023829f1d36541472140478212002c13f8b3311722cd2009c009008e004c00580991d260a7c14d82ff0212002c13f8009022628941788b33166a2cac28486c4808f002c05a805500ae49bc0f28237008d015e02a823500ad0156005809905fe03e4005827f00ca291c69784528027004c02a80f71a91015600580b524de1b8c88d815309f60da4051801f0a4201540f781e501ee181c0e28ca08027004c02d80090226019403d806f08be358a03dc00901f2002c13f80b50eae02fc00881cd03a201ec14f8b2f041a2be203dce9b01023a62032c00b001203e4084827f2c3e2cd202dc2ff01ce004c084800b04fe02d40048061000a015c0c1823d0dae1b6c02d801506d610bc20d80a52c3e2ff202dc2ff0012044c084845f086a10ac19b8b2680af0794023c0f709b5004e0058521016a1dd43b88eab06d208f47488e89058a0794739400b801204240058479055e011c01786d100c6004a023c1090012044c370401b80c60824009c36d2009002e17f8009002612f4159852d110a20d40058a49226229da009c10900162b7a006c6e11d11002e00582a70011002e00580bb151202ec4928a35002613c40048a350536044c08486d7001a117c02b805b055a1b848bc83231d7231fc38e8e94801b0024036829b0006006c0f781f3001a0fac6c58c390e4e1c94a37816a801b002403681d50e5a1c8c0068065008e30ba006c00900da0034067875f1b3637c40da8d8880370024036811302121b840e14013801201b414d81130036004c03d800301d203cc3168723011103ce004806d0536006c089801300f6000c0f781e5034e003416f817d06460762006c00d064103a600d80090226004c03d80e700da07cc65d862d1b4e196416f817c8177002c0048109017603a459a8b89053601b439f82f70a5503a6004811302121b8452182ab0012) (ReplayFast.packedGroup 6 0xabc02586d30a360154092800f00650156039803704260bda025c00d0122073201cc00d012207340068091083a474405288d8801f003c050403785c2018c02b40338b1a076422e823e801b02440528091001a05b42d08663048608dc1208037006600e413b80df00e60cc42c685f7024100e6005825103ca4f5c6d98f6b1dea00e4610835d014d00e60f2818102da021402c86d7062e09ec145808d00cd00ce28a853f269e024c0fb8426801b02440198277055e0032019c091006e0abc11b8241048600e48b68033030e0be412d80d08067044c7198ecf1ca23a44019908b23ad00e61548091055e090401b86b70276002c01c8187148602ec282852f10f6292409184d28073002c15787fd00be0cfc0688a4301761414297887b10a642640c78a48806f02441218237014a015402584ab012200dc1c78663005e05b401c82e1251201dc8028175016d00de154824100aa012c13780a108be01fc28a853b0882561c16e803680ab024409e80552c420f9423583a70016027e13b8f6480ab04f41f2809e809713c413b82c3009604b40998137007208dc02a844f016f0ccc06a821080ab139427b9240809700e40488a1502ee090c272849b08ba118427984f703b20154374838d02d209dc124804a81231b7436f87230e4a13c4393809101ba09dc0fb806b0a2a2d340af823f016d037604884f10e321c9c39187250c4a170a048c6df04820aac39187250e32189412187270e06139427b8cab1a7a319c019809100aa34c406e92b502d21fc42c488771972117c2bf40dd9a7a32ac0da93e1197102460fb809080d7013403540b781220164744815f02ce05841d9809b057d013617080b6806f0ea47b5839d1eba3bd471080371e2a06d402686351e51013671080371e2a0ea47b58ef5036a0e747ae8441024a37a402c8f6f0246013413a85b0806f388477a839d1eba00dc1d48f6b0aea110406e9399024a016206ecef51a0a341c0398f2901ba3d1c0df8fcb0fce40fc0ce901d1ee1087e0ad821e83bb45cc0e241278882049a008c1dd00220fcc1fc862283bb07741d9421f838a45cc11e41e98b1e07a40d982fc83eb0a6c036852a83bb1b6435a40b58126110405a418584ee3d1a08ec2771b55046e79f811b1e9502de0b880630136102205ac09b05a1010e04d8170803700547ec8885106a006c163952f148d006e1289178802b0054021801b016a0b1c03040b585e600b200dc395002a006c31380ba8037002c00a82510036010c169832322f21b84a9a825f110a20d4a978277063e3d4c17080631ea237a40ee8eee80b70d5c7ac40438012006e00a801b02da078410f80608037005400d86270e92275c0b680b6803705b40c280b50592010a00ac0150036078400ec16d0011006e08c8395002a0784065839521ae045c258810b0ada002c00e84d70df60ac407686d923c207d408e801a803b55b4030401b8a42149c3b9830b0112182426b89f10b720a7200ac01b00b6007400a8113013201fe13b800c802b0b8400a8065855a0aac36c8d4d13e20fe41f9833b07ce0c2a00ac01500fd007602d80650231000e00e800285f354cc00140f581ea000a04ac0950005033600182ff01990bde1a580028097000c17f804a8117022c00142f585fe509a0bfc17f000506c60d8800285c30bfc1c1800282e3000c17f817085bb0bfca2342d78c02000a071c0e300050386070800285a30bfc2d7406b80d6000a0c9c19300050b3617f84d885970bfc1e6405f85fe017c001412785fe049a0cfc19f000504d609a80028593173400142c78ece000a162c56300050b0e00182ff06a1008e0118002857f0d34001400785fe001a159c4b300050a8617f9328853b16d40014297867a000a0b7c16f0005097e17f825e852b0b5c00141a18342000a03ac07500050a4e6be8002825f04bc0014115822a000a147c31b00050a2619c8002850f3a9c001428399be000a13fc2ff0d4909ee17c800284ef0b84001427396fe000a138c2ff0b92000a135c621000509a66c9800284cb12140014263ac22000a130cb850005097666e800284af2ba40014255919e000a125c2ff0a8909261638002848b0afc001423f80060bfc144423d9102000a11dd4e70005087e10f8002846b0bfc981423396a2000a118d151000508b6611800284570bfc1418002844f572c0014225aaa6000a111d5490005088630e8002841f0bfc8fa4209aa16000a103c00305fe095a0fec255000507e680d800283ef0bfca2141ed85fe0fa20f4c24b0005077e17f823f0005076e17f947283b30bfc11d800283af0bfc119800283ab493c00141d1a726000a0e7d17f00050736113800283970fbc00141c59936000a0e1cd8f0005070693f80028367000c17f93b08353215c00141a7a562000a0ccd2d50005063e9218002831344e40014183a1a2000a0becfe5000505ee431800282e74e3c001416b8b7e000a0adc6430005054e320800282a3183c001413f8c16000a091c6110005048617f90650005046617f8a7e822f0bfc55f410985fe100a07fc2ff127503ce20c800281d310a400140d9885a000a067c4310005030e21c8002817f199c00140bd886e000a05dc2ff147902de17f89d4816b0bfc51040ad8cd6000a052c1990005026609f80028113062400140818cda000a03fc2ff16bd01ee17f89ec80cb)))) (q (q (ReplayFast.packedGroup 6 0x141411180cb03cd005600a81a480730264170809e805b0024016803300b100b6019803906b600ec0168324807707240e98055001100e6004801505b6086c02a82b8806700540b681a4805f01640044023818e018c1d940158046044c37080148047008c089845f005e11040208038805f002402f80cf006600bc01e803b07e606cc11585f905fa012a01ec009019e07a4025403b801200bc26780390a22013a019c0330073017c0e44033801200540198539005e133c01180cf0a46044c0918d3300721cac38d8721007605da01cc03902b6074a01cc023005e133c00a80330a720104288803f0136044c01c83b9289e102a01cc0090e7e1434091802f099e008c0678523022600f43bd86eb0071013e11383788067008c01795650752110404a402f80c200bc2208032805f002402f80a5005e005413880610a6a008c7dd804f03c50186004802f00be029406782711f8100be004805f014a008c0678515005e078c12580610a763ee41a0809280c30024019805f0046029401781e30496076422083410b2a3ef2019c1970012017c0e4826106f100be0ef8515098a236486e81ed092600ca011c00900c2017c00a80cf039209c40cb873f099e019c017802306f2026c1d781e9060e01b46f34023801214340a9817f0622008a017c539088200bc1bc406784e20724260806f0012033c23c81e30682142c35b806704b200ac6f38ddf046a0932033c53900c6378a030c00900be005428a8703014a072407182610a6a018c1bc8441047640140f1405f80be065c37683070012033c0d0806d0a6e236a008c06900de004202fd1e300c64dbc3c384cf0a2a148c04182010db234ec17d954121b6132405181e3092e002427a81130676157c398817725b20fe201ec00911e623dc42988b7079e02fc19f850e805b002408082292696056c0ee4015801200540168703014a00f402cc037039100f60048515269e14fc0e481e30476024a016c02d007a01061bc8227001100f600a81c8805f002439f850d02460ab41dd8023050616e442888e5079e1d8c19f86b70d6a0eca016c197001200540e4873f005a00f4138847903c60a5442488f3140e122414981d2805b00240e4850d04e2080c06c84bd268e21ec84c876300121adc10180990392143401780631d7a349c0f1834108ce00b403483a9191e2172016c0991aee01b418340158012005401682970a42033c0f18509008212dc01e81970dda13ac2518379077601643a4826503aa0a0c0d4814b029e05341b2836310a2218409f815102d252d406b83450d724bda02cc015008200f41bc8153092e024c2918157031a0dac10e80e703d6055c1bc84970146074c05c817305a604440578c5503fe0c5c13680b08083002414b802d03c6033c037819700120d0428481d103f248b4110403d8882050a00ac2030012044c0168297144a022428280d9268e21ec42983d519263244151800901b20052016c02d0db2044c01e91a503e6055201ec009019e001403184f1205e007c290875709ba03dc1718ea11d5a31f417482bd1046136c814823906063912016c15703d60d4c194401580120b8c282811f032d002608480090029007612d82cc8013042401e801d00120464283805e803b00f4016801d0eae0264370803181da13c4085803104a60d1c13b80010322341466c86e9051e07641228058807b00f4084816d005a028c0f0873f13ae046416c82eb03ea02ea01ec061008200f4084404182da0782016c00b00e60074370810905be05b4004850704ba0bbc016401d803a1d5c04c82771d11007603c810900820b7c03381170a2a00743ab80e10826018414f86bd1efe003475440798212010416f91dd08260bc41c2407382120bc416f8384808301cc2678515003a01e407f804080f31cfc08489d7023101ce033851504ce035c08b817b00c1019e262804f0c7100760f0801d00ce141c084819910f242cc039823d00f501ce257820a80cf149c3ab82af005e0b840f08109005e018c75582df0eae096c66c817501da0564273801f00f2050202fcc2d0331015ea1d8120806f1d5c01b8057055e061202bc06700be015c10f8b8880cf015c0a4805f8406015e28680d900ae0a9443e888910f6426443c90b30976062402b84bb01b21d5c157803702460a742dc86b705661f5c7c58f871e8e1b84031803303e2068a02bca7500ab3f6443f88b7022900de01b875700a900de0918757055e015c10180d9006e0034146819703c6143406c82a510fa22240cf86bd258e3e8437785651ef606ac0f340378eae003401b405780ae065c3ab805700ce003402f81e280cf080c3a180670d7a05ba033c4650e861d5c0cd859502dd017e286828d2c02146c07d836d01d2080c152817d10f9015610f8054806f03ec01b81db1f81015602a805785be070c4768835051a0bc4187405582460034146805500ae094c1558b8915ea27bc37684c302d6033c0e7405780aa003402b8b6113de45e49329123056e23d457a8b83171222248d8405780aa0a9c5b0405581321434091828d0332221443f8835116e0c540e2828705d618ec13b9179058a0494098404d82e2013404d8077025a00d4256404b8172033413581731c5100e60bb838d013a34ca019d14d1a320b841b6400f82ba059411f400d84ee00342c3809109e2090c12082370072) (ReplayFast.packedGroup 6 0x17201fc16d007d00560b6845f00070054005800300e205cc05c80811c55005613b8003008205c400a40418186010c020400783ea001a017c11b000d006e017801b000d02561cc800680130b94004409185ae0022047c1b900110236081800681170aec004408786ce001a042d61f000d020e25f8008810300bc2d8407f841a001a03dd2eb001101e68bc800680eb405c003407384c6001a038c02f04a901b64eb800680d7150c004406787e20022030c231000d017e116800680bb35ac0044059844a001a02bd52f000d01561a1800880a70d0400440518a0a0022027c29b000d013614f800680970a44003404785da001a022c02f0d85010e0798008808300bc5ff403f805e272a01ec2ef000d00de18a8006806b00bc56c4029805e2b92011c02f15a100760178a76801b00bc545400380060004220809b04ee0264004802f1d121b8412d80410045000e13b8009005e007c0518001074a0e6c1d485b90882026c29282c315be00f428281991dbe21fc45b818309e60efc2db8a4919b2139c01580f915b212b4006816302f20abc67e4001805e00dc04d801d005a050c0498163014600a44aa8001000600d481b8a150599000e0008037003a00b4a4481ac80030024017802912aa00dc00e802d0286058c0498515080a026c067852509fa135431d84f307720efc01f81ad037601a419f800101921f2c42983d10a122b6481b834f001a022c001827f0dae034c123403f801200bc00e8029019e16e405688bb0f9e16dc0644029806e007401680b5007e13f426a8407077e00a201fc009006e007401680b50b72478c06780a9018a1f4445e80ad010218ec30482fd0db607f401ac0090b0e00dc067801d005a16e405480c50fa222f4056863b05fa0efc00f80a301261494a44812700ba02ca00ec525006e026c12d801d075e0eb403b80090b7201a40b680cf000a06e401f8163025204dc4a281ef0b1600d47b2812f032500fe004816d00d2033c00281b902c604a409b8945006a12b497a824f0e2e01d201ec02f007e002200ec02f001200dc12d816d013600f402282f5003a0b44020c069007f06e456f403d805e0024891816d007a255456f800d037201a4047403d83f600de01b803d014600fc06080ab224500fe004802f006e03b466c803d007e05b4067804115a60d047c88e391eb63c040f281f31e6e3ed444187ed0bd60b9c16080f71f450106004803719b200f401f816d019e14140cc81b910f601c42e78a410682085c7dc82b7011100fe004816d019e0b2c0f78cd91eb60d0456981b900e2290201ec037001200bc0b680cf15be14140cc887d007a2b648918cd908f21adc19f81c115c900f6004802f02da2b7c282819910fa212c25c83410512292201bc009019e117c08e807100de26c2018c10d02ae07ac0d5811101460b3c058402f800e002410f8009019e00240188123005e09dc9f1402f8eae081c0178277000e00c401e80370b1e16449eb82df00821f9c81f8043194e049401f404380623dc429c8f62808300c402085391eb60c0c77840419eba0c0c77a403f9e4e00c201ec007006200dc2c785910eae075c09293dd01f239f47328e851c7e0b7c028818a806f00dc3ab812102ae081c2b385fb010d00de004800705be070c171915a806300c43ab813480631d5c04c8009000e0b7c01b8157007a0adc0188009000e048c3ab832322f23ec413c80568063001c01e82df0eae00c201ec00902461b843bc8ed4805f17d4014402d8012033c087402b828e058c0a240279fb2002200ac0991ec9003e1708042800f00240168007002a05b400580470096550417d80410a4a009c04c81c9005e3ebc6958123056e00fc0318fb10d6e00f4a1d800f22d60152013c009002a00b402582fb2a8205b4005802b1f5e018c66c81e30a12009c0cb811f0405009e00a80270057148400a816d011212bc0158063009a1c6c38a86f90dee157c19681910b310136015801502da0224023804d07e6013a026c02b002a05b404484af00821494023825b009a1b6418c404f895e14840b687210e560fe4271833b08c200cc078822e8057001c00a816d011212bc29080470082026c292802d00960becaa0825b0016348416887210e561c6c1fc83f309c606c47c18205035e0c1c01581b71e390106020837880970054023825b02da002c085804b0df6013c0298099232a0fcc02c80331a6e12b41cb81bc80b334d407680558752582a029c04700820de404d8052808300540b6802d0082080a029c521002a011c025804f0df6042c2b6825b2c1e00ec02984f10959014e23086d909c5013e0b683f907ee465436c80988097002400a816d0016012c0164047801200540b6800b005a011c025c19704061bb425d850505c64c7a023c015008e042c158804b0a36336407280db0ad1012e004801502da002c170802d03c603041a0804b05c63e8a025c0f70059011e004801502da002c170802d2a820bec7d780992a6a078c1a080c11f45001e00a816d008e03bc00390a901ea15b41848194808f002401680cf03c6011c95d88792166069c0e9404782da080a020c0090a0a0eec0e5403f80121cfc28681230ec6014c02388e4807b002439f850d024601ac09b8733270e1adc37590830ec500ee26486d5061500ce170809702e100b60e980330406002400a80cf005a)) (q (ReplayFast.packedGroup 5 0x1adc0108d2f04ee0cba00ac00100161122009c00105c629d456b8749034e020c4798acf0b9e01ac004400f8006005c00040058002144c0014001801a003c0008005011a095c5314005801a003c002804b1509001600082e3003629c2000c003002a07ac194828500060014012801504fa0b5429081eb00761b64271801902ae0864009800080330014006800b002a04141fc845f05c225a2000c003001a001400a832909de009429081eb00761b642af81570146002c07e835509220ab4848803300de00046dc80190541006e01b882b2166069a00ac00d001e005400d80850e9201b45cd401b801a0054042801b001e2a2200ac00501121b8400a400f800a000c01686e105c2003c00a806501110056001877904e9003e00286e101ee0b8c011400d800a00344e486ed001e27044da809500f5003e0008413000a00344e489b500c201cc00488f90fb62712006c003000a23fc00791e30f0e012403189c3001a0b8c00a89c10012014c07b8fa6802b000c00682e3001e1e1c13486091a7500360078005012a0032007c003000a1c0c4e280c3001e2704000806326de270c95d8879216626d404a815b034e01643bf81570de21bcc3a384dd01ae030c95d887b0b9e12c40288005120223f48f5846d00aa153c4658044801f001403f89b4800b000c002816d21ae2b4c007800115960054034801d038e019a00ac00302da00140078001002a2a144a290d715a603b400584e72c162b7425a8a43041205ac46d88b704e602b2007c16d000a2514273800302da003c170825b00c600741d985b9000a005454290d715a603b4b058add096a290c8c888df106a021c538401d82da00144a28015150a002c034807714861b5c06481590f9a011c4188056802b05b4002894501da043400a82e104b652ec03b86d6802b000c065816d000a29c401e800100290016001800503d60094028819910f221640618521003a024486b80cb01da056436b84e7041e023cb0180690152582c00d8a831502022c1b8825b076632949e2401d800600140658005003e006c531400581da00140149649004e04e400e402782da001401480272c3a051426b825b01820b8c07b82e1011201f2014c0510332221441a828d006e0aa415a4027893204acb24801c800b00140858281056a008e13b8e7a800b05b4061800505c2096c076814100d2023a00fc0790006135c0128027110a20d401b828d003b028c00f84e7011e01a4015401584e605cc07b800b02e23eb2006c0030f0e016cad68322801311040004003803a000c05e8039002a000c01f83f500de008c000805f00ea00a400684cf00c6401401a80090a72) (q (ReplayFast.packedGroup 3 0x134025800f00622a22000c001001a000c0028013004a001c175800b006e20ac2a0806f0012024c00b801523c61e1c008401780020034005800705d600dc2a0806f001220ac00682eb00be08cc536401584662b3a009c0f7000f004c003801502c63ae200ac2e30029001e00a82e30006000400680150f0e02143a48007148d005600180eb0006005410a80788027000c009801703d60c7c1a48125046e0a6200bc27705c60052008c0630021004e000800b002e004c9f38f7f0032079408340198002002c17193e8802f000c000800b063e087409281e504ea14e40174013801a0004001800f009e0134005921f0026) (ReplayFast.packedGroup 0 0x3001a004c0128001051a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32877 : (runProg 6 (evenMask 217) (s32877,get4 s32877 0) p32877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h24 h63 h64 h70 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1163,Z5006,Z1163,Z1163⟩,⟨Z2034,Z5854,Z2034,Z2034⟩,⟨(R u113 Z2720 113),(R Z7060 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3762,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1407,(R (R Z5251 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u43 Z2213 43),(R Z6270 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,(R (R Z7338 u16 16) u24 24),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4055 u15 15) u79 79),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5355 u84 84),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨Z2329,(R Z6486 u24 24),Z2329,Z2329⟩,⟨(R Z3047 u127 127),Z7468,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4580,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R Z5570 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z6784 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7740 u64 64) u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1281 90),Z5034,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2057,(R Z5994 u94 94),Z2057,Z2057⟩,⟨Z2769,(R (R Z7117 u24 24) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3813,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1433,(R (R Z5269 u15 15) u79 79),Z1433,Z1433⟩,⟨(R u107 Z2235 107),(R Z6316 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2892,(R (R Z7362 u16 16) u94 94),Z2892,Z2892⟩⟩,⟨⟨Z589,(R (R (R Z4200 u15 15) u79 79) u87 87),Z589,Z589⟩,⟨Z1661,(R Z5387 u84 84),Z1661,Z1661⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6606,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3089,Z7552,Z3089,Z3089⟩⟩,⟨⟨Z960,Z4688,Z960,Z960⟩,⟨Z1878,Z5721,Z1878,Z1878⟩,⟨(R u49 Z2587 49),Z6810,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3315 u127 127),(R (R Z7796 u64 64) u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3639,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u90 Z1348 90),(R (R (R Z5202 u15 15) u79 79) u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2080,Z6116,Z2080,Z2080⟩,⟨(R u63 Z2795 63),(R Z7296 u16 16),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),Z3835,(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24)⟩,⟨Z1468,(R (R Z5287 u15 15) u79 79),Z1468,Z1468⟩,⟨(R u43 Z2251 43),Z6406,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2963,(R Z7384 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z613,(R (R Z4228 u15 15) u79 79),Z613,Z613⟩,⟨Z1742,(R Z5451 u22 22),Z1742,Z1742⟩,⟨Z2485,Z6692,Z2485,Z2485⟩,⟨(R u45 Z3111 45),(R Z7647 u24 24),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1005,(R (R Z4930 u15 15) u79 79),Z1005,Z1005⟩,⟨(R u109 Z1931 109),Z5766,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,Z6841,Z2647,Z2647⟩,⟨Z3339,(R Z7839 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1385,(R (R (R Z5220 u15 15) u22 22) u79 79),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6188 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2843,(R Z7317 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3866,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5307 u15 15) u79 79),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6450 u24 24),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2989,(R Z7402 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4304 u84 84),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u43 Z1789 43),(R Z5527 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R Z6766 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3178,(R Z7674 u24 24),Z3178,Z3178⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4957 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u70 Z1982 70),Z5808,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2676 u84 84),Z6864,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1168,Z5016,Z1168,Z1168⟩,⟨Z2043,Z5960,Z2043,Z2043⟩,⟨Z2734,(R Z7064 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z3767,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1411,(R (R Z5255 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u43 Z2222 43),(R Z6280 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2880,(R (R (R Z7342 u16 16) u24 24) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z547 107),Z4079,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5364 u84 84),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2334 45),Z6496,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3073 u64 64),(R Z7482 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4606,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1862,(R Z5578 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6791,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3303,(R Z7762 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1287 90),Z5044,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2061,Z6008,Z2061,Z2061⟩,⟨Z2774,Z7160,Z2774,Z2774⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨(R u90 Z1442 90),(R (R Z5273 u15 15) u79 79),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2239 107),Z6340,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2916,(R (R Z7368 u16 16) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z596,(R (R Z4208 u15 15) u79 79),Z596,Z596⟩,⟨Z1671,(R Z5393 u84 84),Z1671,Z1671⟩,⟨(R (R Z2456 u47 47) u64 64),Z6624,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3095,(R (R Z7577 u24 24) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4712,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1882,Z5729,Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z6822 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3320,Z7803,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z5206 u15 15) u79 79) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2089,(R Z6124 u24 24),Z2089,Z2089⟩,⟨(R u63 Z2807 63),(R Z7302 u16 16),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),Z3845,(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24)⟩,⟨Z1503,(R (R Z5292 u15 15) u79 79),Z1503,Z1503⟩,⟨(R u107 Z2271 107),Z6418,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2972 u26 26),(R Z7388 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z617,(R (R Z4238 u15 15) u79 79),Z617,Z617⟩,⟨Z1755,(R Z5481 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z6712 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7652 u24 24) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4934 u15 15) u79 79),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1949,Z5777,Z1949,Z1949⟩,⟨Z2651,Z6845,Z2651,Z2651⟩,⟨Z3392,(R Z7851 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z1390,(R (R (R Z5226 u15 15) u79 79) u87 87),Z1390,Z1390⟩,⟨Z2176,(R Z6232 u64 64),Z2176,Z2176⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7323 u16 16) u94 94),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z3875,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5328 u84 84) u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2316 109),(R (R Z6458 u24 24) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R Z7410 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4352 u22 22),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u107 Z1815 107),(R Z5545 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z6771 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3186,(R Z7679 u24 24),Z3186,Z3186⟩⟩,⟨⟨(R u70 Z1127 70),(R Z4969 u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1990,Z5818,Z1990,Z1990⟩,⟨(R Z2680 u84 84),Z6871,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z5021,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨Z2748,Z7099,Z2748,Z2748⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3774,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1419,(R (R Z5260 u15 15) u79 79),Z1419,Z1419⟩,⟨(R u107 Z2226 107),(R (R Z6290 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2884,(R (R Z7352 u16 16) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z559 u79 79),Z4104,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5373 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3077 u64 64),(R Z7506 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4630,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1867,Z5667,Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6796,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3307,(R Z7776 u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1306,(R (R (R (R Z5193 u15 15) u22 22) u79 79) u84 84),Z1306,Z1306⟩,⟨(R u8 Z2065 8),Z6016,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2781,(R Z7183 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R Z326 u15 15),Z3826,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1449,(R (R Z5278 u15 15) u79 79),Z1449,Z1449⟩,⟨(R u43 Z2243 43),Z6352,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2934 113),(R Z7372 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z603,(R (R Z4213 u15 15) u79 79),Z603,Z603⟩,⟨(R Z1675 u94 94),(R Z5401 u84 84),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6650 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3099,(R (R Z7604 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z991,(R (R (R Z4921 u15 15) u79 79) u84 84),Z991,Z991⟩,⟨Z1886,Z5750,Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z6827 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3324,(R Z7814 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R (R (R Z5212 u15 15) u22 22) u79 79),Z1360,Z1360⟩,⟨(R Z2099 u72 72),Z6152,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2834 u127 127),(R (R Z7306 u16 16) u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,(R (R Z5296 u15 15) u79 79),Z1507,Z1507⟩,⟨(R u107 Z2275 107),Z6430,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2979 90),(R Z7392 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R (R Z4243 u15 15) u79 79),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1772,(R Z5492 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6738,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3150 109),(R Z7660 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4941 u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1965 u6 6),Z5789,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2659,(R Z6850 u94 94),Z2659,Z2659⟩,Z3399⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3733,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1394,(R (R (R Z5230 u15 15) u79 79) u87 87),Z1394,Z1394⟩,⟨Z2198,(R Z6242 u16 16),Z2198,Z2198⟩,⟨Z2868,(R Z7329 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z499 90),Z3881,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u63 Z1576 63),(R (R Z5332 u84 84) u87 87),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2321 109),(R Z6468 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7428 u24 24),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z822,(R Z4404 u87 87),Z822,Z822⟩,⟨(R u107 Z1828 107),(R Z5556 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z6775 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3206 u94 94),(R (R Z7686 u24 24) u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z1134,Z4992,Z1134,Z1134⟩,⟨(R Z2018 u47 47),Z5828,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u49 Z2692 49),Z6876,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,Z5026,Z1254,Z1254⟩,⟨Z2052,Z5988,Z2052,Z2052⟩,⟨(R Z2759 u22 22),(R Z7110 u24 24),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1423,(R (R Z5264 u15 15) u79 79),Z1423,Z1423⟩,⟨(R u107 Z2230 107),(R Z6302 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2888,(R Z7357 u16 16),Z2888,Z2888⟩⟩,⟨⟨Z579,(R (R (R Z4195 u15 15) u22 22) u79 79),Z579,Z579⟩,⟨Z1657,(R Z5379 u84 84),Z1657,Z1657⟩,⟨(R u109 Z2361 109),(R Z6592 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3082,(R Z7534 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z954,Z4644,Z954,Z954⟩,⟨Z1874,Z5688,Z1874,Z1874⟩,⟨Z2574,Z6802,Z2574,Z2574⟩,⟨(R Z3311 u127 127),(R (R Z7786 u64 64) u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u90 Z1341 90),(R (R (R Z5198 u15 15) u79 79) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2069 8),(R Z6026 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2786,Z7272,Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3830,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1458,(R (R Z5282 u15 15) u79 79),Z1458,Z1458⟩,⟨(R u43 Z2247 43),(R Z6398 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R (R Z7376 u16 16) u64 64),Z2949,Z2949⟩⟩,⟨⟨Z609,(R (R Z4220 u15 15) u79 79),Z609,Z609⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5419 u22 22) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2481,Z6676,Z2481,Z2481⟩,⟨Z3103,(R Z7635 u24 24),Z3103,Z3103⟩⟩,⟨⟨Z998,(R (R Z4926 u15 15) u79 79),Z998,Z998⟩,⟨Z1890,Z5761,Z1890,Z1890⟩,⟨Z2628,Z6833,Z2628,Z2628⟩,⟨Z3328,(R Z7822 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1368,(R (R (R Z5216 u15 15) u22 22) u79 79),Z1368,Z1368⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6164,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7312 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,⟨(R Z1515 u94 94),(R (R Z5301 u15 15) u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2294,Z6440,Z2294,Z2294⟩,⟨(R u90 Z2985 90),(R (R Z7396 u16 16) u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4270 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1780,(R Z5499 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2510 113),Z6754,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3163,(R (R Z7666 u24 24) u64 64),Z3163,Z3163⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4947 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u70 Z1973 70),Z5799,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2666,Z6857,Z2666,Z2666⟩,Z3418⟩⟩,⟨⟨⟨Z182,Z3758,Z182,Z182⟩,⟨Z1399,(R (R Z5247 u15 15) u79 79),Z1399,Z1399⟩,⟨Z2204,(R (R Z6258 u16 16) u94 94),Z2204,Z2204⟩,⟨Z2872,(R (R (R Z7334 u16 16) u24 24) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z503 78),Z3885,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u63 Z1585 63),(R (R Z5337 u84 84) u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2325 109),(R Z6476 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3033 107),(R Z7452 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1847,(R Z5563 u87 87),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6779,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3210 u94 94),(R Z7711 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1159,Z5000,Z1159,Z1159⟩,⟨Z2026,Z5838,Z2026,Z2026⟩,⟨(R u113 Z2713 113),(R Z6883 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1164,Z5009,Z1164,Z1164⟩,⟨Z2035,Z5860,Z2035,Z2035⟩,⟨(R u113 Z2725 113),(R Z7061 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3763,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1408,(R (R Z5252 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R Z6272 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R (R Z7339 u16 16) u24 24),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4056 u15 15) u79 79),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5358 u84 84),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u45 Z2330 45),(R Z6488 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,Z7474,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4584,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R Z5572 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6787,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7742,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3601,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1283 90),Z5039,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2058 8),Z6000,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2771,Z7131,Z2771,Z2771⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3814,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1434 u26 26),(R (R Z5270 u15 15) u79 79),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2236 107),Z6320,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2893,(R (R Z7363 u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4205 u15 15) u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1668,(R Z5388 u84 84),Z1668,Z1668⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6612,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3091,(R Z7556 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z962,Z4696,Z962,Z962⟩,⟨Z1879,Z5722,Z1879,Z1879⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3316,Z7797,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3641,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z1349 90),(R (R (R Z5203 u15 15) u79 79) u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2081,Z6118,Z2081,Z2081⟩,⟨(R u63 Z2796 63),(R Z7297 u16 16),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3840,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1469,(R (R Z5288 u15 15) u79 79),Z1469,Z1469⟩,⟨(R u43 Z2252 43),Z6410,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2968 u26 26),(R Z7385 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z614,(R (R Z4232 u15 15) u79 79),Z614,Z614⟩,⟨Z1748,(R Z5454 u22 22),Z1748,Z1748⟩,⟨Z2486,Z6696,Z2486,Z2486⟩,⟨(R u45 Z3115 45),(R Z7648 u24 24),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1009,(R (R Z4931 u15 15) u79 79),Z1009,Z1009⟩,⟨(R u109 Z1936 109),Z5769,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2648,Z6842,Z2648,Z2648⟩,⟨Z3341,(R Z7841 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1387,(R (R (R Z5223 u15 15) u79 79) u87 87),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6204,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,(R (R Z7319 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z486 78),Z3868,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5308 u15 15) u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2313 109),(R Z6452 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2990 90),Z7405,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4306 u84 84),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u43 Z1801 43),(R Z5533 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R (R Z6767 u16 16) u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R Z7675 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1122,(R Z4960 u22 22),Z1122,Z1122⟩,⟨(R u70 Z1985 70),Z5809,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2677 u84 84),(R Z6868 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3555,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1170 u24 24),Z5017,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2044,(R Z5966 u16 16),Z2044,Z2044⟩,⟨Z2737,(R Z7065 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u1 Z211 1),Z3769,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1412,(R (R Z5256 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z6282 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2881,(R (R Z7344 u16 16) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z548 107),Z4084,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1625,(R Z5367 u84 84),Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z6516,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3074 u64 64),(R Z7502 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),Z4608,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1863,(R Z5579 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6792 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3304,(R Z7765 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u90 Z1290 90),Z5047,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u8 Z2062 8),Z6010,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2775,(R Z7171 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z303 8),Z3821,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u90 Z1443 90),(R (R Z5274 u15 15) u79 79),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2240 107),(R Z6346 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z597,(R (R Z4209 u15 15) u79 79),Z597,Z597⟩,⟨(R Z1672 u94 94),(R Z5394 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6626 u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3096,(R Z7587 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4716,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1883,Z5740,Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R Z6823 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3321,Z7804,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R (R Z5208 u15 15) u22 22) u79 79) u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2092,Z6132,Z2092,Z2092⟩,⟨Z2810,(R Z7303 u16 16),Z2810,Z2810⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨Z1504,(R (R Z5293 u15 15) u79 79),Z1504,Z1504⟩,⟨(R u107 Z2272 107),Z6420,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,(R Z7389 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z618,(R (R Z4240 u15 15) u79 79),Z618,Z618⟩,⟨Z1756,(R Z5483 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R Z6732 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3137 109),(R (R Z7654 u24 24) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1042,(R (R Z4935 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1955,Z5780,Z1955,Z1955⟩,⟨Z2652,Z6846,Z2652,Z2652⟩,Z3393⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3719,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1391,(R (R (R Z5227 u15 15) u79 79) u87 87),Z1391,Z1391⟩,⟨Z2177,(R Z6234 u16 16),Z2177,Z2177⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7324 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z3878,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1572,(R (R Z5329 u84 84) u87 87),Z1572,Z1572⟩,⟨(R u109 Z2317 109),(R (R Z6460 u24 24) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R Z7424 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z815 78),(R Z4360 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u107 Z1818 107),(R Z5546 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z6772 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3189,(R (R Z7681 u24 24) u64 64),Z3189,Z3189⟩⟩,⟨⟨Z1128,(R Z4970 u87 87),Z1128,Z1128⟩,⟨Z1996,Z5819,Z1996,Z1996⟩,⟨Z2681,Z6872,Z2681,Z2681⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5023,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2049,Z5980,Z2049,Z2049⟩,⟨Z2751,(R Z7107 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3793,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1420,(R (R Z5261 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u107 Z2227 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,(R (R Z7353 u16 16) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z565,(R (R (R Z4192 u15 15) u79 79) u84 84),Z565,Z565⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5374 u84 84),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6568 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3078 u64 64),(R Z7507 u24 24),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4632,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1869,Z5669,Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R Z6797 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3308,(R Z7777 u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1335 90),(R (R (R (R Z5194 u15 15) u79 79) u84 84) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2066,Z6020,Z2066,Z2066⟩,⟨Z2783,(R (R Z7187 u16 16) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3827,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1451 90),(R (R Z5279 u15 15) u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),(R Z6356 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2937 113),(R Z7373 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z605,(R (R Z4214 u15 15) u79 79),Z605,Z605⟩,⟨(R Z1677 u94 94),(R Z5405 u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2478,Z6658,Z2478,Z2478⟩,⟨Z3100,Z7606,Z3100,Z3100⟩⟩,⟨⟨Z992,(R (R (R Z4922 u15 15) u22 22) u79 79),Z992,Z992⟩,⟨Z1887,Z5755,Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3325,(R Z7816 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1361,(R (R (R Z5213 u15 15) u22 22) u79 79),Z1361,Z1361⟩,⟨(R Z2100 u72 72),Z6156,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7308 u16 16) u24 24),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R (R Z5298 u15 15) u79 79),Z1510,Z1510⟩,⟨(R u107 Z2276 107),Z6432,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2982 90),(R Z7393 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4244 u15 15) u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1775,(R Z5494 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3151 109),(R Z7661 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4942 u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z1966 u6 6),Z5791,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2660,(R Z6851 u94 94),Z2660,Z2660⟩,Z3412⟩⟩,⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨Z1395,(R (R (R Z5231 u15 15) u79 79) u87 87),Z1395,Z1395⟩,⟨Z2201,(R (R Z6246 u16 16) u24 24),Z2201,Z2201⟩,⟨Z2869,(R (R Z7331 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨Z500,Z3882,Z500,Z500⟩,⟨Z1577,(R (R Z5333 u84 84) u87 87),Z1577,Z1577⟩,⟨(R u109 Z2322 109),(R Z6470 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7429 u24 24),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z4412 u87 87),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R u107 Z1830 107),(R Z5557 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),(R Z6776 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3207 u94 94),(R (R Z7687 u24 24) u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u70 Z1137 70),Z4993,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2020 u47 47),Z5829,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u49 Z2694 49),(R Z6877 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1275 u26 26),Z5031,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2053 8),Z5989,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2762,(R Z7112 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1430,(R (R Z5265 u15 15) u79 79),Z1430,Z1430⟩,⟨(R u107 Z2232 107),(R Z6304 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2889,(R Z7358 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4196 u15 15) u22 22) u79 79),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1658,(R Z5380 u84 84),Z1658,Z1658⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3083,(R (R Z7538 u64 64) u94 94),Z3083,Z3083⟩⟩,⟨⟨Z957,Z4662,Z957,Z957⟩,⟨Z1875,Z5699,Z1875,Z1875⟩,⟨Z2575,Z6804,Z2575,Z2575⟩,⟨(R Z3312 u127 127),(R (R Z7790 u64 64) u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1342 90),(R (R (R Z5199 u15 15) u79 79) u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2076,(R Z6028 u64 64),Z2076,Z2076⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3831,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R Z1464 u84 84),(R (R Z5283 u15 15) u79 79),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2248 43),(R Z6400 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,(R Z7377 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z610,(R (R Z4222 u15 15) u79 79),Z610,Z610⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5443 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,Z6680,Z2482,Z2482⟩,⟨Z3104,(R (R Z7642 u24 24) u64 64),Z3104,Z3104⟩⟩,⟨⟨Z999,(R (R Z4927 u15 15) u79 79),Z999,Z999⟩,⟨(R u45 Z1892 45),Z5763,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2642,Z6834,Z2642,Z2642⟩,⟨Z3333,(R Z7829 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1369,(R (R (R Z5217 u15 15) u22 22) u79 79),Z1369,Z1369⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6168 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7314 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z474,Z3862,Z474,Z474⟩,⟨(R Z1516 u94 94),(R (R Z5303 u15 15) u79 79),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,(R (R Z7397 u16 16) u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u109 Z664 109),(R Z4274 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1781,(R Z5522 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2511 113),Z6758,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3165,(R Z7667 u24 24),Z3165,Z3165⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4948 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1975,Z5802,Z1975,Z1975⟩,⟨Z2668,Z6858,Z2668,Z2668⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3759,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1400,(R (R Z5248 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2205,(R (R Z6260 u16 16) u94 94),Z2205,Z2205⟩,⟨Z2873,(R (R Z7335 u16 16) u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3886,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u63 Z1587 63),(R (R Z5338 u84 84) u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2326 109),(R Z6478 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3035 107),(R Z7456 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4560,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R Z5564 u87 87),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6780,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7732 u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1160,Z5002,Z1160,Z1160⟩,⟨Z2028,Z5839,Z2028,Z2028⟩,⟨(R u113 Z2714 113),(R Z7054 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1166,Z5010,Z1166,Z1166⟩,⟨Z2038,Z5866,Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R Z7062 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨Z1409,(R (R Z5253 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u43 Z2216 43),(R Z6274 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,(R (R Z7340 u16 16) u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z522 43),(R Z4060 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5360 u84 84),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2331 45),(R (R Z6490 u24 24) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3054,(R Z7478 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z883,Z4592,Z883,Z883⟩,⟨Z1858,(R Z5573 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6788,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3301,(R Z7747 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1284 90),Z5042,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2059 8),Z6005,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2772,(R (R Z7144 u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3816,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1435 u26 26),(R (R Z5271 u15 15) u79 79),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2237 107),Z6332,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2898 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4206 u15 15) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1669,(R Z5390 u84 84),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6616,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3093,(R Z7560 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z982,Z4700,Z982,Z982⟩,⟨Z1880,Z5723,Z1880,Z1880⟩,⟨(R u113 Z2602 113),(R Z6819 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3317,Z7798,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3642,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u90 Z1353 90),(R (R (R Z5204 u15 15) u79 79) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2797,(R Z7299 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),Z3842,(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24)⟩,⟨Z1471,(R (R Z5289 u15 15) u79 79),Z1471,Z1471⟩,⟨(R u107 Z2269 107),Z6412,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2970 u26 26),(R Z7386 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z615,(R (R Z4234 u15 15) u79 79),Z615,Z615⟩,⟨Z1749,(R Z5473 u22 22),Z1749,Z1749⟩,⟨(R u49 Z2490 49),(R Z6700 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7649 u24 24),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4932 u15 15) u79 79),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1939,Z5771,Z1939,Z1939⟩,⟨Z2649,Z6843,Z2649,Z2649⟩,⟨Z3357,(R Z7842 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1388,(R (R (R Z5224 u15 15) u79 79) u87 87),Z1388,Z1388⟩,⟨Z2155,Z6220,Z2155,Z2155⟩,⟨Z2852,(R (R Z7320 u16 16) u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z488 90),Z3873,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5310 u15 15) u79 79),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2314 109),(R Z6454 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2991 90),Z7406,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4336 u22 22),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u43 Z1802 43),(R Z5543 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2516 113),(R Z6769 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3181 u64 64),(R (R Z7677 u24 24) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u70 Z1124 70),(R Z4961 u22 22),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1988 70),Z5811,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2678 u84 84),Z6869,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1242,Z5018,Z1242,Z1242⟩,⟨Z2046,(R Z5968 u16 16),Z2046,Z2046⟩,⟨Z2742,(R (R Z7067 u16 16) u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1413,(R (R Z5258 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R Z6284 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2882,(R Z7345 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z554 107),Z4086,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1626,(R Z5369 u84 84),Z1626,Z1626⟩,⟨(R u45 Z2337 45),(R Z6532 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3075 u64 64),(R (R Z7503 u24 24) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4612,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1864,Z5653,Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6793,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3305,(R Z7770 u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1293,Z5048,Z1293,Z1293⟩,⟨Z2063,Z6012,Z2063,Z2063⟩,⟨Z2778,(R (R Z7176 u16 16) u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z306 8),Z3823,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1445,(R (R Z5275 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u107 Z2241 107),(R Z6348 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2924 113),(R Z7370 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z599,(R (R Z4211 u15 15) u79 79),Z599,Z599⟩,⟨(R Z1673 u94 94),(R Z5399 u84 84),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6628 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3097,Z7589,Z3097,Z3097⟩⟩,⟨⟨(R Z986 u84 84),Z4722,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1884,Z5741,Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R Z6824 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3322,Z7805,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (R Z5210 u15 15) u22 22) u79 79),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2097 u72 72),(R Z6136 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2816,(R Z7304 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z411 1),Z3848,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1505,(R (R Z5294 u15 15) u79 79),Z1505,Z1505⟩,⟨(R u107 Z2273 107),Z6422,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2976 90),(R Z7390 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4241 u15 15) u79 79),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1768,(R Z5490 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6733,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3139 109),(R (R Z7655 u24 24) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z4938 u84 84) u87 87),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1960,Z5781,Z1960,Z1960⟩,⟨Z2653,(R Z6847 u64 64),Z2653,Z2653⟩,Z3395⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3721,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1392,(R (R (R Z5228 u15 15) u79 79) u87 87),Z1392,Z1392⟩,⟨Z2178,(R Z6236 u16 16),Z2178,Z2178⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7326 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3879,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1573,(R (R Z5330 u84 84) u87 87),Z1573,Z1573⟩,⟨(R u109 Z2319 109),(R Z6464 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7425 u24 24) u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4384 u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u107 Z1819 107),(R Z5548 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z6773 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3195,(R Z7682 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R u70 Z1131 70),(R Z4971 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2006,Z5820,Z2006,Z2006⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5024,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2050,(R Z5982 u24 24),Z2050,Z2050⟩,⟨(R Z2756 u22 22),(R Z7108 u24 24),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3794,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1421,(R (R Z5262 u15 15) u79 79),Z1421,Z1421⟩,⟨(R u107 Z2228 107),Z6298,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2886,(R Z7354 u16 16),Z2886,Z2886⟩⟩,⟨⟨Z568,(R (R (R Z4193 u15 15) u22 22) u79 79),Z568,Z568⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5376 u84 84),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6570 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3079,(R (R Z7511 u24 24) u64 64),Z3079,Z3079⟩⟩,⟨⟨Z936,Z4636,Z936,Z936⟩,⟨Z1870,Z5680,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3309,(R (R Z7781 u64 64) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1336 90),(R (R (R Z5196 u15 15) u79 79) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2067 8),Z6022,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2784,(R (R Z7237 u24 24) u64 64),Z2784,Z2784⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3828,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 Z1452 90),(R (R Z5280 u15 15) u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2245 43),Z6372,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2942,(R Z7374 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z606,(R (R Z4215 u15 15) u79 79),Z606,Z606⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5409 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,(R Z6670 u64 64),Z2479,Z2479⟩,⟨Z3101,(R Z7611 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z993,(R (R (R Z4923 u15 15) u79 79) u87 87),Z993,Z993⟩,⟨Z1888,Z5758,Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6829,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3326,Z7819,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,(R (R (R Z5214 u15 15) u22 22) u79 79),Z1362,Z1362⟩,⟨(R Z2101 u72 72),Z6158,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2836 u87 87),(R Z7309 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,⟨(R Z1513 u94 94),(R (R Z5299 u15 15) u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),Z6434,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2983,(R (R Z7394 u16 16) u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4246 u15 15) u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1778,(R Z5496 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z6743,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3153 u127 127),(R Z7662 u24 24),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1076,(R Z4944 u84 84),Z1076,Z1076⟩,⟨(R Z1967 u6 6),Z5792,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2662,(R (R Z6855 u64 64) u94 94),Z2662,Z2662⟩,Z3415⟩⟩,⟨⟨⟨Z165,Z3738,Z165,Z165⟩,⟨Z1397,(R (R (R Z5232 u15 15) u79 79) u87 87),Z1397,Z1397⟩,⟨Z2202,(R (R Z6248 u16 16) u24 24),Z2202,Z2202⟩,⟨Z2870,(R (R Z7332 u16 16) u24 24),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z501 90),Z3883,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u63 Z1579 63),(R (R Z5335 u84 84) u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2323 109),(R Z6472 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7433 u24 24) u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4508,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R Z5559 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z6777 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3208 u94 94),Z7689,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u70 Z1140 70),Z4997,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2021 u47 47),Z5833,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2708 113),(R Z6880 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1276 u26 26),Z5032,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2054,Z5990,Z2054,Z2054⟩,⟨Z2763,(R Z7113 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1431,(R (R Z5266 u15 15) u79 79),Z1431,Z1431⟩,⟨(R u107 Z2233 107),Z6308,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2890,(R Z7359 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4197 u15 15) u79 79) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1659,(R Z5385 u84 84),Z1659,Z1659⟩,⟨(R u109 Z2363 109),(R (R Z6600 u64 64) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3085,Z7540,Z3085,Z3085⟩⟩,⟨⟨Z958,Z4676,Z958,Z958⟩,⟨Z1876,Z5715,Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3313 u127 127),(R (R Z7793 u64 64) u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1343 90),(R (R (R Z5200 u15 15) u79 79) u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2077,(R Z6108 u16 16),Z2077,Z2077⟩,⟨(R u63 Z2789 63),(R Z7294 u16 16),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3832,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1466,(R (R Z5285 u15 15) u79 79),Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R Z6402 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2958,(R (R Z7382 u16 16) u64 64),Z2958,Z2958⟩⟩,⟨⟨Z611,(R (R Z4224 u15 15) u79 79),Z611,Z611⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5445 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R Z6686 u64 64),Z2483,Z2483⟩,⟨Z3105,(R Z7644 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z1003,(R (R Z4928 u15 15) u79 79),Z1003,Z1003⟩,⟨(R u109 Z1918 109),Z5764,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,(R Z6839 u94 94),Z2645,Z2645⟩,⟨Z3335,(R Z7832 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,(R (R (R Z5218 u15 15) u22 22) u79 79),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6182,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,(R Z7315 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3863,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1517 u94 94),(R (R Z5304 u15 15) u79 79),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6446 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2987 90),(R Z7399 u24 24),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4289 u84 84),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1782,(R Z5523 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R Z6764 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3167,(R (R Z7672 u24 24) u64 64),Z3167,Z3167⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4949 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u70 Z1979 70),Z5803,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2671,(R Z6862 u64 64),Z2671,Z2671⟩,Z3433⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3760,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1401,(R (R Z5249 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2206,(R Z6262 u16 16),Z2206,Z2206⟩,⟨Z2874,(R (R Z7336 u16 16) u24 24),Z2874,Z2874⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4053 u15 15) u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u63 Z1590 63),(R Z5353 u84 84),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2327 109),(R Z6480 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3041 107),(R (R Z7460 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z5566 u87 87),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6781 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7733 u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1161,Z5003,Z1161,Z1161⟩,⟨Z2029,Z5844,Z2029,Z2029⟩,⟨(R u113 Z2718 113),(R Z7055 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,Z5012,Z1167,Z1167⟩,⟨Z2041,Z5869,Z2041,Z2041⟩,⟨Z2731,(R Z7063 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z205 1),Z3765,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1410,(R (R Z5254 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u43 Z2218 43),(R Z6278 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,(R (R Z7341 u16 16) u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z542 107),Z4077,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5361 u84 84),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2332 45),(R (R Z6492 u24 24) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,Z7479,Z3067,Z3067⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4604,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1859,(R Z5574 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6789,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3302,(R Z7758 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1286 90),Z5043,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,Z6006,Z2060,Z2060⟩,⟨Z2773,Z7146,Z2773,Z2773⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3817,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1440 90),(R (R Z5272 u15 15) u79 79),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2238 107),Z6336,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R (R Z7367 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z593,(R (R Z4207 u15 15) u79 79),Z593,Z593⟩,⟨Z1670,(R Z5392 u84 84),Z1670,Z1670⟩,⟨Z2435,Z6620,Z2435,Z2435⟩,⟨Z3094,(R Z7572 u24 24),Z3094,Z3094⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4704,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1881,Z5728,Z1881,Z1881⟩,⟨(R u113 Z2603 113),(R (R Z6820 u24 24) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3318,(R Z7802 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z5205 u15 15) u79 79) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2086,(R Z6122 u24 24),Z2086,Z2086⟩,⟨(R u63 Z2802 63),(R Z7301 u16 16),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3843,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1477,(R (R Z5290 u15 15) u79 79),Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R Z6414 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2971 u26 26),(R (R Z7387 u16 16) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z616,(R (R Z4236 u15 15) u79 79),Z616,Z616⟩,⟨Z1754,(R Z5475 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R Z6708 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7651 u24 24) u64 64),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4933 u15 15) u79 79),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1943,Z5772,Z1943,Z1943⟩,⟨Z2650,Z6844,Z2650,Z2650⟩,⟨Z3382,Z7846,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3713,Z139,Z139⟩,⟨Z1389,(R (R (R Z5225 u15 15) u79 79) u87 87),Z1389,Z1389⟩,⟨Z2175,(R Z6230 u64 64),Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R Z7321 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3874,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5317 u22 22) u84 84),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2315 109),(R Z6456 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2992 90),Z7407,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4350 u22 22),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1807,(R Z5544 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2517 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),(R Z7678 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1125,(R Z4963 u22 22),Z1125,Z1125⟩,⟨(R u70 Z1989 70),Z5814,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2679 u84 84),Z6870,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z5019,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2047,Z5972,Z2047,Z2047⟩,⟨Z2746,(R Z7095 u24 24),Z2746,Z2746⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3773,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1418,(R (R Z5259 u15 15) u79 79),Z1418,Z1418⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z6289 u16 16) u64 64),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2883,(R Z7348 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z558 107),Z4088,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5371 u84 84),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2356 109),Z6540,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3076,(R Z7504 u24 24),Z3076,Z3076⟩⟩,⟨⟨(R u90 Z926 90),Z4616,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1866,Z5654,Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R Z6794 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3306,(R (R Z7775 u64 64) u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1299,Z5054,Z1299,Z1299⟩,⟨(R u8 Z2064 8),Z6014,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2780,(R Z7180 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z310 8),Z3825,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1446,(R (R Z5277 u15 15) u79 79),Z1446,Z1446⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z7371 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z602,(R (R Z4212 u15 15) u79 79),Z602,Z602⟩,⟨(R Z1674 u94 94),(R Z5400 u84 84),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6640,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3098,(R Z7596 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R Z988 u87 87),Z4724,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1885,Z5744,Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z6825 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3323,(R Z7807 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z5211 u15 15) u22 22) u79 79),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2098 u72 72),Z6140,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2819,(R Z7305 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,(R (R Z5295 u15 15) u79 79),Z1506,Z1506⟩,⟨(R u107 Z2274 107),Z6426,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2978,(R (R Z7391 u16 16) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4242 u15 15) u79 79),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1771,(R Z5491 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6734,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3141 109),(R (R (R Z7659 u24 24) u64 64) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4940 u84 84),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1964,Z5783,Z1964,Z1964⟩,⟨Z2654,(R Z6849 u94 94),Z2654,Z2654⟩,Z3397⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3724,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1393,(R (R (R Z5229 u15 15) u79 79) u87 87),Z1393,Z1393⟩,⟨Z2195,(R Z6238 u16 16),Z2195,Z2195⟩,⟨Z2867,(R Z7327 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z498 78),Z3880,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1574,(R (R Z5331 u84 84) u87 87),Z1574,Z1574⟩,⟨(R u109 Z2320 109),(R Z6466 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3009 43),(R Z7426 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4386 u87 87),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1827 107),(R Z5549 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R Z6774 u16 16),Z2522,Z2522⟩,⟨Z3205,(R (R Z7684 u24 24) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u70 Z1133 70),(R Z4974 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2017 u47 47),Z5821,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u49 Z2688 49),Z6874,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5025,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2051,(R Z5984 u24 24),Z2051,Z2051⟩,⟨(R Z2757 u22 22),(R (R Z7109 u24 24) u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z231 65),Z3795,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1422,(R (R Z5263 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u107 Z2229 107),Z6300,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2887,(R Z7356 u16 16),Z2887,Z2887⟩⟩,⟨⟨Z573,(R (R (R Z4194 u15 15) u22 22) u79 79),Z573,Z573⟩,⟨Z1656,(R Z5377 u84 84),Z1656,Z1656⟩,⟨(R u109 Z2360 109),(R Z6572 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,Z7526,Z3080,Z3080⟩⟩,⟨⟨Z941,Z4640,Z941,Z941⟩,⟨Z1873,Z5682,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3310,(R Z7782 u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1337 90),(R (R (R Z5197 u15 15) u79 79) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2068 8),(R Z6025 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2785,(R (R Z7264 u64 64) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3829,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1455 90),(R (R Z5281 u15 15) u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2246 43),Z6392,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2946,(R Z7375 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z608,(R (R Z4216 u15 15) u79 79),Z608,Z608⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5415 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2480,(R Z6672 u64 64),Z2480,Z2480⟩,⟨Z3102,Z7612,Z3102,Z3102⟩⟩,⟨⟨Z997,(R (R Z4925 u15 15) u79 79),Z997,Z997⟩,⟨Z1889,Z5759,Z1889,Z1889⟩,⟨Z2626,Z6832,Z2626,Z2626⟩,⟨Z3327,Z7820,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1365,(R (R (R Z5215 u15 15) u22 22) u79 79),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6160,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7310 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨(R Z1514 u94 94),(R (R Z5300 u15 15) u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2278 107),Z6438,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2984,(R Z7395 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4248 u15 15) u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1779,(R Z5497 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R Z6747 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,(R Z7663 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z1077,(R Z4946 u84 84),Z1077,Z1077⟩,⟨(R Z1969 u6 6),Z5798,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2665,Z6856,Z2665,Z2665⟩,Z3417⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z1398,(R (R (R Z5233 u15 15) u79 79) u87 87),Z1398,Z1398⟩,⟨Z2203,(R Z6254 u16 16),Z2203,Z2203⟩,⟨Z2871,(R (R Z7333 u16 16) u24 24),Z2871,Z2871⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3884,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u63 Z1581 63),(R (R Z5336 u84 84) u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2324 109),(R Z6474 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3028 107),Z7448,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4544,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,(R Z5561 u87 87),Z1840,Z1840⟩,⟨(R u49 Z2526 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3209 u94 94),(R (R Z7704 u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z1143 u94 94),Z4999,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2025,Z5835,Z2025,Z2025⟩,⟨(R u113 Z2712 113),(R Z6882 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1279 u26 26),Z5033,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2056 8),Z5992,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2764,(R Z7115 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3811,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1432,(R (R Z5268 u15 15) u79 79),Z1432,Z1432⟩,⟨(R u107 Z2234 107),Z6312,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2891,(R (R Z7361 u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4199 u15 15) u79 79) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1660,(R Z5386 u84 84),Z1660,Z1660⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6604,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3087,(R Z7545 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z959,Z4684,Z959,Z959⟩,⟨Z1877,Z5719,Z1877,Z1877⟩,⟨(R u49 Z2579 49),Z6808,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3314 u127 127),(R (R Z7795 u64 64) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1347 90),(R (R (R Z5201 u15 15) u79 79) u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2078,Z6112,Z2078,Z2078⟩,⟨(R u63 Z2792 63),(R (R Z7295 u16 16) u24 24),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u8 Z360 8),Z3833,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1467,(R (R Z5286 u15 15) u79 79),Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R Z6404 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2960,(R Z7383 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z612,(R (R Z4226 u15 15) u79 79),Z612,Z612⟩,⟨Z1731,(R Z5447 u22 22),Z1731,Z1731⟩,⟨Z2484,(R Z6688 u64 64),Z2484,Z2484⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7646 u24 24),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1004,(R (R Z4929 u15 15) u79 79),Z1004,Z1004⟩,⟨(R u109 Z1930 109),Z5765,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2646,Z6840,Z2646,Z2646⟩,⟨Z3337,(R Z7836 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1384,(R (R (R Z5219 u15 15) u22 22) u79 79),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6186 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,(R Z7316 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3864,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1523,(R (R Z5305 u15 15) u79 79),Z1523,Z1523⟩,⟨(R u45 Z2309 45),(R Z6448 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2988 90),Z7401,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4296 u84 84),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1784,(R Z5524 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R Z6765 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3176,(R Z7673 u24 24),Z3176,Z3176⟩⟩,⟨⟨Z1093,(R Z4950 u84 84),Z1093,Z1093⟩,⟨Z1981,Z5807,Z1981,Z1981⟩,⟨Z2675,Z6863,Z2675,Z2675⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3761,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1404,(R (R Z5250 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u43 Z2212 43),(R Z6264 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2875,(R (R Z7337 u16 16) u24 24),Z2875,Z2875⟩⟩,⟨⟨Z512,(R (R Z4054 u15 15) u79 79),Z512,Z512⟩,⟨Z1599,(R Z5354 u84 84),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z6484 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3045 107),(R Z7467 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4572,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R Z5567 u87 87),Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z6783,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7735 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1162,Z5004,Z1162,Z1162⟩,⟨Z2032,Z5845,Z2032,Z2032⟩,⟨(R u113 Z2719 113),(R (R Z7056 u16 16) u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32877 ok32877)
