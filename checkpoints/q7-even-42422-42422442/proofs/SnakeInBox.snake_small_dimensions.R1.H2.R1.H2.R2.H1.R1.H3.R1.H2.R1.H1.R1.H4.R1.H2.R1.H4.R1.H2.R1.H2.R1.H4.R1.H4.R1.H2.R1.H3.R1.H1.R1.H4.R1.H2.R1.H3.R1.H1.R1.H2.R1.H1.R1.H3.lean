import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23730 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7822131135164449013776) (lf 90119) (lf 90119)) (node (lf 12416524425) (lf 140752454975524) (lf 12416524425) (lf 12416524425)) (node (lf 8265082710607389065360) (lf 7010528450110397169700) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 25636552814)) (node (node (lf 7379382255801213173892) (lf 7527136356769936703512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3422855189) (lf 1044909887320457224) (lf 3422855189) (lf 3422855189)) (node (lf 614427) (lf 855777391849996330) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 10268876933) (lf 1008893186003435550) (lf 10268876933) (lf 10268876933)) (node (lf 21475369020) (lf 140750642249740) (lf 21475369020) (lf 21475369020)) (node (lf 16443547845) (lf 8560172060188781084734) (lf 16443547845) (lf 16443547845)) (lf 3506553)) (node (node (lf 8191075032088930599054) (lf 1008906380142968886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 1153025968144105492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7584211023) (lf 918828892922937388))) (node (node (node (lf 7158066364012550996100) (lf 7379562399781945344016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 14161674300) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704738771093) (lf 1062950678135930916) (lf 134704738771093) (lf 134704738771093)) (lf 3547567)) (node (node (lf 9887652990688889487364) (lf 927825094175735832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107859607) (lf 78069352218636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 1153051258388316202) (lf 1827023) (lf 1827023)) (lf 3457353)) (node (node (lf 12282159251) (lf 8855301938875533361192) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 8707601871202370748430) (lf 1663171) (lf 1663171)) (lf 66528037642343) (lf 878307490117713936)) (node (node (lf 12953329809) (lf 927847084408291392) (lf 12953329809) (lf 12953329809)) (node (lf 51132458639373) (lf 1044926383753330726) (lf 51132458639373) (lf 51132458639373)) (lf 132507192074449) (lf 900827140743299136))) (node (node (node (lf 882795696851320965) (lf 1080943083460100112) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1958055) (lf 87970057519112) (lf 1958055) (lf 1958055)) (node (lf 1777863) (lf 1044949473765949476) (lf 1777863) (lf 1777863)) (lf 3408153)) (node (node (lf 113810124955787) (lf 7379472335485979164702) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717040758936) (lf 855774093314916364) (lf 101717040758936) (lf 101717040758936)) (node (lf 876647) (lf 13960151100) (lf 876647) (lf 876647)) (lf 3391835)) (node (node (lf 101715094446217) (lf 7600923344060025405484) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412634141899923931268) (lf 1062963870799069198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080992018976014504) (lf 1008895936929988632)) (node (node (lf 88255274378863047984037892) (lf 8855392030659290234956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920480632667160590) (lf 129754721419372) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 66528306159701) (lf 1080973874818842696))) (node (node (node (lf 79791760605864921497911300) (lf 8855193843688383250456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953428137) (lf 936839991085285384) (lf 12953428137) (lf 12953428137)) (node (lf 6510288969) (lf 1044926379994873894) (lf 6510288969) (lf 6510288969)) (lf 3162407)) (node (node (lf 10805715081) (lf 8265006123018195828766) (lf 10805715081) (lf 10805715081)) (node (lf 35738356211743) (lf 140748897206284) (lf 35738356211743) (lf 35738356211743)) (node (lf 8929278100447367282850) (lf 140750239547452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178861)) (node (node (lf 10671579283) (lf 1080958476622889004) (lf 10671579283) (lf 10671579283)) (node (lf 12101460469257547055112) (lf 1153011674492731412) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 13429734148749317144652) (lf 954870333990141982)) (node (node (lf 127005875298439) (lf 14965768204) (lf 127005875298439) (lf 127005875298439)) (node (lf 132505178595529) (lf 127557308776552) (lf 132505178595529) (lf 132505178595529)) (lf 1693419988264583272) (lf 1080987068958376032)))) (node (node (node (node (lf 1204357) (lf 6346436645261274316816) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 116010826154026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8855446076609772716176) (lf 8781415881189735350308) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17248952545)) (node (node (lf 7379454317793767399556) (lf 8855301930079440338968) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7852236837) (lf 936853185225015304) (lf 7852236837) (lf 7852236837)) (node (lf 1826971) (lf 1062942977796046890) (lf 1826971) (lf 1826971)) (lf 3506497)) (node (node (lf 954846693886673028) (lf 7379472340983537303592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575585) (lf 17181573132) (lf 12953575585) (lf 12953575585)) (node (lf 7047274535) (lf 1071971073275052094) (lf 7047274535) (lf 7047274535)) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 7822320312737077985344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443753096) (lf 765702107344224292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175194347) (lf 1008913530458210348))) (node (node (node (lf 4630585349) (lf 8265006115321614434320) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 116012436979780) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1098997070630109332) (lf 855774093315112996) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293449)) (node (node (lf 1171471) (lf 8855446045267516456984) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 114359141564428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556802136) (lf 140749837844530) (lf 193520556802136) (lf 193520556802136)) (lf 3408207)) (node (node (lf 1253401) (lf 8855355982071061905448) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 936842190511226894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129453998121) (lf 89619862323216)) (node (node (lf 123708011454617) (lf 8855446067257749012544) (lf 123708011454617) (lf 123708011454617)) (node (lf 130305886871749) (lf 855777398426681386) (lf 130305886871749) (lf 130305886871749)) (lf 17248952557) (lf 927848738507571264))) (node (node (node (lf 4765048839) (lf 7379409281792660979736) (lf 4765048839) (lf 4765048839)) (node (lf 16040419471) (lf 6272631650169745866760) (lf 16040419471) (lf 16040419471)) (node (lf 2023635) (lf 8707908128071660404772) (lf 2023635) (lf 2023635)) (lf 3522841)) (node (node (lf 13892706439) (lf 8264916051025648255006) (lf 13892706439) (lf 13892706439)) (node (lf 4094058539) (lf 1062939679260966924) (lf 4094058539) (lf 4094058539)) (node (lf 1990885) (lf 17181376572) (lf 1990885) (lf 1990885)) (lf 3440993)) (node (node (lf 6789122479188201341064) (lf 864785694508711980) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5302198343) (lf 801728704534691860) (lf 5302198343) (lf 5302198343)) (lf 13355938164705535279146) (lf 89620399194136)) (node (node (lf 8412490009117514285188) (lf 1080977168320561230) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131405666967695) (lf 107762877497404) (lf 131405666967695) (lf 131405666967695)) (lf 16443662549) (lf 1080976073842098252))) (node (node (node (lf 92919001325703) (lf 7379472332187444281368) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174817449) (lf 765686707470549000) (lf 16174817449) (lf 16174817449)) (node (lf 5973286937) (lf 8560145025396877279270) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 1204243) (lf 8855337962174994251806) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 17181376524) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 140750642249788) (lf 7315693637) (lf 7315693637)) (lf 3342701)) (node (node (lf 10738679956) (lf 8265006136212335362102) (lf 10738679956) (lf 10738679956)) (node (lf 114912455614661) (lf 936846588960456724) (lf 114912455614661) (lf 114912455614661)) (lf 15906726093) (lf 89620801847326)) (node (node (lf 57727112241161) (lf 950352989393338382) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595473) (lf 17181573280) (lf 132505178595473) (lf 132505178595473)) (lf 1693419988130267224) (lf 131954482544752)))) (node (node (node (node (lf 1204359) (lf 7084324422609508073488) (lf 1204359) (lf 1204359)) (node (lf 1053936882281627786) (lf 116012436766762) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1990867) (lf 7010564478907416199204) (lf 1990867) (lf 1990867)) (lf 3187075)) (node (node (lf 2885804043) (lf 8855337958876459368472) (lf 2885804043) (lf 2885804043)) (node (lf 11437512784544503578646) (lf 1044949471886901256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 8707718980185845383210) (lf 2056395) (lf 2056395)) (lf 3195205)) (node (node (lf 1677910023) (lf 7084369471799921393704) (lf 1677910023) (lf 1677910023)) (node (lf 141300197695649) (lf 936830095883141134) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257863) (lf 1062963874422947908) (lf 15638257863) (lf 15638257863)) (lf 3441023)) (node (node (lf 15100813471) (lf 7600977398250670227520) (lf 15100813471) (lf 15100813471)) (node (lf 13893214411) (lf 855774099891798052) (lf 13893214411) (lf 13893214411)) (lf 1080995317913796814) (lf 107213927415852))) (node (node (node (lf 4630683653) (lf 7822338300747308433424) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 74770817318920) (lf 15906218149) (lf 15906218149)) (node (lf 729111) (lf 1062939679261163556) (lf 729111) (lf 729111)) (lf 3244301)) (node (node (lf 87420906365067) (lf 7084306415907579953182) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653868811560468630) (lf 10737909772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441489) (lf 1098976173398392882) (lf 141302345441489) (lf 141302345441489)) (lf 3375445)) (node (node (lf 10330573011789929414664) (lf 7084369473998944649260) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377215173) (lf 882783596854083598) (lf 125908377215173) (lf 125908377215173)) (lf 128108608430249) (lf 878296495538143256)) (node (node (lf 319523) (lf 8855355999663247949896) (lf 319523) (lf 319523)) (node (lf 129756332400842) (lf 101167016443954) (lf 129756332400842) (lf 129756332400842)) (lf 16175145169) (lf 1008913531800387648))) (node (node (node (lf 13355786375) (lf 8855148807692109463576) (lf 13355786375) (lf 13355786375)) (node (lf 1417361) (lf 7231862342004387381256) (lf 1417361) (lf 1417361)) (node (lf 1630359) (lf 1153051257985663012) (lf 1630359) (lf 1630359)) (lf 3473695)) (node (node (lf 9346855575561) (lf 7527091324072197799966) (lf 9346855575561) (lf 9346855575561)) (node (lf 532541) (lf 114360349671436) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 140750240546878) (lf 1990887) (lf 1990887)) (lf 3539297)) (node (node (lf 7969822190145161576584) (lf 8855355984270085161004) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13490512007) (lf 140748226986004) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 878296495940796446)) (node (node (lf 10847144912192706764834) (lf 1080987063925211232) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8781650092566125297806) (lf 130852622024764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121147507) (lf 1008919579315667022))) (node (node (node (lf 92919001325701) (lf 8264916047727113371672) (lf 92919001325701) (lf 92919001325701)) (node (lf 450611) (lf 801715504489578504) (lf 450611) (lf 450611)) (node (lf 14564368537) (lf 140751448358950) (lf 14564368537) (lf 14564368537)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 8855355976573503766558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 127550328635404) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 17181573180) (lf 6778560549) (lf 6778560549)) (lf 3457393)) (node (node (lf 1302559) (lf 900819989085880374) (lf 1302559) (lf 1302559)) (node (lf 119311039013061) (lf 114361558532116) (lf 119311039013061) (lf 119311039013061)) (lf 16175177901) (lf 900827139132686376)) (node (node (lf 12416524455) (lf 14161674400) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353741) (lf 828753601907441700) (lf 132506252353741) (lf 132506252353741)) (lf 17249034477) (lf 7526956208386795044880)))) (node (node (node (node (lf 1335435) (lf 8855211853688846254096) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 1098994318964588586) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632900) (lf 101166076100644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443)) (node (node (lf 13624500363) (lf 8265060162915189489688) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 8781695088973470040072) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 1044949474168602666) (lf 6510321749) (lf 6510321749)) (lf 3293511)) (node (node (lf 10671562903) (lf 7527136365566029725736) (lf 10671562903) (lf 10671562903)) (node (lf 565315) (lf 114359947870222) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1071984268622545000) (lf 16577781927) (lf 16577781927)) (lf 107215269134371)) (node (node (lf 123708011454623) (lf 918839885153534016) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893197963) (lf 1098968479770247204) (lf 13893197963) (lf 13893197963)) (lf 202317723713640) (lf 927848737836482614))) (node (node (node (lf 13221568645) (lf 8265096187314162008080) (lf 13221568645) (lf 13221568645)) (node (lf 1400975) (lf 639585917903945736) (lf 1400975) (lf 1400975)) (node (lf 974871) (lf 936853187104063524) (lf 974871) (lf 974871)) (lf 3375377)) (node (node (lf 10671497359) (lf 8855193846986918133790) (lf 10671497359) (lf 10671497359)) (node (lf 106115288604825) (lf 17181179916) (lf 106115288604825) (lf 106115288604825)) (node (lf 1153045214564909264) (lf 1044949474705473586) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424599)) (node (node (lf 101715094462613) (lf 8264961094718503436332) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907840311429) (lf 140747018305550) (lf 125907840311429) (lf 125907840311429)) (lf 1080992019110461608) (lf 918823944382414872)) (node (node (lf 1400995) (lf 1008916275747618888) (lf 1400995) (lf 1400995)) (node (lf 1504262753983479878) (lf 140749435043890) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 16443662515) (lf 107215269593152))) (node (node (node (lf 22541666230281) (lf 7379454317788934766616) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974441) (lf 6272640657369000624136) (lf 1974441) (lf 1974441)) (node (lf 6510288981) (lf 8560054953404329705510) (lf 6510288981) (lf 6510288981)) (lf 3195173)) (node (node (lf 88520417992841) (lf 7379562407478526738462) (lf 88520417992841) (lf 88520417992841)) (node (lf 1564735) (lf 114360618139660) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 140753327554668) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 221195) (lf 8265096202707324796972) (lf 221195) (lf 221195)) (node (lf 8486430125394151096454) (lf 738671706776043540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 878307491057238046)) (node (node (lf 100616656707719) (lf 116012436488200) (lf 100616656707719) (lf 100616656707719)) (node (lf 123709085573325) (lf 1098982773421408318) (lf 123709085573325) (lf 123709085573325)) (lf 16577880247) (lf 1008922877850550356))) (node (node (node (lf 110511187435657) (lf 7527091320773662916632) (lf 110511187435657) (lf 110511187435657)) (node (lf 133052920774802) (lf 114361558433800) (lf 133052920774802) (lf 133052920774802)) (node (lf 761931) (lf 8707664936990316838954) (lf 761931) (lf 761931)) (lf 3408183)) (node (node (lf 5704458261) (lf 8265096195010743402526) (lf 5704458261) (lf 5704458261)) (node (lf 1581121) (lf 17180360716) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 140753326932028) (lf 15638241445) (lf 15638241445)) (lf 3408249)) (node (node (lf 1288063580368977934) (lf 918834387595395126) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 128106595131529) (lf 114359141892116) (lf 128106595131529) (lf 128106595131529)) (lf 15906480301) (lf 819749701120606252)) (node (node (lf 11342749833) (lf 116009483075620) (lf 11342749833) (lf 11342749833)) (node (lf 123709085524113) (lf 8781397866791225835556) (lf 123709085524113) (lf 123709085524113)) (lf 17181917428) (lf 684626316250775568))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264852992934283558928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 950352991003951142) (lf 15637881001) (lf 15637881001)) (node (lf 8855378520966094717072) (lf 936842191987621924) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 25636552766)) (node (node (lf 7379454313395251101828) (lf 7600923333064909127704) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852154917) (lf 1062924286098374664) (lf 7852154917) (lf 7852154917)) (node (lf 1558296054108602394) (lf 882798990016872490) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3375425)) (node (node (lf 14295441557) (lf 1080950780041494558) (lf 14295441557) (lf 14295441557)) (node (lf 12953575609) (lf 127557308317708) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 1153029269497610302) (lf 16443547813) (lf 16443547813)) (lf 3539321)) (node (node (lf 8191210140627843104918) (lf 1080963974181027894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560226109437932765320) (lf 1153049057888632852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960527) (lf 918841537910636588))) (node (node (node (lf 1089541) (lf 7527136352371890192400) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 14966980668) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470204565) (lf 1071957877390688292) (lf 134704470204565) (lf 134704470204565)) (lf 3178761)) (node (node (lf 9887797105876965343236) (lf 8265096191712208519192) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669479) (lf 114358738862092) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826975) (lf 101167015624754) (lf 1826975) (lf 1826975)) (lf 3391821)) (node (node (lf 10671546503) (lf 864783495485456424) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 747675607495917582) (lf 1613893) (lf 1613893)) (lf 66527500738601) (lf 900827137522073616)) (node (node (lf 15100813457) (lf 8265096213702441074752) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 801734202898137130) (lf 59928551661581) (lf 59928551661581)) (lf 16175194345) (lf 918839888039215168))) (node (node (node (lf 1006706695) (lf 6198817661073102192664) (lf 1006706695) (lf 1006706695)) (node (lf 1564815) (lf 114359947821064) (lf 1564815) (lf 1564815)) (node (lf 2023641) (lf 1062963872275464228) (lf 2023641) (lf 2023641)) (lf 3424537)) (node (node (lf 13892706443) (lf 7527046288075924013086) (lf 13892706443) (lf 13892706443)) (node (lf 105565532782744) (lf 882795691481792524) (lf 105565532782744) (lf 105565532782744)) (node (lf 106994141370981130044981282) (lf 127555697705020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 119307280490633) (lf 7822284272944942678060) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670170696942895236) (lf 1071971070053826574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939) (lf 1008913529116033048)) (node (node (lf 125905692598437) (lf 954875279242330188) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912858300615) (lf 134152767930484) (lf 114912858300615) (lf 114912858300615)) (lf 7852679253) (lf 109964249989192))) (node (node (node (lf 79791760605869319544422404) (lf 756688308335345688) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611218065) (lf 8707610875103090622472) (lf 11611218065) (lf 11611218065)) (node (lf 8120967257) (lf 1071947978161750054) (lf 8120967257) (lf 8120967257)) (lf 3211559)) (node (node (lf 14026940553) (lf 8855301933377975222302) (lf 14026940553) (lf 14026940553)) (node (lf 4362592311) (lf 114361155076108) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 114362363183164) (lf 7315726437) (lf 7315726437)) (lf 3195245)) (node (node (lf 10671579275) (lf 7379562420672666271798) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527523827993837576) (lf 765693304540315668) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13429734148749317144620) (lf 1008913529518686238)) (node (node (lf 1384489) (lf 14161674252) (lf 1384489) (lf 1384489)) (node (lf 114912858284177) (lf 129756332032108) (lf 114912858284177) (lf 114912858284177)) (lf 1693419988264583256) (lf 123156242038880)))) (node (node (node (node (lf 1335429) (lf 7084306408210998558736) (lf 1335429) (lf 1335429)) (node (lf 10994736873683535806474) (lf 116009885728810) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 696403) (lf 1153014974101405732) (lf 696403) (lf 696403)) (lf 17248952513)) (node (node (lf 1138699) (lf 864774699392434200) (lf 1138699) (lf 1138699)) (node (lf 7852236821) (lf 8560145008904202862600) (lf 7852236821) (lf 7852236821)) (node (lf 1728715) (lf 1071950177185005610) (lf 1728715) (lf 1728715)) (lf 3522881)) (node (node (lf 1237015) (lf 7822194198753371848744) (lf 1237015) (lf 1237015)) (node (lf 17248559295) (lf 1062977062656868364) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 140751448555582) (lf 7449927719) (lf 7449927719)) (lf 3359103)) (node (node (lf 10805829785) (lf 8265042170506912530496) (lf 10805829785) (lf 10805829785)) (node (lf 1663051) (lf 801730904363253796) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 1080958479508570156))) (node (node (node (lf 2483134469) (lf 8855301925681393827856) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 1044951125180874820) (lf 11611234469) (lf 11611234469)) (node (lf 1098995421161226388) (lf 882795691481989156) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326217)) (node (node (lf 17043571204103) (lf 1008889887468552216) (lf 17043571204103) (lf 17043571204103)) (node (lf 9076653869361651925142) (lf 90170691190796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556802136) (lf 855781789896507442) (lf 193520556802136) (lf 193520556802136)) (lf 3440975)) (node (node (lf 1261021641035644936) (lf 918826691014000680) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681115943859833552900) (lf 936846588557803534) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 66527500509225) (lf 107212048367632)) (node (node (lf 123708011454609) (lf 1008911877701107776) (lf 123708011454609) (lf 123708011454609)) (node (lf 130306155323589) (lf 114360619106346) (lf 130306155323589) (lf 130306155323589)) (lf 16175177937) (lf 954868685058244672))) (node (node (node (lf 9597689991) (lf 7526983234382605828120) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176328683662) (lf 828752500516749320) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728663) (lf 8781695104366632828964) (lf 1728663) (lf 1728663)) (lf 3359007)) (node (node (lf 13892837519) (lf 8855211861385427648542) (lf 13892837519) (lf 13892837519)) (node (lf 4228276267) (lf 1071946878649925644) (lf 4228276267) (lf 4228276267)) (node (lf 1876163) (lf 1044939579503476798) (lf 1876163) (lf 1876163)) (lf 3473761)) (node (node (lf 7969714099905612644488) (lf 8855337969871575646252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 98531217785703672605851654) (lf 101165808386068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960235) (lf 107212585238552)) (node (node (lf 1026913085091496068) (lf 8855446078252865290324) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405532717199) (lf 13959954492) (lf 131405532717199) (lf 131405532717199)) (lf 16443547861) (lf 112161125761100))) (node (node (node (lf 110511187370119) (lf 7527046284777389129752) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174620817) (lf 936842190108573704) (lf 16174620817) (lf 16174620817)) (node (lf 8120901657) (lf 1044949473900167206) (lf 8120901657) (lf 8120901657)) (lf 3457321)) (node (node (lf 10134659219) (lf 900806794946347038) (lf 10134659219) (lf 10134659219)) (node (lf 516127) (lf 104457765879820) (lf 516127) (lf 516127)) (node (lf 7315693605) (lf 127557308317756) (lf 7315693605) (lf 7315693605)) (lf 3162479)) (node (node (lf 1310874) (lf 8855301946572114755638) (lf 1310874) (lf 1310874)) (node (lf 128106595147973) (lf 9002812830075578630164) (lf 128106595147973) (lf 128106595147973)) (lf 15906726061) (lf 107212987891742)) (node (node (lf 57727112224777) (lf 140752454795278) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556937) (lf 140753058922600) (lf 123709085556937) (lf 123709085556937)) (lf 2056435) (lf 5829855753602429288464)))) (node (node (node (node (lf 1335431) (lf 7527046280379342618640) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1044951123436044330) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 936846590034198564) (lf 1728659) (lf 1728659)) (lf 3195139)) (node (node (lf 10403045515) (lf 900803496411463704) (lf 10403045515) (lf 10403045515)) (node (lf 11437512784544503480342) (lf 1062963870396416008) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1663131) (lf 1153025969620500522) (lf 1663131) (lf 1663131)) (lf 3227973)) (node (node (lf 3691192343) (lf 8264961092519480180776) (lf 3691192343) (lf 3691192343)) (node (lf 17248559265) (lf 801728704132038670) (lf 17248559265) (lf 17248559265)) (node (lf 15638257831) (lf 140751448604740) (lf 15638257831) (lf 15638257831)) (lf 3473791)) (node (node (lf 88521357598865) (lf 7822338327135587500096) (lf 88521357598865) (lf 88521357598865)) (node (lf 15772262603) (lf 114360216453156) (lf 15772262603) (lf 15772262603)) (lf 1974385) (lf 864791194952532022))) (node (node (node (lf 4630814725) (lf 8855355968876922372112) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303844) (lf 882780298318807048) (lf 129753983303844) (lf 129753983303844)) (node (lf 679959) (lf 1071946878650122276) (lf 679959) (lf 679959)) (lf 3293453)) (node (node (lf 9731956875) (lf 7379454321087469649950) (lf 9731956875) (lf 9731956875)) (node (lf 106115288719529) (lf 13959954444) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622460577) (lf 140749434224690) (lf 123709622460577) (lf 123709622460577)) (lf 3391829)) (node (node (lf 1261056275853262856) (lf 7527091331768779194412) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111478853765) (lf 114358739238926) (lf 117111478853765) (lf 117111478853765)) (lf 128108474212521) (lf 864780748853870616)) (node (node (lf 352291) (lf 927851482454802504) (lf 352291) (lf 352291)) (node (lf 129756131049668) (lf 97867272781874) (lf 129756131049668) (lf 129756131049668)) (lf 17248952529) (lf 1080969474624847936))) (node (node (node (lf 10134610055) (lf 711652312061558808) (lf 10134610055) (lf 10134610055)) (node (lf 1974445) (lf 936838891573641224) (lf 1974445) (lf 1974445)) (node (lf 2023575) (lf 1153052357497307172) (lf 2023575) (lf 2023575)) (lf 3490079)) (node (node (lf 149534722342924) (lf 7600878300367170224158) (lf 149534722342924) (lf 149534722342924)) (node (lf 4362575917) (lf 101166478606348) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 127557308973160) (lf 1892547) (lf 1892547)) (lf 3195235)) (node (node (lf 7969822190145161560200) (lf 918828890037256236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15503843527) (lf 6272631656766815633428) (lf 15503843527) (lf 15503843527)) (lf 16846282987) (lf 819744752982736926)) (node (node (lf 10847144904496058220550) (lf 950352988990685192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125265038) (lf 134151156957244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 991351) (lf 113260637388878))) (node (node (node (lf 110511187370117) (lf 8855211858086892765208) (lf 110511187370117) (lf 110511187370117)) (node (lf 100067571941522) (lf 936846588155150344) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272265) (lf 8781695105466144456742) (lf 15101272265) (lf 15101272265)) (lf 3309867)) (node (node (lf 1220629) (lf 918821193455861790) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 129749620326412) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1062977062656868412) (lf 15906709733) (lf 15906709733)) (lf 3482023)) (node (node (lf 1288046537603203086) (lf 7822338321638029361206) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 128107132035269) (lf 1098979474081218580) (lf 128107132035269) (lf 128107132035269)) (lf 132507057627309) (lf 927848736896958504)) (node (node (lf 15637749927) (lf 14966980768) (lf 15637749927) (lf 15637749927)) (node (lf 123709085556881) (lf 747687702123823140) (lf 123709085556881) (lf 123709085556881)) (lf 16846332141) (lf 7822104113566684741648)))) (node (node (node (node (lf 1597579) (lf 774698308798349328) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 140751649718314) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762089264516544363790356) (lf 855785095276511268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 909820593553129611) (lf 8855355973274968883224) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015777091751) (lf 1153049057083326472) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1062963872678117418) (lf 6510321741) (lf 6510321741)) (lf 3375433)) (node (node (lf 10268893319) (lf 7600923341861002149928) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 6272631653468280750094) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 140753059315816) (lf 15503777959) (lf 15503777959)) (lf 774708755769425936)) (node (node (lf 10805780625) (lf 7822347334334842257472) (lf 10805780625) (lf 10805780625)) (node (lf 8634004080183119200394) (lf 140748495519780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192107241) (lf 1008913531129298998))) (node (node (node (lf 11074183301) (lf 8855391997673941401616) (lf 11074183301) (lf 11074183301)) (node (lf 1958059) (lf 666607515668217864) (lf 1958059) (lf 1958059)) (node (lf 12618104419557378146326) (lf 8560145024297365651492) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3457297)) (node (node (lf 113810124972175) (lf 756691606870229022) (lf 113810124972175) (lf 113810124972175)) (node (lf 864792845495894168) (lf 765702099425329164) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1013431976446263456) (lf 1153055656971763762) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490135)) (node (node (lf 101715631349911) (lf 819749698234925100) (lf 101715631349911) (lf 101715631349911)) (node (lf 125908377182341) (lf 936853185627668494) (lf 125908377182341) (lf 125908377182341)) (lf 8855486620552901755048) (lf 918841536568459288)) (node (node (lf 1466531) (lf 1080973869785677896) (lf 1466531) (lf 1466531)) (node (lf 1504245711217672206) (lf 12349341756) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 16577880243) (lf 918844288233209928))) (node (node (node (lf 40133852274697) (lf 7527028270378879615000) (lf 40133852274697) (lf 40133852274697)) (node (lf 1581201) (lf 828753600028393480) (lf 1581201) (lf 1581201)) (node (lf 5973385289) (lf 101166210318374) (lf 5973385289) (lf 5973385289)) (lf 3227941)) (node (node (lf 9731956873) (lf 7527136360068471586846) (lf 9731956873) (lf 9731956873)) (node (lf 4362592311) (lf 1044928579017981964) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 140753461772398) (lf 1925283) (lf 1925283)) (lf 3309929)) (node (node (lf 1302683) (lf 8855392013067104190508) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 7010501419716539875348) (lf 1646665) (lf 1646665)) (lf 62129722712141) (lf 900827138461597726)) (node (node (lf 127005875314855) (lf 122609506254856) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178595533) (lf 140750240350270) (lf 132505178595533) (lf 132505178595533)) (lf 16577781943) (lf 1080980471888609364))) (node (node (node (lf 110512261177481) (lf 8264961083723387158552) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094058533) (lf 1044936277747367944) (lf 4094058533) (lf 4094058533)) (node (lf 761883) (lf 1153019372550635562) (lf 761883) (lf 761883)) (lf 3424567)) (node (node (lf 10268876947) (lf 8855392005370522796062) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028284) (lf 114361960480780) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 140753461166140) (lf 16443613413) (lf 16443613413)) (lf 3424633)) (node (node (lf 10551816850382935736334) (lf 8265096208204882935862) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128107668971721) (lf 1044916484390223892) (lf 128107668971721) (lf 128107668971721)) (lf 8855504637150434525356) (lf 864785697394393132)) (node (node (lf 15637749925) (lf 122606552842276) (lf 15637749925) (lf 15637749925)) (node (lf 132505178546321) (lf 1153012775078117412) (lf 132505178546321) (lf 132505178546321)) (lf 17181917420) (lf 6346391609265000529936))))) (node (node (node (node (node (lf 1106053) (lf 8855148803294062952464) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 116012436733990) (lf 15637749897) (lf 15637749897)) (node (lf 8855446076609906966672) (lf 8560054952304818077732) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 25636487230)) (node (node (lf 7379454317793297612932) (lf 7822284261949826400280) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852154901) (lf 1071931485487333384) (lf 7852154901) (lf 7852154901)) (node (lf 1827019) (lf 114360618287146) (lf 1827019) (lf 1827019)) (lf 3440961)) (node (node (lf 117108257235077) (lf 6715389554328785485864) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691389089) (lf 129756331606028) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369543845) (lf 1044949475510779966) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 7527172407557188288576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262138234951729288) (lf 1153051256911921172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449927759) (lf 927836092177694764))) (node (node (node (lf 872488965) (lf 7600923328666862616592) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 17181696060) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070630109380) (lf 1098979475154960420) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211529)) (node (node (lf 81000834017446539126980612) (lf 8855392002071987912728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322675) (lf 1062927584632881164) (lf 135802505322675) (lf 135802505322675)) (node (lf 1843297) (lf 1071957878330212402) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 12282224791) (lf 7527172394363048755240) (lf 12282224791) (lf 12282224791)) (node (lf 46734412161093) (lf 936839991487938574) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642313) (lf 1008913528579162128)) (node (node (lf 15101075617) (lf 8855392024062220468288) (lf 15101075617) (lf 15101075617)) (node (lf 12249124504285601153092) (lf 101166479573034) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16175194321) (lf 918841539252813888))) (node (node (node (lf 2617319431) (lf 6346391613663047041048) (lf 2617319431) (lf 2617319431)) (node (lf 1958079) (lf 1044923083607834632) (lf 1958079) (lf 1958079)) (node (lf 1777815) (lf 1071971071530221604) (lf 1777815) (lf 1777815)) (lf 3473689)) (node (node (lf 10671480967) (lf 7600833264370896437278) (lf 10671480967) (lf 10671480967)) (node (lf 4228358195) (lf 114360215437324) (lf 4228358195) (lf 4228358195)) (node (lf 1892581) (lf 130854232637500) (lf 1892581) (lf 1892581)) (lf 3375457)) (node (node (lf 101715631349897) (lf 8265006130714777223212) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670172895966150788) (lf 8781695092272004923406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742763) (lf 1080953530968047640)) (node (node (lf 774711505958748292) (lf 1008918474770874444) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405666967755) (lf 17181376672) (lf 131405666967755) (lf 131405666967755)) (lf 66528306045013) (lf 1008918477656555596))) (node (node (node (lf 84122371432583) (lf 6715389545532692463640) (lf 84122371432583) (lf 84122371432583)) (node (lf 16174817453) (lf 8781397851398063046664) (lf 16174817453) (lf 16174817453)) (node (lf 6510288921) (lf 140748628918310) (lf 6510288921) (lf 6510288921)) (lf 3227943)) (node (node (lf 14027071633) (lf 864777997927317534) (lf 14027071633) (lf 14027071633)) (node (lf 4362592287) (lf 140749434142732) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 1044942872669356092) (lf 7047258181) (lf 7047258181)) (lf 3244397)) (node (node (lf 10805797013) (lf 7527136373262611120182) (lf 10805797013) (lf 10805797013)) (node (lf 12101532535098123534344) (lf 801722101559345172) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 110016382146554406048989228) (lf 1080953531370700830)) (node (node (lf 22542605918217) (lf 14966980620) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353743) (lf 130855843659886) (lf 132506252353743) (lf 132506252353743)) (lf 13872496543863466164312) (lf 123158389522528)))) (node (node (node (node (lf 1597573) (lf 7822176171160722800656) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 122606955495466) (lf 11611234443) (lf 11611234443)) (node (lf 1745107) (lf 828760198977306660) (lf 1745107) (lf 1745107)) (lf 17248821441)) (node (node (lf 1006739467) (lf 7527172385566955733016) (lf 1006739467) (lf 1006739467)) (node (lf 7852040213) (lf 1153025967338799112) (lf 7852040213) (lf 7852040213)) (node (lf 2056403) (lf 1098971775351881770) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 1677910035) (lf 8264916056523206393896) (lf 1677910035) (lf 1677910035)) (node (lf 12953526433) (lf 140753058463756) (lf 12953526433) (lf 12953526433)) (node (lf 16040927463) (lf 1153051259730493502) (lf 16040927463) (lf 16040927463)) (lf 3383707)) (node (node (lf 10805829777) (lf 8855337980866691924032) (lf 10805829777) (lf 10805829777)) (node (lf 5302231115) (lf 101166076919844) (lf 5302231115) (lf 5302231115)) (lf 16175194319) (lf 1080971124496269356))) (node (node (node (lf 4630618117) (lf 864770301345923088) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 127557510496360) (lf 15906218155) (lf 15906218155)) (node (lf 729159) (lf 114360215633956) (lf 729159) (lf 729159)) (lf 3178765)) (node (node (lf 43432789811215) (lf 1080947481506611224) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076626847213796245654) (lf 93469226123276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23623114844) (lf 114361155158066) (lf 23623114844) (lf 23623114844)) (lf 3457359)) (node (node (lf 10330573011789929414664) (lf 8265096200508301541416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747322053) (lf 1153019370671587342) (lf 117111747322053) (lf 117111747322053)) (lf 108807456308923179341512744) (lf 878288798956634136)) (node (node (lf 8265006124671624741008) (lf 1080969471739166784) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1062963875027697860) (lf 1044928582776586282) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303419314385) (lf 954870336271843392))) (node (node (node (lf 10134560903) (lf 7822131139562495524888) (lf 10134560903) (lf 10134560903)) (node (lf 1417385) (lf 738665109706276872) (lf 1417385) (lf 1417385)) (node (lf 1826967) (lf 9003056033251550101540) (lf 1826967) (lf 1826967)) (lf 3408159)) (node (node (lf 7600770206283894702214) (lf 774706005379743774) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3422904347) (lf 140748494503948) (lf 3422904347) (lf 3422904347)) (node (lf 1876131) (lf 1062953978012991550) (lf 1876131) (lf 1876131)) (lf 3490145)) (node (node (lf 7969822190145161576596) (lf 900814491527741484) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13893181639) (lf 87970862825492) (lf 13893181639) (lf 13893181639)) (lf 16846266603) (lf 878294296917508126)) (node (node (lf 1026915284114751620) (lf 1008922872817385556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297862) (lf 127554087092284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 134706416615636) (lf 112163273244748))) (node (node (node (lf 110512261111943) (lf 7600833261072361553944) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174817425) (lf 8560054936911655288840) (lf 16174817425) (lf 16174817425)) (node (lf 15101272277) (lf 1062963872409681958) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 12013707411) (lf 7822338308443889827870) (lf 12013707411) (lf 12013707411)) (node (lf 4228309023) (lf 107756703416332) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 129756331606076) (lf 7852564549) (lf 7852564549)) (lf 3375473)) (node (node (lf 1261716) (lf 864791192066850870) (lf 1261716) (lf 1261716)) (node (lf 110514274869385) (lf 1153019371074240532) (lf 110514274869385) (lf 110514274869385)) (lf 16175177957) (lf 864783498371137576)) (node (node (lf 1333122667058085896) (lf 950352989795991572) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 132505178579145) (lf 140753864228980) (lf 132505178579145) (lf 132505178579145)) (lf 2056427) (lf 7084234350616960499728)))) (node (node (node (node (lf 1597575) (lf 7600833256674315042832) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 1062965521945559082) (lf 33538124898341) (lf 33538124898341)) (node (lf 1744981) (lf 9002812838871671652388) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 13624270987) (lf 7600977376260437671960) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 1098992667415445512) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056347) (lf 936856486041649194) (lf 2056347) (lf 2056347)) (lf 3293509)) (node (node (lf 3691241495) (lf 819747499211669544) (lf 3691241495) (lf 3691241495)) (node (lf 1153027620231119008) (lf 101165808336910) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577847527) (lf 1153049061109858372) (lf 16577847527) (lf 16577847527)) (lf 3506559)) (node (node (lf 123705863954585) (lf 8265060184905422045248) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758980235) (lf 1044925284241702948) (lf 13758980235) (lf 13758980235)) (lf 62129856946281) (lf 878307492667850806))) (node (node (node (lf 10000343173) (lf 7822347307946563190800) (lf 10000343173) (lf 10000343173)) (node (lf 1400999) (lf 114358336192520) (lf 1400999) (lf 1400999)) (node (lf 974919) (lf 1098968476816998436) (lf 974919) (lf 974919)) (lf 3326221)) (node (node (lf 87420906365063) (lf 7600815249972386922526) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115288719513) (lf 127554087092236) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345441441) (lf 8707718984583891894322) (lf 141302345441441) (lf 141302345441441)) (lf 3473749)) (node (node (lf 1261056275853246472) (lf 7600878308063751618604) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125907571875973) (lf 1044913185855340558) (lf 125907571875973) (lf 125907571875973)) (lf 132506789159081) (lf 878307490654584856)) (node (node (lf 1351843) (lf 8265096218100487585864) (lf 1351843) (lf 1351843)) (node (lf 129756332400836) (lf 855781796473192498) (lf 129756332400836) (lf 129756332400836)) (lf 1990771) (lf 1080971125838446656))) (node (node (node (lf 7305658333200028598407) (lf 6346436649659320827928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581225) (lf 8781388844198808289288) (lf 1581225) (lf 1581225)) (node (lf 9076798002143725928598) (lf 1153055656032239652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3522847)) (node (node (lf 149534722342920) (lf 7822239229252087496734) (lf 149534722342920) (lf 149534722342920)) (node (lf 499757) (lf 93462515236876) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 134154378739828) (lf 1892515) (lf 1892515)) (lf 3228003)) (node (node (lf 1269787) (lf 7822347323339725979692) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 6567779561946705330196) (lf 13893165191) (lf 13893165191)) (lf 16040943819) (lf 878301993499017246)) (node (node (lf 10847144912192639614982) (lf 116007604027400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 17181179964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447) (lf 113262784872526))) (node (node (node (lf 110512261111941) (lf 774702706844860440) (lf 110512261111941) (lf 110512261111941)) (node (lf 133053122240674) (lf 1153019370268934152) (lf 133053122240674) (lf 133053122240674)) (node (lf 15101272217) (lf 1153049059096592422) (lf 15101272217) (lf 15101272217)) (lf 3391789)) (node (node (lf 5704425491) (lf 8265069173412979130398) (lf 5704425491) (lf 5704425491)) (node (lf 12819292319) (lf 130849266171916) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 1099005860212703292) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 1288063580369010710) (lf 8265060179407863906358) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 114912455598217) (lf 140749837598740) (lf 114912455598217) (lf 114912455598217)) (lf 15906676941) (lf 1008913530189774888)) (node (node (lf 128104447402121) (lf 17181179987) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178579089) (lf 7010510435711887654948) (lf 132505178579089) (lf 132505178579089)) (lf 17248985325) (lf 8264825971336519286800)))) (node (node (node (node (lf 1335443) (lf 7084369458605781860368) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 13960151123) (lf 59927477723179) (lf 59927477723179)) (node (lf 102762974726248130400632852) (lf 114361558663204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3482023)) (node (node (lf 24740152582155) (lf 918817894920978456) (lf 24740152582155) (lf 24740152582155)) (node (lf 105015777091735) (lf 738668406630367244) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 140751448391722) (lf 6241820749) (lf 6241820749)) (lf 3408201)) (node (node (lf 12282175639) (lf 7822284270745919422504) (lf 12282175639) (lf 12282175639)) (node (lf 1614019) (lf 738668408241160206) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 140753461969006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 878301992559493136)) (node (node (lf 12953329817) (lf 8265069192104676802624) (lf 12953329817) (lf 12953329817)) (node (lf 1679437) (lf 91270203015206) (lf 1679437) (lf 1679437)) (lf 132507192107217) (lf 107214598504502))) (node (node (node (lf 13221666949) (lf 954842293893496848) (lf 13221666949) (lf 13221666949)) (node (lf 1564839) (lf 936830095480487944) (lf 1564839) (lf 1564839)) (node (lf 1777875) (lf 8707718976887310499876) (lf 1777875) (lf 1777875)) (lf 3522833)) (node (node (lf 13892722831) (lf 6715389548831227346974) (lf 13892722831) (lf 13892722831)) (node (lf 105565532897448) (lf 101166075904012) (lf 105565532897448) (lf 105565532897448)) (node (lf 1153045214564909216) (lf 104465953177660) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3539287)) (node (node (lf 88520954912905) (lf 7379562415175108132908) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670172896167502018) (lf 1153025967741452302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1049465172316979368) (lf 927831143637172248)) (node (node (lf 1351717) (lf 7822347340931912024140) (lf 1351717) (lf 1351717)) (node (lf 1504262753983479822) (lf 104465953980478) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16846315699) (lf 954873085252239432))) (node (node (node (lf 40134926016521) (lf 7600815246673852039192) (lf 40134926016521) (lf 40134926016521)) (node (lf 1974465) (lf 747672308961034248) (lf 1974465) (lf 1974465)) (node (lf 8120901717) (lf 114361558679590) (lf 8120901717) (lf 8120901717)) (lf 3309861)) (node (node (lf 114908697059465) (lf 7600923336363444011038) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 1062942977795899404) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 140753864425588) (lf 1990851) (lf 1990851)) (lf 3342697)) (node (node (lf 1269907) (lf 954857687056285740) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 936838892378947604) (lf 57729259970569) (lf 57729259970569)) (lf 62129722662989) (lf 927848736225869854)) (node (node (lf 12282290311) (lf 116009885581324) (lf 12282290311) (lf 12282290311)) (node (lf 114912858316945) (lf 114362363936836) (lf 114912858316945) (lf 114912858316945)) (lf 135805928259766) (lf 116559172272212))) (node (node (node (lf 110512261243017) (lf 8855256894083166552088) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094058517) (lf 882780298319200264) (lf 4094058517) (lf 4094058517)) (node (lf 680011) (lf 101166478753834) (lf 680011) (lf 680011)) (lf 3522871)) (node (node (lf 117108257235091) (lf 954849990474891294) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028284) (lf 140750239547404) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 140753863868476) (lf 15906676933) (lf 15906676933)) (lf 3449251)) (node (node (lf 88521357615247) (lf 8855392018564662329398) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107132035209) (lf 1098959680723976212) (lf 128107132035209) (lf 128107132035209)) (lf 1957999) (lf 878307491996762156)) (node (node (lf 128105521160357) (lf 116012436717604) (lf 128105521160357) (lf 128105521160357)) (node (lf 132506252353681) (lf 828755800930730020) (lf 132506252353681) (lf 132506252353681)) (lf 16779215084) (lf 6715326490739862650896))))) (node (node (node (node (node (lf 1138821) (lf 711647914015047696) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 950357389318963242) (lf 128105521160329) (lf 128105521160329)) (node (lf 8855446076609906933904) (lf 8707628904894762926116) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 210014640652350)) (node (node (lf 7379454317793767399558) (lf 8265006119719660945432) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4093943829) (lf 140746615652360) (lf 4093943829) (lf 4093943829)) (node (lf 2056415) (lf 1044928579018129450) (lf 2056415) (lf 2056415)) (lf 3473729)) (node (node (lf 14295408773) (lf 7084324435803647606824) (lf 14295408773) (lf 14295408773)) (node (lf 141300197744825) (lf 130855843250188) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 1062963874020294718) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 8191210140627843072142) (lf 7600959383852160712768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769480) (lf 1153052356423565332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13503521126143666995278) (lf 927848737165393964))) (node (node (node (lf 2483101701) (lf 7822284257551779889168) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 114361960652862) (lf 59927477723149) (lf 59927477723149)) (node (lf 972894631594852500) (lf 140749837729828) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227913)) (node (node (lf 9887797121270128132100) (lf 954846691940007960) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 81367887151116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556802136) (lf 1098979476094484530) (lf 193520556802136) (lf 193520556802136)) (lf 3359055)) (node (node (lf 12282159239) (lf 8265060171711282511912) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 765690006005432334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642281) (lf 1080971122617221136)) (node (node (lf 123705863905425) (lf 954868682172563520) (lf 123705863905425) (lf 123705863905425)) (node (lf 12249052438445024641036) (lf 93469226270762) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175177961) (lf 927847087293972544))) (node (node (node (lf 2617368583) (lf 7084261376612771282968) (lf 2617368583) (lf 2617368583)) (node (lf 1958031) (lf 140748226887688) (lf 1958031) (lf 1958031)) (node (lf 1728711) (lf 140751448342564) (lf 1728711) (lf 1728711)) (lf 3490073)) (node (node (lf 113810124955783) (lf 7822194193255813709854) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228358187) (lf 1044925280483049484) (lf 4228358187) (lf 4228358187)) (node (lf 1925349) (lf 134152767569980) (lf 1925349) (lf 1925349)) (lf 3408225)) (node (node (lf 119309428072601) (lf 8855301941074556616748) (lf 119309428072601) (lf 119309428072601)) (node (lf 1630279) (lf 738678309751390228) (lf 1630279) (lf 1630279)) (lf 7449960491) (lf 1080971123154092056)) (node (node (lf 1026915284316102818) (lf 1080976068808933452) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912858300559) (lf 104464342564924) (lf 114912858300559) (lf 114912858300559)) (lf 8121131093) (lf 1008918479804039244))) (node (node (node (lf 110510650499207) (lf 7084324427007554584600) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174653585) (lf 1153012773199069192) (lf 16174653585) (lf 16174653585)) (node (lf 8120901705) (lf 936853187238281254) (lf 8120901705) (lf 8120901705)) (lf 3309863)) (node (node (lf 936836693155233928) (lf 7822320294045380313118) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228309023) (lf 12348522508) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1071964470836232252) (lf 7047258149) (lf 7047258149)) (lf 3309933)) (node (node (lf 10738679956) (lf 7600923349557583544374) (lf 10738679956) (lf 10738679956)) (node (lf 12101532535098123517960) (lf 7010564470111323176980) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 13429720636300764741676) (lf 1080971123556745246)) (node (node (lf 57727112241189) (lf 17181696012) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573265) (lf 134154378543220) (lf 123709085573265) (lf 123709085573265)) (lf 1693419988264484952) (lf 131952335061104)))) (node (node (node (node (lf 1138823) (lf 6715389541134645952528) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 950367284923760682) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 801730897652367396) (lf 1728707) (lf 1728707)) (lf 141303352131776)) (node (node (lf 2885787659) (lf 7822320290746845429784) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 936856483759947784) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 140748897353770) (lf 1728667) (lf 1728667)) (lf 3178821)) (node (node (lf 2080579607) (lf 774711502937882664) (lf 2080579607) (lf 2080579607)) (node (lf 17248559289) (lf 140753326931980) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 1153055657777070142) (lf 16577798375) (lf 16577798375)) (lf 3408255)) (node (node (lf 12953329823) (lf 900825486644019264) (lf 12953329823) (lf 12953329823)) (node (lf 7181295691) (lf 90170691387428) (lf 7181295691) (lf 7181295691)) (lf 16040911055) (lf 94568939716652))) (node (node (node (lf 2483200005) (lf 7822320286348798918672) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 129756533751916) (lf 130303739125925) (lf 130303739125925)) (node (lf 974937) (lf 1044925280483246116) (lf 974937) (lf 974937)) (lf 3195149)) (node (node (lf 9961593089371192508422) (lf 6346436652957855711262) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653869361651826838) (lf 12349341708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 23623114840) (lf 1062947375842558002) (lf 23623114840) (lf 23623114840)) (lf 3539279)) (node (node (lf 1261056275853262868) (lf 1008898683561574440) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 112713432342661) (lf 101164599705614) (lf 112713432342661) (lf 112713432342661)) (lf 108807751456828358694338600) (lf 774708756306296856)) (node (node (lf 303139) (lf 7822338331533634011208) (lf 303139) (lf 303139)) (node (lf 114362968260804) (lf 1062942981286101034) (lf 114362968260804) (lf 114362968260804)) (lf 17248952553) (lf 1008911880586788928))) (node (node (node (lf 11208302727) (lf 8264852997332330070040) (lf 11208302727) (lf 11208302727)) (node (lf 1581229) (lf 7010501413119470108680) (lf 1581229) (lf 1581229)) (node (lf 2023623) (lf 1153049058962374692) (lf 2023623) (lf 2023623)) (lf 3440927)) (node (node (lf 1187857) (lf 7084369466302363254814) (lf 1187857) (lf 1187857)) (node (lf 1414164371881738266) (lf 91263491948556) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 1925351) (lf 1071961177267748926) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 7600977387255553949740) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15503794375) (lf 114359947919380) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 774708756708950046)) (node (node (lf 1368103) (lf 1080980466855444564) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 129753110380604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023543) (lf 954876383787122766))) (node (node (node (lf 84122371432581) (lf 7822194189957278826520) (lf 84122371432581) (lf 84122371432581)) (node (lf 1080969475229286544) (lf 1153014972222357512) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 14564368585) (lf 1071971071664439334) (lf 14564368585) (lf 14564368585)) (lf 3195179)) (node (node (lf 12013723795) (lf 8265060166213724373022) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 13959135244) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 130855843250236) (lf 7852564517) (lf 7852564517)) (lf 3408241)) (node (node (lf 1310868) (lf 8855337975369133785142) (lf 1310868) (lf 1310868)) (node (lf 114912455614601) (lf 101165002358804) (lf 114912455614601) (lf 114912455614601)) (lf 16175177933) (lf 878307491728326696)) (node (node (lf 11342766245) (lf 116009886548010) (lf 11342766245) (lf 11342766245)) (node (lf 114912724066449) (lf 6272640672762163413028) (lf 114912724066449) (lf 114912724066449)) (lf 17249034485) (lf 7379382255796850196496)))) (node (node (node (node (lf 1204363) (lf 7822194185559232315408) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1071972721200316458) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 1153019372147982372) (lf 64327135043605) (lf 64327135043605)) (lf 3252619)) (node (node (lf 11476885643) (lf 7822338305145354944536) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 140751448113160) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021966727823514) (lf 1153029268155433002) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3342661)) (node (node (lf 10268893331) (lf 7379562412976084877352) (lf 10268893331) (lf 10268893331)) (node (lf 1597507) (lf 87970460172302) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1062977069367787624) (lf 16040911047) (lf 16040911047)) (lf 3539327)) (node (node (lf 123705863954577) (lf 8855355995265201438784) (lf 123705863954577) (lf 123705863954577)) (node (lf 15772278987) (lf 1062939682751217700) (lf 15772278987) (lf 15772278987)) (lf 202317723713644) (lf 918841538581725238))) (node (node (node (lf 11074084997) (lf 8855364976076177129488) (lf 11074084997) (lf 11074084997)) (node (lf 1564843) (lf 140746615259144) (lf 1564843) (lf 1564843)) (node (lf 581655) (lf 140748494700580) (lf 581655) (lf 581655)) (lf 3162383)) (node (node (lf 9731956871) (lf 8264898036627138740254) (lf 9731956871) (lf 9731956871)) (node (lf 101717107875993) (lf 129753110380556) (lf 101717107875993) (lf 101717107875993)) (node (lf 141302345375905) (lf 1153025970157371442) (lf 141302345375905) (lf 141302345375905)) (lf 3359063)) (node (node (lf 88520954929301) (lf 7822239236948668891180) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111747289221) (lf 1062927584633257998) (lf 117111747289221) (lf 117111747289221)) (lf 1080992019110461640) (lf 900827138058944536)) (node (node (lf 1368227) (lf 954873080219074632) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1098976176351641650) (lf 1695823) (lf 1695823)) (lf 16577896691) (lf 105564055994432))) (node (node (node (lf 1122313) (lf 7084306412609045069848) (lf 1122313) (lf 1122313)) (node (lf 1384593) (lf 1153011673687425032) (lf 1384593) (lf 1384593)) (node (lf 1777753) (lf 765703200144965670) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 149534722326536) (lf 8855256897381701435422) (lf 149534722326536) (lf 149534722326536)) (node (lf 4362575917) (lf 855777391849848844) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 140753059119208) (lf 1990891) (lf 1990891)) (lf 3309923)) (node (node (lf 253979) (lf 927836089292013612) (lf 253979) (lf 253979)) (node (lf 15503777927) (lf 828752501322055700) (lf 15503777927) (lf 15503777927)) (lf 15772246187) (lf 864780749256523806)) (node (node (lf 12282306727) (lf 122604673794056) (lf 12282306727) (lf 12282306727)) (node (lf 114912858317001) (lf 114361961283646) (lf 114912858317001) (lf 114912858317001)) (lf 974903) (lf 1008922875703066708))) (node (node (node (lf 92919001391241) (lf 7084369463003828371480) (lf 92919001391241) (lf 92919001391241)) (node (lf 1089971177395601554) (lf 101164197052424) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564270233) (lf 828760199379959850) (lf 14564270233) (lf 14564270233)) (lf 3359031)) (node (node (lf 46730922074117) (lf 927828392710619166) (lf 46730922074117) (lf 46730922074117)) (node (lf 105565935550622) (lf 134148203708428) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638241477) (lf 140753058463804) (lf 15638241477) (lf 15638241477)) (lf 3375481)) (node (node (lf 1288063580369010702) (lf 8855355989767643299894) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 128107668906181) (lf 855765297222090772) (lf 128107668906181) (lf 128107668906181)) (lf 15906676909) (lf 1080971124227833896)) (node (node (lf 12416524453) (lf 950352990869733412) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353737) (lf 936839992964333604) (lf 132506252353737) (lf 132506252353737)) (lf 140754267570412) (lf 8855121781696298680336)))) (node (node (node (node (lf 1597587) (lf 7822239221555506102288) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 127555697705043) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771141) (lf 1044936279626416164) (lf 134704738771141) (lf 134704738771141)) (lf 3514795)) (node (node (lf 42334217707533) (lf 8855364980474223640600) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505339063) (lf 765690004797243404) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843423) (lf 1153049059365027882) (lf 1843423) (lf 1843423)) (lf 3424585)) (node (node (lf 10671546515) (lf 8265006128515753967656) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 936838891976294414) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1153052362060709992) (lf 1908841) (lf 1908841)) (lf 864780748316999696)) (node (node (lf 15100813465) (lf 8855365002464456196160) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 114360350670886) (lf 42336231399437) (lf 42336231399437)) (lf 16175194349) (lf 900825489529700416))) (node (node (node (lf 13221798021) (lf 1008885489422041104) (lf 13221798021) (lf 13221798021)) (node (lf 1368207) (lf 101165808287752) (lf 1368207) (lf 1368207)) (node (lf 1827033) (lf 1153025969217847332) (lf 1827033) (lf 1827033)) (lf 3375385)) (node (node (lf 10671480971) (lf 7084324430306089467934) (lf 10671480971) (lf 10671480971)) (node (lf 105565532897432) (lf 90163980304396) (lf 105565532897432) (lf 105565532897432)) (node (lf 1153045214564843680) (lf 107764488110140) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359067)) (node (node (lf 101715631349909) (lf 7527136367765052981292) (lf 101715631349909) (lf 101715631349909)) (node (lf 7822338331541218279556) (lf 1044949472289554446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1080992019110232232) (lf 927848735823216664)) (node (node (lf 3020234789) (lf 8265096220299510841420) (lf 3020234789) (lf 3020234789)) (node (lf 1504262753983447054) (lf 13960151200) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 2007157) (lf 1008916280780783688))) (node (node (node (lf 40134926082057) (lf 8264898033328603856920) (lf 40134926082057) (lf 40134926082057)) (node (lf 1974417) (lf 7010510420318724866056) (lf 1974417) (lf 1974417)) (node (lf 5973385241) (lf 1044936279760633894) (lf 5973385241) (lf 5973385241)) (lf 3326245)) (node (node (lf 14026940559) (lf 7822284265248361283614) (lf 14026940559) (lf 14026940559)) (node (lf 532543) (lf 1071950177184858124) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1062953972912341052) (lf 1990819) (lf 1990819)) (lf 3457387)) (node (node (lf 1269899) (lf 1008900882584829996) (lf 1269899) (lf 1269899)) (node (lf 12101532535098123534404) (lf 9002749779680795328532) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 62129722466349) (lf 954852741804097566)) (node (node (lf 15503646887) (lf 14160461836) (lf 15503646887) (lf 15503646887)) (node (lf 123709085573321) (lf 140750643003460) (lf 123709085573321) (lf 123709085573321)) (lf 13872496543863466164312) (lf 116561319755860))) (node (node (node (lf 6198790635083801870468) (lf 7379562404179991855128) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7852236851) (lf 114358336585736) (lf 7852236851) (lf 7852236851)) (node (lf 679963) (lf 140749837778986) (lf 679963) (lf 679963)) (lf 3391803)) (node (node (lf 14295408787) (lf 8855446048566051340318) (lf 14295408787) (lf 14295408787)) (node (lf 21475369022) (lf 114362363183116) (lf 21475369022) (lf 21475369022)) (node (lf 15906676901) (lf 936856487383826494) (lf 15906676901) (lf 15906676901)) (lf 3473785)) (node (node (lf 88521357582479) (lf 8855446061760190873654) (lf 88521357582479) (lf 88521357582479)) (node (lf 8560262142083443769540) (lf 140747420958740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856929871) (lf 900827139401121836)) (node (node (lf 128104447385737) (lf 122609506484260) (lf 128104447385737) (lf 128104447385737)) (node (lf 8855446076609906966728) (lf 765702100633337892) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17181868268) (lf 7084261372214724771856))))))
set_option maxRecDepth 524288 in
private def p23730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ba72cc27b1719395e0798e558932171c6ee468b8d1a1a2a729c7130d5b1bcc3564e5182b605aa727c56f07ea0ec2726c05b026534be2ea8d2e9c9717541748e498c06391e6fd84aa9c8b0ff425f4e438c1a12f2720c4671c7f14942f34e39893e064471c42f182b60bc271ec90b1c1f10347074e3b9aaa05aa71cc12505ea349a71bc0bf00410c5617783149c6b016c096415382a6348a254c4610951381e34186890e1a1b3c32586cd1c0e05d232ac68d0ca938ce1f984ba9c6312542fc4e2f8512305a716c2910cf71bf433d4e2b825e38a63648e278dfa190a700c2fd02ae38043414e259c2e054e0a98dee9c47373c0ba4e218d061a2438686cf0c961b340ba8e1f88f612aa702ce050c9538762328d3d82ae34f40ba4e1b881a10a270cc32d08490f761ee8391075d385e08a8dde9c2b10a4079812e9c2710342124e118d9e1b32707c103085138360d184bc9c1703b41394d3d9a7a04ba704c10f1bbd02260c68d26810f021c00280889b6714342798db29c0f10c42554e058e1a1b12178c4a305e204940c14e0389561b14700c70d0c961c2c6ec40b5824602d26ffc19f02d1376e22f840b1bb519f6346867c9bfb1b3436786889bf71b146fcc70d0e1537de2b785fa9beb175c17186029be703cc0b44df1820605a26f7c5d705da180a6f6c1df056137ae3018de98e161c3434182fc9bcf040407d80209bcb127c25e4de3869a0e1a6f0cd510839377e16e815702e91ace1b3869d8d661c2434e4ddd8816116420e8d511a51376e20e812f0c831acc38486409bb335240ba4dd78d9e194a6eac2711761374e2f18dd18d9a1b3c3804dcf85fa3736325870d0d0535e624f8d78838300cc0e04dcb88de109a6e4c32d084d198623581328a37018433087050c45146628d851908a9371e3808dbd8d9e191a6dbc4f50a7136d6279857a9ae329fc0e88a73151e09ec5294a79812e125a0e8c1d114f12a562d384f30a2607cc29c46e983761ba2530c547147b024410549db8a220e024ecc66d0cad1a563618694852b367c32b41d183a20c3c54b41d19b8e2a3c52981af1ae20a3c14a8a61147a276454884e70a12079c0e081d10cad27666b88299052e06ec4ec89db040636d454a85b91b1213d407685cd058611c46de8426947b06ec5478a53005e28f40768d891b6d14be284852e9b8f29fc5478a53044228d26e2c5450acd158e2ca85629b870d440104dc1811e029a6dfc4230b99158e2a185629ae306ec6b882770b7236d454a4d71951e03b46b84dbd9ab61154288853c9b7711bc22a4db5951e36d45294db989e614e26dbca951b6b0a2453f4db38b3614ea6acc03d1ab118be383862e9b631c3437b4daf8ce2185c6bb46138c26000a6d6c6f50dc936ae18c84ed082e0caa310c6210c9136a624883b0839706d427c81ca9b4f13fc6d2c1b503950d1618e83449b47140c6d0c1b5038d1ba60768d888c37186c3744d9f8e0a1982332c1b5007e14140e546178c2e19922a6c54d0a9e125a6cec5bd0bf90786270802103c2138401085db024e0aba6cdc357004119be33187070cdd07360da81cc9b1719b43164d7f863a00fc28283408c230c7401f850506850746308866103a135f60da84f9038d19b6382866c951f2a3c0da8d7e951f06d4118822b152629fc51a8a6b1b1635f45478505049a072a6ccc3950761365e23b83869b2b35540b64d938ace029c37386338d8618ca6c8c46f0851363e3188d8d8dea1a4a6beca35005a08c454983a309d20c6453f822b14d6362c2a28213036a09340e584c90a062a542b386e50c2e1a4c19582c9082e29cc6be8a3c9b17023c10981b50012008c01f803b151e28f418c84e90746029c31886170d260cac164841714e62a546c4c5b904f1361e047821f014d07160da81c49b0b06d401f85050391360e372865b8dea196a6c0c557013208426bfcd7f147a29e40fb81c70a062a541458a7e9aff00ec0e281f714f135f607682788dab185c36a84c29af719b438286e09af311b425d4d778366011c0e94d758c7235ce386864a9ae3294c53f8287147935be0dd815d04f135b6022850903a522ee4878529129922ce21f843d0126025424b461f8ba6179c17f86fb0dfa1a1230ec8bb116623ac29388e882631bfc380861d0c3e1a843238365086e04c26b5c5e906ce35a637f8d678de61a826b2c49f08e60fe425d4d63802a00142808342816b02d46af48bb9ac622ec29288b89ac714a429589028a8316b429fc541098a14fa6b0c49f081a11b422a4d5f82b606026aec1b1035e06cc5f74d5b86ee0dac22a4d378aa616421c4cd370312058c0104383871211041c14d59863a108c28083448aab06d428281cc8aa715542a984969aaf11dc0a74d5582ba057c0104d5388ee05426a8c6c71a9f1c243594d4d82c6026a1d3c38d074d352e1cc83d49a9310e43014d4789420d341c883d7079d35161a6849f07be0f3a6a1c49f07d612e26a0c391075934fe0998d3d8c961c3431f4d3b82ae05dc69cc60302a7194c36787148293054c22281489a6f047c0b081889a6b0b4417e4d338ad215d42704d318ad615dc2704d2f84e20a42696c0f9026134ae23585e29a53116424c84aa9a4f056c0c14d25893612b2691c11502e9348623284ae9587126c253c465094d29460d781c094672944015802714652946561802514a1) (q (ReplayFast.packedGroup 6 0x24f429f83f31286017c54d893f064a14a468a44b1896209ba773c1911dce04ca767c5d30bcd14a601c833e8963194c0d18d650a7e25244a385270a5212c45f045298ca6251c433849f097638cc6b283e7127e24f44a0846900be14a47674eed82b63bae0928ee985ea062625181889dcf043c45f40898946049417a80889dcb128c0444ee399ba309c1448cc89dc30d3c22a4edf82e63b7624083ba9db700440844e6f8226129e23281331c52129a321c465025639bc3214ed787220ec270ec10f1c39071e16181c69cbf385c2f14e1583be14720e3c945038e38544338653127a252429584650ba639c42f34e1588de0d8e72f8942838f219c4a283630ca625243bd8e5f128637240e38ed68d9b10342328d210d9a1b2436786fd0e02190c70a4ed98bea0ed276bc5d308ca10a407984af0d9a1b2436786fd0e02190c2f3812f0256043c02c81eb117e20440c68b8c9cbf25242e9890b128937361a3890e9b9310342e58dcc8853174c2068dc9085216fc49f8e5f0bc5376e07c8dda884b174c48543638ca6219c4a48945127a14ac21283631285109649e894910ce194c2128d289dab12841a684549da70a3460c4ed183d22fca767c349071a16041b2890707713b2624f83eb097536b624f858112820f7c25d46939b5a1a4a751c4f90a751a8634e835e8c8f129c212c6cd0d921b3c37e87010c863a8a1b1c40d00be11ac7648439086a04cc32286470de61b3c350870106c617a419185bf08493b3637984350d420d92765c6f90bc93a8e235805f0a563a8a764c40d08d614ac76385e7086e1bfc38086f30d9e1a84323836302560c8c07984269d8f11ac02f852b1d8b04cc761cdc70bcd3b062c683cc9c2b179c2f484390b7e385275fc10f02e93af671381329d7703cc70d464b8862192a75cc52b0bcd3ade2f685eb09c13ad624a85fc8d3f1bf434f4eb39c5204aa758c2bb19913a8e7518132897b127c30484bc8cc3179c37b870d0cc13abe6e885e69d5b0ba42eb86029c07380c755c431085e2432754c49f032e3912753c46305d6380a752c5d50bcd241e09a869a830f128c301860105b2160448381868837102c20d4195894611d40ca84bc8663109470c83310af5376e2e38dda8c970bfc34186850e1a1bf432586fb02ea3a8e21c85e69297149c295894a8d4f39841f283f11d4624f44a0893f0d3602b41a4838d0e1a1a9a751ce6107ca24f474689409d430d244a04e9f8b02250274ec2e50e17174c385461980061b0c30c4e69881a39a274dc05902653a662e785d508aa04744984e9782923a560a5811d0579377e228814a94cb179c2c08ddf0dfd1a3629f8bea8c7b1a3431e4a55953229540f38a648d4f1a9c1dd41358e1a1a9a095c135086204aa324c649077a1a343574e938c123982748c12f1c4e1a1270cc40d1c313a3e2068dc89d1b14ac233805d06920d92745c6d11d131a2c1804ddf8b321bc637986f09b9b0cc4212490f80ae0e1a483c0cb128122be16e810f05fa37346ef42a988d60aa242ac6f90bc5194e4838653121e174c0c7819d115e2154743c10f1d0b0bac0ab890c920f243c4838e838ba60b7c38548098dee18fc4044e07820605b2485c4631a52171c6e9470b9d02180a330c70b0c05194e703866105e222bc485849f1c86183423a8855021e194c5edc2eb17b5194e703866105e222bc0ab890f05b205d432985d30d9e1c5430142a9825e371c2f142a7854e114c154490b9c0e198417888af02ae243c48588551cf3043c2e98d3985d6243669c81749217381c33082f1115e055c486890f08c60ad41758e030932242c71ec103023a11c40a64e079cf222bc7038855021e241c6ef86530d9e1c5416e8e75121d381e73c88af1c0e241c487847505ba34d434186850e1a1bf432586fb1bbe10c421c85e30b7e171c71e4e07921a241c73c88af1c0e215408782dd1c3a3886079816e9c0f39e4457890705ba055c7108471121612647038d349c43055c48382dd121e118c69a86851c42381c37e843909321bec48585e3081a040c2df84289cf3241c33084a3024a349c16c8e791d031c2c3868e7f8d0634d273ec1751b9a0bfa73dc5d305be37aa73cc90f1cef0b6473ac5d30c0539ce03c8d529cbb35540b346f99a9e1be26c8c06f00ca008233fc5c70bc502c6251815b030202d405880dd1bce052a33cc40d1b210b3e16786790e1219fa482c40b064a106233bc70d0ced198648286611cba063c457815385da055c0a94e718df639be37e8e658d9212ba72ec6611cba243424f8e430c1a11d41608bc49cbb243c23189051ca222bc08a8e5d02d203cc7328855025e39b431f4e6582d203cc48784631be2242c6f0c40b093234a42e38de09cbb2414176815502a536c66d886769c2f37e437b46b78e1a1adc21d4661920a241c72e866103223992330c905121a243c4838661115e39bc386864b1c2d39be2318e5a9ccf1b3436486cf0dfa1c0432188099a560a2c0974661920a241c72e8e6710aa0634404866112131c343858df48cc3044c48784630baa1bdc31f86c51a5619840978d290b7e016c079890b1c3611bc4844e6d8e1a1c2c6f74e6b881a040c734c4710851399e48389051cba062c732ce25115d398e2df85e29cbf1bec24d86fd1cbd398624f83f708e612e272fc6c90955397672888af120a38944834e5b8d8a) (ReplayFast.packedGroup 6 0x219c4a485d3117e043c15f8c1d19820a2414382a880eb01d419983808d9b3be44088867097211cc49e805b0d992a5e0fa894710ce25242358ef910222a5c49e805b0a4a3b3c6e38ee6952f07d40c888bf0962294c76c894294a7252450ec5d310ce243e08788b38b8e03e415446fd88da12e2366c93f127a12e454b846d12860c947898d128d6f18fc35b8e0d1d411abe2e986008d3b0d1c1a68941071a02b41dd86ab0d5e1a6432a847f02e517de78c8dc71d490d9e1b3869d083114d632786ab1dbd081e22f8d2c83eb3be44088867128a06b4232815b03ea24f402d8207127e126c25486c50d9237e47138a5312923c6449885350aa5173e21b8132840f081c4a28ef903ea06b443384650ade25242578ef9102224f4433805b02b6119436286c91bf2389c5298f191262154c025808100720ed2096c5250259081e4a389451df220440fa893d10ce016c23282071286252429284af0d921afc34f8e27025b0d9c1b28323086e10d409685df01e63bba103cef9102206b40ad81f510ce24f402d89451ae2126425485350d92389c2328f11040d14d60258081006a05b2103c94509323be40fa893d09521b146fc81ad02b63c8a0facef9035a056c433894508ca071c4a481f50a6a3ca449f849b09561b1436481351c4e173c4a1846f0bee081c1c38057025603cc21445f790ce25242328931057e044c2ea8f19143a373435b45cf928a3ca449f849b10ce119425586c71a9e252407c8d6c8aa7049473b8188840f049478a80a91dd107d64a48ef9035a056c433894508ca12bc36286c9026a37e435f8e271e5224fc0fa894308de081c28f86cc840f219c237840d0946081c7958455070e173c02b85e302560f2e2df8eba840f11444878f1083eb25144a3886708ca12bc3638d4f0d8a37e409a815b0946071c3bd877d0dfa3cb429985311d6e3c840fa8381087a111424b8f0f031222cc103860f1a3a032c74f42078aa60f2c1cd41f58ef61df475b851f128a219c2328949095e1b2471386bf0d8a37e40ad84a3038e015c10381f51e3224c40928f0f055e11242e785d9092e177c30784e10a9e16fc2fb4f2d928a219c23284af0d92389c1c1805701f204aa795cf1501523c8a37ec93f0936219c23286fc9e5325144338465129212bc36486bf1dee250c70c8f278b7e3c962e985e29e473c3c0c44f2189460d1c223834d092e25041c587069e3f03e46f04f1d871a0e9c06883ba9e2b0d1c1a68f149e370e541d74f19822604ca529c86703a2294c140812a9e2f0d241dd4f159e022502789c039067d3c4608581329e1f0bd475689308243049c0904ed99c320cb476c4f0d8b1a0f426a8cd5108310e96192841b074a1a9435a4f0b8836353c36384aa8d43127419286a108353c2608f80209e0f11146af4f058a020d02781c39107993c061c683ba9dff22fc77ec15b02cd3bee05481729df3095c0e34ef7928a3bd64a48ef38df61264433846509561b1c6a78d6c8c331a741b044c38c32130a778c1d7055d3bbe2df842a8aab00fc2aa435f8bca10d41af4ed38a4a17a2764cd731cb53a9e2358e4b88de10a26eec38d077135b62e3841c9a771bec4a14a3d807a0d02386c391079d1c26096864108351c1e2c083b88dfb0c8c37e470589ee0cf237ec0f908351bee07c88668deb00d401c84268de7049c375c05108a9048609080208663103419840b1832602c2098c46902610e2625183888dc7055c75346df8932377236ec4631c951b5e0ce8e508da70bac69d46cf85163b4a0e0c4f10381158e27185628d8706c451e420b83d235b20e9c1b103a507560d881d4836706cc105432786320c9a194c31906510cae18c832a883b102c20e44198816106230ac6cf0c29000e37a80028c4f1bd431346bb8e0e1aea309c7070c251a4638386908cb31c1c32c46c18e0e1b8a2a4c6f30a911a9637986a48c771bcc31d466b8de619aa34cc6fd0d311afe37e86fa8d731c2435c46a38e121a8a33ac7090ce9120e38684828d031a0436e46978d021a5a1a5c6c3069518a636186288d7b1c1437546378e0a18da2a4c6df0a91130e36b84c28d771b4c26144838d7e120a35cc6c1090510ee35e843a8d331ae421d46158d7610ea1a5c6990695000e30a80029d83174c7424ea98b7203bc14b82769c3311bc70c4e4582b6062c721c119030534ae2ea8d2a9c67127c7194e0b8c123aa26e5c1bb1c1536ae2068dca9b13127c7214031806236aa530c1b314c102d625180b49abf128c6af4d4b83763622539c4a11a950cf618e833c86870c741a140f1882603c20e4c1b5039112fe24f84be8977127c25d44b9893e12e2215c40d0855109e206842687370c841cd433f863a0cfa1a0c31d06810f3e25083ce86b30c7c1ac4211837208421e8c4a107a10f3625083cc87a712841e943d589420f52529ca8f14a507460e88a7284f306ec13c4277837609da139c1bb04e509d60dd82749a4f128c6934181894606020c1c4a30305061625181849b0311cc76442f1831e0bc26a1c1b91b0112c62398d42822f00846f381170295071e25881c69c1b127c1c88ec08d4f127c0d18e448963219c3298949096214a440880591d26021c3048a470c1214a44088059032222fc3538a968a53127c0d183fd0c1212fa258c867096209bc4a48653128e149c24f877d034638346b284bf08da))) (q (ReplayFast.packedGroup 6 0x355c238814f00ae01c41b08341068e0d244a083db02ae1c32725c36300ea040c725435f928a0d8c03a81031292118c2388e1b0b7e109c1918e4b127a14ac1af4e4b928a0d8c4a484631c95113622684511d32178a6abc07506c6040c6ab46fb80ea0adc37d85e29deb04740a84e65869a0f326abc07506c6251c2388945084e386c4a483230b7e118c6ab893d0a4a0d7e1af8e649de7046c0a54d57928a251c1b1894908c601d42388e1b0b7e3a3c49f849b09561b2435f8ef30ca601f42f185d512620adc08e8d569de7149c2f4435f8d7e1a7c1af4eef9c2212b2774c19b00f20522773c38d0905114e229814c9db3124c1d84ed38a020d0a75ec0ad02ed3a861a48ddc9cf3126422c83251e15373601e83429b5b0d0c27e83b09ad306246a0c0bf018a008269cc3db1a811c3621b834902e62504054870c94a701bc0328e5c943b126425486c90d7e11642e38ed290cf01dc0a44811888211440a746fb8baa24c2365c39107a9192628283448c8704f40b646198d5a1b2a0c3c2e702ae348a08bc11b022d060e2c083bf077a10dc240817281630464058412d8a9615ea03ac0751df220444338187025a060c7498609129224f46f284bf00b611b41f88943127e12742e386188307251477c88111db2060c237893d10ce016c0c384af0d92389c6968ef91022219c4a28ed9030611bc49e81871292016c25786c91c4e1a7c35f85d31b99060e4a48867030605540ad8e79117d060e43389491db23be44088945030e060c49e842980b6174c25786430d9203cc35f869f1c4e37320c1c86712923b644a2818700ea174c21484af01e61b143648df91c4e04bc085810f117e060c16c8602896712442fe418790ce11ac4a4412d928e04b40c389490ba6219c259815502b622fc0878d38896701d46bc846d10ce2524259893f0ba63be4408816901e6192449e805b1d41192603a8ef91022219c1ef8dad12820e3432488bf0df604bc31f81351bf20ef475e86068df7042c21b818307720b64359c6ad0e26181a324c10f015a192409744b380ea252477c881110ce36041ec893d1282016c29283491d9e35a41b241879286061c0ad8a53117d061e4a3812d1dce24f44338ef91022016c03a89490a4a1bec0e3893f030e11142fb8931143a12cc45f41c7864a1274359841a830f219c03a89491dce24f42928ef91022016c2fb89310ba612ec50e83d9117e2504092834906ca071c0c34ee780ea25246c085d3127e127437d8edf8b8e1a7642a841c825b251c77c881110ce251476c8949095e1b2435f869f1c4e1a7449e805b02591a764a288671db2251c4a484af0d921afc713846f0d3a24fc24d86c51bf201d42e9842901e604bc371810b030e22fa34ec46f0d393b6677b89429d870bac75f4ebd81520b640c24ebb8b1a0f32753c3b91ca61802750c52502623b3a74fc0c71abd18661f883e5127e250419283490c32106273bc70f1a9e1072706c3f708e612ea6e3c15b0a6b0494259c2f503050d9e0928d5e80eb219c259893d08d23be4408805b06ce01d46e3894507ca06444a088bf069202b40878ebd0a69371e43384b3127a11a425789491df2174c6e3894310ce12cc49e84691022016c36486bf0d3e389c09580f31b9b173c2f14dc790ce12cc49e84691df2204402d836700ea3bd44a283f107ca064449f8941117e0c941a480ad021e0d8434f85349a5b03cc09545cf88d216fc21583230b9e0d822a9c491076512ce1b380751df2219c1fb83e107da25140d68941127e11940ad838d093612ac36286c9026a37e471389490966250c75380f3025e10dc08983bb126202a42a946b7822634ba259c94906ce01d41fb8ef312890d9e35b819106ce250c433894908d634b449f80750d6e12cc77c8811117e043c0ab8dc712820f7c49e805b1dce18fc6b982eb02e9371e087846b071a02b40b9864f0ca21afc71386ad025e0eec07984351cc6386a1b3c6b7032234b449f849d10ce252423580750d6e251c77c8811117e043c6e3894107be24f402d83250a4a171c1b34dc7927e1274205838d015a055c0b98d3b8d721932696c0750d6e251c77c881110ce0fac1ec893d1282016c2348349129214941b2869b1ae604d46968191117d07662e981d89a5b043c0568ede8e131ab432846b780ea3be440888670e1224f4203805b0d6e252254bceb7092d1c2643389450e12183c433894508ca25242e984af0d921afc54b8ef3128637242f185bf0bf217fc2f6857a8d6f25144338465095e1b2471386c51bf23be40d6815b01961ada54bc465095e1b2471386bf0d9a250c34ece8f1c3203cc2df869c8e1311bc4a489430d9b119478f46b79e32154c498469d825e07d621c85e283b31604300407583ea01d430486fd1286076449f849d1d2624f41928ef910ce204402d894908d6064445f810f1a761c220ecc1f5032207d403a86090dfa250c20584b90882219c77c88111d2624f402d894908d622fc08785d30d6e3b9a0e3cdf90d3501d64a38a971df220440fa8867129211ac2e98075127a016c2928ec31dcd01d60fa89491df2204449f86cd0ba612d44338191117e043c23581c70ef61df434e8a531286372403a81cd1a5a076402b8ee70c7e37e4175860283b301d4087846b070e147c2f386f70e0235cc6de812f01e605b46ca8155024e076477d80549a5b) (q (ReplayFast.packedGroup 6 0x13640104fb9893639ba7dbc5a90c1d28061108a009d7f055c75f4fb5899e15ea7d9c2050b6209ba7d1c5f91f4617f27d8c8df064a23627d7c6710a16011c30b81d49f5b15140d94ec5821e3b122b2c5430ac93eae01a80829f4b01147d24fa98a8e06ca7d3c0471f4b142c0e94fa38ae2183a7d0c0470a12074a7cfc4ad095e11e421683ba9f3b14b4340866893b327640d94f9b88ea37927ccc02d064e363c0514f97804e29426c1c4eb1f2a360c2b24f638a0e139c7b18f95805629427c9c19d02dd3e4623a81a71c653e3e0568ec902ed35360608d4c9f1b067c7064f8b88c212ba30cc5811f1618042178435095618641dc4f8b8e261c543568e11077210b42554f898b021c1c2eb86b29f0f11c4037810502953df601c84f706f20d02117c55109fe08bc2bd4f6b845e3de262fc5d31ed52e86081842694f7307c53d81e518bd291627e85010bfd252e5228ba103ca2e5245dc653129622ec4b04c319862302c5708221191d30c6618821b042a2b32618cf81186d301e6038c2d042e2bba603c21b042a2b12579cc8515b208846014add95ba2bcc56a8219157d2bce10f8f7c95bb2bcc618821719112b26564821b0442301a564cadd042a2b227c2c21f19d93cae2318f2a9b73327c10a8c4e8b37166c6dc4f838fca14943df4c938592324a7c0caf9042e323a0d4c1a91b113dfe556821515553df61128bfe858309541604eaf88c6149c75784aa9ef707e40e24f7989fe36827bbc46d1bc93dd60c78e509ee711e42554f71893612aa063c0c70182008278fc46500b612bc7148f189ce300ec01f842685db04542ea846305da3c7c691cd2309550f2e35f8e27079538fe2318e711c7d193e32886ad0c9e02b41a4869908fa0eea7b7c46b025d0f2e23583cb1a553db635f8e4087970f2c0974e379a6217ea0c2cf571dfa349c0ad8185020e048c71b4f6b8bc6385c3004f69873200827b3c3d307a2114424981889d1f11bc7474f65820e05ba7b1c52d0d02197a7b0c44508a20e127afc4e714a22e2e14a81d29693135c2e6469d8ba61a725a3cb49168e0a0413e8b8e96932d245d98287171519f6756867d1a5d3d762fc8f5b892a05b2733ce6709550d8e1b183269eb3063c77e4f57823e349a7aac5790bf53d4e2bc83b29ea314b40308f4f8c521b6a7a6c3c908090ef61c683bc855316fc1544ecb9d963cda784c1231e111c1e1c683490e0d0b9e05c8184859f09c417382cf1e6d3d2e1f384be96cf09ec5b3488f88ba119c44746158c2a179a7a4c5eb04e93d1e1f984be9e8b032c0c24bdf864a2f7a42ac85508313d0e26b857a969b05740b44b47969a09ec5a34f418cb618c279fc4d10b993b6e0028eda9e7b00ec79dc50303993ce6003801702113cde08a8d2e9147118c4514f358bd617ea794c03d0689228e22e846b11453c8624e841c939b14442878454914f229c23289cc9df304240ae816a9c5f140c2e646f98df2107265dc4f51df1315662a8cbb1c5e32ca65dc27f050630da62acc55197633f25cccb991e4209fc794469d89321a72799c27b17352f4e7158ac2976f044c0974b9997a62e645db4f3188ba3cbe2e3849d0d393cb6192841a9cbf397c3014f2b9aae178a5ccc27b17313ca61448b8a9e433c845d94f2387ca12fa790c283171d3c7e23d890c997709ec65d467d8cfa1c5a78ac3f1097d34be1748d2e9e2711cc6f2477d8efa34aa788cead05d238b608982710bae38b43884f0f8baa397c75643e1869a0f841c34f0b80fa0adc08e8d529bab37542554eff8666041c6d54da987e215bc6d48df69a7315bc69c43ad8ade0eb277dc00701010e9622d83a49df313cc2ff4ef78792101a459c075034a22ca761c709077d22ce03a818f116621c4725c8c9128e257a459c18f11663b0a702c4990dc522ce0c788b3118e25744a3c10f1d8122ce4598425128d22ce702810f1166392a69fcd3f128118f6368863d01a938167028d289dbf0c946714d2385ce055c3628d731a4522ce2e988b29d9719ec6f7c7111bdd3b0e43788451d331264737c15705d6380a725c941128d14c6298853309c137566e88d2a9293001c6ca4947831e23324a1c0ad02e525060ab8ec2927f016473743638d2e197a1afc4fd068101d603a835f02060d8a0b1c16301820602355c52508ce174c1c683490b020ee43bd86aa927b0d6422a436386c605ba1afc943128e25242e9845d127e12741af80f31dbd0d7e1b1835f129201d423a85d308ba12ec49f85c71dfe1274205835f02ae0bac301870f1a9e1ae420c838d064a25041ef893c9ad702b478b4a659d9610624a3c94306c601d41af84751b0212ec49e83f107b2116c4a38941129214944a2c5d314c924c638886008ef71afc2f346158c2a1c0237dc5d70d321c421b1c35f033e01d21afc07506c60d7c23881031c36172437d8e3d126209d46ea46fb86c601d423881031c3616fc4a2877b1292118c15b86fb12621df637b8df91d591dee03a836306be11c44a286530206109c70d89491d2e0c8c2df846300ae1dec49e852b1ad51dee1b1807508e20d7c0818e970dea1dec3be806b1aaa37c26abc701117f3844255470d8236020a226c56f0ada0d021afc07506c611c420689450206062c2138e1b117e252428085bf08c60d7c3298e4b095e1b143648d730d7e1a7c37d844d127a0c8c03a83630206) (ReplayFast.packedGroup 6 0xa3c2ea86e30ebe173c42483e10956213436486bf0bc616fc3fe45cf88c6126c6ab85e31ff616fc2e747fd885635fc30585f91e9231523afc1130baa0a3c231849b0582182c7338cc88dc709b4231849b1a45173e33c884c84db07d41368fc70b9e118c24d884909561b2435f85d304d23ae442145cf83ea118c3058ac30d92174c35f85cf0bc50f86231849b139509b67e3826d1a5a126c42685d308c612ac45486c884db3f1c1368d2d07c115b60d0816e87c3118c3058ac30d9a1b7436286c90ec21d7c2df8df90d7e174c2fc85ff0c02179c2b6857d0a3e1b8c75b426d87c209b43fe43e188c6126c56186cd0d8a1b1c36488d5026a1a8c35f8e2708de19e46d585bf0646178c2f08439086a147c099805707c23c744694d2d8cf216fc36ec5d31e55173e2df8f5c884b0bac73a41f5884a07d42e789a90936408472245cf8b9e17547ec80f302061b742ea8e4505b2126c2318e488b9f0bc472282d912fe126c253c4631f9907d62128f750f6626a43da88891baa26340fa896b1e3e20ac0c680b5094e03cc73c89a5020e38ea253c4251eea22244d48dd5131a07d44b58f1f1056063477e41f588c6126c4c684ab0d92389c772882b00b634b44c6849b1dca20ac02d8f27134a118c25586c91c4e1a7c35f84a70b9e07d2772c12520423b92793c463093612ac364869f064a0d8421b84a69bab10947ba89a908c62224793896b1baa03cc5e94dd58baa118c24d8f2f134a19e42df8dd49e4f10947ba89a911123c9c6ed89a51dfe03fc212815b024a26a424d87b50f6640846b44f2788c6126c2558ddb0d92269435f8f26a043118c16c8fcc9c2b044c33e49cb8b8e272a5e9c11317a51b8e2ed834f1c29109621289a909361b8c4714f2788de3c9c70d4e7789fa3ca26a8c5d50bc5272e1928d510955191e1e883d5069a1022212c4250c8d1d9617585d30b8e39dc3014425833a1d9415a8e3d139623fc21288fa9397067415a8e3d1f72272c80dc5d305d622e6301871111531afc7fd4765a03623fc46b849b08c6175425586c90d7e242c2f188fb0b7e39aa36ecf311395191e45488ff0936214423587670eca191c25586c90d7e389c36e88d70ba610942f188fb0b7e3bfc2378e1b01e63dbc095810b00ae095445c8059100a068405b8e3aa03f0e2c1e7501d81e605b2198c46f0661191e454885111fe126c474864704aa22e280dcfc702a625fa454c9471f8e22a2482c5c712094066081900d202f1bd40a550158a4a1dea6edcf2f0872376a6f1c47307be378a325c15705ba192c80a4173871a02b40b98709077532be6578bba915f0b444574809821e174c17288090abb37e42ae501582ae0b7473e501384f20ac2404c68310120bf26edc49d1bb535862ed83531ac13b1607f81070041202623588088abb0b9473a455b8aba156c35d4cb588d63b12657ccc1096e33225d2cbbd17760b1c5d24a6588ce127419285c714c932260af816a98f331e46488cb50592337a63cccaf19120b1463c4caf85960b1c6575011863e103c22a500f8abe165a806cba108e23c147074117888a045a05bc0b703ba3ffa229c44308a5402e08d8054a013133426a8f2920113a5623b80791d2a3ba2804c5391ec1401e192852b1a2940160af83990135400e0dd81b70559400624a816a9bbf11046ef4fff86a201527fec38707021f6627b83448faf040c3eb87d91bcd3fee22e867e8bd3102c24e86b88bc3178421785e89ff314940e34ff79bf23f72729c5d30c0f160430383bd9ca60ef27c3cba11c1e3e1c7824ff5823a01dc15b81508eab030c53947538ea61d540104ff3823601ac0a54ff1820605ba42ac467093a0c942e388549693131c5a44fef9c6205aa7f6c47307be12ea797c46b01f23cba7f5c44109753fa616982fa9fcf37e473a4fe587ce12ec2208445079e124c0c04f2d893a3cb242cc5270a4a21626c1c2251b053f8e0cd8df08d3b118c34e42cf82ae0b3a6d4c6091b513a6e2358e9a8bef11ac2fb41c788b6071a350c45b0d4132962a88ca49f67038c7d948a79146229a78cc46b1d490d2e2358f1886370c6c1a54a258a0228922cdc50d0b3535361cc8d4c9ef700dc7bd488f88d6223a0e0c1af03813f8623684269fbf067c7cd41a988ea06a26e4c46f1b9102d60c680b49fbb0b7c73a4fdb8b0218126e7cdcf02ed3da61e983d106aa3da27ecc15b031605a26ddc40d1b753f5e0d18d649e2f0e3478b42e7831a056c1734fd58c1a3dda7e9c27917313f460a9879a9f9f11b470940bd86420c7c1f380bd079d312e18e831f09a6132c23983f906fe0e0403d853897f31e1c2c0878c94ab312c52a81e903d62fe2662c3ef19892d162928b449f9b174c7244fcb87de0eba7e4c1f903913f1e231849b0ba63f161758e489f8717e424a8168968b16040568b449f0705ac639c4950bf5312e54c8c7303ca312a795c49b1e55301e7c187e087f70fec6624af3980e2bca6ecc2eb1bb13f060de8add04462b2275ec2eb1d790f6e1ed83ad863a0c841d64ba188e22e827dfc321081e056c24b4cc5863a0c7c03c847707012c4e0568b12994b08b42bd4c23994a308c13d8cc49f7b07341308da49b6336c479b4dfb8f4a0c943d64a2588460d0a459cdfb1d59162e0ce88b28b13162c2c484e09403075c156420b93ce280451241b18362082a7ddc1b90422)))) (q (q (ReplayFast.packedGroup 6 0x3fb44138e1513353a5665485270a4a245a369c5c70da5241674189049c1f176c7704def8822176422a4dd58ba63fec35f8dee920b05d41c5890508ee383c1758dd49c1f16fc2e38e0f1345375673a87110d7e174c2f184311d0924160ba898b08ce0e2c1ce82eb195239d4295870f0e22247c6a7867b1e6e25a46ea89051345388e37a814e9bab11c4081900d0dea344a6a2c4fd0679344e08e82b7029d25ee0cd81031d291c1623b819b02063bfc7f98ba1063a1c121f1c34d07c63ff2433cff70ded1d9615b88668e0b35547f1438b82ea1d941c587048da7055c16e82d112f610c4711438b9d06251c1c58883072f02b46ea438b928e0e5c442840b093a344c43f85d302ae0bac3698e7501521c3c6a2838b0d710e5e4a38d1310fe3724236840d0ba61ccc39a8ecb0da63b0443b80a90216351476a85d9072d344e4a38d131cf22222689c39d1d2618241f2887f0dfa22141928cd51a251c1674187049d73185c3184e798a4a399e2338ca8920b127448249138152407a382c1750eca251c1ce87ed1fae068c294887f11121494733888312260f9c38288849ccf14a44448fd70d5621fa72fc47307be12e270ac0ad0c0d155e29385e08737155c1cd4705864a1c12489c1a3122535ae1c68d6a9bab174c3694297852e11526b0c46d1c350e5e1cb8d6109c1370e18f8dc29aaf18e406a47419d6e1d0265ac6f71c81309610182c298371a1417f497b8ba60b9472f492d9aea034a382cbdd0e0a2f82322ccb51d9a1912489c3e71af1192e293864a90c30e342f4451b8362011428d4859892605b22bbc5cb0aee17f23ebc5d508d61a0c34286770d7e389c1488d2b050a04ba3b2ce8302ea251c44347418bf617e42e48d308d1b057c24b41cf998e0a1c612417582ea06a40e7466b8996134c29c453789a613742ee90108887133426a8536862b132c2698536857302cc6f342ab82be123c08e900320221bcc6f341cf82ea216408181cf01e6174c1758e750e2219ec7988f3712f5073e0e78175033a0ad418a41ed80ba14ac0e341cf82ea073c15a82b905f2182c0fa88610a4e21640818ca9086211743a041cf82ea1a3442c81cf04aa0c2c305819d10c20bac0f68fd1055601ac64487d6855704041ce8d530236402471d41ed85f207d4293853f1995073e185817510b2040407d80f30d1a0be430581f5033a047422981cf04aa0aac6a98057049e0714221852703da19ac37f85e10b8e256417581bf1835110e496845d093a1d92155c0fb023a114c0ce89130556110c0a8804f04b63eaa489c0fb023a114c0ce827909ba07746ab4861922604546ea47d781e621843eb845d093a10747f386b09bab19f44894d57837634f66448de690c3171c3eb48599f2605d2346c19d1fe109b613680fb03ae114e15782a70bb209e2136c11d08a63bc20bac26d02ea21844a3860d034a3624239859304aa21643464d2d8a4a32a2324c03f0c91348e19f803d02dd21860d2839d128e3624306847319aa348c452889104aa2182691c60d034a12fc2d58f8290c3218429f90069a1f017c54d4cdd810e291a66aca45067905d613682f902e205d44518255128e217c2938ca98ba60bac33044cf898e133c29c4c3f89f632925f6c37d0a7d2f060ae82768e8319f44bd4305807609a2136c307060a16fc136830d062617e424a85eb0e8205b44e5c0ed04f11d06664827f195109b618285bf05f205c40ba826d0bfe0c3c5e0855f049e3352136c3050b7e05bc08380ff17da1d0418782b30bf2369c1364741849e05bc0838cd504d21d041858237184e31fc10a8cc88e830c142df82f902e205d42c9839d02de03fc08382691396343413c8741054e077471d4bed928e348a5ecc5db0bb234c25ded0010bf92e4635f8ece939713747e9487b899a136c2bd4741928e1d02188c5ed04210c161828307834a3f52182c9cb020e21ec5de82b305d62e441838d0f060a2fb2183c311060e2f625c8c6e90ffa2e4461f830517723ccc5ea4c3f987e338413d8cb697230c441838bc7172209ec5da4bbd9396041c5de8cdd06262f0a5dec6e90b962ef47de8ca9199209ec6134bbd86260c2c1758bbc9a1b13247a14b818aa208425bac27b184921ee17585d31cea1c4435f867b0bc63cdc235887a9397272c0b78311060a0bac6878b810b922dd46b7816c96eb338413e8cb693970be40b881750ada05bc4e58b7506261b8a5bac5c90bea33245ba816d1ade3432691cecb10f5272e33c89ca9a1b09f46544d0396ea33241438c2699ab251c4384ac39c2e39d24e5c593073a102466a49b58ba6043c76348d5815a0eea469c04b00fd22a622e846b114910fe21f8496909b352c5a3484988ba119c4da475f86a20e1a0bacecb02e909a627f81cc82eb3ee40ba81f504d221ec175839d0c161d7c43885710bfe35641778d0d1a060e8c57e426984d205d2136c5eb04d909a617582688ffb140c6d2426981e609a2136c27918a909a6087846b1a7905d6136817504d2385442742699d9605d2132c35507a905d613681f502ea213c2b688030c1609a445b805904ca232416a81bf150e3dec61b417584da07d44a3887b0ba6182c0ab82eb1cea1c4438a86bf1bae1d7c43885710bfe16fc0ba84310bc51d7e16a82ef19c11b8e7ad85fa8b9f12841a68dba87c30324010426d83ea0e7424d846304da) (q (ReplayFast.packedGroup 6 0x34a445384ae8ecb1be43b28dd90d8a3e2c77480b31ce6195438b8d21114222b4795c2eb1fb53ba669088929ce73af47394dd982ae37e46b98dd88ecb05c425280cf0eca06b2739c941114134266848d070b2a3412216c0ad1ce612bc23d8479085a05dc38488d49dbb34a47c589a71dc2263a74bc68b05fd0ae61a482b88ae715cc1d94e73895a37dc362458f8b1e0f52731c3530ea9397600f800d021138ae7158d209a8f3cf418285fc87eb351c12383f49c9f0e441324e159dde1c526fbc1351ae602b40bc8177086e3b724d8c10f02f1243623189b08bbb043c23185d31fce243228ac5150bb9378623b8f61029d2a360688a8c9bab15e41194dd39c2a34a26e8c463095e36b67fb86c49adb0ecc1da8391080d280608e82b71401344e26584dd0b9933160348d12989b10442e64c2187220f425cac5790bf928762e38d50936312646b64985876a0ec421184b29263118c25744a9895205b248ec39113620f523b6cdd3095d1d96305856f1bee097c2ff40b387220f5c0594183815a060a37cc4630dbb0bac73a8f310e290aa67478e1901e60aa21f0c0c307c117862bc85579d6a05b2254c49307650fd61c883d71cc90ae63288d730d5a1b147b983ba84bf12441d883ed092a12447ea816c81670cb41d7407790b20eba037c92904be3a0c25480b300de019403b82b91f220fd40a0891f0a560d6c4988c2100ea07142c981bf0a7e307a1facf910f5e1ec472e42b99bc224a412f806500de02cc2548e830aae0fd403b80f30df20d6c032806f0572379c1ca80e31b590fd61ad83f50ade393c1d683b5072a0d0c2668de68aaf3784494825f00ee019403780b309523a0c7c78f1f06b614fc498816700ea07142ab8d550f5a17843b745578dba1db212fc2571d0624a42548f910eca24744d185c704be26a448f85570dee37e4212491d89523a0c4948f910eca1ebc3d88d908ecb095c4948fcd1d0624a4059825f123a1d94080816e8bc3171c6948dd10bc124764908a1d123924c60b584951fa11d9674180b304be3c7c1ad853f04a201d40e28b948dbb133426f87ab0b9a171c0df8c4c857339543d640b7952231040f28c6a816724a42548f911d061b7405b80b312d237544d140b3816e12a43b283ef1252331403c825f0dba3a0c07382b901e6040412b8079057a1be473980b3022d0ae623b80791dd23a5c6ef8f5c816f1d9449484a91f223a0c15c87af016d0ae6494876500f211dc08e814b01e63c2c254825f0dba3a0c37c80b780f211dc08e814b07de331407380b705711be63d5876d0df21eca3b2c6dd1d0626243b28dd512c51d96741825f131a1b744c4892909523e444c58e570b8e3e444c5849908c61d9480389168dbb24a42548ee1125212a474187a10f3e3642254c9291d0612a436e84671cc6265423a83fd0976265c1f385d31322160480a89308dbb12a474186dd1aca05d44c24e63895205d26f0cff1125136c61a9845489533a0c6d88f831b62129436e89291d063f1c4c985c70952178448c8e570ec912a624c87011c2212a26d8c46312523a0c6f08f2b12ca17546d88e629e5724a4231849b09561b2435f85d31cc7398c7354de1925211c425286dd06b63caa36ece830dba3ff24bdc5810d66377236ece830dba25ec6f08f839f8e25946ea89929bc325ec494847700f2118c741811d029603cc7e38de1132525ee4948e8312f61e8c382497b9d0625ec494849b08c612ac36486bf0e0a39ac7f5879292f724a4785897a8dbb3a0c36e8ecb12c51b7674189851f0626242e386dc9f0724a408e8f828df3118c24c85c70df2155a803c4ab1ba2155a7e6c47102063a5a752c5271d493a9e2c0838d06923a9a494c25712513ef62e988b89d2b174c0ba849b08c63f12733ce211ca926d627e8344925326d474185931f7a12947eb8175125238cc22b8e94925326144948e669f7b0b0c2c98fcc98433a0c4d4891f1ffa0fd42b78e4f1f7a0ed46a180750cca06fc55e8c21043e2ff24dace83200e0ff47eb8889124226d44c6500785863a0c5e2860f1e923ff44a38fb911013f8e7eb8fe2a00708645d34ffd82ea26527f5c5bf1aa134d67998d349fc70fcc0b584931b593f561d98a25807a2892493c175124d19862e986609fa700ec0e24fd182d605bc2bc8493020217f451283b29f9b183c5e24dfd9bfa34a2772c477020a3b925cac1bf17293ef60b585791db13e3e0b384931c9d3e0e2388f8687fb18241fe84be911b05d44464f5d84060e1a7a4cf031c9d3856368868b1c293d0e2938598816f049c05b4f3780761ff2799c6891e633844257436186920d82795c11d20313c9e0f58b9a9e3f149429589209e07124c0b54ef38cca0eca6d6cdad075d39f617081151cf935d61f98d7881ab35d406a492d925a05da778c3f109753af60ab8ebc80830cdc0204ee58666010637a8e710081157623182e50ba6043c2ae890d8d8a387c48645e18a561782770c32d174136467f1847102062e840af815d066e00846c88ef29363111c24b4067865a11bc6e18067070124a677089b10a5624a2770c5270a4a249276ac3d91fd63c0a6e7c0ad1b9d3b3e1ec84ba9d9b171c2f04e899d121c0a70ac2dd1a6924160ab82dd1f1d0e2e0798d6c82eb0e2c482819f1fe23a0c80d8905071611d40cf8175097a26942e982eb1c2a39e44c44e159aca) (ReplayFast.packedGroup 6 0x157c7ce50098ab22ab2803c2130aa9400e1098f7a9e37090c78d4d7b8d261582556cd7b15622ab410e8ab697132e245cb821d171d3fee24f860e9feb3fd411190029feb2ebc10a8bce9b6b169c6da4fc9840205041614f5d806e3f227acc03906bd2e9e7ac8b8904422e9a7acc21b042e2e3a799c1f71ef13a866cf81b0975b2eb410d8bcc9af735ec5d7821b179d35ee113821f174d02061ad80808c8b043c235852500b619147474b6d89d635ec5b64dff834e01ba49ec1dd127937f60cb836686cb0d9474747d782261f5a1e5c113079537c62228df0901b403419f4655833e203223fc6550e2e194435680ad0b0211fa4bfc97f1dd10d9e05c8366829f040c238814e8d671acc1df4df18172357a4c1c18b02b637c2058c18b101a11d405884bd0232357c2018e9f0182379c4c14c1b831604640658d5e9307056c6ff497f8d6204d475043af87b20eba4bec60d097d06660cc8d8892ef02e47c3496f82323c8c1218e4492d737f41e1c2d1078521f643e896b1d06260a46bce27183521f64b7887d1eea235c0878ec1130525be4b786d711ad25be4bb81a912fe25f40818fd911ae3b844b784611b233d74257497d92fa1b5c46b81a91d3225fa4bbcd9112ed045e08b81509b23364425282f903ea260a6c8c17513051c166c88705201935de78183b296df06ec0db82a68d8713945b740018a16151c00044c19b3e19b46bb84c10d8502de7998bf703d202da799c1bd03d602da791c18b1abd29ae64a835d14d528ce0148a32923b128448e4e9f82363a7a759ceb3095529e66a1855114f20842723c4051c32101a6d4c02b1b1f151404780a71ab7362c0d94cef809e3eaa658c175135932a63ff8175104530366c780a6976f0d747cc4b5782b61d643ab8d548127024c0ad80cc9403171c12f48bf8ba63fea41ec475034e3fd241cc50f1ab614fa367ccef19d6165467641cf96ae1b3c0e7483185123032413c27f13e50a0e60c82831945207e0fd8d7c828f051c09d8454900313ac1128f948fe704d46fc83c11bb9097e41e881f10021fcc23184250e2a384412f8f7110611fce41e8827128e1fca413c839196206a4413481f903e32c41788826903f22fc40f880119621b5c413481f903e3b2c41e48bf903e3c443f9483b885e22fa1e1c2df05f90d6608e8a011e1601a413c84d1082216f422a849707860d62417c1911ca1205e0c88de4901b11d425d43d79c8e3f7212fc25f1b510b3e17a8f2284bf20f412f883b176e06a441c83d708c6067440b82d5059e1b5c40042cf99520b3c2938525103e20bc785880c9aa717ec18888349587046c0358d528bbf118c2e985251586177a5dbc7f3176e0ba41758f32976f20f423590071cea18fc38a8dd7128220041788f59103e03cc5db50079bf237647568f3390020bc440f425f84be3ccc413818f034a200441c86f910793cce1eb881705a60b7c5d4883c84bf15bc12f85ff0c1636a64138cb19d0620f25d4c5d31bd520d667c8c370432323a12fc56f02d6097c24985fb0b660ec21ebc57907ae20d40b7816b092612541d983b1172a0fb4512483587ae20f46d4883510710f5e41e83d7196220e40d2819f03222ea43f94cb187ae20f441ac6f91002063c0c58cb10fe50f5e41d883d0af205bc0b58493092a0ecc1d88b95144a0fac2df83d7107220d4231858118bd3aae7ae8eaa9dcf119479982fc9b5f04dc07581089963209c5d481911ba220e25d4c827101220025becf711dce1b125b5cdaf0d852d965dd8b4b05162f0a5afc2130af52d5656e8bc7058a0b2c5d34add858a0b245d44ac996aa2b2456e828904f62daa5aacb5516be30d41428c0e96bf09f41458c1496ab2d545ac827f16bd2b765648b6505062df2564c28d050e0a046584abb95ba2b24113821d15753c6e469804b1c8a03321bdc37b0a7d00060e9800103653a3e2348e4c80cf0fbc77f8e8f065a3c6c07f80671d893376067805b19b93d161798f449ffb0fcc6ba816b02de124c01e83ae9fc71ac47744d759aea3f8a0b0c16103013e1e0c68d5e9e4704940658dc582b60622386c6091e4505260a6870d029109d613a8b46982f11c4382819b1b223e1a5dcc2f51c892db610c8dc496a32d441408bb896c33ff45b68b6104fa305a5b6c28704f62db27fecc3716fe0a046594ff3950e0d746744feb869e0e126c1c3a31b053f362c08fcc9fcb19946d284f907093f560cb8d649fa311c408290169b23066c6c84cc7808600940688060994f13940d883270d22198a5bac201028a01fa1b2c431086e0d924f9cca716ea331a4f8c9f113e6125a7dfc4a31f7d3f3609a8df908fd3f1e0ce82b51c793e3e01b81ca927b146449e42938bae0a4a796c15b031a05aa773c49b1dcd120617c806e88ff0efc1e0c4350c0102ee05d8f2c82f7180c38887150d32375c23f817a82f30644706417782f205dc21b843909021acc1e04e1f8d8a387a7c1c1a51bc93dce0c88d2696e7009427183a316df0d741934b5796de2dcc1448b56895b3a2c2564edd82ae0b740bb47658df23d743b2819d1db93d860648e4e9ebb37643624eab82ae3aac2574e1f82f205dc2188e1e885b37dc362842c9d933b2475f42c185820afa796c1971fc9212623188489dd3116c7964e7388ee3fca3bdc4670ef538ee7b28e3a8573118405682b88ecb12943b28dd90d8a))) (q (q (ReplayFast.packedGroup 6 0x241c1dd419788ba3ab470b8a1c825f119417e86830d0a37e47138d49025d061e7168eac81630b447734093830e0d2c0498e0b032e0ef42eb80b112c21e2c3c680b5054a254442a8e3b12b502c605882a5832e37c471940b1832e0ef405d8e0b06b2183403a82a505c602c2152c2e705b20a921acc197026737c46f240b192c2255c7c489528127024c0c3834b06b2064424f813308ea046429b860d00ea0b8c23a84bb02320ef41ad85d70c123c8c054844312c21e3c05883d912ae0d242c086b28887183403a898305c61824221895b117e242437b4443877a0a9623385408267183403a83bd0c1204cc43a82a510e504ce03a84690266206c40c82e30a810d660498359030d0bce22282f31ee50d660c8835882670ff443a811305c604ca1fec2e302263a3c7f3863e86b306541ac434b81260d2c03a8e8312750d2e049860d035206941ac4187830e06941fe809300ea0d2c712893a8267016c23488d702650ff61fe88cc88770f0c73f43fd830e0ff40cf884487fb061c04981a5117a01d41b2c2e30fad061e04983bd030e0ff41b288cd117a232c2ea8443118610ec1de84bf07ce3a9c462444387fa232c46683bd1e8e10ee30682a500e90d961b2815312750d961fe83bd094a01bc30681a91e963d1c1b281150baa10ec439886d1d4e21aa21dc5d51d8e0954329436582ea24ca152c5d51c821bdc1718fe6830f024c0c38475097a0ef4152881b0ff6203c2e98442854b11d425d84bd035201d425282a5117a21f449d897b02ea24d41ec8932854b11d425e81a900ea0ef41ad8153119a406423382e30c3d061e0498483054a21d442288650bca061c306834b9d3a01d20c3c4a510ea05d443585d5077a119c25f83d910da193c0c342a589060ef41ad846900b60a9446688bd02260d2c2fb85d50c424064304870d13ea10ec46242a5854a120c1b283bc89070ef4252881b0ff6181c4078467090612fc306860900ea206417285418a4a1982241c81b0baa0ef41f88443902a20621b2c36510fa191449d4365821e39b43f9435985822f120f6c6f30dea01fa0a5c05b0a4a390437f87011ace36f41b240938126052c0f6835900ea18340d28f83203e12fc78a83bd10ea115c1ec88730a4a25144364359812607b41a3ce8310e907b60a581c703da052c30682ef17b50a961de835b02e2164c3048529129a096466e41ed829606940e3c8af00e9052e0a58191119a052c0d28e8300e9052e0498dc7077a211423488cd029611b4463840b038e164c30485290e1a3c544a688c51186016c1c6849d064a0d840f6869b01e6120c0aa816683db07b412c8652838f371c049814b08da231c4668845077a0d6c46590190ba60ef423485c714ca317c461857d0b023b54462414b9b8e23342e983bd1b1212f403a814b1195024e0d4847500ea067c6e383bd097a024c46688cb0ba6052e4338e408127067c1de835b08ea12f40d48075023a0b9404981c7054a0d1c0a5801300161e3c6ff8082838f067c08e847502a2071c032826e868f067c1de835b08ea12f445d81a900ea0b9408e82a502960d1c233861e868f067c3c88a5304dd0a960cf83bd06b622ec32a8fdf0a82047423a849f01e6040c1378dff1f2240544ae8953064a1a845158d01068e0a7c22a41c7833e0ef41ad88bb023a11d471e814d02a203cc02b8fab1bfe3e444ae81c712a5024e23a819f023a0adc0a88069029a03ec08081d7107a12f41de8655093e129422983590bb60a945fc84951a8e024c1ec87811aaa1e440ba87828127024c38d8d5508861e3a38dc4d90b22253a221c35b09b6110c3c587850e3616445a24bf9833e05aa3c0c78f02ea1e024a7cbf918450d6608e82b7029a03ec0a882ab06b1253625287fb0c0e3c5440c48159cda32d2409c2b51de91fce31f8e8e852b0a547d243c39bf23f6a1dec3c30fe606a403a8fed1fae3e346c08813102a0ef44a68960902b230c08c8e450486357a409c81512a2204c4bd894e902b12940ba8961094a20544ab897b85ca05da303c81302ea206a1decfed00ea181c466895705be04642c08d5f0c0a02a41de460780ea3fb42e98fdd05be1c4438986bf0cf61bc430388c50b0225ec7a184370ca63c2c69788bc8c0f174c08c89831abe02a430388bf12a92056409881b102a05d416f8e530ff602a4706c1191e45253603a87f3129a3834434895a929b1fcc6c083c3094a35e41fb895102ea260c70f47f387861fcc0d4807482ef160423f80ad02ed1f5e3eb82fe90d33f7438886bf117d0f0e1e1886900ea1fce741894c878740846c0886900ea3fb41e18e8312a50f0e03a83c31d06255a1e1c0750fe61a0c1e147f38b021fca6f4cde90c090a5614a8f96a04338348108e5111954086439894712c121a643484731b11407e252886b02ea21d2434c869203e3dd4460501f821e3b044a64ec3869216040568ec312853f8e1c684831fc538d62348e349e7739c479d50199196233429288c09c3f232c74988c0857302b415c8df71c3d39665d88e5917751b0e01486c2a02f00d40845015807a0cfa49ec6411dd106160c782f303091796432811510890a8e7bc8da30bfd04c609885e485430a84151893c9e9706ac7a5443b869210ea2cfc54b0b3e15ea36cc5070a5a3a8436c50118d7a161a806c4711c253e760f4850906ba00a42748ca70362) (ReplayFast.packedGroup 6 0x1cb2152c1830ec61d9c2318049063a2e840ce876104b634a436486bf054a1d6c18a84070a4a2f82152c31d17421d84006801f003600547858a1d0ea5064e0c381830ec61d9c2c086af0e2a384469041839eea0122044c6d7009301247418088822311bc70940f7863a0c847a940898092060c3f28187011204443a580f70fbe34a43628d731c121dac368868b1bf204d424c845905be39241c78df5086a1fa43ce812505ea37140548fe907761e441c6855b0f99044607b87df0fca126422c81110fd20fec39584ab0da2064c482876a8327391416c8e96822304443f241838092022474981870fd20b7c21d40f781ee1f9418e8fcf08de3a4c625872b05a205e43b582dd02ae373a0bcc8170bde3efa097c2df0b0237a207bc31d17421d2c07b80f302330b44086c2df025d03de18e8daa811301240c3808901ee05e408c87e50f86118408684ae823301246e8811883031d8c0ba87c682f31fa46e887e0823303dc0448315180e136426987e1030e164430785811a3d0446694810d8d8a37e41c740f781ee3efc0c8900081ef12940448049030e03dc3b387e91fba05d438a87c91bae25043a38f911d7a1c9a07bc049030e03dc3e1876b06920e3c2c087130e2a1ab46eb83bf0e0e250405687cd0e963e4439540f78092061c07b875b1fba160438986f1030103de02481871cf212940ba87bb1fba1c4c38a86ad1bae250439b8f9103061c8a044c049011203dc294860906b2061c0868fdf0692129439d874b071a3f740ba87130e5a1ab40c88817077611140548d5e821b061c0868e8306921f3439581730ed5043623481870322371c40b8f77088a357c054810d0f9a1cac15287de821b11a41a48111077611f41c682e681ef012474187c28113012404487c30f7e118c16f8fdd0e2a1c5c708868b1ee21eec2ad8fe90efd022607b810d030e11847b886c5026a3c5c0548df909360124044811902f23ab43ce41799cde1dac0928f86811303dc0868187011201220acc05d1ae102262308f710d8a04d478b8df9023202a439580891d5a3bb43ce411988c236b47b8410d81ee0124086855b009203dc1d6856f0b660464169800d0036132c6a98259039104666e88790821b37443e640f781ee01243e387e5021a3fdc341410d85be3fa42ad878881ef0e7407b840104b20432088c6ad0e263f72086c7250fca003426984cb002a14f43ba80830a56017454840f78fca05d43b189770fca042c092867d0f3502263f2876b0f860b7415c40498326046439080890f72061c0bc87b1009203dc2f486c51bf239d416c8e4481ef174c23187210ede1c6418e8317001a0c7c00a873500fe016449886c50d9237e435f869f1c4e18042f185e71d1a3a6c09585850b06147c29187a1086604440868d71070a0fb423787a50f5a2df42e080f702b2130a0bcc19302321c84044876f0f720c7426984cb009206440bc84bd0f4214f41ac860908da14ac6fd8d148327046439087b9030e0e5c3ac41198f7215cc3d88193093e0d9c08c84751bfa14da1b3c1870f7215cc3d8819301121dbc00684d909a6132c00a87351c161ed462585390b22149c2c087a1010a017c54c41938ba61d646ff8e870e6902263dc857f0e42022439a85c50f6217943ac81930bd21b146fc8ead06ce1e522f4c31d1a522e843d645e5833601ba2e2c7b9093e11d441e8dff0eb2046429b40898afe1c8404487b50ae61ec43dc89471c161d622b9c7b91e5a1be43ac40898f7202243ca81130baa15cc2c9846b025215fc39081870b8a0c543d083490c2a0afc50f40898afe1c843dc80890eb204a449487590df2068c3d845d79fc23cf47e745c5830e164c62587b109b21ee426985910c1e16043578d1d0e2a0fbc7088f710f4915ce2c9857f0e421ee418e831f0a3e14943d08c4b00f61ec41c2846f0ae515fe12c80488ae71b343d64049830e1ed43dc85810d5e1c54708804912621ec2024c7b5030e1ee42c086af0e261ab437881810f421c546eb8573086e01240ab89428093061c3dc85810d5e1c4c37881810f42003400a875916ae06447df8dc71b021e5402487a48ae737741df87a5015a36040c88758830314942cc404985d2174c38c831d062e1aac72987a101523c4c0c085ef02323f3c39a80490f59156e18e83210ae505ce0ab810f02e515265e38add1769150618e83211f9512fe7e08aba890727cc418828288cf38547564443801a007c00d80150e3a10b43a942e785ce1e5a1f8c38d02ae250432686510bd21ab43ed87070f790ef66c58fac871f0b7c7ed43619ace0d82173c1130df63ab2152c05b0549061e0c382e70f510d661f883ac85cf3a0c3ea426188e2109a0c3c2610f9e061c3cc831d05ce1f542e982f11d0e1d72130c01f09ba09e43ea800d099610542e38d1304c21e6413882550ee6369460a81bf049e1e1a130c01f09ba09e420a8d13001a007c265826104aa0ad46d281091591098620a8d130faa171c17882610eba183474c87d084c300342ff89f304d209846d3434b83fe3e3a18dcff51711061e18e82e9030e0b9e5d0873e859b1234243845483af075c137429384563d720e9cbad1569012673a87110d7e1174752840b0cf61c4c38781131a563c6414982910d3217142e085210092074c33186670d76156c18d838f0afe152416685e8854b0d24192838d06c2)) (q (ReplayFast.packedGroup 6 0x10c66ec86c5095e10c42178e8487fb0f5402441999d3610e475740898d260224476818f011239444764089811226fc37c89c2817706745ea40899386022447680bb128e225a044c9c30176225c04489c11c163a4c12f89af1eea264c34d83fd12e502262e981990112097a0ccc5d30176225c0a589af08e606644c9869b06ca25ca05dc1a90d25022605d8fd5137a26bc7b680888d3738e44768e9d13851a4e4c982d11cf6270a345ce811be919f633e868b185e089c563468b84460894578467d961631241108cf28cdf079c52d465f950e30dc0f58cf68ca31194759464f808a14247a8464586ba158a31ec31f06420f3402443e9863e0c8402483e91d7518be18885fa8c4b084404b816a8b1b17ac2e485f88b13163402485888c3f13442ed90128c3711c4303426d823a09b230ad009175d181e2aa8f3b1c2514f64e6853c86cf0e341b345e98c7a34822a4c27f0a92179c37485e88a93152413fcbbb1762396413e827f16963cdc5e145f78936119a2f7c4951ea917a65dd8b8d050e2d2a2f3cbbb17860a245c645e589263bca2a4c54916ca352c00487fc8a9300ec4e584c91b4913d62a48b5509ea0b1c5d145c5886e3dba2b3c4e90b221a4c2b345c19f9e28f46b045658b2a15922c8c4e9005a0c9a295c52b0c49161627381eb14a1160e10b821b13f115ce2628fb48ac707a428d455b811e079410b84428a37009428d429d853a115229dc4f903f614ea22fc4f903f614e222cc8a71146116422f88aa8a47073c4e5828289eb2d545d944ef99c232cc1658c8e8893112452e44c3999a1654667444998c207ac5f940b9824a02e40c4440f85fa37ac41d868883fb148c51740d981b2234a0e5c48f081a104c01b8109027a05aa021c1fd039500be5058411082609e4503802f13ee103413f8e2f143100be20684131412010c017857f13d900be4f7840f13d200bc2618a130892280c0f38509008e2e2c27744498086038450481450402021c18684c3088e10f42c2803906fe123c225823d031217940d6440f8ab627bc5048043028a283c27a80db0096130c50982130822103c223844904020efc043800b06b62774123823f0a3a280c0f38315074634c450a455b9412010c02580390ae514de01c89b4898714dc4f684c3051a286229bc043081a160c50440a586b6021a021ca11141214dc02185b10b22183c50d404393a613d40de8a13008628442e282328087284c4e9802703d613bc32f868109ce16445048043142e141c296859314360c3c30740439426029406789d3004e07ac277865d0c521644504848f0896156c4f4804300c627bc094830d035a09140c4455b9426274c01381eb09de195c6cf85c0814b274c01381eb09de197431486330b2213d41098a110ac6285c2f385a506b627742ad839d014a02344f480df1ded156e1ad855b0811158e4e9802703d613bc32e86290cbe284430d86571b3e13d410985e90b8a158c50a45e980c2010c2e089e88bcf0184021804513d208fc50145e5896e286a2e2c40d06b60d7450783ab1a89164650d8591142113be27a821314a213bc2738a190986284a2e0c247047e285c7d28a028b2312dc4f744f589ea0a245054585881e104c0db804f0042123c245807f01b6026a2c1c4130aff050480b4573877e27ba1fdc35d07f513d650c84f50bea286a29bc30d13dd13d627a85371415130e208840d098513d627a8a188adf123c0b644f59412286c1878a1509d6104420685cd09ea1404509856f141e00cc5098a090ca6294410081f10cae274c7508a028adf28240f181eb0586274c0a289ee8ab703944f74541806a04f408445378446085450a443f887a10fa295c62f014514a62d984088a470e8c51444dd881a125a241c98b131e1be446c428389060a0c4f94483904e120a261c4f50b9911f66b6840888f70d6c1af44438a8e3e9433781b288770d74549443586ba0ca2219c5a51e990fee0148ca687e30b74755431580660c521edc49b127d0efe0708b7480cf1504033436380360d8a195c4f106550eee02b8a328737062c74f40bd817a012204cc09907350eb61ed804883c32dbc0f042ab89120aaa1d2c46517a50e3e0d18d7486cf12741d24363803225221acc45d14390cae019832a862f39f417f847b1dde1a22157c1df055d0c56278836303810bce60f81e917e10ae66f28406838b36840e284c7000e08420c9c4eb1f2d061e2258496830711cc7c140898e220762042c09f16090126024808503061dac15c87e5030e02243a541879a421b146fc8ead05e21e720c1c08503061fa4024818702ae064c3f281a5060e06a43068f130e961f0c08783f11d861f347a3872a832702140ab81830fd2061c1758e031bb205dc24d86c50e561f347c585410f85021615c8193010a1be44a3874285cf0b9c292852b0eed0b9e3e085270ee10ae602482a5860e344c0d2860d1fdd064e024825b063a2e8404281710092061c00d8015019a0a940d48193015a0ad40ce8b14854b06a40a981710e3a0a94221879a854b02b40ce84dd003e09e458982c5162d064e3928e0504bd0216042818384ba0122042c0490306069404282f31b1102163b38049030606943068f13062a09540d2860d1e261d6c29281a90e5a003400a874d010a343a0c1c1830ec61d9c0c9874d1262149c2318b910d91064e0c182a50326) (ReplayFast.packedGroup 6 0x3d8a0b9c24902e609ac67c831589fe08c47ae426b849205cc043835b15f20ff4678837d19ee400c2c886950dce13a402f84a504d615940468cfb08662ce2124caf9010e05cc1248cf9186e017c2528317042e323c67880e30b560dbc18a8404862f2be40438173049233e42928c3706b6017c2528cf101c616ac1b7837d080a33dc18a8c8f064e33ec28383290792079c18b43c98a8e27640e0432999f6151c27881af15f200b418c8b3907aa2984249867102da363436a80f30652170c36f43278866090459c8c6503ce130432b81c0862b08b411d8755170109ae0168c0d064d092661b802d06b60ff42c882250d2a1a5c3738635014e023c0468c8f167233c41be824919ee159467d417382e609ac38b8cc884d705cc5438af9005a021c1ad8cf909d20e8c2c886950d2e1b6c31a862b04d6084c10f8c8f046a319440f8cf703d21424663852d167216541248cfa84d7035c0538b39011e1c020b9ca8715f200b4043835b186e13c41358cf919e216ac0508217191e08e46528235167213cc63280d119ee197c28d40a18a4a017c25280a119ee161432b865d0cda18cc06b8b39086608e467d8fa9191d02862d5852500be12942798ca5191e05cc05086310cb63e5c0f28a9518c905ce06780d1080a2ce41e4817284d730dc543802d0746164411283150d2e079431a8c6501ae09a611f8b3883ff084c13440dd81ba020a0c9c50d03fe3a8a043c59904d616642c9819300be129467c8cf101c616942008cfb0a86190c61b865919d200e4406808704023322321c1f9006e021c041805100960f54249864302d5196657c8d8303c614860438bd5028a33220c9caf90b32064c67c826b8b5633c20c9c593150e017c2528cf10b62169467b8cfb03260edc20080cf04ce09ac06f8b39011a19646748d7f0a41196627183a3176d064e2a18cf70a0e2a1c32c8ce91afe30dc32f82250326404432b46598a86138c1d18d7b16e51496047808d0a49166602f86590b3233c232cc4a5081233c22ccc0e517a914963808b388a4330dc11286d087fb0e8c67883e586ea33a218bc23f18c905ce11f8cfb0ab6319206bc08d01a2028205dc31711c1017e02f817300be035c02f80bb07fa0bd4670825d05be094c1f243fd80be02ec12e825307fa090c67082df07c90ff612c825d1c1a3ac21f2c99510521d4c03a4397842609ba05dc05f017605ce0c88bd4817702ec3a380d700bd02ee05d805e81af06345ea40bb8176032c70682cf0e9902ee0c78bd480bf02ec06b83fd00be05cc3538fdf072e22bc3ad4397915e39847ef83e50a420e5c45086ab11390e5e0ba839711291486446889282e739843538fdf0ece043c760817307cb0f94678405f9cc21a9c7ef805f0d4e14947ef86a71cc21664290805b150e0964043463b8cc619647ca8af88b333a0c42945259cf6201a290ce7b11d5017e423825900bd05ce4cc882d131e05cc4d0405f810e017c54343e3924e24ba18bc99502ea26aa0b9c34902e5035e12e80bb81761cec18b80d70e0e1d9c3b7810f17aa068c760882d1bb20bac742863f02ee10bc4d08e5f1c9a263a06bc52107c6068c06b87431752240a06bce7b100e214c47982df19c20bf46f4873f0d0e160404f863b11ee035c72f805b11d50f8e6f28f771e26115c66a8ce90b32149447883e311f5166647986fb11f9149616f8fdd0cc21c4429286bf117e239a290c8470d52068c3ff88db11c623942908cfb0b02237472f88d90a4a016c67b869b150d14862be823b0482091c3578c8f18ca2ce438986f10b2e3d0c2cc900f0a8a14845b546a99eee3c4c66a86a88edf32c44cb4767910205d4445475b8ff205d43f843178eb61d9c18b89aa8e9b0afc664473b8e761d323aec21715f11d3605d8bd503421d743b3815305d61d323b3ce95128e22623aec84f11fe24044018cf104aa22dc293805919ee2fb454340bb9fbe02ec1fec75b07fa3a54383899487fb0ff44d5475b91c239ec4804753813e2be23a6cce105de26023a3c40519e11aa63548ce883e707cc632474385d60b7c471473f85ee08dc1228243047a0a3c6478cfb167231947d78a608e7706945ea473782ae34ea396c899109e05d445546a99f62236a1dcc38d0b020ee21e0c8610e1e3caa1dcc6b90d521c3c1e083b88e4f40245e74725842617f418884be8e472b9c60c821718f905465e78151171d0abe2ed82ae8e4330cc57a82171915017e390880b00be2082390c05b00b2245a38ec20f04650d2e1a58a868e370d2441b46ed8ad634c42988fea828714940a145e39d12178a0a1c5810b321bb46fc81d8828305040a1463d8c7a3da238cc4c51e7d15962718564886b139421a443381be10ca2c2c0270b0916461d1859081730bd405c471784623cca1b1c00f06c50106238804081b7036c78d46d986b63372155c1e90db1050e0a182aa816f015c05b470d816e35c2345c4a10bb636c21fec70712010c7e18f832107f90c5e45588af12010b8617083168083041402042e385c61a2a0f6c40d03d910e66f582fd087210bc7484709892a3e8a383c2e51c0105461128ab080cb046c03281508e0308e464746ff916634a237dc32511d51a861a486a08de70f6476b46d18cbe194a1f1c32511d101e623b807907c51ace08d81508d5735ac3848ebc8d3f191c202469b840a14fa349c4631a69))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c2b3433b819601246a04291867610aa142ce270cf60a441428f6e840f016c08780f9127a081a292c1e714cd148616f84008a370834802414d823a0adc0a643f387e60ed21e0c1570781141e23a8ef489e73ab443b44eb9a8608441d984c71b99130617588b08893090c51f8aaf01a22c52222cca9105910d6500882c88130bac3ff440185d60ba446743e587ca22b21fec245054d0a7e71c887c853b0a7c14e43e590a205d444d40858abe02121e4ce3912e10ef63b38846876f06447b9844509750df60c88f0709750dee58f80d115890dbe5a180d1160d0d2e56c80d116510cae593821716390ae615c8a308653293451d828114e10c9e014843481df03bc139431799d629fc1ae8ce2857329a410b8a4c85572b3c5788a3107f62bb20b0cc87042e30ba08fc11f02c10a560ad82f68527003c77d426184c205ba017c02f0b06277a13bcc2f15e2085c643426b9852320410b8aea84d32e9c5584031806a00c2130c16d02b606b20b9c1731481009e3fe803f1e6e009a0f9cc851f0a2bba0c9c35b081105ce55880d1162d013602686ea825b29a4541821f146103d66408c290432337a06bc0d70891036e59b8aa1044a2c7206bc0d703ce07a452640d7985e2a040f28c60815f33b4616822515dd029e6568c2d05022de2051c13f035902367848d5e810f3c240c4405f8b7a09da01bc03f076500c676d807e804f38bc13082c2800319b4000402586b60d02001c02500be05cc02f839d000600940138231062a2a1c40f8cf70482021c63240278006009461b802703c6090463281e70b3633da015c2170651009e61b80250006017c1ce8027150e00dc6478af90056085c19486310cb629440e084e719d233dc10283791b65009e6788c37004a017c1ce83ab19d22be42788037191e085c1948f411f2d00966788003004a2a1c01381e300be33e457c839d01c6091c11d8b39191e023410f8fad0ce618cc6c3802d07ca1482013c00319f200c467b8af904823194284824118ca091c59c823b191e151410f8b6a804b00c467b802718ca017c57c8025073a029c59c808d01a2028c31886170361029e1238002810f0fec674403199f2000c02f85a30a1a2be4043853b0062000c11d8c8f043e023c02f839d004a0c5a043c05f15f233e41ce8c37044a00dc6d48c8e806f08ec0014031950e04b41bc83b4804f0904001c05f073a00c40018315150e009c67b803718ca0fec0c94037804e33dc0188003062a2a1c118805f073a07bc6c28af919d23fcc29284e51f32034413440278062000c118881e800730dc0018027167208e47c04027986e009c67b808718ca079c0d7803119f6017c1ce80471f4e198c3488af90a4a00ac01b8cf117aa0eac67483190656184c20a80e901ea15045bf4087986e000c11a8f80806f33dc02f839d150e197c068826b02e63fca013c003186e3e0402f8031186e0a4c54a8c650b4e33ec1ce82391672011c57c85250056009c05186310c5a185c31b8fa7015e078c66481e5076e2a1c67880e306fa3ecc1bd830d0571009e2d380d1150e33c41028bec800730dc0018c8f19f6151c02f839d004d000e61b800319ee139c67d8239167208d463281e70c763e9a001cc3719f6017c1ce800301b5009e57c8525006d000e0188c3700be0e7411c8b39004e08d4632804719922be4292802b014e18c40c98d8d035e0c641958003082a03a407a857f16fd009e61b829304722ce467d8a87004e2be406b86310c2e021c3298fa703e50a4e0188cfb00be0e74109822d01b72be464785250a8e00de6ad8328806300c406d82131ef633e401b8c3681b700c41098cfb19f2036c1498c8f043e2be2149ca8700be0e7411a8c65103e33dc0f48af9004a08e459c80d1011a0aaa06dcc370062022e67c8037844a2be2018ccfb19f2150c02f839d052a33dc28385950aca1b84372866d0d7a3634193834b150e07e401b8031191e29847d485871672022c1db80da806307e4149822b0a06141467e8ce900623f4c5bf434b99f6017c1ce85650dce18cc3708d9f069606c4632434b80be0e7411a8c8f15f2023c01280a6864f33ec02f839d0aca1b843368d9f186e0c9c6478a61167208fc63281e700010ca60158dc0864f017c1ce85650dca196c61b823518ca079c4008af8852b33e414a834b15f2017c1ce8025064e07ec1158d7c864f363c6474317877a029a14accf9052a2a1c67882050b622fb214acc3709d633ec02f8317191e0a541ce823f16722db4530431789d608d414acc6503ca0a52155cfa71d72028a06ec04b01b904b61be812c84d70094046852b198d064e6748173875633c2096c5a1032502862ce812c810f079411a8c6480bf021c0b98ce904d605cc67480a100be08c42aa40a182e633a402f8087186e2be4543802509fa0d6c1558cf101420dcc2738cf6855730dc5438213042e167c6478cfb0aa208e46528db51672164c67b865f09ce141c6638f4f0a59017e0b98ce9010e017c135c37519e109260fc866480bf33e4043817319d22be4124900702e633a457c808704922a1c1ad805f094a33c41b98cf709c609ac59c843319f616541558c6503de1992135c17319d2141401f8af9004a021c1ad80d70c62189c66381e31b49092661b8225150e00941ad805f094a33c41b98cf70cbe161432e863301ae2ce42198cfb0b2a) (q (ReplayFast.packedGroup 6 0x6b2088c18f1e89042e18f8092820b012418e8321075d02c60cf8ece812708cc25f806680eb066c0b44067812610c40a480b103b6041403388451cd6040c30d88cd0b923a0c03a8fc704e9019e05880670ff6076c0828093021623040d088cc821702c446681db020a11bc303809308ca02c403387fb029224c436286c70d9204d435186bf1c4e0f2c79288bd0b7e19e470c811101e6230c191812b1ede042c21b814b118a173c2ec89cb1731052e24d8f1c829302c40498149030a211423288cd0b22076c08281490162024c03387fb030a211446681a1118211bc303814b094a06b433c8e1901e6230c24d83a50ca222f402c86530566148a0d0c4650851052e0588149030a211446685d300ce024c25281ad0ff6076c08284d70bd616342e485fd0c160cc4465814b118106160588149033a061403a4149812605241f880748293024c37c806710360be43b28fb912a5019e0338075029202c40c2ce83119905a67b28704829305240e3806780ce15b20a4c09302921be443a414980ce066c0b481db020a39ac0cd806702ba186c4264067830a024c37c81db020a040c43a8067034201d40c282e50291061603381a100ea076c082810301e602c442282d105be10e2033c1db020a040c0c2806710ea096c037418580ce06140a4c0f31c3a024a033c1850292076c08281030162024c422846500ce12ac3628df9016239d4466406781621d440ed81051c76024c24d88c300ce3d2446088cb1f161b146fc86051fb615f47b088c4830b096c16f8074829302c43a782eb03b6041408180b101261cbc3a785dd0f1d02c60a480750162076c08282a113060612150c0b1177205241a38074830b0b8c43241498162076c0828983029102c605882f103b60414150818f02b63d140248184816301d416f80b101250a86788877884df174c33f41db8126076c4b5807483b7105417c858b03b63a6404941db84de0bc40ed88cc84df09bc37f809284df024c24c8e6f1ca222f20edc5d31216024e049826f03b601d214dc2df0523376473f426f84de21c414882f11c950a4649c826f1e2221c2137c26f1192260c178810512723ab438886bf06b2257a137c95f1d9624e47e3901b0209076e741895e837f3bfc6e18dba816b02d471d41498e621cbc0c24105820a024c4ac4105820a21bc21888c7029201d41788f11126d052616f8105016221ba082c431118e383472280a905b2041403a814912aa06fc17e810505a201d20dfc6830d1204d47088f9e829310c460d88c6820b10c436b88c6817720d405d8c51043a302a05dc2150446328205bc7a70b021eca041c083081a11c408e862b1c1d020e2688041010609e400880b681372a6c0f28c74810704742ed8ded0292076c0df8041017609bc041844d1741020e0ed81bf029202ec121823709aa1344262826f0b12041414d85a70bb6010425f8653013616cc2d7851d06ae020c38640f1930a3b640b6409b8bb613542698041023a11c42fd8c7309220b34078809b1b3502ee082829b03b6176c0208253048a14fc05d851c820b176c08e81048293076c0df85db09a2010408e8471056a0a841848291102617940a442a1856a047415742918612272c0a441db88e2134415b85db023a076c15689cb198a135426980411b2906fe08e84d509a6305a0d3c5951a3504160ef82ac81770d5c05bc4d509a6040c6ca40418176047420684710c56176c22a85170082002c0068e71020a0a4473485c9016e06fc37a80091ae20b5c11985f5193a311c6388d1d0ab62c2205dc471001600347388105052239a42e480bb016d010605b81051cd21724148811d1fa23b94020800d0016069c15085bc834f1034238811d001600347388105052239a42e4862b016e06fc7e88ee50082002434581a70ae20ca20d3c3ff034e100a194c23305af08dc30f42a181ca12dc29441bf8a3202ee2708d310e3902de08282911dca103408e84710bbe0adc315853d1ce21bd4006800b1c0e305c24980bb0ca60adc15a826f016e16cc2d586e2816f35c405b82a1047e3c3205dc1051cd2172477280411c0e35bc238811d0bbe0adc7ec8fd1033e0a44206862b0a7a16fc15a8e710dea0f8c05d82d70cbe17d425f867d046a06fc76883288177120c05d84610c5a126c2f1462d91b61be44cc45e389561b2435f8f251cde23921f1c3e30bc624644918e951161178e16b83010bc61a242178e110956126c7c589248bc70c043448e110bc6349449545e388c6178a315c4891c0d189e3138a9d044e2c82313c22304422a92177c2ef0446088455b42ef9556089c5cb426d85de09b22f7cba71571177e23885de84d32e9c7bf8268863f08ec11c831e8bcb33bc15645df820a388a1eec31d07ba012223fc47f1d7d170e2bc8f550bde05b42a985ff0bd629146df45bd9d6e38da2d3c4710cca39c43fe900c81ab03544d845a5821e34fa2d1c7371d7d073e1418dcb039d1686036875e81fb01a435940f181fa03c21c4c5a108a20d541c445a194e60f5424980868b3b190471a4599886e3c022c8c5bf0ba61db22c3c49b093202222c2cdcb169a09ca2c1cc93196d06666908e2903310f8e1f188b6850330a41408caa8acf16fc2ef4565861633222afcd0b058e32722aac0590bd10a462e582908a8307a4327426d856e09b229dc1290db114b611885e48a57) (ReplayFast.packedGroup 6 0x3cc45788ad0caa3fc41f389cf1392102c24e8fe280df04cc728806f002a359447182570586187429f82d1198504ce0378ffd1aca3ddc09981a91a4623a45ef88f083533ddc41788fa826304140d281ab049e019c0d4860d030604c442088ad1376016c29d8a4705260a8c0fc85ee826304140d2860d060e25f46c48e5108ae06a418d832102620f94452885107b2109444f870f0e260d246a786ad11aa11e41854321820a0c6c0d581a5060e25f46c48e5108ae06a43fb825f100a102c2e9810502ea043c21288330e220f6438d8698826304c4082431b8c1a060c0d488910263174c743813086170c2c2df8fee8617388420e4131834a362422b860d03060c1c0d481ab1eea2014428890311f623a42e985c701f2016c12a861d0261041618d824f00ce0b541858f7511fe0bac082430b8636093c03382d50616000a18fc2b31c350c7619d808c863726a474189d0861337540334015802a2ee417c80150dae26b443e85d51c8a0b644c188b91349005617c88e3002a183447f401585f2238c481831b10fa00542df85c706110c6e7e388fb1cae3e4a184ce6b11f50be617c83090c1d0c3e13a8fd886130c2470680bd017e031400c827486130c247f888fb10d2240a184c2f9033e183a181ca8714de086c51b42a3970218ba0e2c24f00ce0a8c7bc81c506262ab205acfd302dd00066cf8000801b003405a42fd801a1d0217dc00d0b790bbe00683e085cf00341c440c7801a031a046c00d0119021e006808685cb003437642d7801a35a208bc00d022d0b4e0068f08857f00345ec42b3801a3b12090c00d02410abe0068a96855b003471d42a5801a14c2150c00d1d6d09d60068de684e300346ca426f801a3552128c00d1a6509360068d30846700342704021801a008210cc30f186106ae0d581e1893e093c0338d890c1a10f40b7816b092a38c46398f3d14f209a20a8c00d1a7901d60068074815f054405741db99d6089c581415182a2088c1138ac4838f30241108ade831f063c10a875c831f30dc10d8acc8117022c61b8acd044e3142045c08b0446088458741519886088458240f785de054200ec24f003902de4fe89ff092d007612a81c4803715c40334019831e006c3db801b01ee006425281b9036a06ec62a8fb7012500660c7801b01ee16fc0ed80190df21d5a00cc00d0036063c0e380f708c6137c26d801d0016006426685d31e4a317c37b8df90c060b640f082cf0586096405b41db8b7e006c0c781c70e6603dc23181b903761e4c15f8d5104e231dc37b86770d6e0b1c65141c78036063c26f84cd038e076c4c185cc83b739ac3d58e4505b23ef20e3c01b031e1d5c37c80f683430474158418f85a203dc16f82fd1bd61a242178f3082f33a2c257414b8bea024a07bc01b02f2052c0c7875701ee1e8c3db85d31d0e1ccc23a8655033e02c477883eb0f4e1ecc0a1879e831f25bc00d87331e2238e43c94179829605e4417818f0e161da20c7c14b02f2063c45786091fbe06820c7c8af02f2052c0c7865503431c2c3a4418f829605e400584cd031e068407283e7071e3f5c24083410fce1f2c3a487d317420f043ee41a18e161ca20c7c14b031e1d243a2897b0e7a05d41ec8738831f137c0da84cd0376067c5cc8b47020617320c2c24d00cd05e60a5801b05be0ba417587931c721d5a0a5c01b0f5e0b7c00d87af05a20bec3418df91cea1f8a07bc1750f6d006e07b81b9036a0c2c181801a81ef093c03381b9036a06ec16a80f70296303c10c8c7909de0c3c2fa8282829703dc127806705aa0b2c082ccbd061e338207bc24f00ce0b540dc81bb18fa0c3c27740bd83223bf203cc6e91b3a272a024c2211809007e006816b02de04046aa401b849e019c6138565042a31fa00ac4631e1d003607b800d075a02f2006c0f704b6132c00680f7049e073400a801f00363eec03380bb00f20c74265800d01ee093c0e68015003e006c7dd80670092128419081050bea17c421584dd0223059413441058222005400f801b001a03dc1278fbb017a01241fa8255020903de088817900f20c745d080f70e6a251c3ac411182f201e418e8ba10092044439a8f11029505e674180f780f20c7407b87e508da3f3c15287b9174205e43a588af0ed503de03c831d17421d2c07b87b905a20b7c77340f780f20c745d0874b08ca03dc3ce82f11b221daa07bc079063a2e84788874a80f3061407b84a500f201240c787b90ba605d474387a50e6a0f6432a418f8536061603c81850ed61d64434876083031c4435f826e81ef01e40c2818f00f203dc3d68e990f6103de0c080f700ce0b4c3834181830a06042c38e6e831f1d6416f81850ed61d843b1810b8932129a05dc0bb06260c6a03cc079030a005400f801b001a093c7dd80bd063a012469c8067099609541fa81c9020a0c4c1344105820a0034265824f039219ac03382f9000617bc6dc82e7180e1cac3b2861c817b093c26c84cb017a09742bd40bd849e003426580bc80f3096c03c40bd84aa0724085407987ba061403c81a30336060422c858709561b146fc8dd90ed63f743ac407987ba0614024800d031e01e405e8f9b0302161c7378587030a1dac3ac884907ad02f61f480bd0c1d063e72e816e830b3efc7288f5b03163972088c15b022201220c0c1810fc905a6128806682970b3c3ca4149859e))) (q (ReplayFast.packedGroup 6 0x3f0c2048567104110d6416882b028620a40798103086a1a7412f414384b2050a246c823091a2ee4414882d08c6174c24d8fc50ffd11164178444891b129471c844485d3174c71f8828828711d47678d81104a050c4104285905220ac0c185d30c1e0a1417487ff08121772174c8290e3e128c0ad8dc7024a118412f840d0b1a38fc4108dc908de383c15082330bf6153c26e42858ba620740898ead05d21df4142871088c320b42e9818308c2243c3ff4461905a060c0c886cd1051065e4168197103909660c5819f0ffe1be4414425384b2094c2308329091912563ff8e951059123612c825308c20d5c1c78556890306b4134446188c216ac240845d04a5120e316899488bb1174678448184a611e62d985a9015d1186129808b0b6602ba22ecc4704422c2221ec195186110de0f48bee885b10b462c81e514d910b60f581e714b106ae0d58c6903ca2a2a0d5c1eb035510960f581e714c50ed661d8bf503d2293a105c20b0e450d8e6278bfb03d2295a0d0c2bd03420b0a183c23b0125097645781838ff2060c23183b50dba1faa0c1c3630fda0ed43f587f50c1a0c1c0c187f90fde223c12e8d2d01610ed61b18f750fd90d8e74187f88693119472d41fd83fa278a117c56f045e0c14118422f8ade123411785fd053f061479b422f8ade0c8c11741cb853e10340e5850518990a7e0e59007081a1924246829e85cb0614332422f891a17f20e5c48f02da06d42468411081a111c21e803b03960e147f284f9039a173417285fc833b10942fa822f0ad2093c0ce82110859082e1a4821b0769067611784250be6057c1ca836302d6067479c84dd084a17d4105824e842b10dc60082210429109605a8ee2845f093c2148551016a097411783e3061a109222bcf5b02da123c1d6444d874e088458d443784d6086c10a442d9862093a214c0b5049e0954214442b8856085c10d8b5888572d8c1108b5288530714618421584d62b5c10a8ac0884b33245748221184d071e39081c704360854565441d923a191a1a4c34915cd0e2e5618274862705bc80083230bf902d612a8313049e02d41c583e589fe07221c5c0b50626093c1ee831304d2093a0e4c38b03910f762a883e284472eac5e58215172502d61118255062602d4127438b807605ba111c31301ee093a07ac22301e90cae582821b193509de19583a6809309dc024821b07150ed65fe8ad3044231f21d3ca9f153a0854550438b842a2b1a1b0c21d161d0d26569821515790be613483ad01ed01260248ada81b7189c06d42f1860a05ba111c223043a085461e42239802088c6484027838a009a059c029016506360cf801e801b063400640678186019a0ddc1bb0b7208ca176c26f092d0b561d283e4856b093c1ee42918d6a0d8435a86a50d6204d4192849d074e034478b426d9d0623aa12dcd4b16c1084e0cf8ff08357079c52f41958b52024a0c0c03b03fe0ed20bdc1a31ff9059e14983b4829b2f2c5598221172504c664d8ad90746325208ac4a3035503162dd89ca817f056c706818b018a02fc13a81668217119476440b984ae0722059c4e506ba1502058c0b11eea214405c80b310f902e67ba885102620bb445640b3915a1094059841511520602059c015114a042c00a80b3017201bc42840b9821600540ad80b301721fda085c131002a02c2059c015021602cc428410b802a0bc405840b3802a39bc6ec82eb09361b14216889b1f16227c059889080df01bc08588af021e3b044d6410b802a01bc058c8891d0622b2037c01504b61fdc4a38840802b02c400a806f02a621f2037c06f056a06741368548816301bc12782d5000501be109806f020a02c40cd818b1056238c3b281f4816301bc08282130162238c0ad8e4313060b644d2810b135902c67378499093637644d289970d8a3b847c5898c80df084c252865508ea06540cf806f135a05c47f885d30ede269405883eb08ba267c4c680ad06921d0c0bd8e75022a1c3c388871310fa353c3bd86ad1e3e23540a684790715084e10982f902e21d0c14843ff854209342fe4151827a01a4038827080cb01940a842139fbe000c10982d103eb265c0fa89ac84270b541f440b5842602d2151c2130545019e28d806687eb15dc03342fd85fa019a1f4c5c300cd093e127806687cb084c27543e3842618921f0c2130c35028610980a087bb1c2403342e585ca019a1eccf5500cd0f5e10985728797084c2eb43af8a5a019a1d6c21314f10e961098b8083af084c0eb438f84263f4a1c4c2130b3d0d66109881e86af084c6d1431184260c421a3c2131a8d0d062f08066860b084c182433b84263432198c21310f50afe15f80668653084c7bc432384263cf2190c21306610c6e1098d848617084c6a1424d849a019a17dc56b00cd08c61188066839b084c0e6422b8456019a116c22d00cd083e1078066841b083403341c984260722133c26700cd094e12980668423084c10841c38386019a131c26300cd0a7e5ca8066852715e40334195832a238a0d5c1251c1d06a617d8066826729142e58fce80df04c4082806f105621040998fdd0e221afc0d48ff1117e097a0d4c82b1fba1c546eb87110cf60b7c3fb8e09100a1adc14f4195802a0652099c1050322067c40288090fed01be08281a3020a04c46b28ffd00de26b44dd89c71ca2240c0b5816f02aa) (q (ReplayFast.packedGroup 6 0x4360c18807105e04320c1c495021a069412e410d892a20fc08683f1100d043624a82d10e52043405f8182821b056c24a883f203a04320fecfcd0691072e12981850851028e0e581fc803b00740514281803a0a02240c01d0901050e00e81428907007424141f5803a07d2200c01d0801136600e852085e7007417944d7803a13ca1dec01d0779098600e826083af00740eb44d5803a3fea269c01d1f910af600e82bc8997007448f44c5803a1eba07ac01d01e906b600e81ac8987007439944c1803a264225fc01d11b512f600e8998895700744b24499803a265224ac01d1059124600e89a0891f00744cd448d803a220a23ac01d1235119600e88dc88c300744b3444d803a2672222c01d110910e600e89a2886b00744d34429803a2482212c01d1161105600e8922881300744404403803a222a1fec01d110d0f6600e88768793007442b42c3803a0b0a1dac01d0c1d0e9e00e88e4873700744704397803a238a1c5c01d11bd0d9e00e884685ef007417b4361803a25b21a7c01d13590c3600e89aa85ff00744b441cb881a072c30842e386ce25fc2ca86a084db12442fd42599cca00320e8ca7f15120b140e841d982b640740cf410b85ba042a013c2d905fd00360068e8305a21c1c0ec834f004e23aa0ecc00d1d0609b412c81d911d60b44086815b1be509b60068e8311260034741825904da3a647f889b684db0b8c136800c85c7394412cc2e3001a0b4412c870711d50b8e741800c84b30034741818b1126056c16f82d1203a10e20ecc8af0019052625b816a804f003417183c8801b00744c7801d004e094c1a783610f3e09644c4800d130621fc232898d095e1b146fc81d91d5a0c344b181491ca1096600e898f004e0d3c69486c71a9e243400e841506c203cc7ec825886c3007446c802708620d3a013c01d105e2364013887f021e3b044c7413382661bf42368e130bfe0eac2e040c19c1a0e6c7ec80c104e90d3e00e898b1d0626e20bcc2d102f10c3600e89b31d06261a177c4b7150d0aee1d1835d15e10a8e53e83a31461096e004825a810f056c0434265803a2454741891084ab007415d424f82b605b20e2c1b5037202ea0cec13702d9040608080fb00ce0bbc1328274812f025c14f40b586360f946bb409799ee165467d401d849e02d421482a3003a025c0b5830d033a02d41278255038a022a195c5fd064605b2184c3a704ee086c22642f9872a1a32179c2df09810a0629082f700f102ee05d8c31061102ee1848af30b660c2405d8219896e09a205dc60f061202ec1848219033901f623b807d069e0a941c2427d84fa0a045bb427d85e62d6c13e8c1085e70a1c5b342f1983a0a1c660411f823e090c7ab42e989ce079c29742d59602086c64b42cd993e086c58642a9959e087c62b429f99da2f3c14f8cf9096e16cc307429f816a33e214ac35b14490a16512816e822f1bcc76c8d36814f045c053427b800609ec650822715c109ee10d8360839b084400381cc831329ec0c4866f149506260f582f2830f128c0ad81870311010e01d8042843b2e145c38595170506960d2802683c33be40b741a5834a07820f9c1f30656089c10e8ad8846717242e5823284d716b4203425f8be2125a12cc98901f221fa10ac94b14aa16542128b9684272c440688aa883432c145818595160d067e2328e2a831b130c665414b9886165462240c7881a3132046c0c701190506396889d0df2212a016c02d09d20e8c6c94139816a309208bc11716d20a1c609411784fa09ec5ae40fd86460a7a07ac253072d03761ec82930aa50316646821715ed01965a485cd16be3cd2013c02702d2067c24f816b02de4004247834705f1009e0328475033e12f432a849f004e00640628c89052605ac0b7818d091e040409c825908aa0afc0c282bc818b067c23a84bd00ca009c1cb82f112de0adc0b5815f052a0e942908079842a09aa013c19f177a01940628019057a009c0ee818c804f084c23a819f097a031432a8065057a04740138c8902de006408080fb0afe09d402a8fff04b228946bb4027833e03140328243047e08e406e825f00f206842ec816b0126009c75a40dd818a0af403240c580ca0adc0fb80c512de061412182390a4203d2062c065003207dc0f88201018a06140cf8ddf020211441098475097a19540b5818d0126057c12c8fff05a90316032801903e20804805818c80cb00640c68475033e12f400c825f00ca05040a581010caa003c08d80fd1586096408b8397080633bc06e828504620312142c5fd00f212442f582cd07aa0ff428a414b8032007c07e839705262ef20a0c19f0032097c1098fdf0bea322413a838b0282358c6bb4141833e006412f8475097a01940a08c8907161954080811701ba09d412c8403029608ec78183d48297050412f81010ffa052c7ef41418032067c23a80fd03190316141825f033e16140628507028205aa12fc19f02dd06ae0d583b484b300441aa8dc30805065e17782650041050e1298143104609641428409032e3fc412f4285828620b414284a5088909664168259092a06441424143905620b42e9814304b211840c1828504be06443ff810f055239e44104143905620b438f848d028610d400f8e7305d22082246c183050a251c41787fe881320ac416871f04b212340a188290c1e2ee400f84351ce6) (ReplayFast.packedGroup 6 0x278c11080b6805f095c01780e502d602d41d7402f805e059c017818100ed00be803826702f60ed4017826d076100be149803f03fd00a60308029005e011403c8cc0808b00bc0228063017204340688b2e805f00a40228063017200bc024810d01ea0a14068809f040607c459183fb166901260308029009201e607283dc80930114017831701ce066c09c80028053018c05c8045005209dc068810d15e603945d3404580c602e40178029047208fc1238243038e01e405080df021a03d404f8045042e012464183fb02c2080c105404583c602746ae83bb18562ffc5f983190a8e01142858fa50cc6184c07482cb181e02cc35d85b504f102ce2768d4b18690286014823915e5018e0508aa1047e0284550823915aa00bc5768029157e13c40d7831901720eec567804503ca02cc578835d0a12091c57a8fa50556151c33186670cd21a4435d86290d020c9c03182e90ba23cba059c0a1154202cc06d80f48167037c57740a1805e2bb405c80b3019e03d4050800d06ba036c57840a18166033c07a835b0142036e1018ae6814302cc06780f501722bc4050868f1b3e06c456781f115cd028603080b9005e00a41298aed157e02cc06780f515e2036c57b84fb05f202a4361839d187e2d7c050854f0a0d036e0f18ae703e22b3c7d086630cd21a4434083270b8e0ba2059c10d025a043405480e7005e0c5c0868af9033604e45734061805202bc01480b900c20444049810d01a208e406d406184a6139c030825301660fe412b853e816700a413d809280c300bc014829f00c2024c05c867d06ba0034059818f07f209ea096c0e5156102ce014867d017200bc14f806106ba0034049825309d208d40eb406195da08946154029805e0184014817280c3072407a81f715cd00a60de81c50ab2072411486750dde02e40968acf008a00bc5768029019e037c55081d315e202cc1ae81e900c2188c6cf8fa70b2d074e07281fb07c9072605c812d03920d64017831703a603d40fb8c5b1986043404f83fb197d074e06780df16622cd43228b22839302e4096802f01a2043410f81c9062e03941408b9d01a2158c0e942818502043210fc1c503df095c7b541c584a6071427341d7847204340f780d11f3a2c8a0e2c02f03920c5c0e2812d0172087c00683f9021a08e40eb81ef01a2027c59883fb1645087e0e481c5017200bc10f8aed05020a1608680d104722cc2140c02f062e039426c421f805e07241e581c5053e02e41ae82bb15e207bc1f9808904ae0e3c1ab83f083df04340688239166907260e485b10b5e33c20e4c1fb01ea00bc27381fb0a7e117c1fc847313b507160e281fb01ea13e40f980e503910716017829f038a04b415480b91f3a0a020e2caed043e320a096c1ef046a03d409681c501ca1c9a140cc87043e2bc20e2c02f02e70d6418b412d83de0ca205cc17301720ae40178359025905ce05c82b901ea07dc53b40b989ca28c4017829f054608d452e8173150207140f1823b0172136c54286630a861b0424a412d825a0c5a0e2c02f14620a7c0b98317025a03d20b9c225149a07ec07a8a7f025b039452040b984723e8451c402f805e02e4086818f038a04b411c817305de05f20e2c18f038a2bbc57c84b7156109ee08681d7847205cc0be84b715f1071605c810d01a2075c0e24219896e022a0ebc18f0172043411c817302fa12dc59c41c5805e0a7c10f818f0c2a07cc25b827a831f094c27340b984a602e2088c0e501ed02e601780b9007a00fc0b780e5015d02e60178111017218441a1833f1da602ec26384e107c603946cc4111805e02e408880e501e235fc057411199120a1480387248173000c7eb83b4805f13f4129802f081a07140c780b916be075c1d4854d04320d7c00185f5022219e210ccf6501ca2bca0ebc18f04ae0c6a05cc18f038a00bc27e8337017202ea0c7c25301ea0714017840d09fa401c05d83a907120cec5af854f0a9a056c6b7828103ae063c12182a7056e30c4240821915e5063e15c810d02e609dc17c80d10d3e2b5425b818e838b00bc27e8253194a0eac20680030be2288c1d6402f89fa00bc3088343067a001c176417d94fe031617c8b328093315c10b8ace805f094c27e835b038a0eac1b983d706622d7c65289b51cee192402482a10a9e00bc15c8005000e008c1d48497018a2afc146810d01ea03440f18309171e08fc0be8bf3019a06c402283df0cce06b4314812900c50a360728b8e818b32942158aa7194a30c42fa828d0189141e086869f02e613ce25b8c30885710ac10b828d191a17d461843a993c2283410b89fa85f3034457742ed874a02ea0e2c25309e6000c1da8003065e0ea40bd80f508e6127c2b485f1038a141c17682f90b420e940fd80ba8a0f111c20882a5070d13ce12984fd194a192457944eb870a0032274c3f909cf0ed400141cd89fe15440e644e593aa275c00184e38be20eb2270c3110bf90fb61f6800c89bf12dc1da44db8b2a2a146318f9d19cd13665208bcd06ba2f2224ac4e30ac102ce57680b315e10ac615884d885070b0c1414429808a105e28481e71ebd0fc65bd8ce5082e33d218bc383062e0032108c35d001906761d28211169217f208dc11b04de06740b54143830a0b0a086c10d1d06050a1a6cde3001901b6036800c86930d34006425d88e600320c1c2d11991)))) (q (q (ReplayFast.packedGroup 6 0x2f5c000824517c900060168b9300562f7407082230382195c5d58001047a2e7a015c08b0ce618cc0ce839d005a2e4c0708bab00562aca045c0e1005a088c5d58bcb1566023c0d98547058e022c5f2419d805a2e4c5e58289050e2f9c6ac8b4e829b0a245f34043837a0972016c017008607e40708bab04622f8c2a28ab3011e00b43328bdc8087010c5df408b848a2f5a021c08b0166010c0b740b397c2290c0598bdc81c30384559814d047208b40c2823b04a605a458c8be317ca005406885430b2a290c5f081a9022214ac5ee40e1802e08aa038c25d097501a60ce801b0019007e038806901c2007a08ccc89061d008603380208227094c00a4105802e05a2058c34907a501be089819f01e61294094806f02a205ba037c11303b1005603780f3002a02c40f881ef02320412037c24f00dd07d60658eea83e700343ec818e83e307bc1da81db03e907be417806e819f0d241e74081819e02020c9c0cf032506fe06781be80ff033c03f41ad819e1012066c0cf0199029606780a482a3033c0d6410d82a204320b4c169021907b61f3810c8337066c08641a3834604320f5c263021907a6796810c83cf116c14840f1838a03c20edc01707d1075e00b82fc83a7005c15a40dd802e03720b3c01702cd07360e283b08397005c1a041c9802e09320e3c01707e9071600b8292837f0d6c20341bd86b60cf20d8c35b068506be1ad833e83530d6c29f400d870e00320cec37f0019063e1c0800c83030ccc006417b86e600320b9c37500190596196800c82c30cbc006415187de00320a5c377001904e61b5800c82670da4006412d866a003208ac533001904461bc800c82130dc4006406b80d60032039c073001903de237800c81eb0d4400640e985d6168a072c0170351038e743842f0b4901d603a810c80df038c037801501ca03a407180170162043c1a78e9b039503a6071863f1ae600544a080b081cf0d4c2c740e581c6005445780b081c70e5c741890281c304f4138409b86c6026c0f5852481bf00341fc810c81b70fdc00640c787d6003205ccafd151a2cf205bcb3b15f6034454440b5802e0ffa045c1f70cc901f66ac816c80f700fc2828da500f3005c0c24065891205b200dc01b007220340358065027a03ec00c8c890041019600d8039101a01ac022c01904e100c61788b708037019400b804500360614018401b803600e403283450a02155a032c01b049201942fe8f5b0bd6134c2914065849200e46ac85c91e0a05b46b78375014d011600d80e102d605bc6ac8eb4805f052c0f38c6d0b2a31ba00ec299052d006e7ac836d06ea14dc124801b0bea356468185f50dfa005c17d8019046611bc20682c3058201ec15f8115003a06b46dd8b9b1d522d4200dc01b005e01ec161402f8032005c16082bf08de007410081ec8037073c0178ee3002e3f5c00d83b4805f006400b82bf08de00740c281ec803b1214243848913e2128c24f81ac802f005c00e802f087a0ed4618402f802e007457984f3002e09a400ec01704a601e40b7807d062a13fc02280f506360394017801d099e2d7a022c07d00f205bc12b81fb011601942fa84b7096a386c0224065811607ec03e84ff062a01e40b6815d02be12247ad8253002e02dc05a844f08a217e40da84b1037e019205bc08b03f601f418a80b708e6401c1c240b783f601f418a8017016b003480380b50051022e0fb81fb04ae01f418a802900f205b40ad816f002e06b41f088110116378400680af016b0b54166835d060502be12983b48117192430883ab1b2d01f603c816f1eb6094c00b81f30bf602e407284b701ea09840fd81f7200e378423e407984a6005c191834720020c1405a81f280930eac4da4045862a005c00e80e70c2100761c180e90019005e185801d008a01242f8845d003a01242f985f10622005c0038f5b04a617b411d82390bd606e403c807d034a0424190813280fb03d400b800704a61a7c12883ab1cc6391c203807d02110126022801d04a6400402483b50115012610c80ae808b00741298f5b20020c8c02280b5200e012412b838e816b137c2ff4045803a0c147ad401d82220734088855107c608e407b80db018e06e411b8187035a054407b80c7022215441f18239046e061c11a823b04a6036c0dc80b50bf2037c0228457016e00740b285750412107407182a504d5037e12984d4816b044411c80f7021a17d406f80b513d603444f340b5816a044607b80c70bf6044423c83b4822317f4195832302be09841f0819c81ef095c06dc0f501b6154403c83e301c200a40f7804513ca08844ff40db81ea17f407b80e506ae02ba063c0c701ea068c06d40f7862603da063c257093e031c0888045045e138c8038048822312dc06dc16b02de0f7475a832301ed031e24f85fb0bf202d62a8845709f60f8c0b280c7092d0116057855108ae0f8c0b28497008a2882024c0f503f604440fc802901b602d40068227009104460ed8d1681d300a407480b5043629aa074cceb1606086c64c40e7a00e036a071c4d108220aba06fc029146e088452b40db81ea07e40fd8382816f16cc05b40b981c607e407a40b7880a08e411d8646816b2bfc51a8b0301670e0c10840a187be003204fc4690b3a106a04ecf1105fd01de23b800c80c70f2423a847f08490186288850d07a5012621d8d10808b) (q (ReplayFast.packedGroup 6 0x2406d80df007e026441780a1030a0054161809b05b208f40c482c30306018a04dc1171991026625b822d030a0b0c2248ba480ab2f34075829e807f0694004402989fa14042fe4009813200240b4802d0266094c11c823b005204b40b0817f02b900a60048239046e08d404c820d037205a4016813302e6021c014826f201600fa014c16b02da00a40a8805504e90266004820d037205a4016813300f606040b2823b04a606b411b8239032a0f5404c8f031c0e0542024ce0703190026004804904a6091403d813f02d210cc0168173076a02e2004c07b001201f627e80928013048c03d816904a601f404d813f035a1284024802d0266042479483450ade05bc0048151048608fc1298127023a114c1da801d0291049e139827c824701ec09f816904a606b403e80c9078e026c0168181003209bc09b407d803200b4099807b027e05a412981ad07aa124c3aa818502e604240c3819702fe01f470d8e6b056601540918127005209542f34197805a04cc03d813f02d2094c0d6819707a9061e016813300f604fc0b48253035a0f540c3819789fa14042594187805a04cc03d813f02d2094c0d683d5092608f40bf81811c0e06540a884f5055a07742c2417f89263ca40b6404982fe0b6403d813f009205a40c28253048e06b41e282f3003e3d6c0c3417f803201ec09f817f01250656129809b05cd05fe016813302d2094c0d6875505b205fc01e801f1cee040c04c818d82a205aa0bfc1850092093c17940fd858e10b452484371809026e11c80cb027e06b2024c02d02f605cc03d804901fa026a0aec3d503590126016813302d208d4120823f04a601240ae81ad10b20f520aec07b027f0eac049404984a60124016817b02e601ec1da8beb1e4e291a024c1e302d200b40bd817300f601240c4813f02a2007c17a8254809305a403d803d046a08f4049801f0092040c0a8414d846a024a016c02d02d10266249815d032d00b6129802d00f606fc0c983910756024c0dc8237047208ec10780e71c9e1b2c2288dc5026e09bc01e83390072072c0dd83b5013104de0b5816d02020542016c02d09fa0eac01281bd1eca12dc03d8025037a11b401e825b1c3500b60d2807b02d200b414a80bd012605bc25b8253030a08d411b8239014a06a405c809b05e500b60d28185014a094c09b807b105e024c11a8237047200b425b82c3035202e40c482f2805b00b40b74137806e11b470d803d004a132407f807b034a09e40c28282826b1404077c037004903ae2ca8bd0818b004407f827080bf013c03f4029826e054200fc0290196017c11d801e813304d4001401f818a00a400f8451013209b41ea40c58052017c07585b3018903ae11d8f66818b20bc1da409980be00a400f8451019608b411d8a730749017e417805f0052007c00c8d4d05a600ec0ca83b480bf007c09280ef00bd00a6129802880bf0534277402983d200dc41781ad00be007c0918e45031a053c014815b0131017e00f815b00be02660bf816a80bf007c225815b006e0264251849701d6049402f882f024639140f48253035a06340a780c503d1063601a807900fd04d605c82c5165a2b940688a74821b0744014c17d016e0b1c1a5401f9c8a00a400f8dc51a4e00d40fc80d8805337140f48f7304a600a4693801f1b8a00d472280d904722bcc0c2401f803e3714065810d1c8a3dcc22c8dc5015203cc168818d006e04d20c6c3fd088a39542014135826a12640b3c30d1bb610e209ac4af0d8a1b2409a8e2702ce022424784350b8a3c020b3c6cd033e12f42cc8490829f06b46b84029819600dc0d6401f805239147b98dc503d2094c00f81850586032c0d68cc0829b160c16382c518f505262c184ee8237336466b859519b5045e66882c718fd04360ad80ff020e006416b40c580ae031405b82c501e32cac0688ae281bb097423681b0806f094c00fc01f038a076c1d881671db212cc0b68295006e09741da4037838a007c00b83b1096603c40b385010b9a16dc7818ed902da00f46d78295072a122c0ed84d50032115407a82750286005c0c28036818f2d0c59f8595168100de0e2801f02ce0ec42598ed902da0a5424580f10a0217342db81db09aa3c0c01e8daf08aa04e438c8037022e20bc1c981bb002a199405d8237046a0ac40c64037876a076a00fc1c5003e037401b8d76803f071400f816f0dc600de25b80fc803f005c01b801f0032108c14a803d018e04340998173041a08e411b8235010e00fc8058274807f05440f04037838a17fc75a81490235007e0e28017017600fc00f814d096600dc0a781c303620eca0a7c1c5017605342598ef2829b02ec0e280791e6e1994254401f838a007c0ce801f08da046e0e285ff01fb16cc1da401f8176005c00f82e51c25007e07e81c5029a02ec3fe8019003e07dc08d814e81fb02ec0e2814d0ffa03f401f81db0b6606cc21183b31aee0e4425b81be836705b40b7815b096e054207ec01703d500fe01f80bb018e0fb407e81c5076a17fa01fc1cb017607140d9803f095106ce05d8017030a1ff20cec41f084212a20a6ce710125038612e834903e502ce7568460811703dc213402d807a0782015c1ad000300040168b9317960a1c5a784d3177d000600081e304a600b45c9802b1796290c05981e5173e144c6db814c800303845d58bcb058e) (ReplayFast.packedGroup 6 0xdc6e880bc806f129401b896b011100de00c8e6b0106172c05781d6806300dc01881128057044c01b802a8053044c01b8028827b00dc0d7413b806e06f2034c03700d104e601b81f2803700dc00d413783fa044a04bc097022504ce1718112825f0874089412d806e0502093c0370905048e1dc8112823f0664089411b825e044a042c0850225045e7e68112822300dc1de410b8782044a012c0250225042601b8e7681fb192c08940eb9ff2044a070c6190225037e71f811281bb00dc79440db806e356206cc5950225035e01b889881a700dc4e240d1806e1302044c0370111031e01b88f2818700dc47740bd806e227205dc0370f9502e601b8878816f00dc4bc40ad806e12f204dc0370955026601b8974812b00dc24c4091806e1f12047c03710b5021e01b840880c700dc425402d806e00b47418979006e38e4043402d806e018c047897512f200b42ae88d0811f044c01b802b011e11ac0488179006e22bc4774091806e044c167802a811f00dc4e2810b059e23ca016c03712ea25e434982d90059018e031803700023a0c0c88087915e23ca031c03700c625d46e8897880c704a4000815100c60164741803700f224aa031c03700c63a0c4e2406380c617a2040c85904b201f612380ce80cb00dc20484bf021e3b0425e406381523bb202fc2c304fd015609e885880a73c941d34051806e11ea027c39b006e12640ba830c809b0e9c186803702e23ee42414015848e0052023c23b002900c62c981928057164c0d640298b2600aa012c5931b6d008e12e818e803b01340404015802a08e401480150472008c03d801d00fa009200ec01d093e005411c82430046094c0c28169001201ec12e8031034a0edc03884b901b2011c00681f3081a0144066804f0125014627b8053107214e2027c40d02be025412f4047888e03d4066815f012a097c0494031802a00241a483cd003a03240618023030a05a40d2807f01c2216400c82b2805301ec05d401d84a60ed400a8239048600242af8cf0802b00240b4801d0052005403d800102a204f40a2803080870544000402982d206140118015005225bc03f4029804600540078013010e08dc02a807b0125005603d8015012600246b8801d0052008c129818502d201ec0dc820d046e02dc017808705e607941da8c46802b00a4116824b002a094c0c28169001201ec6b8836f069600bc013805d03ca052c09c89ff13fa307414e805e802b00a40b4800900f600541168d710e1a0dbc1a5802f004f110c048808f154500560048253002a05a46b880c701a2068200ec023001200741e983d1016230842208355073206bc01284cd0a020c7a00ec00906fa00a40118253002a06140b4800900f6009c125822d008600740238d71005e07941bd402f964a0344568401d805e127c3868d050d9e34646698a2d1a2e0b140d38cb9000212d41df814500a2007412a4047806e3df2021c029004e092c1168253002a06140b48009034a0bcc68480b7014a0442013c029030a05a4004807b05b208dc013804308ea10940d2804f0791010e0138237093e00a41298015030a05a4004807b0086311458f8bf71806142c0238a610ce2185c0ea828f00be310429383a7015a124202fc9fd09ee14e441c8001183a04ec12a4027846e00a40c2800900f6009c0218c45163e2fdc601850b008e2984338861703aa0a3c04c8c1c8087127c014802304a60614004804309ee14e40d4813901ba143c0888d7103ca281462e829d04aa051c000404380f60024014823704a60054386804300aa00ba021c0290012061468c8c6b167e334c64c850b008e2984338861703aa0a3c04c4027830a010c16c8253002a009c1e18682809f37dc056863901a62c9458f8b431652156c06a4043834a22d4457885c805308d411e823f004606140b480090052043402f8039827a0002014c23f001208d411e8169021a008c0db804f04e1008e0b480090072008c11f823d046a0432011c03d0052008c27b8253030a05a4004807b035214e409c850f00ca05bc2b7824f02a2051c0184029804600f401c8007000a094c00a818502d200240d48139005221640d2882f079a0bcc03140298012008c0c282530352058409c84a5007a00e400a81691ae2016442c81a5105e0ef41e68e8305be214c0bb88a0804700f40048859039a00f40c2807b001205a404d806510b23d6c0b780390046060426e815b1ae200a40a88041057a00c2014c05b034a210c42d8e9510c5008e01e818500f600240b4809b1eb605bc01c8007000a008c02184b5005206f441782f3034a094c00a800d0692018e066806305a205f2021ca45008612e2011c03d1eb6008c01481bc804705a41298039017a0d240a783b50046002403d80b8817b00f4004816910b23d6c0b78039001a01dc0a8815b087d02e66238c710852346a04dc0390e1902660d2825480ab071400d403f88da11c40a8402d82b6007c0b64009830a026c00480b9096e035c6448099007e00b406d801501be02840bd80bd05e6015205ec0bd023e00f400c831c80ab0154168806281af00b40bd817300f603ac120824501ae06ac11d80fc81d700b400480db002a02e425b809902f605cc03d821500f602640a640b9807e02640c2802d0012036c0bd809b002a0b0c08d409b813201ec1834099845a01ec016817302f6))) (q (q (ReplayFast.packedGroup 6 0x8c09c80db00f613dc2068027024237bc34580b4804f0b040e74015820a0074021800b00e209741a4806d00960154034800b002a033a010c10500160074021825d069200dc010818f006a081403f4021820a0074021800b006e005c013803d01fe0064010401d80160d2403b801d031e00e4005834900ee00740c7807300d6011200ec01d001601dc1a48069004f002c27b80dd010100760058103010100060c580008017002c082801d00320304014801b034a009401382d119c62bbc19283a1095a23e2013c07b027602640b680a7099235ba012c1a5020639ac5d085c900f604d402480a700822f0200ec1050016009c00e800b020a009c00b82cf030a0092013c017030a02946b8815900b6210a012c0a51ae2056402d826510be17dc014401d8322000200ac0610b360094259400b820a00a400d800b002a00bc042807b014608ac098801d05ba009a00ec243007606d4250824501620f4c31e8441089e03ec076801d151e05f416480f0805f006c00a800b00f6216416e8027048609141e84027805233fc68383a315f5005600580170461002e0008171004e005c019800b007a0424028803f069201a400c8015005e06142cd400b804e00cc27e8859002a0f4406783cf0a9603bc09d844106a6002c1198e1a802b005c00a80268067024c00b8047004d00be01e863d0162031404c4027802e013c026822d006635c41a5810d048a08f4058836f005e017401340338036000400b8185009a0154122824105ba2cec61c8cff18ce02ac01984170b36341202ac0b107a20154052404d80a6013414f405385a2006a027c01b0052090c05482dd02ae3b7467f8a27125a19341d0839f0d7101360148aef0746338a016c0310059006e014805f0036062c029840105ee069400b80571a1600245d08059093a0134253804e80af006c0d280ae80a700a400d811d0032014c03b805f034a062c02680af009e174c37c84631262126c02b8e4908ca1b1416c84a1069237e4300857d1bde018c2ed81df0d16104c8094063802e0724072826d0bfe32ec281810100dd014e02f801b034a062c026804f0ba6037a00dc01b00be018c0c8805280c700a400d83fd0936015c7378467091a0d9c16783d880bf006c02f8063088a01941fe84311a520d9c362815b1bf214d426b4065905e017c00d805280c7006c02f806307fa0194029406380c605bc07f81070036017c261843100ae0d9c246812502c60232031c01b00be0f6403180658036017c0b780ff020e130c644831c80c7017c00d815306cd017e7f8805900c634a43628df90032015c218801700be11941d386af0afa05ac249810102dd017e02c80631a521b146fc805700bd018e0d280631b8e013a031c1a5098a0bfc05f81530735017e0ad8e0d0a6a032c0594059834a10e421880570716306c24740578052126c1c680e080a71294088401b820a00a403c80530036126c02b846704c9015e014801b0936014c1ed811f06c1006e029801b0139014e03c801b0252017c0a8815b1dda07d405480530996113402c81171aad014e2aa813708e90036006800909d5006e014805f0322006c03a80630052014c02f8191003601d424e840b034604a474a808700ae105402c8d71014a0d2417580e91226035202bc02900be064400d807501f23a540d1805300ca021c01b81150112015c0714089869209740d18d71031e037442c8213048e0f32032c2070051014e014805f0322006c03a805300c7376c1d340538052017c0c8801b00ea12740d18e95021e021c050832501f2027a00dc0290036017c0d1805900a63a5403c841480a7017c0d1801b00b2064400b81850849006e02f819108da018c6b8801b00a6384a031c05f0322005c0d18009012e014e7f085bf01e6038c1d3812b08d61884381805280bf00a402f80631ca205ac0b7807502aa03cc205849d024602241d3849100ca3ba46ec86b0811300a402f80631ca201d424e840b02d60554091816f01e6251c232806501d6016c0f68000810f00a41d3810b092101d621a894707150196050807080c700a402f8167005204a402f84591ee21b1c6a7849b1ca205ac0b781d31cde03cc2df8f210715017e082801919124004781816f038e0acc031816f002e35e400480970dd204a40c2805e80c702bc5f481d700560324073402980ca20bc0148063010e025469086c51bf201d4756809a80eb00a40318087012a01940ad81f51dd60344054813680cb00a403280638052069403180891306049a031c029034a025469486c71a9e049c01481a5012a3f64079890d015900a601481e9016e018c457808f0122035c069802900ea1b4c044408f834a02f40d28017005203f40f5808e80c7018c45780b79d06031a031c02900c6022405b84a50259018e6e98063018e00a40cd8e66816f006403a4099807a04f204bce131f9e00c407b408b80620024045408381420962037c097025e0a1c6278c5301b2314201bc25d01420d24034402d869200aa014c02d005200dc16d869305c2031a01bc2db00de1a4c05d80bf017900a601b802d01a600a471280c280530244014836501ad00de01b802d034a20bc0318365018d00de712802d805a00dc041809901ae0a6c71c80628133069400c80290536030a014c1a50316030401440838132069405c4037806e374405b4037805a) (ReplayFast.packedGroup 3 0x3447c851f001f003c34286bf1d9a2402003c00704e1008600b81a50026006400f82750042019c0154021801623d40298026803f062c08c401d803200740c58e0d1fb232240258274803b0694009802f1201005600e845b003e00cc010802905161062009c01500a6004c011401b8536006a014c1e7005100ce0998028805f3a0c00d40278236006a011c40f0035008676f8028803f0c94014401d893a00a200ac49b0051004e16f801a801f0c0400d400b801e002c00980b1019e2164122801e8027032c007c01d00160414021800f10b201f4041400f820a002c00e804304ba0d242508021000a003c0098015069a)) (q (ReplayFast.packedGroup 2 0x403b80f5001a147c005800900562e8406088f900a6003a005c0770272063c735810300f6352c0534001834a00c400081a50062002c0038005002623d401288f9027a0052003c021034a006400f801d00a6001c0188022800f001c00580cd02f9008e00b8077034a00740098019003e014c010802d0116) (ReplayFast.packedGroup 1 0xc0028001002e050a002c053195d000e05780530005000600d801702d2005c00981a50032007400380050022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23730 : (runProg 6 (evenMask 217) (s23730,get4 s23730 0) p23730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h40 h63 h64 h70 h78 h87 h88 h90 h94 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s23730 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4778,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1032 88),(R Z6348 u64 64),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2097,Z7415,Z2097,Z2097⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z189,Z5013,Z189,Z189⟩,⟨(R u26 Z1315 26),(R Z6851 u94 94),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2310 45),(R Z7597 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613⟩,⟨⟨(R u78 Z496 78),(R Z5304 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R Z7021 u64 64) u70 70),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z7798,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3863⟩,⟨⟨Z772,(R Z5699 u124 124),Z772,Z772⟩,⟨Z1885,(R Z7271 u64 64),Z1885,Z1885⟩,(R u63 Z2795 63),Z4338⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z6578 u40 40) u94 94),Z1112,Z1112⟩,⟨Z2197,(R Z7449 u28 28),Z2197,Z2197⟩,Z3339⟩,⟨⟨(R Z268 u14 14),(R Z5039 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1394,(R (R Z6892 u70 70) u94 94),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7629 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3656⟩,⟨⟨(R u107 Z554 107),Z5378,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7078,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2633,Z4012⟩,⟨⟨(R u78 Z817 78),(R Z5771 u124 124),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1961,(R Z7315 u16 16),Z1961,Z1961⟩,Z2872,Z4556⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4898 u124 124),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z6770 u16 16) u94 94),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u107 Z2228 107),(R Z7474 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3433⟩,⟨⟨Z341,Z5213,Z341,Z341⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z6938 u70 70),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u49 Z2495 49),(R (R (R Z7735 u28 28) u40 40) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3735⟩,⟨⟨Z605,Z5466,Z605,Z605⟩,⟨Z1780,(R Z7159 u40 40),Z1780,Z1780⟩,(R Z2680 u124 124),Z4102⟩,⟨⟨Z906,Z5824,Z906,Z906⟩,⟨(R Z2022 u47 47),(R (R Z7358 u16 16) u28 28),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2949,Z4608⟩⟩,⟨⟨⟨Z164,Z4948,Z164,Z164⟩,⟨(R u88 Z1238 88),(R Z6800 u40 40),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u43 Z2247 43),(R Z7534 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3498⟩,⟨⟨(R u88 Z396 88),Z5272,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1578,(R (R Z6970 u64 64) u70 70),Z1578,Z1578⟩,⟨(R u113 Z2521 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3810⟩,⟨⟨(R u109 Z657 109),(R Z5503 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1859 u40 40),(R Z7201 u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R Z2755 u62 62),Z4232⟩,⟨⟨Z982,(R (R Z6068 u70 70) u94 94),Z982,Z982⟩,⟨Z2081,(R (R Z7383 u16 16) u40 40),Z2081,Z2081⟩,(R (R Z3074 u28 28) u64 64),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,(R Z6410 u28 28),Z1039,Z1039⟩,⟨Z2101,Z7420,Z2101,Z2101⟩,(R u126 Z3304 126)⟩,⟨⟨Z193,Z5017,Z193,Z193⟩,⟨(R u26 Z1325 26),(R Z6857 u40 40),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2321 109),(R Z7601 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3618⟩,⟨⟨(R Z509 u90 90),Z5318,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u88 Z1659 88),(R (R (R Z7026 u40 40) u64 64) u70 70),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2579 49),(R Z7805 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3875⟩,⟨⟨Z776,Z5755,Z776,Z776⟩,⟨Z1889,(R Z7294 u16 16),Z1889,Z1889⟩,(R u87 Z2817 87),Z4352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),(R Z6630 u40 40),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2204 u110 110),(R Z7453 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3357⟩,⟨⟨Z300,Z5047,Z300,Z300⟩,⟨Z1408,(R (R Z6911 u40 40) u70 70),Z1408,Z1408⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z7696 u28 28) u64 64),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3682⟩,⟨⟨Z565,Z5393,Z565,Z565⟩,⟨Z1755,(R Z7101 u40 40),Z1755,Z1755⟩,Z2647,(R Z4038 u124 124)⟩,⟨⟨Z822,Z5779,Z822,Z822⟩,⟨Z1975,(R Z7324 u16 16),Z1975,Z1975⟩,(R u88 Z2881 88),Z4564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4928,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1190 87),Z6780,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2233 107),Z7479,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3439⟩,⟨⟨(R u87 Z345 87),Z5217,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u29 Z1471 29),(R Z6942 u70 70),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3760⟩,⟨⟨Z612,(R Z5470 u124 124),Z612,Z612⟩,⟨(R u43 Z1789 43),(R Z7177 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2705 u61 61),(R Z4110 u124 124)⟩,⟨⟨Z932,(R Z5847 u124 124),Z932,Z932⟩,⟨Z2032,(R (R Z7363 u16 16) u94 94),Z2032,Z2032⟩,(R u126 Z2978 126),Z4636⟩⟩,⟨⟨⟨Z175,Z4957,Z175,Z175⟩,⟨(R u88 Z1245 88),(R Z6809 u94 94),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u43 Z2251 43),Z7541,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3506⟩,⟨⟨Z406,Z5281,Z406,Z406⟩,⟨(R u63 (R u29 Z1585 29) 63),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R u49 Z2528 49),(R (R Z7781 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3817⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5667,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1864,(R Z7242 u40 40),Z1864,Z1864⟩,(R u126 Z2768 126),(R Z4242 u124 124)⟩,⟨⟨Z999,Z6118,Z999,Z999⟩,⟨Z2085,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2085,Z2085⟩,(R (R Z3078 u28 28) u64 64),(R Z4712 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1093 u93 93),(R Z6426 u40 40),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7436,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3318⟩,⟨⟨(R u1 Z206 1),Z5025,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1383 u28 28),(R Z6869 u40 40),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),Z7608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3633⟩,⟨⟨(R u43 Z521 43),Z5353,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1670,(R Z7047 u40 40),Z1670,Z1670⟩,⟨(R u113 Z2604 113),(R Z7819 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3883⟩,⟨⟨(R u78 Z807 78),Z5761,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u109 Z1918 109),(R Z7299 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2834 u127 127),(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),(R (R Z6722 u70 70) u94 94),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u43 Z2214 43),(R Z7457 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3375⟩,⟨⟨Z328,Z5198,Z328,Z328⟩,⟨Z1412,(R (R (R Z6923 u16 16) u70 70) u94 94),Z1412,Z1412⟩,⟨Z2478,(R Z7703 u94 94),Z2478,Z2478⟩,Z3707⟩,⟨⟨(R Z589 u28 28),Z5444,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1771,(R Z7138 u94 94),Z1771,Z1771⟩,Z2664,Z4064⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5792,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z7343 u16 16) u28 28),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,(R u88 Z2885 88),Z4572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4933,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z6786,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u107 Z2239 107),(R Z7485 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3464⟩,⟨⟨Z354,Z5250,Z354,Z354⟩,⟨(R u29 (R u26 Z1520 26) 29),(R (R Z6953 u40 40) u70 70),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u113 Z2512 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩,⟨⟨Z616,Z5484,Z616,Z616⟩,⟨(R u107 Z1819 107),(R (R Z7187 u16 16) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113),Z4196⟩,⟨⟨(R Z958 u23 23),(R Z5863 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2046,(R (R Z7367 u16 16) u94 94),Z2046,Z2046⟩,(R u43 Z3002 43),Z4656⟩⟩,⟨⟨⟨Z181,Z4961,Z181,Z181⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z6830 u94 94),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u107 Z2272 107),(R (R Z7556 u40 40) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3521⟩,⟨⟨Z455,Z5288,Z455,Z455⟩,⟨Z1604,(R (R Z7004 u70 70) u94 94),Z1604,Z1604⟩,⟨(R u49 Z2532 49),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3829⟩,⟨⟨Z724,(R Z5677 u124 124),Z724,Z724⟩,⟨Z1874,(R (R Z7251 u28 28) u40 40),Z1874,Z1874⟩,(R u126 Z2775 126),Z4280⟩,⟨⟨(R u88 Z1020 88),(R (R Z6270 u16 16) u40 40),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2089,(R Z7401 u28 28),Z2089,Z2089⟩,(R u126 Z3186 126),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,Z6442,Z1102,Z1102⟩,⟨Z2176,(R (R Z7444 u28 28) u94 94),Z2176,Z2176⟩,Z3325⟩,⟨⟨(R u65 Z239 65),Z5031,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,Z6875,Z1390,Z1390⟩,⟨(R u45 Z2330 45),(R Z7618 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3649⟩,⟨⟨(R u107 Z545 107),Z5374,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7062 u16 16) u40 40),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7834 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3934⟩,⟨⟨Z813,(R Z5765 u124 124),Z813,Z813⟩,⟨(R u109 Z1931 109),(R Z7305 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),Z4488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4889,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z6739 u94 94),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2224 43),(R Z7462 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3392⟩,⟨⟨(R u87 Z334 87),Z5204,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1456,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1456,Z1456⟩,⟨(R Z2482 u110 110),(R Z7718 u40 40),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3719⟩,⟨⟨Z594,Z5449,Z594,Z594⟩,⟨Z1776,(R (R Z7144 u64 64) u94 94),Z1776,Z1776⟩,(R Z2676 u124 124),Z4090⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5808 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2017 u40 40) u47 47),(R (R Z7352 u16 16) u64 64),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,(R u113 Z2928 113),(R Z4580 u124 124)⟩⟩,⟨⟨⟨Z158,Z4943,Z158,Z158⟩,⟨(R u88 (R u87 Z1234 87) 88),Z6793,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u43 Z2243 43),Z7496,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3489⟩,⟨⟨Z384,Z5268,Z384,Z384⟩,⟨Z1572,(R (R Z6965 u40 40) u70 70),Z1572,Z1572⟩,⟨(R u113 Z2516 113),(R (R Z7765 u28 28) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5494,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1833,(R Z7193 u94 94),Z1833,Z1833⟩,Z2734,Z4216⟩,⟨⟨Z970,(R Z6006 u40 40),Z970,Z970⟩,⟨Z2077,(R Z7375 u16 16),Z2077,Z2077⟩,(R u107 Z3041 107),Z4676⟩⟩,⟨⟨⟨Z185,Z4994,Z185,Z185⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z6842 u28 28) u40 40),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u45 Z2299 45),Z7584,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3574⟩,⟨⟨(R u26 Z475 26),Z5298,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1625,(R (R (R Z7008 u64 64) u70 70) u94 94),Z1625,Z1625⟩,⟨(R u113 Z2552 113),(R (R Z7793 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3859⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5684 u124 124),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1879,(R (R Z7259 u40 40) u94 94),Z1879,Z1879⟩,(R u126 Z2780 126),Z4322⟩,⟨⟨(R u88 Z1027 88),(R Z6314 u94 94),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2093,Z7408,Z2093,Z2093⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z4748 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4779,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1033 88),Z6350,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2098,(R Z7417 u40 40),Z2098,Z2098⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z190,Z5014,Z190,Z190⟩,⟨(R u26 Z1316 26),(R Z6852 u94 94),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7598 u94 94),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3614⟩,⟨⟨(R u78 Z498 78),(R Z5307 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u88 Z1656 88),(R (R Z7022 u40 40) u70 70),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2557 113),(R Z7802 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3864⟩,⟨⟨Z773,(R Z5702 u124 124),Z773,Z773⟩,⟨Z1886,(R Z7286 u64 64),Z1886,Z1886⟩,(R u63 Z2801 63),Z4340⟩⟩,⟨⟨⟨Z35,Z4860,Z35,Z35⟩,⟨Z1113,(R (R Z6580 u40 40) u94 94),Z1113,Z1113⟩,⟨Z2201,(R Z7450 u28 28),Z2201,Z2201⟩,Z3351⟩,⟨⟨(R Z269 u14 14),Z5042,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1395,(R (R Z6895 u40 40) u70 70),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7688 u28 28) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3672⟩,⟨⟨(R u107 Z556 107),(R Z5379 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1731,(R Z7086 u94 94),Z1731,Z1731⟩,Z2643,Z4016⟩,⟨⟨(R u78 Z818 78),Z5774,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1962,(R Z7321 u16 16),Z1962,Z1962⟩,(R u88 Z2873 88),Z4558⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4921,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z6773 u16 16) u40 40),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u107 Z2229 107),(R Z7475 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3434⟩,⟨⟨(R u87 Z342 87),Z5214,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6939 u70 70),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u49 Z2505 49),(R (R Z7736 u28 28) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3756⟩,⟨⟨Z606,Z5467,Z606,Z606⟩,⟨Z1781,(R Z7160 u40 40),Z1781,Z1781⟩,(R u49 Z2682 49),Z4104⟩,⟨⟨Z922,(R Z5825 u124 124),Z922,Z922⟩,⟨Z2023,(R (R Z7360 u16 16) u28 28),Z2023,Z2023⟩,(R u26 Z2956 26),(R Z4612 u124 124)⟩⟩,⟨⟨⟨Z165,(R Z4949 u124 124),Z165,Z165⟩,⟨(R u88 Z1239 88),Z6802,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u43 Z2248 43),(R Z7536 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3500⟩,⟨⟨(R u88 Z398 88),Z5273,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u63 Z1579 63),(R (R Z6986 u40 40) u70 70),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2523 49),(R (R Z7776 u40 40) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3811⟩,⟨⟨(R u109 Z659 109),Z5663,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1861,(R Z7218 u94 94),Z1861,Z1861⟩,(R Z2756 u62 62),Z4236⟩,⟨⟨Z989,(R (R Z6078 u40 40) u70 70),Z989,Z989⟩,⟨Z2082,(R (R Z7384 u16 16) u40 40),Z2082,Z2082⟩,(R (R Z3075 u28 28) u64 64),(R Z4698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1065 u23 23),(R Z6414 u94 94),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7422 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3305 126)⟩,⟨⟨Z194,(R Z5018 u124 124),Z194,Z194⟩,⟨(R u26 Z1326 26),Z6858,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2322 109),(R Z7602 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3619⟩,⟨⟨Z512,Z5321,Z512,Z512⟩,⟨(R u88 Z1660 88),(R Z7027 u70 70),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2588 49),(R (R Z7807 u40 40) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3880⟩,⟨⟨(R u78 Z804 78),Z5756,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1890,(R Z7296 u16 16),Z1890,Z1890⟩,(R u87 Z2820 87),Z4354⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),Z6634,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z2206 u110 110),(R Z7454 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3359⟩,⟨⟨Z305,(R Z5048 u124 124),Z305,Z305⟩,⟨Z1409,(R (R Z6917 u16 16) u70 70),Z1409,Z1409⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7697 u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3683⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5394 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1756,(R Z7122 u40 40),Z1756,Z1756⟩,Z2648,(R Z4040 u124 124)⟩,⟨⟨Z823,(R Z5780 u124 124),Z823,Z823⟩,⟨Z1981,(R (R Z7326 u16 16) u40 40),Z1981,Z1981⟩,(R u88 Z2882 88),Z4566⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4929,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1200 87),(R Z6783 u28 28),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2234 107),Z7480,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3460⟩,⟨⟨(R u87 Z346 87),Z5218,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u29 Z1477 29),(R Z6943 u70 70),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R Z7743 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3761⟩,⟨⟨Z613,Z5477,Z613,Z613⟩,⟨Z1807,(R (R Z7178 u16 16) u28 28),Z1807,Z1807⟩,(R u113 Z2708 113),(R Z4112 u124 124)⟩,⟨⟨(R Z933 u90 90),Z5853,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2038,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2038,Z2038⟩,(R u126 Z2989 126),(R Z4638 u124 124)⟩⟩,⟨⟨⟨Z176,Z4958,Z176,Z176⟩,⟨(R u88 Z1246 88),(R Z6812 u40 40),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u43 Z2252 43),(R Z7552 u40 40),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3512⟩,⟨⟨(R u65 Z434 65),(R Z5282 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u29 Z1588 29) 63),(R (R Z7001 u70 70) u94 94),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R u49 Z2529 49),(R (R Z7782 u40 40) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3818⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z5668,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1866,Z7246,Z1866,Z1866⟩,(R u126 Z2769 126),(R Z4244 u124 124)⟩,⟨⟨Z1005,(R Z6168 u64 64),Z1005,Z1005⟩,⟨Z2086,(R (R Z7391 u16 16) u64 64),Z2086,Z2086⟩,(R u126 (R u109 Z3137 109) 126),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z6430,Z1095,Z1095⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7438 u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3319⟩,⟨⟨(R u65 Z231 65),(R Z5026 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1385 u28 28),(R Z6870 u40 40),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2326 109),(R Z7611 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3635⟩,⟨⟨(R u43 Z522 43),Z5358,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u88 Z1671 88),(R Z7057 u16 16),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u113 Z2605 113),(R (R Z7822 u40 40) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3884⟩,⟨⟨Z808,Z5762,Z808,Z808⟩,⟨(R u109 Z1924 109),(R (R Z7301 u16 16) u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2840,Z4474⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z6724 u70 70),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u43 Z2218 43),(R Z7458 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3378⟩,⟨⟨(R u87 Z329 87),Z5199,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1444,(R (R (R Z6926 u16 16) u40 40) u70 70),Z1444,Z1444⟩,⟨Z2479,(R (R Z7704 u64 64) u94 94),Z2479,Z2479⟩,Z3708⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5446,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1772,(R (R Z7139 u40 40) u94 94),Z1772,Z1772⟩,Z2670,Z4082⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5799 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z7344 u16 16) u94 94),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,(R u88 Z2886 88),Z4574⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4934 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z6787 u40 40),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u107 Z2240 107),(R Z7487 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3465⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5251,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1521 29),(R (R Z6961 u28 28) u70 70),(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u113 Z2513 113),(R (R Z7754 u28 28) u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3767⟩,⟨⟨Z617,(R Z5485 u124 124),Z617,Z617⟩,⟨(R u107 Z1827 107),Z7189,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2718 113),Z4206⟩,⟨⟨(R Z959 u23 23),Z5978,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2047,(R (R Z7368 u16 16) u94 94),Z2047,Z2047⟩,(R u63 (R u43 Z3005 43) 63),(R Z4662 u124 124)⟩⟩,⟨⟨⟨Z182,Z4962,Z182,Z182⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z6833 u40 40),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),Z7558,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3524⟩,⟨⟨Z459,(R Z5289 u124 124),Z459,Z459⟩,⟨(R u87 Z1606 87),(R (R Z7005 u70 70) u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2549 113),(R Z7787 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5681,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1875,(R Z7255 u28 28),Z1875,Z1875⟩,Z2776,Z4288⟩,⟨⟨(R u88 Z1022 88),(R (R Z6272 u16 16) u40 40),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2090,(R Z7402 u94 94),Z2090,Z2090⟩,(R u126 Z3189 126),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4810 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R Z6446 u64 64),Z1103,Z1103⟩,⟨Z2177,(R Z7445 u28 28),Z2177,Z2177⟩,Z3328⟩,⟨⟨(R Z244 u70 70),Z5032,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1391,(R Z6877 u64 64),Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R Z7619 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3652⟩,⟨⟨(R u107 Z547 107),Z5375,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7069,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7836 u40 40) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3990⟩,⟨⟨(R u78 Z814 78),Z5768,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1939,(R (R Z7306 u16 16) u64 64),Z1939,Z1939⟩,Z2867,Z4496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4890,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z6755 u94 94),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R (R u43 Z2225 43) u47 47),Z7463,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3395⟩,⟨⟨Z335,(R Z5205 u124 124),Z335,Z335⟩,⟨(R Z1460 u90 90),(R Z6933 u70 70),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2483 u110 110),(R Z7732 u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3722⟩,⟨⟨Z597,(R Z5451 u124 124),Z597,Z597⟩,⟨Z1777,(R Z7146 u40 40),Z1777,Z1777⟩,Z2677,Z4092⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5811 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2018 u40 40) u47 47),(R (R (R Z7353 u16 16) u28 28) u94 94),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,(R u113 Z2934 113),Z4592⟩⟩,⟨⟨⟨Z159,Z4944,Z159,Z159⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z6796 u28 28),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨(R u43 Z2244 43),(R (R Z7522 u28 28) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3491⟩,⟨⟨(R u88 Z385 88),Z5269,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 Z1573 29),(R Z6966 u70 70),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2517 113),(R (R Z7767 u28 28) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3799⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5495,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1837,Z7194,Z1837,Z1837⟩,Z2737,Z4220⟩,⟨⟨Z971,(R Z6008 u40 40),Z971,Z971⟩,⟨Z2078,(R (R Z7376 u16 16) u64 64),Z2078,Z2078⟩,(R u107 Z3045 107),Z4680⟩⟩,⟨⟨⟨Z186,Z4997,Z186,Z186⟩,⟨(R u26 Z1312 26),(R Z6843 u28 28),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2301 45),(R Z7587 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3575⟩,⟨⟨(R u78 Z486 78),Z5299,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R Z7010 u40 40) u70 70),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7795 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3860⟩,⟨⟨(R Z750 u47 47),Z5693,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1880,(R Z7260 u94 94),Z1880,Z1880⟩,Z2783,Z4330⟩,⟨⟨(R u88 Z1028 88),(R Z6316 u94 94),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2094,(R Z7410 u64 64),Z2094,Z2094⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126),Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1034 88),(R Z6378 u40 40),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2099,Z7418,Z2099,Z2099⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z191,Z5015,Z191,Z191⟩,⟨(R u26 Z1317 26),(R Z6853 u94 94),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2319 109),(R (R Z7599 u40 40) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3616⟩,⟨⟨Z500,Z5315,Z500,Z500⟩,⟨Z1657,(R (R Z7023 u40 40) u70 70),Z1657,Z1657⟩,⟨(R u113 Z2558 113),(R Z7803 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩,⟨⟨Z774,Z5753,Z774,Z774⟩,⟨Z1887,(R Z7289 u64 64),Z1887,Z1887⟩,(R u63 Z2804 63),Z4342⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z6600 u64 64) u94 94),Z1114,Z1114⟩,⟨(R Z2202 u110 110),(R Z7451 u28 28),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3352⟩,⟨⟨Z270,Z5043,Z270,Z270⟩,⟨Z1399,(R Z6897 u70 70),Z1399,Z1399⟩,⟨Z2435,(R Z7694 u28 28),Z2435,Z2435⟩,Z3675⟩,⟨⟨(R u107 Z557 107),Z5382,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1742,(R Z7089 u40 40),Z1742,Z1742⟩,Z2645,Z4032⟩,⟨⟨(R u78 Z819 78),Z5775,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1964 u40 40),(R (R Z7322 u16 16) u28 28),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u88 Z2876 88),Z4560⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4922,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z6774 u16 16),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u107 Z2230 107),(R Z7476 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3436⟩,⟨⟨(R u87 Z343 87),Z5215,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u29 Z1467 29),(R (R Z6940 u40 40) u70 70),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u113 Z2506 113),(R (R Z7738 u28 28) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3758⟩,⟨⟨Z608,Z5468,Z608,Z608⟩,⟨Z1782,Z7164,Z1782,Z1782⟩,(R u49 Z2688 49),Z4106⟩,⟨⟨(R Z930 u90 90),(R Z5829 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2025,(R (R (R Z7361 u16 16) u28 28) u64 64),Z2025,Z2025⟩,Z2960,Z4630⟩⟩,⟨⟨⟨Z172,Z4954,Z172,Z172⟩,⟨(R u88 Z1242 88),Z6803,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u43 Z2249 43),(R (R Z7538 u64 64) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3501⟩,⟨⟨(R u88 Z399 88),(R Z5274 u124 124),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u63 Z1582 63),(R (R Z6991 u64 64) u70 70),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2525 49),(R Z7777 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3813⟩,⟨⟨(R u78 Z698 78),Z5664,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1862 u40 40),(R Z7239 u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2757,Z4238⟩,⟨⟨Z992,(R (R Z6080 u40 40) u70 70),Z992,Z992⟩,⟨Z2083,(R (R Z7385 u16 16) u40 40),Z2083,Z2083⟩,(R Z3076 u28 28),(R Z4700 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1071 87),(R Z6416 u94 94),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7434 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z195 1),Z5021,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1327 26),(R Z6862 u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2323 109),(R Z7603 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3620⟩,⟨⟨(R u43 Z516 43),Z5322,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u88 Z1668 88),(R (R Z7030 u64 64) u70 70),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2602 113),(R Z7814 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3881⟩,⟨⟨(R u78 Z805 78),Z5757,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u45 Z1892 45),(R (R Z7297 u16 16) u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2823 87),Z4356⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4865 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R Z6654 u40 40),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u43 Z2212 43),(R (R Z7455 u40 40) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3372⟩,⟨⟨Z309,(R Z5051 u124 124),Z309,Z309⟩,⟨Z1410,(R (R Z6919 u16 16) u70 70),Z1410,Z1410⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z7699 u40 40) u94 94),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3684⟩,⟨⟨(R Z587 u16 16),Z5403,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1768,(R Z7127 u64 64),Z1768,Z1768⟩,Z2651,Z4056⟩,⟨⟨Z828,(R Z5783 u124 124),Z828,Z828⟩,⟨(R Z1990 u110 110),(R Z7327 u16 16),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2883,Z4568⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4931,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z6784 u94 94),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u107 Z2237 107),Z7481,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3462⟩,⟨⟨Z348,(R Z5219 u124 124),Z348,Z348⟩,⟨(R u29 Z1483 29),(R (R Z6945 u64 64) u70 70),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2510 113),(R Z7744 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3762⟩,⟨⟨Z614,(R Z5478 u124 124),Z614,Z614⟩,⟨(R u107 Z1815 107),(R (R Z7179 u16 16) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2712 113),Z4192⟩,⟨⟨(R Z934 u90 90),(R Z5854 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2043,(R (R Z7365 u16 16) u94 94),Z2043,Z2043⟩,(R (R Z2996 u90 90) u124 124),(R Z4640 u124 124)⟩⟩,⟨⟨⟨Z177,Z4959,Z177,Z177⟩,⟨(R u88 Z1247 88),Z6813,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u107 Z2269 107),(R Z7553 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3517⟩,⟨⟨(R u65 Z440 65),Z5286,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 Z1591 63),(R (R Z7002 u70 70) u94 94),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2530 49),(R (R Z7783 u40 40) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3826⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z5669 u124 124),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1867,(R Z7247 u64 64),Z1867,Z1867⟩,(R u126 Z2771 126),Z4274⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z6182,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z2087,(R (R Z7397 u16 16) u64 64),Z2087,Z2087⟩,(R u126 (R u109 Z3139 109) 126),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,Z6434,Z1100,Z1100⟩,⟨Z2155,Z7442,Z2155,Z2155⟩,Z3321⟩,⟨⟨(R u65 Z233 65),Z5029,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z6872 u40 40),Z1388,Z1388⟩,⟨(R u109 Z2327 109),(R Z7612 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3639⟩,⟨⟨(R u43 Z531 43),(R Z5360 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1674 u94 94),(R (R Z7058 u16 16) u28 28),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2612 113),(R Z7826 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3885⟩,⟨⟨Z810,Z5763,Z810,Z810⟩,⟨(R u109 Z1925 109),(R Z7302 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2841,Z4476⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z6725 u40 40) u70 70),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u43 Z2222 43),(R Z7459 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3380⟩,⟨⟨Z331,Z5201,Z331,Z331⟩,⟨Z1445,(R (R Z6927 u16 16) u70 70),Z1445,Z1445⟩,⟨Z2480,Z7708,Z2480,Z2480⟩,Z3712⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5447,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1773,(R Z7140 u94 94),Z1773,Z1773⟩,Z2673,Z4084⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7345 u16 16),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,Z2893,Z4576⟩⟩,⟨⟨⟨Z139,Z4937,Z139,Z139⟩,⟨(R u88 (R u87 Z1232 87) 88),Z6790,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R u107 Z2241 107),(R Z7488 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3467⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z5252,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 (R u26 Z1524 26) 29),(R (R Z6962 u70 70) u94 94),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u113 Z2514 113),(R (R Z7757 u28 28) u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3769⟩,⟨⟨Z618,Z5488,Z618,Z618⟩,⟨(R u107 Z1828 107),Z7191,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2719 113),Z4208⟩,⟨⟨(R Z962 u23 23),(R Z5994 u94 94),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2048,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2048,Z2048⟩,(R u43 Z3009 43),(R Z4664 u124 124)⟩⟩,⟨⟨⟨Z183,(R Z4963 u124 124),Z183,Z183⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z6838 u64 64),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2275 107),(R Z7560 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3528⟩,⟨⟨(R u26 Z469 26),Z5293,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u87 Z1615 87),(R (R Z7006 u70 70) u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2550 113),(R Z7789 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3854⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5682,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1876,(R (R Z7256 u28 28) u64 64),Z1876,Z1876⟩,(R u126 Z2777 126),Z4296⟩,⟨⟨Z1025,(R (R Z6289 u16 16) u64 64),Z1025,Z1025⟩,⟨Z2091,Z7403,Z2091,Z2091⟩,(R u126 Z3195 126),Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R (R Z6545 u28 28) u40 40),Z1104,Z1104⟩,⟨Z2178,(R (R Z7447 u28 28) u40 40),Z2178,Z2178⟩,Z3335⟩,⟨⟨Z250,(R Z5033 u124 124),Z250,Z250⟩,⟨Z1392,(R Z6886 u70 70),Z1392,Z1392⟩,⟨(R u45 Z2334 45),(R (R Z7622 u40 40) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3653⟩,⟨⟨(R u107 Z548 107),Z5376,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7073 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R (R Z7841 u40 40) u64 64),Z2626,Z2626⟩,Z4004⟩,⟨⟨(R u78 Z815 78),Z5769,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1943,(R (R Z7311 u16 16) u94 94),Z1943,Z1943⟩,Z2869,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4891 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z6758 u40 40),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u107 Z2226 107),Z7464,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3399⟩,⟨⟨(R u87 Z336 87),Z5210,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z6936 u28 28) u70 70),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R Z2484 u110 110),(R (R Z7733 u28 28) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3724⟩,⟨⟨Z602,Z5464,Z602,Z602⟩,⟨Z1778,(R Z7151 u64 64),Z1778,Z1778⟩,(R Z2678 u124 124),Z4094⟩,⟨⟨Z883,Z5817,Z883,Z883⟩,⟨(R (R Z2020 u40 40) u47 47),(R (R Z7354 u16 16) u28 28),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,(R u113 Z2937 113),Z4600⟩⟩,⟨⟨⟨Z160,Z4945,Z160,Z160⟩,⟨(R u88 (R u87 Z1236 87) 88),(R Z6797 u94 94),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u43 Z2245 43),(R (R Z7525 u28 28) u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3495⟩,⟨⟨Z386,Z5270,Z386,Z386⟩,⟨(R u29 Z1575 29),(R Z6967 u70 70),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2518 113),(R (R Z7768 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3800⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5496 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1853,(R Z7196 u40 40),Z1853,Z1853⟩,Z2746,Z4228⟩,⟨⟨(R u87 Z979 87),(R Z6050 u70 70),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2079,(R (R Z7377 u16 16) u40 40),Z2079,Z2079⟩,(R (R Z3047 u124 124) u127 127),(R Z4682 u124 124)⟩⟩,⟨⟨⟨Z187,Z4998,Z187,Z187⟩,⟨(R u26 Z1313 26),(R Z6849 u94 94),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2306 45),(R (R Z7588 u28 28) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3579⟩,⟨⟨Z489,(R Z5300 u124 124),Z489,Z489⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z7015 u64 64) u70 70),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7796 u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3861⟩,⟨⟨Z752,Z5694,Z752,Z752⟩,⟨Z1882,(R Z7263 u94 94),Z1882,Z1882⟩,Z2787,Z4332⟩,⟨⟨Z1030,(R Z6326 u40 40),Z1030,Z1030⟩,⟨Z2095,(R Z7413 u28 28),Z2095,Z2095⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126),Z4772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4781 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,Z6406,Z1035,Z1035⟩,⟨Z2100,Z7419,Z2100,Z2100⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨Z192,Z5016,Z192,Z192⟩,⟨(R u26 Z1324 26),(R (R Z6855 u64 64) u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2320 109),(R Z7600 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3617⟩,⟨⟨(R u78 Z503 78),Z5317,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1658,(R (R Z7024 u40 40) u70 70),Z1658,Z1658⟩,⟨(R u49 Z2576 49),(R Z7804 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩,⟨⟨Z775,Z5754,Z775,Z775⟩,⟨Z1888,(R Z7291 u64 64),Z1888,Z1888⟩,(R Z2810 u23 23),Z4344⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,(R Z6605 u40 40),Z1115,Z1115⟩,⟨(R Z2203 u110 110),(R (R Z7452 u28 28) u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3353⟩,⟨⟨(R Z272 u14 14),(R Z5044 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1407,(R (R Z6908 u70 70) u94 94),Z1407,Z1407⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z7695 u28 28),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3680⟩,⟨⟨(R u107 Z558 107),Z5392,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1754,(R Z7098 u94 94),Z1754,Z1754⟩,Z2646,Z4036⟩,⟨⟨Z821,(R Z5776 u124 124),Z821,Z821⟩,⟨(R Z1965 u40 40),(R (R Z7323 u16 16) u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u88 Z2879 88),Z4562⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4927,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z6778 u16 16) u64 64),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u107 Z2232 107),(R (R Z7478 u40 40) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3437⟩,⟨⟨Z344,Z5216,Z344,Z344⟩,⟨(R u29 Z1468 29),(R Z6941 u70 70),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),(R (R Z7739 u28 28) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3759⟩,⟨⟨Z610,Z5469,Z610,Z610⟩,⟨Z1784,(R Z7173 u16 16),Z1784,Z1784⟩,(R u49 Z2694 49),Z4108⟩,⟨⟨(R Z931 u90 90),(R Z5832 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2026,(R (R Z7362 u16 16) u94 94),Z2026,Z2026⟩,(R u26 Z2962 26),Z4632⟩⟩,⟨⟨⟨Z174,Z4956,Z174,Z174⟩,⟨(R u88 Z1243 88),(R Z6805 u64 64),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u43 Z2250 43),(R Z7540 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3505⟩,⟨⟨(R Z401 u70 70),Z5279,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u29 Z1584 29),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2526 49),(R Z7779 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3816⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z5665,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R Z1863 u40 40),Z7240,(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R Z2759 u62 62),Z4240⟩,⟨⟨Z993,(R (R Z6100 u64 64) u70 70),Z993,Z993⟩,⟨Z2084,(R (R Z7386 u16 16) u40 40),Z2084,Z2084⟩,(R (R Z3077 u28 28) u64 64),(R Z4710 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1072 87),Z6422,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7435 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u1 Z200 1),Z5023,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1360,(R Z6863 u40 40),Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R (R Z7604 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3632⟩,⟨⟨(R u43 Z519 43),(R Z5324 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u88 Z1669 88),(R (R Z7033 u64 64) u70 70),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2603 113),(R Z7817 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3882⟩,⟨⟨(R u78 Z806 78),(R Z5758 u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u45 Z1904 45),(R (R Z7298 u16 16) u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u87 Z2832 87),(R Z4358 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4870,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R Z6658 u40 40),Z1128,Z1128⟩,⟨(R u43 Z2213 43),(R Z7456 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3373⟩,⟨⟨(R Z323 u23 23),Z5193,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1411,(R (R (R Z6922 u16 16) u28 28) u70 70),Z1411,Z1411⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z7701 u94 94),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3688⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5409 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1770,(R (R Z7128 u28 28) u94 94),Z1770,Z1770⟩,Z2652,Z4062⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5790,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z7328 u16 16),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R u88 Z2884 88),Z4570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4932,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z6785,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u107 Z2238 107),(R Z7482 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3463⟩,⟨⟨Z353,Z5248,Z353,Z353⟩,⟨(R (R u29 Z1489 29) u61 61),(R (R Z6950 u70 70) u94 94),(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u113 Z2511 113),(R Z7745 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩,⟨⟨Z615,Z5481,Z615,Z615⟩,⟨(R u107 Z1818 107),(R (R Z7182 u16 16) u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2713 113),Z4194⟩,⟨⟨Z936,(R Z5857 u124 124),Z936,Z936⟩,⟨Z2044,(R (R Z7366 u16 16) u94 94),Z2044,Z2044⟩,Z2999,Z4652⟩⟩,⟨⟨⟨Z178,Z4960,Z178,Z178⟩,⟨(R u88 Z1253 88),(R Z6817 u64 64),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u107 Z2270 107),(R Z7554 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3519⟩,⟨⟨(R u65 Z446 65),Z5287,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1603 87),(R (R (R Z7003 u40 40) u70 70) u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2531 49),(R (R Z7784 u40 40) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3827⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z5676,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1870,(R (R Z7248 u28 28) u94 94),Z1870,Z1870⟩,(R u126 Z2774 126),Z4276⟩,⟨⟨(R u88 Z1016 88),(R Z6242 u16 16),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2088,Z7398,Z2088,Z2088⟩,(R u126 Z3185 126),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4807,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z6438,Z1101,Z1101⟩,⟨Z2175,(R Z7443 u64 64),Z2175,Z2175⟩,Z3322⟩,⟨⟨(R u65 Z237 65),Z5030,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,(R (R Z6873 u40 40) u64 64),Z1389,Z1389⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7617 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3641⟩,⟨⟨(R u107 Z542 107),Z5373,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1678,(R (R Z7059 u16 16) u94 94),Z1678,Z1678⟩,⟨(R u113 Z2613 113),(R Z7833 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3886⟩,⟨⟨Z812,Z5764,Z812,Z812⟩,⟨(R u109 Z1930 109),(R Z7303 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z4484⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z6730 u64 64) u70 70),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u43 Z2223 43),(R (R Z7460 u64 64) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3382⟩,⟨⟨(R u87 Z332 87),Z5203,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1447,(R (R Z6928 u16 16) u70 70),Z1447,Z1447⟩,⟨Z2481,(R Z7711 u64 64),Z2481,Z2481⟩,Z3716⟩,⟨⟨Z592,Z5448,Z592,Z592⟩,⟨Z1775,(R Z7141 u94 94),Z1775,Z1775⟩,(R Z2675 u124 124),Z4088⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5804 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1996,(R Z7351 u16 16),Z1996,Z1996⟩,(R u113 Z2921 113),(R Z4578 u124 124)⟩⟩,⟨⟨⟨Z141,Z4942,Z141,Z141⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z6792 u64 64),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2242,(R Z7492 u94 94),Z2242,Z2242⟩,Z3488⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z5254,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u26 Z1530 26),(R Z6963 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2515 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3773⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5491 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u107 Z1830 107),(R Z7192 u28 28),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2726 113),Z4214⟩,⟨⟨(R u87 Z967 87),(R Z5996 u94 94),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2076,(R (R Z7371 u16 16) u40 40),Z2076,Z2076⟩,(R u63 (R u43 Z3018 43) 63),Z4674⟩⟩,⟨⟨⟨Z184,Z4992,Z184,Z184⟩,⟨(R Z1304 u90 90),(R (R Z6839 u28 28) u94 94),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2277 107),(R Z7578 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3572⟩,⟨⟨Z474,(R Z5295 u124 124),Z474,Z474⟩,⟨(R (R Z1621 u93 93) u127 127),(R (R Z7007 u70 70) u94 94),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2551 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3858⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5683,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1877,(R Z7257 u94 94),Z1877,Z1877⟩,(R u126 Z2778 126),Z4300⟩,⟨⟨(R u88 Z1026 88),Z6298,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2092,(R Z7405 u40 40),Z2092,Z2092⟩,(R u126 (R Z3205 u110 110) 126),Z4747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z6549 u28 28),Z1105,Z1105⟩,⟨Z2195,(R Z7448 u28 28),Z2195,Z2195⟩,Z3337⟩,⟨⟨Z263,Z5038,Z263,Z263⟩,⟨Z1393,(R Z6888 u70 70),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7626 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3654⟩,⟨⟨(R u107 Z551 107),Z5377,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7076 u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R Z7847 u64 64),Z2628,Z2628⟩,Z4010⟩,⟨⟨(R u78 Z816 78),Z5770,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1950,(R (R Z7314 u16 16) u40 40),Z1950,Z1950⟩,(R u88 Z2870 88),Z4554⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4895 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z6769 u16 16) u28 28),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u107 Z2227 107),(R Z7467 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3432⟩,⟨⟨(R u87 Z340 87),Z5212,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z6937 u70 70) u94 94),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R Z2485 u110 110),(R (R Z7734 u28 28) u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3733⟩,⟨⟨Z603,Z5465,Z603,Z603⟩,⟨Z1779,(R Z7158 u40 40),Z1779,Z1779⟩,(R Z2679 u124 124),Z4096⟩,⟨⟨(R u26 Z894 26),Z5823,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z2021 u40 40) u47 47),(R (R (R Z7356 u16 16) u28 28) u40 40),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,Z2946,Z4604⟩⟩,⟨⟨⟨Z161,Z4947,Z161,Z161⟩,⟨(R u88 (R u87 Z1237 87) 88),Z6798,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u43 Z2246 43),(R Z7526 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3496⟩,⟨⟨(R u88 Z389 88),Z5271,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u63 (R u29 Z1576 29) 63),(R Z6968 u70 70),(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R u113 Z2519 113),(R Z7772 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3806⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5500 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1858 u40 40),Z7200,(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2750,Z4230⟩,⟨⟨(R u87 Z980 87),(R (R Z6066 u70 70) u94 94),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2080,(R (R Z7382 u16 16) u64 64),Z2080,Z2080⟩,(R Z3073 u64 64),(R Z4684 u124 124)⟩⟩,⟨⟨⟨Z188,Z5012,Z188,Z188⟩,⟨(R u26 Z1314 26),(R (R Z6850 u40 40) u94 94),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2308 45),(R (R Z7596 u28 28) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3591⟩,⟨⟨(R u78 Z492 78),Z5303,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R Z7016 u40 40) u70 70),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7797 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3862⟩,⟨⟨Z755,Z5698,Z755,Z755⟩,⟨Z1884,(R (R Z7264 u64 64) u94 94),Z1884,Z1884⟩,Z2790,Z4336⟩,⟨⟨Z1031,(R Z6328 u40 40),Z1031,Z1031⟩,⟨Z2096,(R Z7414 u94 94),Z2096,Z2096⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z4774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23730 ok23730)
