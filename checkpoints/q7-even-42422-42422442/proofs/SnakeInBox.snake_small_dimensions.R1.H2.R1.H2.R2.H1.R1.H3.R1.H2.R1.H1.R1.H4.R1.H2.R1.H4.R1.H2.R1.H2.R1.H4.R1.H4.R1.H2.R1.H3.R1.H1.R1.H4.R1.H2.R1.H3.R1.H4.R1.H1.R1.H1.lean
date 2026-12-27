import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s37140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 1044936279357980728) (lf 57349)) (node (lf 123708011454609) (lf 131952334995510) (lf 1099008059235991612) (lf 123708011454609)) (node (lf 1441187619047702576) (lf 9371900839435329765406) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 1044957720908464176) (lf 1925315) (lf 1925315))) (node (node (lf 40134926082057) (lf 3522881) (lf 8560090981101837107236) (lf 40134926082057)) (node (lf 101716168319113) (lf 1144046257687216240) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 7822284272944942678060) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 8560027915313891016712) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671480967) (lf 3449251) (lf 7231916403891613597738) (lf 10671480967)) (node (lf 1071961176731369638) (lf 9371846788543219826704) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085556881) (lf 954876376337989690) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363561) (lf 747675607495917582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560988168) (lf 89620801339422) (lf 1098992670099800112) (lf 10330573028832560988168)) (node (lf 4093943829) (lf 7822320290746845429784) (lf 4093943829) (lf 4093943829)) (node (lf 14564368537) (lf 950352989795991572) (lf 14564368537) (lf 14564368537)) (node (lf 15638143161) (lf 882786895388966932) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1204363) (lf 3490065) (lf 140750240350270) (lf 1204363)) (node (lf 1026915284316102818) (lf 131954482479162) (lf 1153049061109858372) (lf 1026915284316102818)) (node (lf 9445602264933327044768) (lf 927833887449989160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443580645) (lf 14966980668) (lf 16443580645) (lf 16443580645))) (node (node (lf 6198790635083801870468) (lf 3440975) (lf 1062939679261163556) (lf 6198790635083801870468)) (node (lf 10994736873683535806474) (lf 711647909854298128) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893214411) (lf 9371954890327439704108) (lf 13893214411) (lf 13893214411)) (node (lf 13429734148748914294828) (lf 8560054936911655288840) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 97316511015049) (lf 878294295977984016) (lf 882798990016872490) (lf 97316511015049)) (node (lf 11215908654132547092496) (lf 7526983234382605828120) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 747685509006147604) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7969714099905612644488) (lf 1144021518340046878) (lf 1062947375842558002) (lf 7969714099905612644488)) (node (lf 35737953558569) (lf 7084306415907579953182) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 14966587452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249034477) (lf 1044925284241702948) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 6272640672762163413028) (lf 13221568645)) (node (lf 22542605918217) (lf 1080971125838446656) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 8855301938875533361192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 1062977069569114216) (lf 16577798375) (lf 16577798375))) (node (node (lf 1417355) (lf 3375457) (lf 1153051257985663012) (lf 1417355)) (node (lf 97318390292645) (lf 9371702673355143708688) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 927851479636181046) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834702) (lf 1153022668803866632) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 8707908131370195288106) (lf 12013707411)) (node (lf 132503030833321) (lf 7379472332187444281368) (lf 132503030833321) (lf 132503030833321)) (node (lf 974931) (lf 9371873840927309676616) (lf 974931) (lf 974931)) (node (lf 7852679253) (lf 9002749779680795328532) (lf 7852679253) (lf 7852679253))) (node (node (lf 1319061) (lf 94568939208748) (lf 1062950674377441336) (lf 1319061)) (node (lf 94902964506261946789871642) (lf 864777994169139230) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1040479) (lf 122606552842276) (lf 1040479) (lf 1040479)) (node (lf 141304358887615) (lf 93469226270762) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 8560054952304818077732) (lf 10134560903)) (node (lf 57727649128457) (lf 1080976073842098252) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166948361) (lf 918828887084285996) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145191) (lf 87970057519112) (lf 16175145191) (lf 16175145191))) (node (node (lf 43431850270727) (lf 3195245) (lf 855775192826740774) (lf 43431850270727)) (node (lf 11879637135) (lf 864770297587777552) (lf 11879637135) (lf 11879637135)) (node (lf 8191291231262545068174) (lf 1144037459110920246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1098992667415445512) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 918823944382414872) (lf 882802288551755824) (lf 1237015)) (node (lf 4094107699) (lf 864774695634288664) (lf 4094107699) (lf 4094107699)) (node (lf 2023647) (lf 1004393985495842824) (lf 2023647) (lf 2023647)) (node (lf 2023655) (lf 9002803822876323872788) (lf 2023655) (lf 2023655))) (node (node (lf 10805829785) (lf 1144008874291871788) (lf 114362363183164) (lf 10805829785)) (node (lf 69823216705591) (lf 7600923336363444011038) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976446263456) (lf 950360687853895722) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2105585) (lf 1071953479075741744) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 140749837697080) (lf 155659)) (node (lf 352291) (lf 105564055535674) (lf 936856487383826494) (lf 352291)) (node (lf 106115691389089) (lf 774711498508697640) (lf 106115691389089) (lf 106115691389089)) (node (lf 1597603) (lf 116010422599730) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605869320014209030) (lf 3227973) (lf 1153019372147982372) (lf 79791760605869320014209030)) (node (lf 128105521225897) (lf 684626311821590544) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107668906121) (lf 7822320301741961707564) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 6272640657369000624136) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 9002803834970951778346) (lf 7600770206283894702214)) (node (lf 1071961176328683662) (lf 7822347307946563190800) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178546321) (lf 1008922871206674490) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363505) (lf 792711603769704462) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929289) (lf 900827138461597726) (lf 9003074054247129382960) (lf 88520954929289)) (node (lf 34638441930791) (lf 8265060162915189489688) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 122605479100436) (lf 1777865) (lf 1777865)) (node (lf 1108019664322756792) (lf 1098959680723976212) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1597587) (lf 3408153) (lf 140750643003460) (lf 1597587)) (node (lf 1368103) (lf 900827140743299136) (lf 1071986467645800556) (lf 1368103)) (node (lf 1614019) (lf 1144006672784998440) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 129757338239036) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399558) (lf 3375445) (lf 8560145024297365651492) (lf 7379454317793767399558)) (node (lf 1053936882281627786) (lf 7822131135164449013776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 113254932627510) (lf 15772246155) (lf 15772246155)) (node (lf 16175177957) (lf 7010555456314998652936) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 107212047826960) (lf 1071950177185005610) (lf 10805715081)) (node (lf 11216124835161333628944) (lf 9371657641756916432920) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632852) (lf 8265069192104676802624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464106941382832) (lf 87970862825492) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969822190145161560200) (lf 107213658439720) (lf 936853188043587634) (lf 7969822190145161560200)) (node (lf 4362543129) (lf 9371702681051725103134) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 127558315409512) (lf 1728715) (lf 1728715)) (node (lf 17181917428) (lf 792724804620124198) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 747687702123823140) (lf 11074183301)) (node (lf 57727649128487) (lf 927851485340483656) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 7822320299542938452008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 639585917903945736) (lf 16040911015) (lf 16040911015))) (node (node (lf 1417361) (lf 3490145) (lf 8560054953404329705510) (lf 1417361)) (node (lf 130303739125925) (lf 7822194185559232315408) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 1144024264971190326) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194347) (lf 1044909887320457224) (lf 16175194347) (lf 16175194347))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 6789203556619568693296) (lf 46730922074131)) (node (lf 132503030800529) (lf 8264916047727113371672) (lf 132503030800529) (lf 132503030800529)) (node (lf 581655) (lf 9372026963314640552008) (lf 581655) (lf 581655)) (node (lf 16443662549) (lf 6567806583544469602324) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399830) (lf 864785690951942188) (lf 936853188446240824) (lf 10551960982613777399830)) (node (lf 4362575931) (lf 1008893184392478750) (lf 4362575931) (lf 4362575931)) (node (lf 2089183) (lf 1044951123033391140) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 1062942981286101034) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 6789194542823244169252) (lf 11208351879)) (node (lf 101716168335525) (lf 954876383787122766) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532535098123534344) (lf 1144008871808253996) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175145189) (lf 1044923083607834632) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961376916589078724614) (lf 3162479) (lf 1062940778772791334) (lf 9961376916589078724614)) (node (lf 16040468623) (lf 1008885487811117072) (lf 16040468623) (lf 16040468623)) (node (lf 114912858317001) (lf 954868679756480570) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 666610814203101198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 954870333587488792) (lf 1071953475719888944) (lf 10268893331)) (node (lf 4094058533) (lf 954846689523875864) (lf 4094058533) (lf 4094058533)) (node (lf 2023575) (lf 116007604027400) (lf 2023575) (lf 2023575)) (node (lf 16577896681) (lf 7010564470111323176980) (lf 16577896681) (lf 16577896681))) (node (node (lf 88521357598865) (lf 105564055535670) (lf 1098986069003108412) (lf 88521357598865)) (node (lf 17114341567) (lf 9371810767442782191646) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 122609506533418) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 97867272781874) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 127554087092284) (lf 1138821)) (node (lf 1400995) (lf 112163272884282) (lf 1071971073275052094) (lf 1400995)) (node (lf 141300197744801) (lf 7822194198753371848744) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852597349) (lf 116010825252920) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3408201) (lf 8707691955289546227748) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 7600743184681767469072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262138234951729288) (lf 8855355984270085161004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 7010510420318724866056) (lf 15772246187) (lf 15772246187))) (node (node (lf 149536802742286) (lf 3473791) (lf 8707664936990316838954) (lf 149536802742286)) (node (lf 62125695672361) (lf 8855446040869469945872) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906966672) (lf 1144037459110920250) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 114358739238926) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715631349909) (lf 954852741804097566) (lf 8560118010396182773810) (lf 101715631349909)) (node (lf 93694038668630720082395158) (lf 8265096191712208519192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 122606553661476) (lf 1007709) (lf 1007709)) (node (lf 8523833459) (lf 747687708834709540) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 134154378543220) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 927848738507571264) (lf 1153051262549065832) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 1008898681950650408) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 17181597756) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 3539285) (lf 1062963872275464228) (lf 5033287691)) (node (lf 59926672416811) (lf 6346436645261274316816) (lf 59926672416811) (lf 59926672416811)) (node (lf 1495245658989871172) (lf 139646432919606) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 15906676941) (lf 8707655911099364409352) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 878307490117713936) (lf 8560145027595900534826) (lf 14027071633)) (node (lf 16174686381) (lf 7379454317788934766616) (lf 16174686381) (lf 16174686381)) (node (lf 972894631594852500) (lf 8855392024062220468288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 111830139851395719213236274) (lf 1098966279941685268) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3959676955) (lf 878307491728326696) (lf 1071971072469745714) (lf 3959676955)) (node (lf 12953526441) (lf 7379472335485979164702) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 950352990869733412) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 114360350670886) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3522857) (lf 1153012775078117412) (lf 1006706695)) (node (lf 31339370061861) (lf 1008916280780783688) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 9371864816135868874792) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 666607515668217864) (lf 1908841) (lf 1908841))) (node (node (lf 1679493) (lf 3195235) (lf 8560081975002093977638) (lf 1679493)) (node (lf 15906250925) (lf 79168729956368) (lf 15906250925) (lf 15906250925)) (node (lf 12322920488879339945998) (lf 1080976068271767606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203907735759) (lf 140746615652360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981044251920580612) (lf 89620398653464) (lf 9002812845468741419056) (lf 10182981044251920580612)) (node (lf 3959873587) (lf 864774695634255896) (lf 3959873587) (lf 3959873587)) (node (lf 1827033) (lf 9372026965513663807564) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 9002776801278559600660) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357582479) (lf 918828892922937388) (lf 140751448506424) (lf 88521357582479)) (node (lf 1564735) (lf 900806791725006878) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1099000915631702052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2105599) (lf 801737501433020464) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 8560081973902582349860) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 1080980469741125716) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 927836086473277484) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 6272631650169745866760) (lf 16175145161) (lf 16175145161))) (node (node (lf 87420906365067) (lf 3342703) (lf 936853187238281254) (lf 87420906365067)) (node (lf 12819193999) (lf 7527136352371890192400) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595529) (lf 927851479636181050) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 828750301896310798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671546503) (lf 1144003925751349272) (lf 8707718983484380266544) (lf 10671546503)) (node (lf 7852154917) (lf 7379562404179991855128) (lf 7852154917) (lf 7852154917)) (node (lf 5973385289) (lf 1062965519663857672) (lf 5973385289) (lf 5973385289)) (node (lf 16577798329) (lf 1153019371074240532) (lf 16577798329) (lf 16577798329))) (node (node (lf 10805780625) (lf 112163272884278) (lf 130855843250236) (lf 10805780625)) (node (lf 1581121) (lf 9371846796239801221150) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 140752455024682) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 1044932980823097394) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 17181179964) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 116561319460922) (lf 8781713133058793504830) (lf 88255274378863047984037892)) (node (lf 141300197630113) (lf 92362869489704) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693605) (lf 1098994319904112696) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3391821) (lf 855774093315112996) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 9371630615761105649680) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302231115) (lf 8265096202707324796972) (lf 5302231115) (lf 5302231115)) (node (lf 13429734148749317144652) (lf 6494019600652427411464) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10805715087) (lf 734170311808974864) (lf 8707691958588081111082) (lf 10805715087)) (node (lf 35737416572945) (lf 711652307632373784) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 8265042170506912530496) (lf 1745107) (lf 1745107)) (node (lf 141303419314385) (lf 936856484162600974) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 119307817394313) (lf 1008893184392585246) (lf 1153022671622438962) (lf 119307817394313)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 122607493185586) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 828752502127525924) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 140753058922600) (lf 4630814725)) (node (lf 1035920284480454790) (lf 1008913531800387648) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111747322053) (lf 7527136365566029725736) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 140752455188542) (lf 7449927719) (lf 7449927719))) (node (node (lf 1663115) (lf 3473751) (lf 8707908128071660404772) (lf 1663115)) (node (lf 33538393350181) (lf 7527028265980833103888) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432139) (lf 954868679756480566) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 9002812823478508863496) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850312) (lf 954852740864573456) (lf 1044949474168602666) (lf 7674638256168252850312)) (node (lf 12953460881) (lf 9371702677753190219800) (lf 12953460881) (lf 12953460881)) (node (lf 729159) (lf 9372026958916594040896) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 6789140490831622602772) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579283) (lf 1080971124227833896) (lf 855785088431390776) (lf 10671579283)) (node (lf 34638710399027) (lf 8264916051025648255006) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321741) (lf 950357388916310052) (lf 6510321741) (lf 6510321741)) (node (lf 14093884494345342271550) (lf 140748629737510) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 765702100633337892) (lf 2617368583)) (node (lf 57728185999397) (lf 954875282128011340) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 9371954888128416448552) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 765699906710355976) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3228009) (lf 828753594928267302) (lf 1171471)) (node (lf 12819243179) (lf 954842291477331984) (lf 12819243179) (lf 12819243179)) (node (lf 114912858267791) (lf 1144027563506122806) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718443) (lf 936856483759947784) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295441557) (lf 864780748853870616) (lf 8560118009296671146032) (lf 14295441557)) (node (lf 16241811618) (lf 954846689523843096) (lf 16241811618) (lf 16241811618)) (node (lf 1728711) (lf 9372026976508780085344) (lf 1728711) (lf 1728711)) (node (lf 8523800631) (lf 792714902304587796) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843104918) (lf 1008900885470511148) (lf 1044939574134423612) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 1080950779504181278) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622460577) (lf 122606687060006) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249067249) (lf 882802294725836848) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13745036271621) (lf 3408193) (lf 6789203550022498926628) (lf 13745036271621)) (node (lf 128104447402121) (lf 1080987066810892384) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013061) (lf 1144008871808286764) (lf 119311039013061) (lf 119311039013061)) (node (lf 8855486620552901755048) (lf 738665109706276872) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124972175) (lf 3506545) (lf 1153049059096592422) (lf 113810124972175)) (node (lf 16040583335) (lf 8855301925681393827856) (lf 16040583335) (lf 16040583335)) (node (lf 123709085556937) (lf 1144024264971190330) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 140748226936846) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 774708756708950046) (lf 1153029268558086192) (lf 10330428896601853558792)) (node (lf 7852236857) (lf 8855301930079440338968) (lf 7852236857) (lf 7852236857)) (node (lf 5973286937) (lf 122605076447246) (lf 5973286937) (lf 5973286937)) (node (lf 16443580601) (lf 8707691946493453205524) (lf 16443580601) (lf 16443580601))) (node (node (lf 15100813457) (lf 116561319460918) (lf 1071984262045827132) (lf 15100813457)) (node (lf 35738222010417) (lf 9371864810638310735902) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 950367285326413872) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 101165807665208) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1062950677867495480) (lf 90117)) (node (lf 8265006124671624741008) (lf 131954482479158) (lf 140753326932028) (lf 8265006124671624741008)) (node (lf 1441187619047669808) (lf 8855446048566051340318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 1062965522348212272) (lf 1925283) (lf 1925283))) (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 8707664933691781955620) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 1144046259834699888) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 8265006130714777223212) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 3187075) (lf 936845490925207594) (lf 113810124955783)) (node (lf 1071953479747289230) (lf 7822338300747308433424) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178579089) (lf 1008919572671742010) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 7010510423617259749390) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560971784) (lf 107212987383838) (lf 140751448440880) (lf 10330573028832560971784)) (node (lf 7852236837) (lf 8265042148516679974936) (lf 7852236837) (lf 7852236837)) (node (lf 15101272265) (lf 950356288330924052) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913527000) (lf 114359141892116) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1335435) (lf 3522833) (lf 114362363936836) (lf 1335435)) (node (lf 8412490009117514285188) (lf 139648916504634) (lf 1062977069367787624) (lf 8412490009117514285188)) (node (lf 1153027619828400288) (lf 954855485616865320) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15638241477) (lf 127557509644348) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 1071946878650122276) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 7084261372214724771856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772262603) (lf 9372026947921477763116) (lf 15772262603) (lf 15772262603)) (node (lf 16175177963) (lf 8707628889501600137224) (lf 16175177963) (lf 16175177963))) (node (node (lf 114908697059465) (lf 774708755769425936) (lf 114360618287146) (lf 114908697059465)) (node (lf 11216124835161333661736) (lf 7600770210677578252312) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 64327135043605) (lf 8855355995265201438784) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014896) (lf 792721505279934484) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7969822190145161576596) (lf 774711505823563816) (lf 1071954575231516722) (lf 7969822190145161576596)) (node (lf 35737953558553) (lf 7379454321087469649950) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 14161674400) (lf 1827019) (lf 1827019)) (node (lf 16846332141) (lf 1062939682751217700) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1220741) (lf 3309861) (lf 6494001601647080685604) (lf 1220741)) (node (lf 57727112241189) (lf 1144019869408149568) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 9371810772940340330536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 1099008065611399276) (lf 15638257863) (lf 15638257863))) (node (node (lf 1679499) (lf 3408225) (lf 1153055656032239652) (lf 1679499)) (node (lf 11879686315) (lf 774698304369164304) (lf 11879686315) (lf 11879686315)) (node (lf 14027432133) (lf 954873077803057206) (lf 14027432133) (lf 14027432133)) (node (lf 13503584177088541573222) (lf 855758700152324104) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013723795) (lf 1144003925214478352) (lf 8781713122063677227050) (lf 12013723795)) (node (lf 132504104607917) (lf 7527046284777389129752) (lf 132504104607917) (lf 132504104607917)) (node (lf 679959) (lf 8855392028460266979400) (lf 679959) (lf 679959)) (node (lf 7852564565) (lf 1153011674492731412) (lf 7852564565) (lf 7852564565))) (node (node (lf 10738679956) (lf 107213926907948) (lf 1071957873766400056) (lf 10738679956)) (node (lf 94905178124558541550665770) (lf 900806791724974110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778271) (lf 950363985986175012) (lf 778271) (lf 778271)) (node (lf 140204578889919) (lf 855777398426681386) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208302727) (lf 3326257) (lf 8707628904894762926116) (lf 11208302727)) (node (lf 57728185999369) (lf 1144026466477916236) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 927836086473244716) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 855771899257929736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43432789811215) (lf 3244397) (lf 882796790993616934) (lf 43432789811215)) (node (lf 16040468647) (lf 900799095143612432) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297806) (lf 1144046255204073526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 140751448113160) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080579607) (lf 918841536568459288) (lf 114361020940336) (lf 2080579607)) (node (lf 3825623077) (lf 900803493190123544) (lf 3825623077) (lf 3825623077)) (node (lf 1826967) (lf 950356287525617672) (lf 1826967) (lf 1826967)) (node (lf 17114783987) (lf 1153018271562596372) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805829777) (lf 1144021519279570988) (lf 1044942872669356092) (lf 10805829777)) (node (lf 69823216705567) (lf 7822284265248361283614) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564909216) (lf 116009885728810) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105569) (lf 1098975076840013872) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 104464342564924) (lf 548875)) (node (lf 417827) (lf 107215269134394) (lf 1153029269497610302) (lf 417827)) (node (lf 141300197744825) (lf 774711498777133096) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 122607492366386) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209028) (lf 3293509) (lf 828752495416639524) (lf 79791760605869320014209028)) (node (lf 128104984289417) (lf 684626312090026000) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769540) (lf 8855337969871575646252) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 6494001586253917896712) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 3383707) (lf 1153018273038991402) (lf 1187857)) (node (lf 1450033) (lf 8265096187314162008080) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 1080980466318344250) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 1153018271159943182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349911) (lf 918823944785068062) (lf 1153051258790969392) (lf 101715631349911)) (node (lf 34638441930775) (lf 9371864807339775852568) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564270233) (lf 1044951121959649300) (lf 14564270233) (lf 14564270233)) (node (lf 1153056760108089528) (lf 140747420958740) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 127557308776552) (lf 7158066364012550996100)) (node (lf 10846928731713944436742) (lf 918839888039215168) (lf 1099008065410072684) (lf 10846928731713944436742)) (node (lf 1630403) (lf 864783491727310888) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 134154579509308) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399556) (lf 3391829) (lf 8707718976887310499876) (lf 7379454317793767399556)) (node (lf 1417261) (lf 8264852992934283558928) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 116553870164022) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057823917) (lf 7231916385199915925512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879456905) (lf 89619861815312) (lf 1098971775351881770) (lf 11879456905)) (node (lf 11879686313) (lf 6346436649659320827928) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771093) (lf 8855365002464456196160) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445818463007429755056) (lf 114359947919380) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269787) (lf 92369915953192) (lf 8707718984583891894322) (lf 1269787)) (node (lf 3825541145) (lf 774706000950558750) (lf 3825541145) (lf 3825541145)) (node (lf 2056403) (lf 129756533358700) (lf 2056403) (lf 2056403)) (node (lf 17181917420) (lf 801732003874881574) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 7010510435711887654948) (lf 13221666949)) (node (lf 31338833174537) (lf 954873083104755784) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 8265042157312772997160) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 936826796945555464) (lf 16577781927) (lf 16577781927))) (node (node (lf 1679505) (lf 3514795) (lf 792724797909237798) (lf 1679505)) (node (lf 15906218155) (lf 8264916043329066860560) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 927853678659469366) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1062924286098374664) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704425491) (lf 878294296514854936) (lf 801737494722134064) (lf 5704425491)) (node (lf 132504104607889) (lf 8855211858086892765208) (lf 132504104607889) (lf 132504104607889)) (node (lf 974871) (lf 9371873843126332932172) (lf 974871) (lf 974871)) (node (lf 2007269) (lf 6789167512429386874900) (lf 2007269) (lf 2007269))) (node (node (lf 10551960982613777399822) (lf 878307491996762156) (lf 9002866893062316474424) (lf 10551960982613777399822)) (node (lf 35738222026797) (lf 1080950779504148510) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 1071950180540858410) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 792723698397610020) (lf 13355835527)) (node (lf 92919941079177) (lf 1008919579315667022) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098123517960) (lf 864785690750566444) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789388457) (lf 1062937482117349384) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593089371192508422) (lf 3244399) (lf 1071947978161750054) (lf 9961593089371192508422)) (node (lf 12819194023) (lf 1080943082922786832) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573325) (lf 1008911876090232890) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 738678309348737038) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 1008913529116033048) (lf 1098975073886765104) (lf 10671562903)) (node (lf 4094058517) (lf 1008889885857628184) (lf 4094058517) (lf 4094058517)) (node (lf 9076798002143725928598) (lf 122604673794056) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896633) (lf 936846588960456724) (lf 16577896633) (lf 16577896633))) (node (node (lf 106113677910169) (lf 107215269134390) (lf 140750642249788) (lf 106113677910169)) (node (lf 140200686117023) (lf 7600959365160463040542) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 1062965521945559082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248821441) (lf 855781796473192498) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 129753110380604) (lf 1204357)) (node (lf 1466531) (lf 113260637044794) (lf 140751448555582) (lf 1466531)) (node (lf 106115288670369) (lf 8264916056523206393896) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258181) (lf 122607895019576) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 3424585) (lf 8781478931584518651940) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 7822104113566684741648) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769480) (lf 9371864818334892130348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 936839991085285384) (lf 1941613) (lf 1941613))) (node (node (lf 1225005488064806920) (lf 3506559) (lf 9002812842170206535722) (lf 1225005488064806920)) (node (lf 35737416605713) (lf 9371954874934276915216) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906933904) (lf 1144046255204073530) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 1044913185855340558) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094446217) (lf 954870333990141982) (lf 8707691962986127622194) (lf 101715094446217)) (node (lf 93696104730989123407855654) (lf 9371900836136794882072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 116010289201200) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 765702107344224292) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 17181573280) (lf 4630585349)) (node (lf 11342766215) (lf 954868685058244672) (lf 1153052362060709992) (lf 11342766215)) (node (lf 97926681079912863791333380) (lf 1080956277062320168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 17180647484) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171595) (lf 3359063) (lf 1071971071530221604) (lf 1171595)) (node (lf 33538124898341) (lf 756683905859649552) (lf 33538124898341) (lf 33538124898341)) (node (lf 1495254455082893380) (lf 900825483422728246) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 15906676909) (lf 1153018270757289992) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 900827137522073616) (lf 8707718980185845383210) (lf 14027202705)) (node (lf 12953460905) (lf 7527028270378879615000) (lf 12953460905) (lf 12953460905)) (node (lf 1098997070630109332) (lf 9371900858127027437632) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577896691) (lf 140748226986004) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 900827139132686376) (lf 140751448457266) (lf 1302683)) (node (lf 12953526425) (lf 7527046288075924013086) (lf 12953526425) (lf 12953526425)) (node (lf 2056347) (lf 1004396186398179364) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902529118) (lf 1044926383753330726) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 6494019616045590200356) (lf 1543577607)) (node (lf 26940786647049) (lf 1080973874818842696) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 8265096200508301541416) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 936830095480487944) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758734469) (lf 3342691) (lf 1153018272770555942) (lf 13758734469)) (node (lf 15906218149) (lf 864770297587744784) (lf 15906218149) (lf 15906218149)) (node (lf 12322920488879339913230) (lf 1144026463994478646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114734831) (lf 936853185225015304) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268876947) (lf 107212584697880) (lf 1153019372953288752) (lf 10268876947)) (node (lf 7717969971) (lf 900803493190090776) (lf 7717969971) (lf 7717969971)) (node (lf 1777863) (lf 9371900865823608832078) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 1153014973027663892) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282391) (lf 927848737165393964) (lf 9003074058645175894072) (lf 105014166282391)) (node (lf 35738356244535) (lf 918821190502924318) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 140751649669156) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249067249) (lf 828759099197292592) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1122313) (lf 3522875) (lf 8707655926492527198244) (lf 1122313)) (node (lf 128104984289447) (lf 1080980471888609364) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 954857684640153644) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145129) (lf 6493992579054663139336) (lf 16175145129) (lf 16175145129))) (node (node (lf 87420906365063) (lf 3375473) (lf 8560145025396877279270) (lf 87420906365063)) (node (lf 16040583339) (lf 7600923328666862616592) (lf 16040583339) (lf 16040583339)) (node (lf 114912858284177) (lf 954873077803057210) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657386792662171696) (lf 87970460172302) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 711652314142883974) (lf 1144021517937393688) (lf 8781505959779352690736) (lf 711652314142883974)) (node (lf 7852154901) (lf 7527136356769936703512) (lf 7852154901) (lf 7852154901)) (node (lf 5973385241) (lf 140746615939080) (lf 5973385241) (lf 5973385241)) (node (lf 17248985321) (lf 828743699323617300) (lf 17248985321) (lf 17248985321))) (node (node (lf 12953329817) (lf 113260637044790) (lf 134154378182716) (lf 12953329817)) (node (lf 35738356260921) (lf 7822338308443889827870) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 1004403883784994864) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1062947379332612146) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 114361961283646) (lf 1204359)) (node (lf 95119098552453) (lf 123156241842234) (lf 1153052359242137662) (lf 95119098552453)) (node (lf 1153027620231119024) (lf 864783491727278120) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 116011227922492) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3457357) (lf 882795691481989156) (lf 110511187435657)) (node (lf 1400875) (lf 6198817656675055681552) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 8855392013067104190508) (lf 7181279307) (lf 7181279307)) (node (lf 13429734148749317144620) (lf 765686707470549000) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11879456911) (lf 878285499884830736) (lf 9002839863767970807850) (lf 11879456911)) (node (lf 62126769446953) (lf 711652307900809240) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 9371846814931498893376) (lf 1728707) (lf 1728707)) (node (lf 141303419314353) (lf 1071971070053826574) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119309428072601) (lf 1008913529518686238) (lf 855781789896507442) (lf 119309428072601)) (node (lf 4362543159) (lf 6346436652957855711262) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 116010826072120) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 90170691387428) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1122437) (lf 3178789) (lf 1099008062188847212) (lf 1122437)) (node (lf 1384489) (lf 1080969471201902627) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 7600923341861002149928) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 1062965523690389572) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3490135) (lf 1153049058962374692) (lf 13624270987)) (node (lf 59926672416805) (lf 7822176171160722800656) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1008911876090232886) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 828737102253850632) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 954870333050617872) (lf 1062963872678117418) (lf 1204243)) (node (lf 16174817457) (lf 774702702415675416) (lf 16174817457) (lf 16174817457)) (node (lf 974937) (lf 7822347338732888768584) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 738671706776043540) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 1144021519011135528) (lf 882806686598266936) (lf 10671579275)) (node (lf 34638710399019) (lf 8855211861385427648542) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820749) (lf 1004400584444756004) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 792727003643379754) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 7010528450110397169700) (lf 4764852231)) (node (lf 57727112224777) (lf 954875284275494988) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 94561892745260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 792721504474628104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 17043571204107) (lf 3309929) (lf 936849888703348774) (lf 17043571204107)) (node (lf 11879669903) (lf 1008885487811084304) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967695) (lf 1008922871206674486) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 1153029265873731592) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235077) (lf 878307490654584856) (lf 9002839867066505691184) (lf 117108257235077)) (node (lf 133052920774802) (lf 1008889885857595416) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023635) (lf 116009215262728) (lf 2023635) (lf 2023635)) (node (lf 7986798647) (lf 936845489448812564) (lf 7986798647) (lf 7986798647))) (node (node (lf 8191210140627843104910) (lf 1008913530458210348) (lf 1062953972912341052) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 1144001175226892318) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345441441) (lf 1044957720237375526) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 114361021759536) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 801730897652367396) (lf 22541666230281)) (node (lf 101716705222821) (lf 1080987068958376032) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7010501413119470108680) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 3539313) (lf 6567833617236861780010) (lf 10671480971)) (node (lf 16040386703) (lf 9371810759746200797200) (lf 16040386703) (lf 16040386703)) (node (lf 132505178579145) (lf 954875276826345530) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363565) (lf 6272631653468280750094) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573011789929414664) (lf 878296495940796446) (lf 1044949474571255856) (lf 10330573011789929414664)) (node (lf 3825508373) (lf 9371810764144247308312) (lf 3825508373) (lf 3825508373)) (node (lf 15101272277) (lf 1062972117136277518) (lf 15101272277) (lf 15101272277)) (node (lf 16443449529) (lf 9002839851673342902292) (lf 16443449529) (lf 16443449529))) (node (node (lf 15101075617) (lf 123151745204259) (lf 1099005860212703292) (lf 15101075617)) (node (lf 11806208975238779568176) (lf 8265069173412979130398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 116012436815920) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 855785095008075832) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 1071957877122252856) (lf 90119)) (node (lf 303139) (lf 139648916504630) (lf 140753461166140) (lf 303139)) (node (lf 1441187618913452080) (lf 9371954882630858309662) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990851) (lf 1062972119417978928) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 8781451909986754379812) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 5829855753602429288464) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 8855301941074556616748) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 9002749773083725561864) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3219847) (lf 8560081977201117233194) (lf 13892706439)) (node (lf 1071961176731369614) (lf 8265060158517142978576) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353737) (lf 1080977167783411770) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 765690006005432334) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929301) (lf 864780749256523806) (lf 8707908134668730171440) (lf 88520954929301)) (node (lf 7852236821) (lf 9371846792941266337816) (lf 7852236821) (lf 7852236821)) (node (lf 1843417) (lf 950357387842568212) (lf 1843417) (lf 1843417)) (node (lf 1153056760913526968) (lf 1044916484390223892) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1597579) (lf 3277077) (lf 1062957274937262148) (lf 1597579)) (node (lf 1026913085091496068) (lf 139651063988282) (lf 1071984268622545000) (lf 1026913085091496068)) (node (lf 1597507) (lf 1008898681950617640) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 127558314950716) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454313395251101828) (lf 3490127) (lf 1098968476816998436) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 7379409277394614468624) (lf 11611234443) (lf 11611234443)) (node (lf 15772278987) (lf 105557411708982) (lf 15772278987) (lf 15772278987)) (node (lf 15906726093) (lf 6789194527430081380360) (lf 15906726093) (lf 15906726093))) (node (node (lf 114909770817679) (lf 878296495001272336) (lf 1044928579018129450) (lf 114909770817679)) (node (lf 11216124826914660876304) (lf 7822131139562495524888) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726248130400632900) (lf 9371864829330008408128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8892402629997261095088) (lf 801728704534691860) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969822186296669536392) (lf 878296496611885096) (lf 1098976173398392882) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 7822176178857304195102) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 14966980768) (lf 2056415) (lf 2056415)) (node (lf 17248985325) (lf 1098968479770247204) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1351813) (lf 3326245) (lf 6567788577942053109796) (lf 1351813)) (node (lf 31339370061863) (lf 1144021520621748288) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 7527172394363048755240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 720654014831771656) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734475) (lf 3440993) (lf 6494019617145101828134) (lf 13758734475)) (node (lf 130304007577771) (lf 774698304637599760) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513101) (lf 1008916274136809526) (lf 15906513101) (lf 15906513101)) (node (lf 13503521126143666995278) (lf 882780298319200264) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7748434236364146507923) (lf 1144021517400522768) (lf 9003074050948594499626) (lf 7748434236364146507923)) (node (lf 106114751733905) (lf 7600833261072361553944) (lf 106114751733905) (lf 106114751733905)) (node (lf 778263) (lf 9371900862525073948744) (lf 778263) (lf 778263)) (node (lf 2007283) (lf 747678906030800916) (lf 2007283) (lf 2007283))) (node (node (lf 1302559) (lf 864785690750451747) (lf 1098979471933276216) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 918821190502891550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 116012436717604) (lf 1843423) (lf 1843423)) (node (lf 140204310388927) (lf 114360619106346) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 1153014974101405732) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 1144026468625399884) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12101532535098123534404) (lf 954857684640120876) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257865) (lf 882793497022201864) (lf 15638257865) (lf 15638257865))) (node (node (lf 43432789794827) (lf 3309933) (lf 114360349851686) (lf 43432789794827)) (node (lf 12819243151) (lf 918813493921529872) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125265038) (lf 900825483422728250) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 1153049057083326472) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691192343) (lf 927848735823216664) (lf 1044931877553012784) (lf 3691192343)) (node (lf 3825623061) (lf 918817891968040984) (lf 3825623061) (lf 3825623061)) (node (lf 2023623) (lf 1004399483054063624) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 6789203541226405904404) (lf 17114783975) (lf 17114783975))) (node (node (lf 12953329823) (lf 10939220022) (lf 1062957271447273532) (lf 12953329823)) (node (lf 69823216672799) (lf 8265006123018195828766) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564843680) (lf 122606955495466) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105537) (lf 140749300826160) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 107762877497404) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 109962102112314) (lf 1044949475510779966) (lf 1351843)) (node (lf 106115691323553) (lf 7084324435803647606824) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1099000916571226162) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3342661) (lf 936849888569131044) (lf 84122371432583)) (node (lf 128105521160329) (lf 7084234350616960499728) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 9371846803936382615596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 6789149491433807593480) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3408255) (lf 6789203553321033809962) (lf 26939175854089)) (node (lf 35737416605737) (lf 8855391997673941401616) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 1144030862041055290) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419347177) (lf 7010591488410552565774) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462601) (lf 918841536971112478) (lf 1153052358302613552) (lf 101715094462601)) (node (lf 34638307680295) (lf 7822347312344609701912) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777817) (lf 1062965520469164052) (lf 1777817) (lf 1777817)) (node (lf 1153055660596461752) (lf 9002866873271107174420) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1089541) (lf 3522841) (lf 129756332032108) (lf 1089541)) (node (lf 10847144912192706764834) (lf 918841539252813888) (lf 140753461969006) (lf 10847144912192706764834)) (node (lf 1663171) (lf 900812289283145768) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 134155384815676) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3424597) (lf 936856485638996004) (lf 1138699)) (node (lf 26941055131685) (lf 8855148803294062952464) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 123151745237046) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 936845488643506184) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 107212047859728) (lf 140748897353770) (lf 14026940553)) (node (lf 12953460909) (lf 756688303906160664) (lf 12953460909) (lf 12953460909)) (node (lf 134704470204565) (lf 9371873836529263165504) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 1044923084413141012) (lf 1990771) (lf 1990771))) (node (node (lf 2080595987) (lf 107213658472488) (lf 1153025970157371442) (lf 2080595987)) (node (lf 35737953443865) (lf 774706001218994206) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 129757338665068) (lf 1728667) (lf 1728667)) (node (lf 16779215084) (lf 828753601639153702) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 936839992964333604) (lf 13221798021)) (node (lf 57728185999399) (lf 954873085252239432) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 9371846801737359360040) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1152999579059339272) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734481) (lf 3539297) (lf 7010555472807673069606) (lf 13758734481)) (node (lf 11879686309) (lf 8855211853688846254096) (lf 11879686309) (lf 11879686309)) (node (lf 12322920488879339946054) (lf 954875276826345526) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192058063) (lf 1071931485487333384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46730922074117) (lf 774708756306296856) (lf 936846590839504944) (lf 46730922074117)) (node (lf 8855301943827363070096) (lf 9371720692151699734552) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103367511432038938879508502) (lf 9371900864724097204300) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007253) (lf 765693304540315668) (lf 2007253) (lf 2007253))) (node (node (lf 10551960982613777367054) (lf 900814494413422636) (lf 1153029269094957112) (lf 10551960982613777367054)) (node (lf 4094124077) (lf 1144001175226859550) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 1062965521542905892) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 1098971778305130538) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 7010555471708161441828) (lf 11208417415)) (node (lf 128104447402149) (lf 1144027568137027662) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 900814488306401324) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 140748226887688) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593097067841052678) (lf 3285391) (lf 1098969576328626214) (lf 9961593097067841052678)) (node (lf 11476983951) (lf 1143993478645497872) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595533) (lf 1080969471201902650) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 747685508603494414) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893319) (lf 1080953530968047640) (lf 140749300006960) (lf 10268893319)) (node (lf 7852236851) (lf 1080947480969297944) (lf 7852236851) (lf 7852236851)) (node (lf 1777753) (lf 1044951121154342920) (lf 1777753) (lf 1777753)) (node (lf 17249001705) (lf 8707664924895688933396) (lf 17249001705) (lf 17249001705))) (node (node (lf 123705863954585) (lf 109964249595958) (lf 127557308317756) (lf 123705863954585)) (node (lf 17114325151) (lf 7822320294045380313118) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1098994318964588586) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 882803394237464626) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 130852622024764) (lf 1335429)) (node (lf 1351717) (lf 113262784528442) (lf 8707908142365311565886) (lf 1351717)) (node (lf 141300197695665) (lf 8855211866882985787432) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258149) (lf 950367285863284792) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3539273) (lf 9002839860469435924516) (lf 84122371432581)) (node (lf 8560118005452542083208) (lf 8264825971336519286800) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 7822347323339725979692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722712141) (lf 8560036922513145774088) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 149536802742280) (lf 3539327) (lf 1153019372550635562) (lf 149536802742280)) (node (lf 62126769446957) (lf 9372026932528314974224) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609772716176) (lf 7600959383852160712768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419347121) (lf 1062927584633257998) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119309428007061) (lf 1008893184392323102) (lf 8781478939281100046386) (lf 119309428007061)) (node (lf 93696104730989123407855638) (lf 8855446045267516456984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 122607358967856) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 792723705108496420) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 1062977066146562152) (lf 2483200005)) (node (lf 15503532199) (lf 954870336271843392) (lf 1153052362329145452) (lf 15503532199)) (node (lf 97926681115941660810297348) (lf 1144006672785031208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 17181696060) (lf 7449944167) (lf 7449944167))) (node (node (lf 1269899) (lf 3408215) (lf 1098992669294493732) (lf 1269899)) (node (lf 59926403964965) (lf 756683906128085008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1495254456089550922) (lf 918839882200645686) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 15906480301) (lf 801715504489578504) (lf 15906480301) (lf 15906480301))) (node (node (lf 114909770817673) (lf 918841536031588368) (lf 1153025969620500522) (lf 114909770817673)) (node (lf 11879653521) (lf 7822176175558769311768) (lf 11879653521) (lf 11879653521)) (node (lf 1098995421161226388) (lf 8855446067257749012544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846332147) (lf 6493992585651732906004) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269907) (lf 1008898686447255592) (lf 9003074055346641010738) (lf 1269907)) (node (lf 12416524441) (lf 7600833264370896437278) (lf 12416524441) (lf 12416524441)) (node (lf 1126021966727823514) (lf 950356289404665892) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 14093884496544902398014) (lf 1062940782262845478) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 6567806592340562624548) (lf 2617319431)) (node (lf 57727649128485) (lf 1144024267454660680) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 8855392010868080934952) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040712) (lf 738678308946083848) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1679533) (lf 3178857) (lf 6789203551122010554406) (lf 1679533)) (node (lf 1062946280693907620) (lf 900799095143579664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644899552838074382) (lf 1008919572671742006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 8560145008904202862600) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295408787) (lf 89620398686232) (lf 828759092486406192) (lf 14295408787)) (node (lf 7718002739) (lf 918817891968008216) (lf 7718002739) (lf 7718002739)) (node (lf 2023641) (lf 9371954912317672259668) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 6567833605142233874452) (lf 8523800691) (lf 8523800691))) (node (node (lf 105014166282383) (lf 954857689941966892) (lf 882809985133166652) (lf 105014166282383)) (node (lf 35738356244511) (lf 954849988058759198) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818524) (lf 140752454975524) (lf 193520556818524) (lf 193520556818524)) (node (lf 17249067233) (lf 96767761154096) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 9002803831672416895012) (lf 13745036271623)) (node (lf 101716168335497) (lf 1144030864524427348) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 1008900880973905964) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 6567779555349635563528) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956871) (lf 3457393) (lf 1044949473900167206) (lf 9731956871)) (node (lf 16040419471) (lf 7822284257551779889168) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353743) (lf 1008916274136809530) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662138928) (lf 855771899660582926) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1253401) (lf 756694358199435294) (lf 1153025970023153712) (lf 1253401)) (node (lf 4094107685) (lf 7822284261949826400280) (lf 4094107685) (lf 4094107685)) (node (lf 6510288969) (lf 950340894765252622) (lf 6510288969) (lf 6510288969)) (node (lf 17248985305) (lf 7010591491709087449108) (lf 17248985305) (lf 17248985305))) (node (node (lf 15100813465) (lf 113262784528438) (lf 17181573180) (lf 15100813465)) (node (lf 35738356260913) (lf 8265060166213724373022) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 116010288382000) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1098976176351641650) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3440913) (lf 1044939577892864062) (lf 1335431)) (node (lf 125905692598437) (lf 123158389325882) (lf 1062963874422947908) (lf 125905692598437)) (node (lf 1153027620231119008) (lf 900812289283113000) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 116011630624828) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 3359055) (lf 114360215633956) (lf 110512261177481)) (node (lf 10994520700901422022666) (lf 6346391609265000529936) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5167996939) (lf 9371900847131911159852) (lf 5167996939) (lf 5167996939)) (node (lf 110016382146554406048989228) (lf 7010528434717234380808) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026940559) (lf 734173610343907344) (lf 1153022671085568042) (lf 14026940559)) (node (lf 62125695639569) (lf 7084261376612771282968) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990867) (lf 7600977398250670227520) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 140751448162318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007049) (lf 1080953531370700830) (lf 882803388063383602) (lf 119309428007049)) (node (lf 3825655849) (lf 756691602441043998) (lf 3825655849) (lf 3825655849)) (node (lf 614427) (lf 122607895838776) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 855774099891798052) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 140753461575790) (lf 10000343173)) (node (lf 26940786663461) (lf 1080969474624847936) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 7822284270745919422504) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 127558315802728) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3391835) (lf 8781713118765142343716) (lf 13624500363)) (node (lf 59927477755949) (lf 8264898028930557345808) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980293) (lf 1080969471201902646) (lf 13758980293) (lf 13758980293)) (node (lf 69826438324303) (lf 936849886690082824) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 1008895936393117712) (lf 1071971071932874794) (lf 3422724115)) (node (lf 16174686353) (lf 774702702684110872) (lf 16174686353) (lf 16174686353)) (node (lf 729111) (lf 8265069196502723313736) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 7010501419716539875348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319067) (lf 94568939175980) (lf 114361557811256) (lf 1319067)) (node (lf 33539064487979) (lf 9371720695450234617886) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1004403882979688484) (lf 794719) (lf 794719)) (node (lf 141304358985975) (lf 801734202898137130) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4765048839) (lf 3178801) (lf 7231889378995314442276) (lf 4765048839)) (node (lf 31339370061833) (lf 1008918477656555596) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 864785690750533676) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 801728703729385480) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 43431850270731) (lf 3342697) (lf 8560118003799113007142) (lf 43431850270731)) (node (lf 16040468651) (lf 1080943082922754064) (lf 16040468651) (lf 16040468651)) (node (lf 131405532717199) (lf 1080980466318344246) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 1044949471886901256) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408773) (lf 900809545872900120) (lf 1153022671488221232) (lf 14295408773)) (node (lf 133052920774802) (lf 1080947480969265176) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728663) (lf 950349690455752712) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 8560081965106489327636) (lf 2023667) (lf 2023667))) (node (node (lf 8191210140627843072142) (lf 1080958479508570156) (lf 1098982770468175932) (lf 8191210140627843072142)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345375905) (lf 1004399485335765034) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249067201) (lf 1044931881311469616) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 7010564478907416199204) (lf 40133852274697)) (node (lf 97318121808009) (lf 1144037461594194016) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 7527136367765052981292) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 7231862342004387381256) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 3391859) (lf 792726996932493354) (lf 113810124955787)) (node (lf 16040583311) (lf 7600959357463881646096) (lf 16040583311) (lf 16040583311)) (node (lf 114912724066449) (lf 1080976068271767610) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107217) (lf 738668408241160206) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988180) (lf 89620801306654) (lf 1062963873080770608) (lf 10330573028832560988180)) (node (lf 7852204069) (lf 7527172385566955733016) (lf 7852204069) (lf 7852204069)) (node (lf 14564368585) (lf 1098994317085540366) (lf 14564368585) (lf 14564368585)) (node (lf 17248887001) (lf 1153022669609173012) (lf 17248887001) (lf 17248887001))) (node (node (lf 106113677861009) (lf 123156241842230) (lf 140753058463804) (lf 106113677861009)) (node (lf 11806208975238779568176) (lf 8265096195010743402526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 122609506582576) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 882806692772347960) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 1098979474886524984) (lf 548871)) (node (lf 319523) (lf 139651063988278) (lf 140753863868476) (lf 319523)) (node (lf 106115691389105) (lf 9372026940224896368670) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 1098994319367241776) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 9002812838871671652388) (lf 79791760605869319544422404)) (node (lf 101716705222793) (lf 6346364587667236257808) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035209) (lf 9371810775139363586092) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 1153011673687425032) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892837519) (lf 3416479) (lf 8707655929791062081578) (lf 13892837519)) (node (lf 1071961176731336846) (lf 9371864802941729341456) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085524113) (lf 1144027563506122810) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363537) (lf 8707628892800135020558) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094462613) (lf 878307491057238046) (lf 1153049059767681072) (lf 101715094462613)) (node (lf 7852040213) (lf 7600977376260437671960) (lf 7852040213) (lf 7852040213)) (node (lf 15101272217) (lf 116008409333780) (lf 15101272217) (lf 15101272217)) (node (lf 1153056760913395896) (lf 1062930883168141332) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1335443) (lf 3375385) (lf 1098986071956291652) (lf 1335443)) (node (lf 1026915284114751620) (lf 900825489529700416) (lf 140753059315816) (lf 1026915284114751620)) (node (lf 565315) (lf 1080956277062287400) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 129756532932668) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3539279) (lf 140748494700580) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 7600770206279531741200) (lf 15772000427) (lf 15772000427)) (node (lf 13893197963) (lf 109955995090998) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 792708305234821128) (lf 15906726061) (lf 15906726061))) (node (node (lf 114910844559503) (lf 89619861782544) (lf 1062942977796046890) (lf 114910844559503)) (node (lf 11216124835161333661712) (lf 8264852997332330070040) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762089264516544363790356) (lf 7822347334334842257472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107209818288) (lf 828750302298963988) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7969822190145161576584) (lf 92369915920424) (lf 140749434224690) (lf 7969822190145161576584)) (node (lf 4362543145) (lf 8264898036627138740254) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 127557510103144) (lf 1826971) (lf 1826971)) (node (lf 140754267570412) (lf 140748495519780) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1613957) (lf 3162407) (lf 6789149506826970382372) (lf 1613957)) (node (lf 26940786663433) (lf 918844288233209928) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 7600959370658021179432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 6272532570977943535624) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187973) (lf 3473761) (lf 765703200144965670) (lf 1187973)) (node (lf 11611234469) (lf 7084324422609508073488) (lf 11611234469) (lf 11611234469)) (node (lf 15906480325) (lf 1080973869248479286) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735787) (lf 114358336585736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 734173610880778264) (lf 1153051258388316202) (lf 1220629)) (node (lf 132504104607913) (lf 7822194189957278826520) (lf 132504104607913) (lf 132504104607913)) (node (lf 974919) (lf 9371954905720602493000) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 6494019607249497178132) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960965571011592206) (lf 864785697394393132) (lf 140749836877880) (lf 10551960965571011592206)) (node (lf 94905178124557991190806554) (lf 954849988058726430) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 122609506484260) (lf 1827023) (lf 1827023)) (node (lf 9445881521099734106334) (lf 1044928582776586282) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 6567833613938326896676) (lf 10134610055)) (node (lf 97318121824421) (lf 954876381639639118) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460469257547055112) (lf 1008900880973873196) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257833) (lf 114359947821064) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789794823) (lf 3342701) (lf 1044926379994873894) (lf 43432789794823)) (node (lf 16040583345) (lf 954842291477364752) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092016033906830) (lf 927847081589604410) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 6567707501054132387854) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 954852741401444376) (lf 1062946276330930224) (lf 3691241495)) (node (lf 7852204083) (lf 927825091356999704) (lf 7852204083) (lf 7852204083)) (node (lf 1630359) (lf 1004403881100640264) (lf 1630359) (lf 1630359)) (node (lf 17249001717) (lf 801722101559345172) (lf 17249001717) (lf 17249001717))) (node (node (lf 15100813471) (lf 13086703670) (lf 1071964470836232252) (lf 15100813471)) (node (lf 12953575583) (lf 8855301933377975222302) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 116012436766762) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 828760198708920370) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 13959954492) (lf 1106053)) (node (lf 1368227) (lf 109964249595962) (lf 1062963874020294718) (lf 1368227)) (node (lf 141300197744817) (lf 7527046293573482151976) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315726437) (lf 140751649783858) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325703) (lf 3375433) (lf 8560118002699601379364) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 7379382255796850196496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560226109437932765320) (lf 7600977387255553949740) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 747672308961034248) (lf 16040943787) (lf 16040943787))) (node (node (lf 149534722342920) (lf 3441023) (lf 801734196187250730) (lf 149534722342920)) (node (lf 26941055115281) (lf 9371900831738748370960) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855378520966094717072) (lf 1080987063388209210) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 882783596854083598) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88520954912905) (lf 927848736225869854) (lf 828760191998033970) (lf 88520954912905)) (node (lf 34638307581975) (lf 8265069170114444247064) (lf 34638307581975) (lf 34638307581975)) (node (lf 761931) (lf 116009483894820) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 9003074038853966594068) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 130855843659886) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 927847087293972544) (lf 140753864622196) (lf 10847144904496058220550)) (node (lf 1613893) (lf 927833887450021928) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 17180549180) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3473749) (lf 1044949473765949476) (lf 2885804043)) (node (lf 33538393350187) (lf 9371657637358869921808) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285601153092) (lf 131948912001078) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177901) (lf 8560081958509419560968) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 864780748316999696) (lf 7231979454286396899370) (lf 11879587985)) (node (lf 11879686289) (lf 7084306412609045069848) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109380) (lf 8265096213702441074752) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852679219) (lf 1062937482922655764) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080595979) (lf 864783498371137576) (lf 1062963873214988338) (lf 2080595979)) (node (lf 106115288604825) (lf 7084324430306089467934) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056395) (lf 1004393987374891044) (lf 2056395) (lf 2056395)) (node (lf 17181868268) (lf 91270203015206) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 1105927) (lf 3326247) (lf 8560036937906308562980) (lf 1105927)) (node (lf 57727112241161) (lf 1008916278633300040) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 8265060171711282511912) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 6493920521460625080328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1417349) (lf 3162467) (lf 936845490656772134) (lf 1417349)) (node (lf 130304007577765) (lf 9371720687753653223440) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322848423038629232654) (lf 1008918473160097846) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194343) (lf 1098953083654209544) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704458261) (lf 878296495538143256) (lf 8707664940288851722288) (lf 5704458261)) (node (lf 1466419) (lf 83566776467480) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 9371954907919625748556) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 8707628896098669903892) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 900827139401121836) (lf 1062963873617641528) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 864777994169171998) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1062972118612672548) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 140748898172970) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 936845490522554404) (lf 13356032135)) (node (lf 101716705222823) (lf 1008922877850550356) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595147973) (lf 918828887084318764) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241449) (lf 6125057697579801018376) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 140748628918310) (lf 9961593097067773902854)) (node (lf 16040419495) (lf 7379562399781945344016) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573321) (lf 1144019866924613690) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 801728704132038670) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546515) (lf 1080971123154092056) (lf 8560145030894435418160) (lf 10671546515)) (node (lf 3422855189) (lf 1143997876692008984) (lf 3422855189) (lf 3422855189)) (node (lf 6510288981) (lf 1044957718224109576) (lf 6510288981) (lf 6510288981)) (node (lf 17249001657) (lf 9002812830075578630164) (lf 17249001657) (lf 17249001657))) (node (node (lf 106113677910161) (lf 112161125400630) (lf 129756331606076) (lf 106113677910161)) (node (lf 139650863194270) (lf 8265042151815214858270) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925349) (lf 140751649718314) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 114361155977266) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 134151156957244) (lf 1597573)) (node (lf 3020234789) (lf 116559171977274) (lf 8781695118660283990078) (lf 3020234789)) (node (lf 141300197695649) (lf 9371720700947792756776) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315693637) (lf 1062965522885083192) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 3375437) (lf 1153022670682914852) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 8855121781696298680336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663051) (lf 9371873825534146887724) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1153012773199069192) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 13086670883) (lf 828755793951522858) (lf 9731956873)) (node (lf 62125695672337) (lf 6346391613663047041048) (lf 62125695672337) (lf 62125695672337)) (node (lf 696403) (lf 7822320312737077985344) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 140747018305550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349897) (lf 1008895937332641822) (lf 9002839868166017318962) (lf 101715631349897)) (node (lf 93696104730989123407757334) (lf 9371954879332323426328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007699) (lf 116010423418930) (lf 1007699) (lf 1007699)) (node (lf 2056435) (lf 801730904363253796) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 1099005863165591656) (lf 4630683653)) (node (lf 15503515783) (lf 1008911880586788928) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115943859833552900) (lf 7379562412976084877352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 116012436930622) (lf 7047274535) (lf 7047274535))) (node (node (lf 1400971) (lf 3424599) (lf 140751448342564) (lf 1400971)) (node (lf 59927477723179) (lf 7084306408210998558736) (lf 59927477723179) (lf 59927477723179)) (node (lf 1495254456089550916) (lf 927847081589604406) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 8855504637150434525356) (lf 936846588155150344) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114910844559497) (lf 927831143100301328) (lf 936856486041649194) (lf 114910844559497)) (node (lf 16174686377) (lf 8264898033328603856920) (lf 16174686377) (lf 16174686377)) (node (lf 729171) (lf 9371954901322555981888) (lf 729171) (lf 729171)) (node (lf 16443662515) (lf 6567779561946705330196) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 1008913530189774888) (lf 1153055656971763762) (lf 1269899)) (node (lf 105565532782744) (lf 7822194193255813709854) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510321749) (lf 1004399484933111844) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 1098969579281874982) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 6789167521225479897124) (lf 4764803079)) (node (lf 31338833158153) (lf 1144024269602144328) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 8855446054063609479208) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040680) (lf 747685508200841224) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918828891648376964) (lf 3211625) (lf 801731997163995174) (lf 918828891648376964)) (node (lf 11879669927) (lf 918813493921497104) (lf 11879669927) (lf 11879669927)) (node (lf 131405666967755) (lf 1080977167783411766) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 8707718961494147710984) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268876933) (lf 107212584730648) (lf 936849889374437424) (lf 10268876933)) (node (lf 12013813906) (lf 927825091356966936) (lf 12013813906) (lf 12013813906)) (node (lf 1777815) (lf 9372026969911710318676) (lf 1777815) (lf 1777815)) (node (lf 8523800679) (lf 6789194534027151147028) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191075032088930599054) (lf 954870334929666092) (lf 114361960480828) (lf 8191075032088930599054)) (node (lf 69823350956091) (lf 1008893184392511518) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818520) (lf 116009617293350) (lf 193520556818520) (lf 193520556818520)) (node (lf 17249067201) (lf 855780696961564720) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 40133315338247) (lf 3375425) (lf 1153018272636338212) (lf 40133315338247)) (node (lf 128105521160359) (lf 1144030866671910996) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 1080958476085575724) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 6789140484234552836104) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671497359) (lf 3482023) (lf 140751448358950) (lf 10671497359)) (node (lf 12819161231) (lf 8265006115321614434320) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595473) (lf 1080973869248479290) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792527921200) (lf 114359947870222) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 31337759285257) (lf 878294296917508126) (lf 936856486444302384) (lf 31337759285257)) (node (lf 4094107669) (lf 8265006119719660945432) (lf 4094107669) (lf 4094107669)) (node (lf 6510288921) (lf 116008006680590) (lf 6510288921) (lf 6510288921)) (node (lf 17248985273) (lf 936849887495389204) (lf 17248985273) (lf 17248985273))) (node (node (lf 12953329809) (lf 116559171977270) (lf 1062977062656868412) (lf 12953329809)) (node (lf 35738356228145) (lf 8855355976573503766558) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 122607358148656) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 140749435043890) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 1071961175657136190) (lf 1597575)) (node (lf 774711505958748292) (lf 131952334995514) (lf 140751448604740) (lf 774711505958748292)) (node (lf 1153027620231053472) (lf 918826688061030440) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906709733) (lf 14161674300) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3408207) (lf 1044925280483246116) (lf 110512261243017)) (node (lf 10994736881380184383522) (lf 711647909585862672) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302214667) (lf 8855446056262632734764) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 936842190108573704) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417992841) (lf 878288798419763216) (lf 855777391849996330) (lf 88520417992841)) (node (lf 62126769446929) (lf 7379409281792660979736) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 7822338327135587500096) (lf 1728659) (lf 1728659)) (node (lf 141303419117745) (lf 738678309751390228) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6789122479188201341064) (lf 1080971123556745246) (lf 114361155158066) (lf 6789122479188201341064)) (node (lf 3825655833) (lf 756691602709479454) (lf 3825655833) (lf 3825655833)) (node (lf 1007643) (lf 14161281084) (lf 1007643) (lf 1007643)) (node (lf 17249034485) (lf 114360216453156) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 140753864228980) (lf 11074084997)) (node (lf 31338833174565) (lf 1080969471201927232) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 8265006128515753967656) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 130856850686062) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187979) (lf 3318163) (lf 9003074047650059616292) (lf 1187979)) (node (lf 59927477723173) (lf 8855193839290336739344) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480331) (lf 1144019866924613686) (lf 15906480331) (lf 15906480331)) (node (lf 69826438291535) (lf 8560117987306438590472) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 140751448391722) (lf 10134659219)) (node (lf 106114751766697) (lf 7084324427007554584600) (lf 106114751766697) (lf 106114751766697)) (node (lf 680007) (lf 8855365006862502707272) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 936838892378947604) (lf 2007157) (lf 2007157))) (node (node (lf 1269909) (lf 107213926875180) (lf 1044936275599523896) (lf 1269909)) (node (lf 34638576115755) (lf 86865311350814) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 116009483075620) (lf 778319) (lf 778319)) (node (lf 141304358985967) (lf 828755800662409258) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 936842191987621924) (lf 9597689991)) (node (lf 57728186064937) (lf 1008918479804039244) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 900814488306368556) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960214593576) (lf 828750301493657608) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 17043571204103) (lf 3178861) (lf 1153022670817132582) (lf 17043571204103)) (node (lf 12819243175) (lf 1143993478645465104) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297862) (lf 1080987063388209206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 1062963870396416008) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 900827138058944536) (lf 855780690384879664) (lf 954846693886673028)) (node (lf 133052920774802) (lf 1143997876691976216) (lf 133052920774802) (lf 133052920774802)) (node (lf 1827015) (lf 1004392885984198664) (lf 1827015) (lf 1827015)) (node (lf 2089207) (lf 8707655917696434176020) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140077751713934) (lf 1080971124496269356) (lf 140750239547452) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 7527136360068471586846) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564909264) (lf 950357389318963242) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358904033) (lf 1062946279820984368) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 936846590034198564) (lf 40134926016521)) (node (lf 128104984289445) (lf 1144037463741677664) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502109321) (lf 7600923344060025405484) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 936838891573641224) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706443) (lf 3252619) (lf 7010555475006696325162) (lf 13892706443)) (node (lf 855780697633505422) (lf 7822320286348798918672) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132506252353741) (lf 1144026463994478650) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107185) (lf 8707601871202370748430) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252196339615170568) (lf 107212987351070) (lf 1071971072335527984) (lf 84628054252196339615170568)) (node (lf 7852204053) (lf 7600959361861928157208) (lf 7852204053) (lf 7852204053)) (node (lf 1777877) (lf 950349691261059092) (lf 1777877) (lf 1777877)) (node (lf 17248886969) (lf 855765297222090772) (lf 17248886969) (lf 17248886969))) (node (node (lf 123708011454617) (lf 123158389325878) (lf 1071986461069115452) (lf 123708011454617)) (node (lf 1441187619047702584) (lf 8855392005370522796062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1044951123838697520) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 114361558630456) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c32990c44f09254c7e2b993178a2e16dc98b531d8b860f540d881c8a62f053c98b47f18fe2178a98dc46b112322ac4838890915b240445653198a2e15bc98bc52924e2492298ac52902fa4c4e455890710514c460e4854b0f694c3e455890710614c362c292fea61705ac0d153098ebe1724330860b0f3a1b1c3e3530781c6044a982c5190e9e1a2c30553038e8a1d2c3055301919620da97fc7e30bc54bf61ff92fb905e4be64858876895312a42da529f8b8a4a7a10cc03904314bde2be8530a5eb10e42984847908e240c404464d8c9a192c2b5406f841e193403752f38c3e1ada978c689016e0b2c154422d871218e41164ebd9d7a001c73f83751d8d0d7e109873906be08e2953c213254d4bbe33f92c4a5db019c2b5528d8aa6155494652c5815e0a82116c205047e08b2949c007258a4a4a975d2c710754afe10992be911722fc44552e9a55620ea1aec21306b94b9e25f85b4a5cb1144249426f84de08e296fc4bd0b694b7633e869ea5b70b0c15452ad88a600aa954c4270a4610d293ec21306bf006c1af523b8cfe48ea037c06f04711e36025927c8f0b1e142aa878ca47b218446cc8ff11b13b8642b87fd25391fce3f9800c8fef1fdc0064ed98dda195a194d2af0651112621484c708913b4e213861b0a4610da75bc4bb0b6920b60c08807900e20b2112c20d0c4a0892749c62b1ca7083411248e780d615aa425c42908910d56037856a844f18bc110c20d0441001e425820d11ce001c7698ebc800f239c10680070c5e089c0098049257e394c9758eb6800f083477092ad05063b7430882691d2618dc473823b2552001c106835506a20dcc7298049044e18ac3188edf1db2109c91e8e9f0cfa08b42f58849120a234291ed23d041a02dc15452a1841a4a82473c20d11ce4ab675b8ec706b20d5c39b81411dc20e1472948e7858e3a7c9548007077a3b1a350c6a11007200c47352ab9206211a954c20d040e082c7498eb7109609a475e8ec706ee0de47298ee1254f050495f4ed3a55a394c02492a890a708341558852800f001c425c35310963b82725c20d009a18c41124855841a214e022821e90970834763836d070a3adc7298049028208941aec5f106b90d4e106862f008a0892003c8531d6e001c9738ebc800f214c75b884b000e0b241a947f5908e1fd446f869a86a74aac75682831dba3b7c377860f04d23a4c31b823b06a608b43fcd2a7108d0d4e9558ead05063b7476f86ef0c1e09a4749863704760e3476992a50fea211c178822f00b2392a003c84b25ca0a0c76e82691d2618dc4298eb704763a7c96e92db06a621543fc8849045e001c96f8edf0c1e4ba296fc8531d6e3b1c1b692de9097214c75b884b0092394c975c36b1d8d212e4298eb7041a089c3178ee106da3b1a3fec7fd10954ba6971867d10b6234e2f5880311a54b9615592ab1d5a083402282270c564b9476f52e786c23b1a972c2bd1d8d4b8e33e829ea5c31a1434385b4a5b70aac96d485390a6394c0a0820d06ad4b7674f82ab04764b72959c73b0f594ac619192af908e240c42e485390a63a7c16392ada5664b42429c8532562497e10692ac90a74aac75682ab255e3af41418edd25c23b7c33e860f0dde0a7c42987f511be497a970cec7070a4b7e77087a51dc54b7613482831d263b7431b822d10921fe442a92db853e19f41698edea5b3212496bc90510a94b5631792d1841a4b42969c20d044d4b460228226a59f10a4026863108894b36214804d0c62111a965c20704594b26106862504414b1e4818852a58b070473352ab859a083495552a9844e18bc95452c38036114c0af858b09254b062be8532911323fc44452bf8e6e0d7295ec27b2577083410f52b9841a01343188222a56f238c41fc8ff107d4ad634880bd05514aae9558e53255e3af413d8221256718bc958cee1070a3b1a957c3771d8d4ab6317873706ba004c11352ab8092087c113827b0c5e3af4954cee106f23b1a953c7f5254b235432b52a390a6240c46f52a186ae0d6400985f1044d4a7e2bd85e0a53b082402c822ea537206494cc90b105d4a5e31487a6a52b15344198901116d4a4e73f8ec70702394a948c213036a0d72947c0550c6e08ba946c5c50bb617643e385af09bd03ce0799284a517092411e8e80a51317142c292878fda178a942c1b303ad4a0e103820504124102940c68b0dc949fe92d81df092b06ec015448f892a154c247527d885214b43168448a4f7083431882268d171a3434585b4a4f312942da868b09cd49de2c581a4a4eb06d40db802aa4e7162c0d352719186197e48388aa8cbb197c2f3865c914b12642584805894e139a2a2c59f0b3a152c2a485450f6a1aec48984cd100a2292937c54b0a8a1ed2936c5c7089e128427484e0a4d7113c27252698b8a13e42ef526789421322932c18124c720bc4858826a4c31ed40d4c8371196244a0cfc1a90aae067a92fc67d0d35497631a867f0d89496e0b781b903bd4966065925781921ada92ac6a50d62182a929c6a70d66182a928c39b07a60d441ca417f82ca053c0bf524f813e1242926c1e1248d492e1ec9244a49316f42b785b70ba5491e0d981d8a48b059c0e452438b7a15dc2eb52418b7248fe2de85cf8aee173a05ac0b5017216d291ec6030bde0124113523b84120eec14f523982820d6a91bc2050431) (ReplayFast.packedGroup 6 0x4fba9fac17d27e74e2c43d45338a3214ca9ccc51927314bd628c92f4a7e323344408404a7df1f4c36987ca91eb23dc47a53ed8d5a1e9a9f5c7610cc21e0a9f4c43d0a5d4f9e2e487d10ebe1f22866c7af27c61e1a299c74d0a653aa675490cd048241b2432c86512164f9643b8402a7c71aa43519324a7c31aec37a53df8fc24d0a97ec5c325f94f761ea816327b70ffc97d931ca7b30d348b653d787c649862e09260a65f170499753d58fd20cec20d53d3894216d29e8c0d9021d4f3e0b19314a4c349840e453678b921f5c9b353cd83924f2e97d8402a7934be420053c7812a023401553c58fd20d2c21153c383624f02960c51925814f061ca83c510ce21be483886ea77f145c2188524a77b00ec06b53bb921621929c4c6d90ec51d9648588b30a991d8e3b187650c154df69a98402a67b167c99953298a3205642c08532a623171428285830bbd305e1b48f989103220c4404c139222228e47b88a2981f01f40c049a38a16179210fc9a318261f8c10f49a3843e1f944d14c0d80fa30260a7817a97370dfc0bd4b2b8a324e224d1c9a318112ac603e92929347268c606937d182e0f6c9888b9b03c607845588c0f1655304603e8e66981702d401549a393462e6c606937d182e0f749dd49a5817e4caa4d1c1b3181a4df460b8c0913462cac1d1933d0f26302a4d1c5cb1822268c4d2858d02d6068c0d3928502a6055c02f8c1581f600aa10fcc09182a087c0f28b9b2662304c9be9329182d4d663cb87a8982b30349ac8c130b8a16142f181e7181230545cd5359981a302c9be8c1707ae4d645cd93bba62230229acd35903c607845588b2b1812303e1d18c0ea6b330449ac9008a77313fc2ef537780fa05ea2e8c5750ba123264858909268120be43b887f1216232c41788c926ee07229dbc5cf02c623340e48839910620e29dacff9202e0df47cd4c1198221f946089331182630249be8c17043e07945cd932987ca4c4210fd329043e16cc3d4421f9812268c0e18c0b2706010c1a891a7236e087c9d9c38321114ec641993ad872a21a64808868a75705f49d4c8c52717240441553258ec21d743055311a6fa305c2e0932927524ccc48489131216232c46088372716164c9224c11981a30445cd839926fa305c1ee93ab18160ffc3c981b110ee242c9884c15a6fa305c60581a98f264e5c0d4933298233044606839903ce078c0f08c1315622cac6048c0fa6fa305c1ed93ad08060c7c60a87e126fa305c99487af0f521ab43c78c0f26824d1c92052fda5fa0722926c54d104e242c4594c11981a30445cd924d26494ebe43b887f1216232c41788c90392164c2e953a9a6fa305c2e093290b3e16449229361271549369be8c1707ba0e6460493ad275d30466068c11275249343f18c12a6b7242418f890b26b530462e5839926fa305c2e085570ada15fc2c292471822304c1e885b70ba62324465887f275f0ffc9d5c3c918154cb61ed932d26814be697c8908a6b721dc1fe524d876e30349d485cb073205ac9268c0907a24eac558935b275b4df460b932910ee21fc48588cb121223249a0859127154eae2e5816b01ee4a129d4c5cb2752178c60953a9836630341cc937d182e4ea45958c0b0f26302499ec57726fa305c0b293411212242c413933d02f94ea6606937d182e172c1cc85c102d6493460483d10eb2302c3c983c9265d4e9e2e483eb248d4d869b0882ea74b15dc2de81b124c607229d1c79d0f36182a9d0c51d0f361cf29cfc7dd0ebe17241f49366a73b20dc9a88400a73714642995399887214ba9c5c5bd2492174c608856d0aee14649c5539782ce4c727fdcffb07f23f5a9cac5190a5d4e4e3ca87a8a723232c464538f83f24c329c6c75f26d717243ca936aa7172cac9c4c1590a654e1e0fc85e2a70b1a0c37c92f2a70705041ab5263a4c605f29c0c16326394c362e4930c8157114c2b540a98152003c055537f8f2a17241f687c8a61319a4984537da6524dee3ca93798fa21ea29bbc53d0ba54dd632883990f154dce1a891a6a6e31b6436f860aa6df145c9b6c14f0a514dae36987c6a6c71f643af85c90e8a1d2c3ca9362a6d31d7c2e487dd07d64d9e3ca87c8a6cb0d448cd53638f8e4cfe36386cb0c154cee2c681a2a6534ca460b875f0b92268c4d287950fa21eac3e386830dbe4c0a994c73f18161e4c3a68c1126764ca499f8b9b07c606c4991936318254cfe3a68c110e7e302c99d93290b9606cc99f535f873e0e5299dd35f1736079c99d8c12a6bf1e4c2e083e303624d7c60985b726c715bc9aec5c126b94d8648588c0a6bf07ec9a78c0d269a2caa988c5c126214d762e988c112164c464178909262103ce0b880f281e306ec07881d6a6b7100c3f0831f18294d661cd8c08a69b0ea49a653158ae6145c98a5357a4924d561ff935391924d46465887ea69f17140fa930ca69b145c2b98163029e05f441388291216241c41788ab0392164c294534b8e7e4c7a9a4c5890ce21e2a998c5c50b0a4cc29a3c8c1268b242c48453438d5a1eaa9a0c5c10eb20f6c3da533b8b6e4cec0f08b2aa67f4c346099319267b051c0e1533b829e4c6299cc8c124914cde0ac81c2a66b06041bb817aa66717043ac83e50f694cc60fd87f0a65f1ed4996c909121621dc1ff532b82ae054c01553298b6e4c92993c5c50bc54c9660993238b8a)) (q (ReplayFast.packedGroup 6 0x49fe01e80410a6149ee032856aa4f31ecc3ac8c5ca19f37f48674acd8e8e4c12485c5bf2885241e28c941a920b16f49d7482f8b7a20ba481c00f258524062e5927e91ff1f6498448fd8b6e4c6247bc5c3269923c62e3927891db011493d417f8ae605fa474c385289523861868acc8433187410c48dd84224b6a468c2072589233e123928a9197093c947488384124b8a0e5c5c3039508ae103822a8baf16f42eb422f840e08ba118c20704610a8610482a0853b082414e429f84120a7a151c209054510ce2138432886b109c21a4437884e10da267c5bf099d14a628b85288a4b145c29245d58b7a17523dac5c10f69073e2e181ce838f170c0e341cd8b8607323dbc5c10f6d1ece2e087b28f7717043dd44d58b7e1352269c5bf09a513362df84cc89a316fc2684873910621ca428c88310a122d646588b49043232c41047fb91fe1fea45cc90511711fde48287f6910f2414443483d920a20f245fc90511c1226e47b889a903f23dc40f48b7920222da398c9070e61168648385a09133241c44c486d921621b243ac87511e122f643a88dc911b21d44464817917e205a406c8bf1019209647688248bd7240c2f547f392061fca45dc90311d1204648188108e6323f439845eb919e17aa45cc8d10bd5168645e85a08a9b22e42a648b7916e153245ac8bb0a99200645a854c801b200400647fb8ff600329c3c79303624f5a2e8c5bd0ba14e0e0b381c98b86072297fc57d27314bde0d981e103b305ac0ec47b98b821ee2925c5c324954bc62c59428a4d713c493552ef84264e0a3f8c51925ed192e2e287f086bf192c1af4ed3806e3b4a942c20925dd03ce2e580f29cff172c94248058b8e2012220c4290881111e21484468e7b147439e41458a3e0512111c20d044508e610782388bcb17142f245e18b8a17822efc5c50bbd14d628c85348a63146429844ab885a12aa221c42908851116214844489c3171c270445b8856116a154c2110551138e2e384e289bf171c26f44e58b8e1392273c5c709cd1f3e2e487ce8f8f17243e347cb8b921f2a003c0071cfd0d6e109835a86af084c1ab435984260d6291cc213247107762e581dca48f172c92341d78b96075a0ecc5cb03b1076e2e581da8f9317243e447cd8b921f3295ac79527cd49a610892f0a4b7084495a50098b0649a2785c5cb24b535ce0f880c7017e20ae015932b02d20682137c58d0ca2098c127825b04c2123c24992b908a61144846906f04de41322f1c5e31055268e2e281f9134522760f394650301178e2e28b3f043e16142f187ed27724a249c393110bbe31f40f38ac718f602a427a8baf00f615e46b98c7f02c6113424c80e3099e2274485888f1032209c234811304be06022f1cc850b0a171459f821f11262b1c1a6807b063a1f8c2f193fd0bbe3acc0f384ef175e31fc0718f0b00be02840088108912716140fc92fe90570edc59f8893105514be2bf852e90572cfc10f83ab1055077e2e581de9057320c59f821f158e01ec2bb9243118a240441594450301224e641821f28c231ec0408893190a0eac3f0900902523b02a32c163175d224e04085770b7a194c2eb88c51202224c41584690a920eac0c05463a88a05f2a2fc16328bd5186641821f28c232041d585890aee490c29988cd100e5162a30c589190615dc10f9249118a24044158c5d074a0594a0f817ca8bf053c0be545d8862119aa2cc9c71396051c0ae815502fa05840b18baf0b96078c0799458a887071c2ce84ce9167113c27984929157230c48388ab1182242c45985170a4a153439f875928861e0a9f6c1650b9f15dc2de81812752173a416c577105a4922297c5190e9a14cc297878327d60574311943727da1112416c82d11994e960b193a4a83f051c0a7941ea8b716243f086710f054db62bb873f0e9a320428b85b726d95166078802aa8af00ec0505455819631f29f4c5190ea24fa2a29c1c302ba0554a2754518d461d8aa27c0bf005551362e3844f0ad5512e1bf838721155126127904881e3172c078447788ee15aaa23c5231c0d51160b28c5ca8871f6464353b98b8a4ee2a20c6250cf1119644884648ba716f42e9543f89d61322378c7830f4e194434986f0a87b170c0b181c8a8774be420152ff8b8a4bfaa1cc877080150de3cc87970c1550d62d987aca86724044495431a75205e2a17c3b7238d50b630593030eba1e0aa15c6a928554d46415890110f60ffa41bc83726a20feaa15c6a30c1550a60b581e901360682935c6d524d54dae3e9936aa7df1e541f693eea50f171494349099216170448487b4a71b1f849c650cf9bf6433ca13c06f0ad550963c985c107c21d643da542387c64d769ae94218a7a14ec930541f8a663202a0ec6930f5549ae2e5810724d5149e28b8526a83714bc9cc843d0d6d4f362e193cca83316a42b554178d061d8aa0ac44d08d1504e0a394118afe14caa07c3a10636100aa06c75f0f0d43363f090cca81701cc04d8ac7063a044a922c5c32806491464383d127cd50269368c7e8fff003445f87fea76f170c9db540782c605f2a02c23d1fa5500e2e183e5248950062b381a0a7ff0454411c88310454ff610f80a903063aca40ed38b10394fee485889c959b0c6c18c8acc830701ec03f8b4082f3060c29e8178a7f31f9c98853f78ebe1f449b193a18f064e8498453ef8b92) (q (ReplayFast.packedGroup 6 0x16e40b2839f2756174a073cc81190603945638b3f0b6e174c462938b0bc631ec03e80e728d94c661f1943c8bc7320c2db85d311824d14461865f167e178c9b68677263251fc3c2547da8fa321aa46c0470889510e2e081650eb222d448987b2a7c71b5426f52db899a304c3d952c5a4fe0a62450d38b114149e60818e7e913b02cc06b45d9889a038c2ec88a08d17510c29445d9a86611a2297d2c5291a22744e389cb0bb23204a4893e30a5d176644e868b24f2320c27f85d90b7631f22ecc89d0bc619cc28b8b3f258a31ec2bc948d0d16039456385d909ea079c96d8c7f175e1d4c2df844d01c6058ca4952c5913a1a2c2828c83291a1624962548d8fc22272a45c04101452276a4581e71139511633b866f08894b6e59f94452959227696d868b291617642ee889d19021d349ca948d0f51227659f8baf02c64b6c63e948b0b7652cc63d8431113a1d4c3af8c5d190e31aca5ec1b128d5227659f80e5158e01f42b98baf02c61a2c2ec85dd295a19442358891112a1cfc403878707322272a59d2db18fa16ec59f81630d16522c2ec85dd190a039456385e309de19dc63f94ad0932038c3af8c5d190e0f9435d94b2a5b7522c0f3868b291613e463d84eb18fe113459f857901ca2b1c03e85d9175e058c07188a127164b6aa5dc05f014552e60b194b781c6242aa5ac7c90f8e0f4435c94b3839a1344a58c8a3106902ae03380aaa95b2cfc3c5878307321cfca54c14f2629522e34580e5167e320c10185770b9606cca5685130a2a1284a5494b10aae15fc64085b70ba623049a28107291552c634594b119021d349ca84c10f5d52c659f85770bc6271c4e585b72632174c461865f26da1e143c386670cde156ca57d4370b6952b62c494a9258a320aa46c7990f5e18a435b52c58bc6271c4e58677291a1e143c193190ec232049f492c4a91b1d34a4654ab898a035aa54cc83167e15dc2eb88c1268a51fe3e8947ea94f15943c554a5885e194424854a38b3a12c2989d31302f152862cd87b2a93f167c3da549d816a035aa4dd299268a526699e94028d1751dc345540981b2038ca0454978af6177aa4ac67b0c1e196434e88bf11ad224623588910a49524e45b88a1906622844854c098ae63022a48c7e1291f1d343d752798bc61f843399278939315fca08874d028e4e540bd842f138b1524233468b8d1632040e094108d17039456389c5167e31ec03e8c830b6e1744466882327a223149c585771392320c2db80e5138a31ec2e888c1268a080c0d9948a89bb1a2c26e84aaa91752040ef49c59906178c4e389cb0cee27143f0948b291b49e4640548b8fc216249f4874d28f74fac962d4370f5149e659f85770b6e4c642e987851186197c9b649c58b12178c33b8b3f190615dc64289c518fa16e42e988c3118a22649c592c5291231724e2cc8301ca16242f1867704062cfc2bb9487190216dc98c85d31182230c9fd865f28f6321c93c80d9138a041c2178c7f0916516422584d2a4f323049a293fb0b12178c33b926d18fe516493c859b099a112c245842f138952260b2839f03014b162f18073258a124c217844f114a31faa43c57f03824bd2a42c44d099d2716461865f138a2cfaa41c6571172235a4e4c16113920602a40c3ed28ff321c62e947da84a31aaa3dc5890ebe1e2439f936ea8f316143f685dea8ef16143f185dea8eb1b542715271a4e21492459c09d116551ce9a385d29167162433b88b2a8e310c429384af113622baa2cc6bb2836321a961c5270cbe230c2e944658b7610c4232852681cb4b0c0729322a8ab05bc01552c3990651d4961541b87da4ad2961cb3f2836490c462938b0aee03949618073024651c40bd52c3a8aa2cfc2bb92c31902490c462938b13925162a2ad41b025a51cc961d2c3167e15dc2f185b70ba6230c32f85290a4e1cfc217947718f610c4a2a54778b1219dc9a6d34d09214b0e59f9319190231740b292c2a8eb051c0739473a8223202961c0cb258551c60b081631cfe2ebaa0dd41b13922cfaa37c62d088951b6a22817aa8370394a0d85850bc151ae3c983df24c151a62ce84cea8cf185491b54658ba649c4294541ba836320aa31c7772735506e59f857701ca3ffc98c8c812822506ca2c5319967e15dc2db814f0ba64ea498c54618f2a1f2aa25c6230889510e989817aa8531a3c154541f8302506e9c593eca7fb1e543e453ed918a175a9f3d29927af23042eb53af8f2a1f1a9ccc49909994d362b28788a61315fc3c29395273619bc9845245a48a500c3ca8c86a6332cfc1cc9462a613012c2225305a626149a971c6bb09994b1633b848e81cb04c407252c3967e31f42dc923f118a4e2c961474f87a24ad2072cb3f03f2320c2bb81e3175e058c2f180e5258a15fc0658c7d0b7248fc2e788c5271605ec0a3837b273614c4003874f0082027422252dba83e05ea962cb3f03f2320c2bb81e3175e058c64085b7247e23149c58c0881cb2cfc0fc8c830aee078c5d7816301ca175c462938b167e4b0e2bb857f167e507c0be89c9873e3172072cb3f0aee32042db923f1182230c94c93fb0cbe039463d80cb18fa10c44e2c14f0a4d039e0a78b3e81cb01cc59f81630216178c11d89c9138a11742c486771166124c2478c7f089610bc485852701ca039c0178149010a1fdc405528f889e122a945c3a527d9) (ReplayFast.packedGroup 6 0x53064358869260250264879498959703949b38acb298e0394a0494c116994d760d883e30f264d72a60cb472492079458b88c1268a4a64a72540981ca079492188c111864a649a2865f282e16dca04936ea82f32746329499176d50269c99243118e23d439f87e50f0a50243d75393a982532c99c5367a98e4e4c4ed89d926cd4e4e9c9894d129e4d9a9c9d393262e275c4ea936787d22ebc3ca87d70f56189c9b394170f954e4e39f8baf8fae4e4a565d4c70812104c20b94dd175e2b2c65081e51772319c1f29175063a537a5d7cbaf0e7e538492488c125324d1498b8b4d03ca2c5ca72d4991675538e32f936e975f2ebca70cb47193a07949218bb718e6230494c9318975f105c2db94e1169a079458b87a9167a1e3c5d754e1a49223042db839929964a2e94594df8762087aa65d3452532532ca669499299d537620492b4a9b71f74a0654ad81c652b426854d98cee1e2a945c07b0b9e4a2c0b194d783ca2eaaa6ac1e51779534e071810ea9a3038c0e3531983624c62a67c1f7159d53360fb8ac2a99707dc0f28a9ca993094c8ae54c7a98e2d1c2bb8c98a98f15cc2b78b48959707dc565482d80f620b2a62c07b2515530e4468844a98307dc56446dd8ce61e1236bc6dd0dae182aa5fc6290889116e22d856a8207059ca5e40e581ca4c8c08154b78eb222dc48740e5820607d407254a59206071aa49d275266d52069c885d2a8ff0564a08545b8aca124a081c0e502060564a2d5475889e137aa2dd41102055166047816d034151469c885d4a19b1aa4a2844a982ae163486683b524ce1d2c2b4855b0ac21d840d39303286e023c99592750951508e2aa85690341502e35685030e554fde0238442a7db16341da926726db15a40d150cd8b1a0ed4866533d81c6072a961c44d2731499e2c68673076a1e2a922c5b70ade10c496150cf8ce60ed43c24c8781f604040154c8589da1284a3a4c83a4ea070a640c44d296d31ee2769266975f06c4a1141039906040c5d78c7a81e305ac07880f3265531fe3e8879518bb1d7c3e34baf990216dc2e888c1268a4a640728c5d175e520497b4c5d98ba32149224c6b8aa6159c0d249cb8cde182a4e3c58d076a069236fc6311095040e0818c830dbe433c07280970122026c4e3819318fd271e0728c5d1396271c2c58c6b06a24cf406b802101660d5c9fb8c8702d639fa643cc5d18d6321c1f083ef1fd54cf633887e124ea1ab427d80c30e4200ac0b481450d9e1b241ac93030e72516a867c0e5032e31fe4e389cb0ce21f843c293490e8a1d2c3b094370c161a8c3d54c7d8ad2069a563c8a3118d22ae0b581a68dbf320436f80e5028e162c2db856f138e272c33888ab092210bc96149038a92133a455c1570aca15642af845308a2516c99592750e964c0ca1b84a88dbf3204455890318fa03942c581a102d62ebc63f85090dbe2b1a481c0e5138e272c27d90cf0ce2240ca3f50cf89f631fe2c581a10ace19c424948ab81ca32040f081f1175e2b1c4558c7d0dbf15bc2db85d311824fec94c86df09e231fc24c80e3099e15240e38c85836231aa455c0e503c22ebc64084fb0dbf16dc2b785bd0ba603942c586710926123c2b2844b085e31740b388aa82073204a05810284df0f7c0d893828207320c64293ed158e03944e389cb0dbe040c04b809f012249d410f834d063a09bc5d7816b03ae433c28880fd01ad433e4e389cb01ca5164059932a84df1b7c072858b219e3172081cc830dbe4fb4072858b138e272c62e90cf175e06cc0b581d724e606841da8157257609bc28880fd02064caa867c5b70ade174c4609299268a4db499e8c868dbf32149f68ac701ca162c4e389cb0dbe2ebc2e581b302d6075c867805f012e027c10f834d063a524c23a947f018600ac28f81450ad61d741ac549381ca271c4e5945928ff030c99554599eb6317463592bb06a241bc8a6838706b21d148c050cf81ca4fb436f8baf02d606cc0eb80d9190a2b1c2c5927303420ed40a38157043e4aec18e826f09d231fca2c85b70ade174c46088c3118e4fec32f88f509a6149c37a844b294909be6428ac701ca49cc1da821f063a0d342c589c7252641bc137824122f61dc486746df8b6e15bc2e988c1119a4a649fd88230dbd51f60b6882aa817320464193ed0ade16dc2e988cd104623049a293fb253203940f08baf0b161b7c9b68c87267a3172a04c69328154cf699e9244a6db271c4e587d10f2a1d7c9b686d90f8d1b7e6428ac701ca5024a498c8728fa52cc63f84e90dbe51faa59c6bb09a613442a494ad8b3a071aa3fcac7190a03942c5947f092619dc10f834d063a460aa49d2b507a207340b38c5ca8ff4a4c5638c8501ca162c3e88c8728fa123424986770efe087c1a692b9063a455c12b906ea8fb112c2278c7f0d76134aa36c44f0a21502e32886770dee0c7410f46df813e502c10f46d98dbe1b6498153ed8196039462e858b0b6e15bc2e988c111864d1432f93ed028e14a439f936d28f94fb607281f10136162c4e389cb034205b46b9536d8fa21e543af87a70f061f1c30f931b8d061ada59fc56509cd14be2d787ac81cb03942978b3f0aee4c8c64145e3914624443dc40e58a5e4c8c07240e7886216ec98d852681cb320c07380e5158e2cfca08874d028e178c63d807d27da50cc9c589c88bc72cfc97f8c7d18ba)))) (q (q (ReplayFast.packedGroup 6 0x573e35d92e30f6614ec2a385d3158e1332971c9111226228c9c884cd0a72174a2f1c6bb25c61d642f155cd82b21604298939b0c5a031c06580bf088a026ca3e81a0ab9701043118481088957260ac8530a1bb4374847904f04963a0286ed0dd047e095c74a50dd9d7e090486e55c791ea231aab2c34b2ac956d6314862d0f5d3a2e7458255049209847374e8bab6a096c1218e8aab6b56d47395105a20a449484f82ad22c9441688282af05724182882d07105664412ae2ce691f6609047d055c3a0fa0eec82a411b823604cc27055c18486092483555bf8f2a1eaaadec4c50a2156ee0c780a0a0db43fc83682b322bd44d61de9134ab73208c46655b789d6177a0ffc1ff0c954a5e3a89297272956d61279042ab6709f495d514fab6656d48a782ad210556d615882b520cd56ce88890fb05764152ad8d5b12b66421c1bf8f36ab670df41bd8f6eab63465c7b2838720f156be3eb8ff6ab5b18ac11055ab8af64c9aad2c3e72b4956a626895a78b1e174aad2c1e5083d568e2dc85d29df3043477c55a185da0a4aacfd59d0a1900360068434ab3b1cac26d8722ab3701240268530a7ab4f542e9559989f61ab439555978b361332a8dd2530f553056ab3951b248e06cc0ed815d02e23052acac6632b2708d4327559189ca138c2b385b103bd4bd62be92f4ab1f1a1c255558d8afa124aac5c1450055562602180470a61561e30f8292a8a749d4a294495aace07740ed8171092956163b187ccaa37491cab381b30aae05c40ed85310166011c0155389808a546a3e5c7c927121f2aac1c511206556064768292aa9f07bcaa7557f8f263832abecfd11faa0ef47dd557b8aae159c2485579a7264e0aabbc2ef052555d630a923725d208baa9dc09d2a7554f6aba953d06de0dac7cd55759e4a3fa41c08f96aae71fa49a154658b6e5192a27c0c7289d55c63ac8394aadf530c219556da21e55ae156914aaad30794a9f556782de491aab2c1f7083d558e35a87aaaac31964042955f901a236aaaec4db0a21556e35787aaaab316bc3e555578d761ee2a2ac17128a9555603e8178a5c7126422692e2aaa703dc0ed555186d23da2aa7c3e701ee0772aa6c3e703b9552e08381daaa9310c481455478bfe1adaaa2c1b5095616d2a35c75928d54c5698a81ceaa870fa43e65541836a070aa9fc1b3038554f679483691e3d498e0b39263270554ee33a8509091d54e615682bb0572449aa9bc2b3056a459aa9ac0492a6718bc9695531802200840af53cf8b6e4f3aa7bd4f702f954be35782d4aa5b058c931943caa57143439455298b22174aa93c5bb0a51549624184730ad5190e32186410ad55486a9084e0aa4716dc294552185fa137aa8fc3cd234d53ce31094f2a76708241568218a36f0acc15c910aa187430c8db93b3234d46de1b68371214d430e86191b7240d38b66e88e2caa3b1ab435780d6a9ff1d64706d4ff0ba537466e8836d1c19546e31582d325a554661b48fa6aa2f4eac920551582ca05f2716d0171c5a3fd2a89c04302bd54462188526aa1f1ce491c429d815e0a72716c3691f4938361c18f969ba337447f44e0b89ea17926e8c3711f3536ee6dd8e2d1b820dc47054dbb9ba238341c18dba9ba30db41b48dd0aa1b164c2c89260a36f0da48db533f87c21d6499f550b8b064c9aa84c46320514eb6a12875907c24eb44875507a5ae217aa82c43f02ba1fc2a81c8030d3954063568c7aa9ff242446054fd80f605e2a7dc6ad099153e6083926ca9ef4e2c4629248a9eb1624338848aa8e315c4a38400d911a0032a79c61f0f5d53c625094eb820e139aa71c1071929060e07281fb03054c56a5884d29597053c1cf931483072b2c0c180e4a98f4c640d883e30f2620c4419886f271627660bd933503020d941e2418383ca531c4ec818316922ee40b18ca118ce3264a638c75263220cc9c594d7829e53561cf817c830707940c18b47162e2ceca668b4c830707940c18bb7193a31941f2875902c631cc98c839f06a24ec2a67c26f18f1533692493d5a93623020c1c1e50306535ca6a8bad02ca1d641f0814f073e4cfe1a8817d262f0e54945d3bb104d060e0fb87e5262e4cfc94583d108124f543d787850ce619c4387821f0152060c94953d58e7e4f54a1e81b118b6500c63c53d58b6e538c418528b83ee4c5c99f85b725164f529b1c06328ad4cfea6694cf158a0f940a7839f27494c5e6518c7726324a6446094ea993f0d6c010801301ad326e21685b493b32ebc3eb87950f56189c39f94c70ebe1d143e38c9b13b24c5c4a6894f267e2d2a4ecc9db193e27649b14c9b93ae27549b18c9aa9df1b4c3e654ed917a0032a75c5b70ba54e4e9b09248959703940fd80e515962d249c98c66a9d3207c08a54bd8cde199ca1b539383ca2ee40b1939f297a3282565cacb27260392a0bc41b061604529c9d4c727262d1c59d85b703ca174c58b88c1253209bc59e539383ca4e7c9c99243118a4e2ca0b94d7176201f4a44541783ca4e4c92188c125324d14a0b88c52716058c6068c5f29323232a73c43123c153961f486e30f9953862b481dea9bf1f243e694db0f161e743cd863f0c42182a945c3992515532e92483df26cf06c4460929927052b2e072936715962d246508c6703ca2ee40b194bd8eb252f463a540382c6053c1cf817d262a209c2c992992805) (ReplayFast.packedGroup 6 0x5940be9263104e167c9a29332ad6706c41ea93ccad635aac80956af82aa057401556ad9faa45b42ee9162ad57480c2ee91eeaa2746f42ee91c6a7fb2ef464b80e3159d4e8e3ea93fca357198c33593a2a20f544c0e14f07a0e654dc8834eff9e2a3bfc1598f06a223444489991ab077a476a888d6ab224e0ee488856ab877e0eec8d056a9855217bc96956a78856146c2b555458042147caa256a58d2e1bca595d5c90b0251bc595547d8aae51f2b51c16902894db62aa936cac7b58f411c56a182da01c2b4fd16122d6148c7ac569d9efe475429191dca803154ca00569b88a601c2b35c3d52cd55a66249848d2d2f188c425569580be00ec0525693a27e46cc1de91f4ad23243443783c48117145c2dd85a081130224000808aad1f03fc402497f92fa25fc015568d87aa0f64568568b82da02440d05685ad0a2bb41ed8ad0aa2316eca88568982e204fc01556878bfa083c10886030dca0c02b42c3d307ae2b7ab35c3d307ae2f32ae6c1f12b994abe12492ae81cf15c407340f183c603c2232c57108c90d1e1d88346ac7b083cb1e561b826e586ab09c3db2c2556ee01e95ba9d4b096475255e184a657821c9c37f072554de156953682ff0e7c0bf55cf8b92573a1e1c62d0785594e1389652ab6700fcad94219840a0862294c14f0aee16dc29488a9253250f2af2c57b0a61161e0fa95e483ff161c0ff53e98afa4fa2079c1e301e5565e35d95970f6d21c61e2887110de4c04486966aad0706cc0f081c289bb113426640bb8b6a02ec26e530b83c24c2ab40c4992909573e28d842b0b1a1d7c2b54ffb8f26573a1facffb07e60fd47e9555383c606ccaa9567f8366575ab3ec5770ae629bab3dc7e50f5559e60fb87e50672108ab3bd6772cf20de41c19090acf34704900837d214159de8e990bf06ea4802b3ac57f272950fe214842d287d59ce2bd939493a7274c4f186bb13bd59c61d9875f0fba578a27ec4fd2cb1536e1d9858d29b5496604f966ea44b488c8bd86eb24494346ad88f7b06c63d02111c27d0445413e30085f324b13a563d485b303853a2e2db8e0c919f3a2c86888cf209e094c74a566f885210ac2c58490acdb146c215877b0ed615aab35c1b12cd30f8cb33c7b52ccb152c0e44347868e19cc14b45cf80f6173ab31c5b303ee070ab30c347084555aeab5907aacbf162c214842b0cea493a99ec3e3267953ee2768429085a53eaae4c5812b9159763ca85c92cb710b428d81b30b695966214842b0136162c24650d19d163abc838824121a153d6214842b29e9595e13f92c8acab06c48d1564d8afe14c29c9c3b32675468e9c981c8a32b038c777509386a23fa2842d085232a424c1b491c2a32b0d8c1b090a2a10b42148ca837523450cfe969833f1ca5592e5168431146929965328a57086229da46ec0b711b94a3e3ec8c5c8a5b13c494743c38a5a111a1e0c3c30b3e0f024e5c66713954d1e9a39424ab7b4f9c0e653b78b22167c9db4ddd907224543db4db783e6060a6d9cdb71bba379415c8db29bbb0abcb264db79bee36dc1598ddc9c0b003c00c80d69b9f592c6e782b9057e38126e7cdb7057a373a224c0470c5211226f8c6cf0d92182a6d6cd951b420af46d64ddb9bd20acc7104dcb9be20acc71a4daf95da0f7c56f4d6f8b8e1714ade4d619b4236b415f8d909197081c4654d5f9ac236bc6e5824f1abd35866ed8d61048635ba6edc24104b6376ab29c12b26c5380603180a09b7b36f47005651920a100ab27c21105521804015564d855a3702b25ce291bee0aec6e0564982320c0ab21c5610aa2590ab23c67f053d59160d8943cac831894b2056438f4a1e22b20c285007e088ab17c2792c5d58a64068842ac370a2c38e834c9be70a9c152963d2c3608e26decdbd1ade094c6e54dbd84aa58a26b3c649047135966b38dbd1b6e095c6b24dbd84ba09446af4d679be636f41298d66ac7f121c052563d8bf608dc0154e019b6e359412d8e00ac77191411c563980c6017c1815635955e0f54576561f8b92172cb0f96352c2658deb078be8ac6b587c2e485cb178232fcb19c3e3194958c641d92c7250958be322962d80c608e2b15c67d054158a61308d5eac4f19ec34e4327aa0e0c9ab12c1350e51040e3ac8102ac471bb4191561f8b96587cb10c3dd07b60f5c5df561f8b92172cb0f8cb107aa2f32b0fc5c90b960f4c1ec8bdaac3b17242e583eeac37007c30556198b6e4d72b0bc3e3188558561eb8ba8ac270f941f08bceac230154afc560f87be33ba965c3892595583605782a0ac17131408e955cac1319fc150560782160c92b02c6ed2c0718d432c560180b257e2400c05904551cc63988800abff0f7461a55fd80b208baafdc63f0b8e172434186f90dc957e631c822eabef02cc08455f5a53a4b6494255f380b257c631b822eabdf17542eb858f0a72133aaf6c22f2bd71964af4c8bd109d579e02f8108a5d74bac15055e58b0e4c9aaf1c58d0f150e4e1bb837b21490e461c9854b07213a9612a825b1d49029e2c4858d014d578615695df806248daaeec47d259d576e33f83252a0e0a82957c0590c6e0c94957822e8bcf179c2f4869cabb357647b2838120f157661b583691e71575e1f381ef2aa557562bf874d27291b36366845509bd4d362c4934caba7187c3138782aba315d42eb53618a7215242e993610391)) (q (ReplayFast.packedGroup 6 0x72c0e6859f24dd5fce2ea97c31181242e37084e68ba3038c2ba85d1089a2304ad393fb12151cae33087610f16104c39557f18afe15aa484c90910ed599694c93450f6e1ee42cf9664afdf0f7443b887f120a4d149c897edaa5249babf5c39b26595fa63298ee4afcf23042ea57e58052005c0af570b82825c2a9d5d3ab24855f8e00b860a98932aec03e8c48afc354d4b9187acafbf053c9d54b9b97360602beec51f0a3a0d6abedc3a108055f663dc85472b2d5f46413938b25322314be857d78cee124abeac4a12dc50e9603d83a4afa74e4498097d1a47e164ca1e57cf8aee058c1f2875927aa4edc2c99260af9b1d6493057cb8afe4e6abe4c671091d5f1ea288912af7715bcbdd43a5874a06029a1c163119a208c462938b26860602be2c57702c6233441188c5271601ec9a185ce8cd319a43c257c3a7f64a640719469839a072c2a49468af83058c0e657bfa6a6175abdec0452eb5326e28d8c9aaf771cfca9157b9a4ea16d26f3ce1f0566379abdbd20122560ac48b5572d8e265cb2bdac6b50f59493e2c5924eaedf0f2cbb757b386260c6410f53d38b8e4f4a642c1b104de071c06c80e3190a3362bd8c07d283d52ce07194b2adbb131425f84de81ff03fcb6e57af897216d2b61c56500e152b644388d6a8eb038ca56854909a54d0eb61817a98f7128427494748d9b1ab425084ed18f61b349a195b5286d569e41a929911462304ad384ce958f1f1c3e486b907a256a40e585930b3a174c56384d0a94b16e42e988c125324feca5257ad8b26174aa52c49901c65292ad4c8352532228c46095a8a79f053c9e750f5958e174276ecedd215e090487a4c0b8aba05b460557ab84521ae41814c7d8aaa31f2bd4c3bd1f8d5e9e314884aac1f58ccb078cbeaf4b0ad47e04fb99f4e08f47dc43c380960f0abd1c3cb062a1002bd0c87f27225742bcfcfe507f24062bced52d280e164c9d4579b90ea213aaffc3d52bfd5e661fc8fd0af2f14c4a37939aaf2b1134ae8979391824fec9cc5791a90221fabc7c04925755e360b383d903995e2e9a99248af130f3c646578787924062b35c3dd2cd55e16ae386f4af07091cb08578187e60fdc7ea577fad5e4b02bbec3f520155deeada884aaef30124b73577780d208e2453c8a71072071a976c25b1f4d01ae03592ecaeeb017c015577387b2059c9e64e0b9c16072a438c1b110e15aee2f9802aad6b22042004abf863e1002470c8e12d765ad455f577183624cf2bb7c313080110169f98404a73b02d425541c9a73a0722bb6c4392b915dae27585e0aed321d442257678daa1c8abb2cfe51cda094c7d357638632100abb0c3d9195d5d7e22696b6ac670f94b19575d8faa161ab5bc0e309325ada62bc31918ad5d6e16396e8aeb30aaca4e57578c521102ae6d5c908525732b52c3152d495d562c184ef0bbd5d4e16a869309695adeb5b81cc8d231a442555751863e1012ba7c57b27355d362c1844f09de1232956c42b25595d2e9c583d12d715d2618a83cf08095d1e3f3955aae8b206408954b9889a52e2b8bc57b2b125c5aba1c6290c3e122ab5cc87b08054a3634b84b49c174a6c08847df8fbe1b4427a8e0b251a177a29fc5c30a7d12be44c84ae8a7f126407196b9038e14fc2d08830ae830ab4853573f8932022a9d8c6fb060503d607a8233066a49a4181526382c6498c9c1836b27615b363ca87d32d9a4daab9ec74926e15ceeb9d8ceb07ba3442b9dc3d507c634dab9cd1c507024252aecd5d92116463c1b78f72ae6f16a427356d3841a5b4ab9ac64d047146a68eb91c906c246a2b99c4e70e0e1382b98c27d2e015cbe16695b2875f0564ae481f3075e067c04f804116551b7e02686deae5b1bf43e3572bab6a1102b94c1fb0fd6108a40ec81d02255c9e0248e52ae4b53041f28394ae470124b7657218a6a4b04b79948cae3f17d430186b6ae3b1e64154571b820a01c2b8cd20123120ae485f57178af64e6ca3795e4ae2b06fc2da55478be2551ab89c2b921815c4634482a8896f0da484a44b38966163c25b570fae1e0f8c1ef8ce0ae1f34441f28cacadeb5bd43d4570d86d64662a25c47b28955c2e024815e9df339b477c8fe4ae13114c0498490ae0f08cc149570581c6133a6d7cdaf07c60f94568570380be0282b80c62f059a0882b7fc6e30a215bf616196e8adf718b4b7cc047109553460b194d0adef15442da56f5a57e54f2b79c6270c5214d2b78c33b08455bbe2298492addb18ac96956eb87ca4ccab74c0b701ad5b9e3178e52aacb1fa4ab256c9a5825b22a04c83328115b96896910b05724192b71c45709cd10262049018adc356cc85356df8daa1392b6ec10500555b6e39186d50a195b66653807d15a15b5e0fb93c4adab329c98c8cc8ada7084416a54ef87d253bab68c07b02295b3e1f4841cad9b43343d552f181e24bc2b44c1b3248e076c0599688a8db1244a36848ead97018c05253ffa7fe2332938c43124e2174a271c4e309ce113c28a56c9a59e14d2b63d68b1ae55b160d88caead33114cb4c56c382ee043a483c57d120d4ea69d4923ead83058c9c3566b87b20f546585621ac4259ac5ed56bf8b0613bc99056bda01617748eb53cba7960732b5dc8e10626087ab5cc49901c6071cb5bd4b1099d5ad618d8315043d544ea898ff8a7bb0f249ee52fd87ba4bf42cf932ea667) (q (ReplayFast.packedGroup 6 0xdd48cb44b7896e42941b191c4896f0d8425b569583e60eccb78565582ce5952b45c19f034e055c2ae856302da5ee2b35cda31b4a16d219fc20d2fc60cfab2dc5cb2cb543561a8839d21a958861e68351042e41ea707d7dd1c1d578e2a58908ab774fec9a284d0ab5316cc0da8c0a8cd31d843ae860b260619a2368c6d10f2a4a3aad3c5850bbd56662c68786aa4700fc11255119f2a3e6412f8fa09e733ce41b9909483b706cc0ed550daa1a09541289000aa1b3f7412c8fd2a9df193422d54a18f2a1f543d454758eb20e5a94ac3311be21c8a609c5b90ba9152647988f927f64e442ea85d70b1e14e426644d189a613442a394a089ab13543da890f122622dc9808599039d13562cf8597252a073a0e6d47511825ff4a7741cb839a072c2a4854b0b3a167c26a8c130f755396be19511283b2304acc526783f64c9a923c1e7248d3dee009800f06b617e411c4f73829e10d26a9c4630865341e7b98f7b07063ce2680c3b32bc5335e3af87d924cd325e18f93f10ba930be1ee95a693e71e543e886e318b91d3e08297d48de31f743af94e4838f071c64b8d070e9e30bc378924907aa175c29e931d253221dcbb7879528fe1f44ab18c948de31d3c6178d07192e071c46088c7253223d4137931d02c2573c2c6938d0f2a1f4462e86b90ebe27cc66b86d9063e1bc2617c74f1a0e071c0f98c2f11824924ad44c2fa53209bc65b474f9a0e071c3a7924928fe34023a7c74f1a0e071c0f98ce7192e1d7c46688c7110223d43ca87d118ba1ae46178d05063e50743794d07a9721d3e3a78c97838e07cca869523192e4924683942128fe354aa10c1b10f2650842eb55a9a8fe349a683cd012eda57446784c97838e07cca869523118223344408d072b5259a4bb780d5192d56a6b348d2c9a0f2304a868d07293632a2617c7e124ce30bc1d39762ab4f4d1494c97f4aa47548c1f183d51a59548e67383dd1a0d54360e381f328fe548c92495a71a1a54346745523838e07cc46092992f86548c137977107aa32faa91c8c12f86071c0f99522ab4f52c41f183d507be32faaccc1cd039614f4bd65475a7f64a64a3a5523acd658cc67741c7838e17340e2810b273e080aa88c8352b52228c29c84d2a9df17542eb858f2ffd52e6be188c12961523e2e681c5021605d4101939f038d4f761d493dca90f59acb1054538ade548aa0bc5712a21500e08b9694a7db162cb454df3841e37ca254c4a927d94d860639452912315c444853438ae6500a345c5730d154cf603e89d8967f1d7c3ee94ee8f9b2cfc3e64c8187c606c40718c8099b319943c14c81a67a4d84ad3472b8aea1caa5cdc5470f751cae07197f68943162427d93df0d5a16ac2d285af0b661ebc395874b295d071e2508b9b2686071c6068b93190249220e3c4a117364d0c0d881632486230494c826f038e0364071926d19b14d0e0e285cd0216080c1f8935d07c659a42db88c12962490c6068b8d0fca13a406a91f5079a060a5cdc4a117364d0c5c295d11903230494c8c80a68707142e6810b040612840b185770bae230446288cd25324e2c411826f2c8a0f443f2934303020e64a0b534380fa5b525cdc1032cd22304ae88b530d9b59a44609242894312840e285cd0216080c5cd85890d9a2dbc92188cd1046521c68685b72686341c936844f09d2036408797c500e65f5c61a534391825f0c1e880e30b6e5f1461a83b106664bd63f2841a990b19dc24846cd981a1b345b4856f0b6e4f545a746cdaf9e15dc2eb86cd11824a640b1926d01b2071c2c984e9089e15dc2c493432f8a01cc249867718311b36be785770bae1b344604c0d887257525cdd805118a4e2c6428b9b16de343467c81630aee30325cdd8051182526c5a798051182526c462938b038a1734085820302c615dc3f280d5194e01f4bd8817b17364cd41bd8365234e481c92f90a6990b6014462938b286632145b78cf90aee01f44e44c85b00a2304a4d8b4f300a2304a4d8577118a4e2ca19810b194e5b644e446cda7f64a6465794b3195112860e285cd0216080c25088c12492321436692f50bae14f429d8577270e2e4a366cc8509422304ae89249038a173408582030fde523c6a28a4b149a0f8ca5886cd1a75321625088c1249207142e6810b0406321497a8d0d16d25f3c6554c85a91e601a250d299094259a41378b5f02c63212640c26f16bd12862508671038a173408582030fde0cecacc44a1ab7607142e6810b04061fbc64084a109da601ca7d94b912aa1b32c03d2492ba233caa5cc57702c61fbc085980700fa5ec49a18ee30732036405484e10ce6529e2a994a699031fbca5c949b0d5a1ebc39f8b4f19024c7c68055bb838a1734085948f04054bd62bf87ef09f619c421c92f5091e122c2b280650f160ec4add580799f2526c653548f8fde1ab4a475805aba2175c2bb8b62a9734fec94c8b6f19f252e46834c8182c64fec94c8c81194d59a60d8934525321e4cb34580387ba1aecb325801a422483e90786e924195f360b397ccafe70e9c8aa5705af864ce2a58c0e32fe6175c2c9858f0a72072ca589704afff14f445357fd8b261752453c0e3114e1342563c7c907a2038c563853d0a7252d42ce9314aff70e6c20157f98ade0ddc1bc9464ad6b5ad446657e7a9365f9abfbc44d2b4d54361ee85d70baa14f429d950cafeb) (ReplayFast.packedGroup 6 0x2502470c8e101ca5b646208317156d5b66187831115f15a469698e2ca2e70f54bb0516fa2de45cc3749170ac77592c51455fb82da49eaadbc239031a1932ad4c20f04220c0a605c169181555ce2bf8446aa6f47c48f686e923dd537ea6f95392a6e43f2a6fd06b21420ac482c549f8afe1902a49d1c7214e08fc877526580f615cc93296448347162c0cf81a30386025c2b195a89a0f5414a4948e99a0e23a4b9c5079870641e2a40c36d096d4eb69d6836706fa41ea9d6d08b06e2463a448c43111214c5622680e326292c3e3e88c5c961709dcb1d4b03805e18442318523086a52b432d4af58336062c2b54ae7a7f64d149cc85470f652b660e18ac980865b62554c7e5083924e63ee94de89431e4c1f09254868f0d1c49c8aa9094238fc57a4939868e2b6457383df03622b9c2508af512722c3c3c9925509422bd41d981f315ce0f345648a938fca0cb4211434795ce4eb45548ad907be06c45499481161650f42bb929911820d1cad18b02a90312849988af4a75b2b645498165073e2b9c1a89481275a2c3aa40c4a126d22bd292ac3512d225092250d255304a2c3c56c83db094151e63ca93db8fa2608c62e53d9af2210029c9c53b29014e0e1eb83fea51f1e5462e86d9294149565738b0915524d3cbc051c389ea51e2584c5850fc62c2271ec79330692c3613c80a49613079c9934aff8ebe4dfa49dc8ff0f364a3a49cd4db0fba24ec49c875f0db24eba55dc3c927b527661f692f691f356ec460487190ee5fbc41793450def14eca4f44a98fc212a2250cad916161d64250853d15ce5094487886924a112861a38b030b7253fc3c98ae6868f1bdc06a8ac9068e2c342508af5062a60945878871264616143f181e72b6e2aa458486bb079e4e0a438c4a115ea2a4c5858577068e2c3406a8ac907525efcba446f781aa2b241a38b0d09422bd418a9825161e1bdc1e7887111f22b641ed839b238e46e43b987a505ce46fc8e086e9238523e606a834709421bdc5868af515920c541e7887122aa0e6c56c48718eee0ed49ec46f781aa2b241a38b0d09422bd418a9825161e1bdc1cc8ad9079e0f6c1fe8877268a509457346f78b1a60945878347161a128457a80d515921bdc3d68ae70f1e1e643cb83d7079621c43c487530f6a245444097a290e32b245868af5062a24ec49c89cb15760d34bf946f7a69e163406a8ac9068e2c342508af5062a6094587893b12721a4c35886410f421bdc92a851d0eba1e2439e8651069e23e40f08aa907ba2b9c3c983cb10e123e6c128b0f068e2c3449d893901a223e42d381b5037e302c99d48f9897e13144ec46f7961616343b087890ca2199457f85750dee60ac47c46418f521e143c38641286d128649d8939094238f43f283b32b321ebc3ae876124a938fe1f392f69c7b12840f9893b1272034471e85a70b6606d40df8c0b272538f60688ae7094207cc06a8ac9038654cc95383cd18931f948d390a706c60ecc8e349d9a7a616d45848e3d2bf61aec71f44a195264cc45858577304a2c3c2eb88c115ce4d14a128ad8868f6094587893b12721ab4c1687e115ce1e4cc108af52ae607940f981fb0f5e1e645548a9316160f8c0d88163287a15dc418883309424c0c437938b13b201cc6248235068d60d61d1932cb067244cc15d3910bad6086c128b0f305a60845858ae707ae60aac16c6ad305a1f843d7582d8d5a035456480c3305a070ca9a93df0f3e5c7457383cd3063480c853982f856a44b2c16c5b327bd60ae1e4942130522aa40f08a92a8435084b3488c0b0530ea42bb97bf07fd609e2a593f4b04b31fc3ca893b12721f44c11c6d90f515386a7087ceb043079c0fa81fb15522bd45739781a7ba2a4a9c1c3dd2cca50e241bc39b106e4e0abbed27f2f2d5bce0a7839f2625034e30f8784818b0314069802a87eb5df41fa97811ff13b8677088d08a6b5bcc29a939b098e15f4a464f319e623ca480b837f1ff13cc6c108f2706f23cc2c10c377070a401a624cc49010201ec57f560d8cfa5832c0fc2ab0d6d60762ab806cb037606480583b9077e3f02b7cc6232df13dee7bd8e52b0330ee41de8fc2b02f1914036c06f047201b42b54f6fb0324694c0b838306d23dbac0cd819210e42941b9907aa10f0dac1c29086b0333cdc79d836d1e81605e8d28f6706e23e228d2c38707020dbc8d258158032004405058138dd6589ac08d70300be4bdc0844489833a12240545629806658a404240eb815e4a14075980f902e216290dc84f10b6484611780050541407e908901f0bba486aa8ac3a32a29303e2bc8c0eaa970f9caa541b98372075ac06c1b303bd4c4e9899416ae4b1d64b9252dd856a4b72c05d7f728da14527a1d80b301a3d0c1b59088b01b0e041b48f70b017429c7c5836f234d6026768846323d5601e2288490b00b009400b80d6afff008c00a80d6affb18b4a4657f78b12161428a57f5807220f444382190d2e10cabf1c4a509cd48d637686ef24695f5e35d95baac5358a410c57c59c96394c3128490af73304ca88d5b902215436a869510a74f07ac0b593a6ad770834b5d8e5288430f9c210554d82d607acaa657ad8e6e0d62bb1c4310961073e0d8816707be073ab6cc1c12d115b5630988cb0866221c42452cb832e02827b9c61d110e3dca8e2cf9b055a3f028cbc245259512de25b9087234a))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec13e827f04ce39848088faf2bd718dc23180330c2e5b5446586972bd5604634996b910a65b42befc2ab2575195646d8654a57b5ae41558f932fbe3efc7e08045057a4af47dd57dfad723e4cb9e97df1f814aa601b92a8afe70aac47657df86f23f32bedc62525a15e9615597a1807e4aeaad9c2ab2b655df6030818d01415d2e1729810abdb090c31b80592bd91fe631b80590ff15cf615592d4ae4722344078086ada33e4c7d182b71f355b1631196bd808e1114960884a9f933f24b5cc2bf2f493f267e482b320254bce38892f2ad23235c46d8f73101a021ab44c6370ff1088e01f8222accb0104a5f56638aca1e0aabfd5e90cb55566404952da556232aa61c27b0f0951a681a846320495196a3291c5a8d2609415791c4a97b11740515469a8ca3eec7c982b91f8151969c48cdea7e71adc3cc80b499bf337c9f98fc9055e404a9f9c2bd05623f029e7c73b06b5337e7dd8fdf056e3f5204cc09919bd4f1e2b9816507465f7c92452dd86325f6a951c61925464b729d1d6bd23bd4986079944ea2e70f540d8917296570f74b3245439656110a2a0c5430a824982268c839122a20d445180e30d7613429d0c90d10621e4c937931c913f227c4189468a707187421a937fa986086297dc3dd2cca4f92961c53b03014a5eb57941096bb2d74a0b50218fd2556a75bd4550ad5341e3ac8869116e51d422582290c9d338e0ac85810349337e2c68cde91f323e49244cdf876a069a66ec7592afd33463af93a092771d7c3ec893b0f05331e0b581e101ee39fa65ed7a1080532be0f081b3266d2f2e0f0816b020e39fa5aec8a927f64b0a0bcd3f302f11f36aac87cc8fd7028c94945e58fd61792089c3190225280e22e84311a0d2806a8885d48db31b6463f43fb87f64bec9c044af895e1d7c0d1cce3034632f45008bcb07ba280c9d1947f20422d72501ccdf095e1d4c9a78b5d02c64e1c6574a0194022c2466f4a0199c612bc3a981a3197a280465783d70f261ed448993912492574466e8c0d198d280666885b90baa23049a281a3197a12bc3a98a010f6a0f5c6574a018f2632ba3e3c07d02291e1e0b5913705ca4bda257c7c7179612bc5008a030d1b5a0c0b5913702ae054c64344af834632f43468cdf16ba1f1c5e583a9095e33743c38caf09764dfc67144bbaf1612ea3c3c1a3197a0ea43468cdf0fa2492467188cd110232bc25dc3c9270512be0d18cbd16ba0ea43468cdf0aee1f1c5e581b30b96280450185192baa1d34a0881470f0e1f4467184af0f1e32bc1e483d71d6d12be217868d19be15dc3e38bcb0366172c2da84970f5a1a4c25d8cd10b72174c25788c29d6f4cbcc1383fe8f0f5044aea804b0e9a15fc28c87870f060edc3118667288a50dc75b87a68f8f1a3466f81a3197a4f1c3e38cdd28fe2d7494b8ce30f2a1f241e883a9282232bc0a393a4a2e70ea4417c14f2a591f1e3468cdf278e068c65e8caf079206c48b985b71402280c9ae882f27ba0ffc6718b5d07321e543e386d92b314f1e94b87d119c54a5e3468cdf252e2d74a3f93a399ba16dcc1f52f5874e100a94bc1a3197a0f743468cdf204315dcbe881a3197a0ea4a038147029e504466e468d8fc62c245e581a3197a1a3467183dd204233742bd934f1402280c3a687870f521e0ca5e83b6a043068c65e934f16ba0ea4810468d834632f49a78b5d16122f2c1d493a307a21a3466e9021829e15ccb62952c8d1b1f543ca87c71402280c2bd87a9252e5cf2255c68d0955309e1da93c695bb5d2c0bc4821a7165ae2294c3d12aa50ebe410887e8347408466e83af1796309c56e81f7195e06c43f281a316ba4cc466f92f50e7e14a49e783d10732107297ac1f701921ea43d785a50b5e16ccb3197232fe638b2810cc2715ba07dc3f295d50e9a031ca0895b501924bbcb484c27b07240846718c2707a20ebc5e581a316ba058c65781b1263220cc94c9433271623049208cd125ea331c60691a319b94bd62bb807d2492272466e502187d2309e61392b519c5309e1d78bcb03462d740b183f1204207ec66f948f19a216e492088cd28ca208c97a830b06665b4461354658732173cc1b5021875e2f2c3f2902107c632ba1d7c3e703ca2804501956900865a220ffc5892899068ec1c83af19ba07fc66881a3198e10c4c1e85cd0a2a07cc683d3f72045068e0d18e3f1795068e1d78cdd28ca07cc5008a030766068a1d7c1ff307a07cc5008a0302b20ebc2c08c2730721734bbe93ed1a0d5df656e8cc70a2a5df403f8e6683ff07fc66f984302b25a0c5e5976d198e32bc2ba85d730822302c21ccdd1c7e2f2c0ff8cdf249223046579841acd24e7c671546583fe337c2b785b7028e519439f8baf19c660fe9ae8caeb07b07cc5008a0307664f1e2c680bf018e60ec04693c7265605a499d583ba8fa069ac1cd33119bd60de65e83b1184d354e3098d52a42318e433f9210b05b4aac963929d0bd2234276ed82d209a093c76e582d842a096c76e513783c239fa3fcc7f9045d3a7e89b84631d3d60ae23190acb04b3eec7ea82b31f29608e1f681070f9e16bc2d984e70ace077ac10c1670eb20e6c97ed72506d64bf2bf9d7dd24721cec2da5273813e49cabf7cc8705e2559abc0d5cf148949e60b69278aec35044aea815d088950c6a1885d2a5ff144497f8512ae7305ac0eb56d98626) (ReplayFast.packedGroup 6 0x251418f84030746281a518c7930d761eda50aca7f14ee55e450349f58852575453b498f885257545374965acba1d7c2e481750052007c0b998552a4615fc4c783d3074625949ee83c926ae264a4c7c0170052009400f93dd12fd25969ee899a899310a421684c8835728540d589651eca28c44fa93dd131d27d658489f494d701f4534c4311db527d64fa8a6d035625947b28a3114d628549e08a6921a30ea425d4c9b83c6070a4faca1513ea59744c749f5835625947b293dd146106ae4fa81ab131e326c5368103142906ae0d58a6b03db07b49914c9b83565d7453541ab8852572453485b70ade49244609299035629b464d898f25ee596c1e8878f29fe27d264dc4292b9229a492488c1253206ac5369345293227d20d5cf6514621724b2e87951936263c4fa81ab24954256ad890d106ca0dbc84a4f659eca27d2a91c5c50b0a5a9aa6ec2852a453d967b2933114d53d96014860506b64f0453480172f8e29b450a835130b625940af814f073e3c94a6e8f64b0b75f1c5368a15278229a49d395cf131e05840d883df23455f1e9e085cd2f8e23049a29425142960862b794f7829e05941cf94f69f933f24b6857ed876659e2be3ca69249229aabddc5ab0b4a15aaa0ac57528294ade33d86190d364adcaef578daa22174abb0c3d51a2517660b185d8abaf184423192a8aaa70b04111551785025b9aa6ac4c30a8545368ab916306c20ddc8a692391eb5524635c84e2a8f70594a6a5429828e5eea9fed6e70f05396672c8e5d077a39829fcd08906ea46629dcd3b9278310a4aea53b98afe51ea9b5ce79048e41220ddc5cb01ee575caa7833926d616b40dd85570ad201b42fb864905520c129b5c0f72bae0ce417f8307037650a2999c25121a549563c983c924a94a3e3ac83a330d1328e35d88f893bb15dc1ff887710f621fc9a2938b27225fb40be4529819620a44ee85291942324c6638b4d073e4f045a2c165168715dca8b452993ba14a4414875907c2509448788691686331c5a24b43976a323c6638b42991f16e4638d7c728492ed6a12890f10d20f844ef4529905231d463c8cc7167a14a41cf87592cfe61a40724b45a6be2d225a0d425121e21a44efc75926bd27764148c6718b6331c59d967f2aa603941e889cf879260a24e6c16530b520a6584932303f62ed499180e503ea07e49fe80e503ea07e4638978d07b2059c4148b4b27f22d044e68b4328ee13d4baf8b44939b1f9c07293b90aaa15ec59e936b02065d82414c0e50fc620a464789cd13be27749478ca3020631da4e6c3a307b24fe4a4889cf139a32249478573191a60849994c8fa012322c27fc4ff28ed20a60b383a330d62284607882710524a6444c826f2496164c2ce98710d2612d464786ad13be277465198778db25282647cc8f28ed61c63d5879518f15e360fc81f5158612bc59d93f918be51dc27f949118c24c4c6324c7181ca31c49fed871150d31c618f8c7116764f7462d4c7182ce0f64c3b83a330b65acc20188772532526cbc680e328ee4ff463f86e318e14ff664684ef27f961de1cd81672d662cf2c2dc07d0af20e8c410c82103012ed69918bab11262a745da81fb01ca07d458b807d02ca15e41d18181271621ecc2d8bbb063e100cc3ac3d107b64ad45de585b83ea2c5c22e947709fe2ecca489313176d2ed64498bab2646616c5d8947709de07d40fd8b17176a1f8c54e897b12f203941d19873251e2ef2c39c31f07b65f649f2586b82c6526c1d1986ab0e34f74562531380fa4c4a842c9d3210961be2da84b9293961b61f69552a6bf05941a8935eb0d7209c607586982ca15dc2eb9829118223149dd938b072a0daca8a586787b6526c1d193e4a87359a4a1c585fb0be5842becd34527f61aecbec586587ba072ac31c16b226d13460b580f703ad072e35d84d101c6072a9e4d3c90f6d618697488cab0bf4ba4aef531387524c4aa2fc3a928bd4dde2bc93769143038c22681631142303ac2ed59b2a6517662bc807d0bb1616e5dd93f9176153be00e8023021256a21aac35529dd507624385148e57038c39597c3283961663b086610f15614e0fb8422a4c70e7c9314421867610829e2d85310cd305e7f38c171ff107f60fe93c4b0af0e7c7f34d538066354ac2ac01f005205ccb5358538cbe514ac28cf9104aa3ecac27c51f0a3216b4883584d807a057a989c14f2625612e0b581e11cfe500c0d0526387ca1d640b2879306a2498ac24c577074b05941d2547babaa1d34ada947a982b07941f38c14b08f2cec0b38b16912301fc2dd8890adeb070c2d981b52de9089ead682270f5d4d961e99364aec32d3464e8c7922e715cc8b953c386a24f0aa48d5d5292218a4bb052638362498a40ec07d103a303a648c14f16b9323e64884f5191d4f060a3814f28223272931d2632781611602c929d01d2205c42646ff8d061bfc35b56b98986512a95ed6b9257a1a4cb6858118c46523295ed811257a0adc15588ed2019610e0bb802f010d51be221946f2e9e5e5c28a850d0aa61c2c27355e98c6e57a2a96c6350cb254b446a58418c6e093caf4c6592bd24a7296fc04725be5272c1fc71d02660d32c1ec209015e01443f9583985565f6ac1bc8bb0d89609e2c09394abd7093caf55825807604ac059940305d25d2c63d80d6b0234af415882b72d721a4cb688fd53022)) (q (ReplayFast.packedGroup 6 0xd4441c833f059120e625b891120f24eb2164c1ab003e009408480170c0a17cc9698e5304da15141818513059220e48a691b10dd646ba488c4b706f24eb2481c1f3076600a4302835b0c0217ec2f9877308460cfc453c35127f2312241ac537106a15a43f28d00913f0f7c1f089a0906b14dc0f983b3155214dc1e887e5106a1d4c68048358a6e38fc2c683b303e6069c30096710bf607ac41a86e508525724014860506b607b42f987e508460cb41998223210a227c0d88167270e285244fc0290c0a0d6cb1089769073250453d94b9133d20d63f796948a6f07ac28081ed034606ac2148a39126214dc4c3816b2f021e4c3ac83e12b92259451a453794720f7ca5c41eb834627ac28081ed0a6e07aa2a2c09f0cee59ba29bc3d10356005c0148025003e20d44ff41eb8a6e0ecc28081ed0356005c0148025003e27fc49481eb0fde335cb2f85a1140e27b44bf83e30e5507ae0d581ed0a0214dc4ff89290766005c3008029004a17ec00f84af114e25fc9d381eb02d6281c37292730d76144c81745378766140441c87ef0a6e16842fd801f135208e42a245a183d610822a2c9290356005c0148025003e04244bf854507c62cfc503454581c63c3478197c304960914ba2453790721fbc1d9850103da06ac00b8029004a007c1e889ff125214dc2b4816b269225fc39589ec8a6f140441c892903da27fc1e881ab002e00a4012801f2b9e281c3c98903014a53d427d89f10a8a16e424c85bf0362038c44f94a50a6e1682481c3b30b1a005c0148025003e069c0f5897f0e5627b4338966e907307b44ff83b30a0216340d580170052009400f8839095e26a4494831d114e25fc9d381eb02d622ac0ee8a0700e6036435d95bb2e89229ea5c81cd07c61ae450387dd28c120e61e881ab002e00a4012801f106b24a4a5c854587ce25fa280c1ed03465fb42804541885257544c9453f85ce1f22280c4292baa14fc94c93450a8214044c3454182d627aca1297808a7f28e499c8a348a0309bc4f541eda69e068c0f693311612261a0f6c1a3035607b4998895b0a02224c49845018852575451a85bb02c612640d88201114e1e3c3c986b9161e2912100c1630a7d07b60d1932328ee07b41008501266224c2100ca2d040224d20f6c1c5034606ac012801f021604240f69331145907b608587e3002e007c80480a303da038c3f19331145201f472644679072245441a88a30d760f8c5cd84d283db4cc44ad41a3834607b44a9934f08cd07b623381ed14da068c9a785850b8a61543af810312e5119e0f68a6d08ce068c0d5896b0a8a150453f89ff005218141ad938d256a1f4463f8a7b05ce0e6c1a8919922a60ed418d89b68a83263c3c98499036216fc2dd85408a8b119c0f68a6d03620f540d58a5f019624fc07180d51c160c4c4ed41ed88ce068c0d58b4103da151458489ff14f600a4302835b02d6005c2f992f7226e0bc417283511206297c35680d513b64b4c8a74903961205ac89b85cb122e27fc06c8a7f0f261634b53875309321ed4487891110d2228c481925096830f5c1e98a07122e254a0f6c467034607b42a2cb0912d507b623381ab03da172c4ff891714fe509448788690b1a05acb53875324aa15149284a738ae222da536c1ab08ce266c0d1894909ba267c00f8025002e00a44bf83d307e218042fd975d13421b941f784fd8d76407a26ec7ed0b0d119e0d58a6d0852005c0148025003e1374aea8993249223049a28467133e13f44d092b512fe0f441e4839b26ad13f61eb8a3088cf005c0148025003e4e3423389a089bb0f540d58a731d162d04ae78161263a20d494c88a3118252c492485d50852163c2dc95c9068e296c63f84fd0d7213745264e8b87aa50825a0c1b107aa173421495d5142929ce0d18a6d129206c41ea84292baa25a48d1816712a529b6a0d81a308525754536897312d229be3c983d70ade16dca7f895294db10a4aea85cb0b1a05acb53875325ee596c1e8878f079229b41cd9357265e27d2536ca0713f225962b78e8a922f05acae748078852575453946bf8a0a53d235ec4292baa1af48d18a5a8d7b10a4aea86bd019610a4aea91a3068d1af60d58025003e042c071872b038e04249248ef7149a13ec539454187ae4e842a085a0884b1424a7a41a394da4f740d1842488cf50944bf442587ae005c0148025003e2d044bf41a3885257545368b092cfa068c48a88cd284a175c4ff41a3900e10a4aea8a6d14de3b8c0d18a4d249223049a2942513d9068e0d5896507ae1e4c21495d5161259f42eb88c1268a1ed43aa87b70d7a1afc9378a31284a2314a19844d084a068c48b87e11eca50540c084670c260eb4a414f658852020403e89a9125219cc0f1950920713b8e5368a6f085257540d58b092cfa16fc4c78a510a2e11344ff8165296e5092537c80708525754584967d07ae29bc5a089fe94df0f5c3c981ab12ca29bcc1981a3a84a28c40d14a6f8b1210a421587e10ce2175c24888c100e64d143da926f0ea606041cc934894db4f744b28429085626844fa95d50ae62c2453f9249118a23349c5888114da2a0c3f08a6f1dc619c42c4849100e6281c0b283a303013b8e2148ee3128a078c0658a6520513b8e52b8175002e007c085976f00fa028c4f18ee301aa1432536c96514da29be1e98a0694db2594bd189e30192) (q (ReplayFast.packedGroup 6 0x283c0f195d50fc2552450c41ef8b72126497187eb0f720f6c4f341db8356068c2dc84990852282c0f7842125c61fac3dc83d12baa286447c80d903b510860f785cb0a3617ec35c86bb14420f9c1a587ef01ee553c21083070ad20ec4c0e47eb8b7214ec2a397930ba515260e385490ba3068c5084549838e16843f581a3035615244c685b90baa2334440875f0b924e7c63f92b514161ae41e885d113ce1624a0798550a8a26b24c6c1a3144115264c68549150616e42ea88c113a7526c25745498356263456389d30b7217542a488c115ce600cb5280c913c52b9e2dc85d511822914a4d89ea93a706ac2dc85d51186226424c80c9251a274a563c6010bf61b940d18a2503561aec3f2903d026248b24c6c1a313051fae2d081c7035610943f5898d131212642ba95a31186226421289890b725d8c2a047eb8346071c3f585a0955316e4bf348f584be096473947eb884a284450785b90aea4e3451293d513cd17465089795141d16860e385a10ba11af62dc849925c62b9c3d988c10a76174a2e8c5d1003e009408486bd0b9a068c0d5842908561fac28685890ce2124403988f51305245e4668823021d23d621495d514324924466882329a51fae21495d529ea260c0718f19142228642188a0e8ba306ac35e81a30ba2038c4c145d18b9a144400f8025021206ac0d186010bf6288478e87d10dca3c6c35d8a248b43071c2e893ef034610a4aea8017005216843f58a0b02be55a23f5c1a3142216e42d08957247e23049a28a2513ce4d043c7965a8b43068c51285d10fc2172c35e85cd0b1a05acb5389e70ea616845058b0f07b62304466934511021ee496e86b9135a19cc2a283372a5516861d985a08ba306ac35e85cd034610a400b842b003e144451085d1161e283c4638589091a122c47a86510cee02844d68917063a4f84512472b8b12124235ec1a312590e2e2578a83268229020e3c0cb034624b41c585d1141e2c3c462938b038e255c2bb8589085210ac4f39849135a19dc24880732911071e0d581a3019624b41c58a210ba2283c2a28b0f118218142fd8029004a007c35e8a25122e04244c1835b13ce08e407197c3038e46541c68eec8d7b4fec94c94b32fb21af44c145d18b9a068c51081ab125a117428985d112ae1cac46095d08e5711349fd872b09a6521435d8aff0b1e28945058c91167d1cae9a293fb01b2038c4c189172a9a28944f38aa91415174622e892d002e007c0ba807d0fd50e2e06581a3125a06ac00b8601004a007c5a08a0f01aa270c1548ac714160e2c4ab80a300fa17440f292bd0d5a39aa2e8c1a3125a06ac012801f0212260c07181c71c890e2e0d581a3125a10a4012801f076638fcae481f30212260c50c80e30e5616dc77885d10716279a563cb41141e10a46408147158e59344ab8a190b1a16dc648898326160ed4c254c81961e15d49e08a190b6e32044ab8c911306245c97b965b144a0f443c794ff13cd324658788c101c6174461781612b9e2892587c429161d32062ba88c5271654544f34ac788522b1a5a0c4fb29e92cfe48b8982961f4924aea8a1895ff1ae435d82c914492b1e0a3964d029e2862554c3db2b2d044e03d811294db0f7cabc4a1582c64992503d12322060ae482f49f5a7764d7a4f8d65d14fd277618f840293b72524b2e8972937715f49ca49a187a659524b2c79307ae1aec9e4494b87ae27720f6c1ed1295240e896916d0562480a1d7c3af08051af61e892f6867f5794a9a967283db01f403d89b283d716241d894d883471af43af85c9067e07ac0f681a303564ad463f83d10d72240c51c896b26d227fc4cd985502ca06c42c4931514a1240e35e833f034606ac63f86b90fa21e543af939f158e2bfc4c348ab8ade49c244fd00b30323faa233c0e30f26119a41ac57926791af6014860506b6068c0f681eb113e005c35e898f0a42057c0f581ed12d6053c2b981a314720cfc08581ab004a007cab48109133606c41f180e3105e3b9c1b08ee88d7b068c0f681eb113e06ac19f81eb034610a400b80292baa057c35e895b12d215bc2db8c812ad2252235ec577067e07ac0148017085257540af81ab0f26068c41a8a352ad2264c0d883e32ee2058c07194a52f86119c46086bc906b16dc98f873f005218141ad8835002e17cc7b792d3271203543d78a2d0fc212647fd8a40906b1f9441a489f8852005c3028029148a25cc53f835b13ea57543f2931f02be1cfc41acf6f27121eba29bc1b129a10cfe29b833f106a4e7c4a248358a6e0cfc9cf9679002e181401485f307620d6c50389bb1ca60324b1089e28d9b4254ad8836706e23ce229bc33f034624c452280cb034614dc51481eb12b606ac2148a2d2baa31fc51a86b9192114de0f585890ebe1724b2e9854867f07ac0f681a30f260cfc51c895b126215dc4f5875907c228e406586cd14590cfe00b8029004a007c29b833f125259fc4bf433f976a0cfa366c5b91c1914de19f81b102c651ac0f686cd13fd14060d8857727ce50f219fc1eb123607ac4a9833f2cfe252219fc3e103d607b44b581b102ce10a4aea91a312d10b263af87dd2a8507ae29b81f3076607ac3f796f083d714dc0f5883512060ecc014860506b60b24a6e835110710b2630085fb0a6e07b428081eb106a240ca6d86e503e60ecc014860506b616342f988ab113e) (ReplayFast.packedGroup 6 0xd2c12a8253047a3b949c990f8a7430d2c85d907704c209247439051272704a4096841f05f21ca2148c7e90df20ec41485383865257ca999d33306de55b2999cf59055a3d328dbc2b305720e047a342918696108c20d829105320be4b1246f98fd20d2c37c81f72706108a86fc23d21bd41ce11f93328df31be4b6b4ec19d82425c83b825d1d0d3b068398ec104a23aca839c2572991418e50382af20dd414e89182ad22c51be61a593150fd21be47f2d6e51fca5d048b64fe5a36e0abc83b46f98fd20d2c1f883b1043e1be488981831f7258bcbb246f98fd20d2c8298fe50d461be41d89063043e137ca7993150c161914b248fb8a0c7087c10781f71f71137e215842d09be068a829c7e90ef21eba7f2d31506961fa43878131025a108c9c193931fca3c1ea6f8f0720a60abc15e9062a0a741cc15b90529e0f537ca9c82bf1e0d4e4e1a587e90262108c08e8703262a09dc181538385064b2299ec42b085a068c27b93e2a63f49a4b8e87aaa63b0d44c2b531581921fa48d7d269235e1eaa985c0b705514b662a9966291d316ec47452cb842237c288dcdf10e45444e3cb87490f51410e8209043055e4122862d0c5218e0ab486550c585720acc8624df18daa068c6f845bf8b7e5cfa7f2d765043d3ee67dc8fe48cd31634c2c93030cd25662886c0b72c9d125664384948c973d943254f5191da4b2a7a5c03f04d64aea7a4cf491e96446c1b9910c9e933d247a8836522253d261bf83671e914b2ec2e9394a35f02dcb8e51598cc24c0a7facff5235e3da27fac36306ca3cf2372c4990dc93e5e72a82431cad3c9ea8892429e4b56ac2c3815e982f305c792924b254e3c7a792d159182f305c7938fe91e4a0dd41bc8f972ef23fd2793c36306ce0d841b290171f365de47944c179ff23f9c60b836b06da3c9cbbc90069e4b3f9c7f483771e493c7e78f8ff91f360dec7944f1f9e3e3e641c08f269e3f0dd41bb8f1ea4974ed4925838306f23e62925d00706ea3e928accfbd1e624afc00996e69f7b012491c85f11ca5227e44f981b24960eec7de508fa3724264847837d06f647749538f7ea11f46e484c836323351f263af87c8966b0da47fb4b33966610c459a48b19162095c12e907091634564129908e90e721cc45852a986b25eb439c9598a51b1e543e887aaa4f30f6ca7f4917922e492293bc6e92c4d49c63749494908f020c4239610a4df185412d92368e7b1d1439e5265856204344d6950706491e767618e9b077e3ad23cdc79b0f3a4dc4ac252558c6e3b82928c393247212da925d81b1fd146c68ef91b1234d48fe1078211060146c61df912c9c3338647474e15873e3852469c8d3243546be1bd907ca3330f4c8ef519586ca3e2a70cce1921cd463e3bb9018a29f1e24a6e8392a29b0644a31513785f643ba881cf9b06c63fa2843c62b2b0d3b6643688769c33096c8244e1586a2463a6f7c79307ae0ffc997939310fd37260cb80a89adb363472185231c7535766ae825504a635b26aecd5d04c237226f6c2492be5378e28c85590a9e5e9cbab80410925378670c85231c29184631a861104be3b626efc25f2c45239601f82812595179e44588e511b6179c32c411f823e5c0a6d8c55d0a9e06940e081a69b03147428f835b1bbe378c6f78db10a3201141b0836b1bda37848438d80a12b0a0c1125087876a057a6f6cdef1b620dac1b68d812ef237b2842c62f0f1141e602097a6a08f185412186370cb140f622e80a8a0531c0caae4def9bde0e0c6f14feb83266132640c463190137be6f68feb1bc21ddc6f7501f80a2043404250098e2614527f5c3751bc53e2601d851b0a3e02ccbba4deb9bd6373415b8db09bd70afc1598dea9ee7361c0bb8d689ecb153cb7b4f4184823ce631c96011e3b5e6c3624f1baef24e52786c71f0a2930be28c85b491d315c49df4839985e23021c9c8e91e1a0e4c79d837d1f1112de41c93ad096d20e6a4088389e33177428a4f0d91d20e4c1ba83791e813c0e22e94be9ddb49dc28a4ee984564b644414ee78cfe584496c82a09dc71dcc3d64edf80fa3b6a745c4631dbd393606c980c9c8b118c21a4d018e165572438c3dd10e132462b4981c990300ccb6a4b418c3a5fd259fc0351ee52c3e2bc97b08a9300e42a44aff8fc24ee2573c5b929892b1e01c938294230e0484349c981c65392455c5b9115510de30e8436935b0ac4b06498d83c249e2244c28d0911186e30d92a891f300fca8b47ef859a595a348c2d32b5902f605e86908fd750fc0d147dba9f6068a3e6c57913911ef62bb979c8f73059cb9246e58b7651c235fc577280d17461ee9632886f00e421b41c9863e0724200853d2f7d168618f97730806164ca28887e8a931874ab7821889fb011c22484c72b1a52fa212c619246d1086847824f208d07be30c95de83db15742da41db83b61bac376903483b73f7c3748fdc812f162c04b81a083570fb437181070f9a608c3de94e08347076c0d181ab1305071e0f68920835706ac0e381a32662282a0d5c1a313ce0fc40e381db034606ac0b383d903de0fbca3b842109fe1afc2858a11141e5d7c4964421834628940d586010bf6288437284fc83df16142e2875f0fb6161cc2a41db9612071e0e381a31439071e2d08549038e068cc368a24838f06ac0e385a10a9217440d1842903b607bc35d8a21084a)))) (q (q (ReplayFast.packedGroup 6 0x35348ef49c5938a4dda7abc5790eb21aec2268f56a9a7102c2079154a9a319fc02a94c98c7208bcbcd86c2a98b0f6caab4b1586260c5458a54898c4e522259cc07d00fe2ce2a5cc04729a949de31c86c49c8b183c93b4d018c263912093c1271a0124461cc8910992315746484bf388562fca937c03124dd1cf63ae873c8d97011cb5c46c798fe1b1c36586d103464c0a683c5c11a0d4f0e1ef93c2a7e703049f9412182425d2a501c5211405527e3a6949e92731d7c49c44d58b821352a5bc0352d2152ce127952c905f15cc4174c0b8ac6302aa58c0af3089526630a95ec9dbb01cc76e549584225fba938c63524e152469568492a9130fb43cd54819dba4a4aa18c1472f2d136626c856aa1eb43d4b404bf38be61814a1847cb885610b45f9479b8f361f2aa38c3a90d7d51461d185a187b216829c3d451270d51ae1f7948723bd2cce1ed8b32a8c7220455f53f580f60eb40c04c57863e315a9aad3551825178e1ed85e289a34cbc1ff854b0a764fd20f4c1e909a1518627081a2a8a30e8c1d68c24a89319843945443841e084417f543f85e2476aa1cc3dd287150ee1ed83d7195950c66f8842d29d6068aa10c5ad03bd505633885890a59502ebcc8fe68c8f191c94053f9afc6143a464c78f11914fc61ed83d715a14f9ea128baa94b70e8c52d53e381660c0a9a3d34724914f86311867888d7194c2354465889a11929e4d1df07ee471a202c3a3080a54529dfc629091d4ee6794900d0a46405a9dad3af0d4e1d8a668cfa91fba093c72d48ff9746087a22dc1a30b1a1f643af85c90ce21de447f8cd10a3a116c1ab53ad9ae60b5222dc01b02d2116a9d3c35305a94e4e1cd8b5aa70f2d6c1d08b3686ab54941aa5383aba61d2c3d353718dc6068c9b8537f863e0c6c55e483787b220da9a9c3a326a2545298ac3db13994be63c993c8a58b0364a48519582da069a8adc6ef205544161d594fca203138c28850d3a7160e92842c5af0f51417631f878a9a3f470415d908a881b347c8b6840d23bd347e2088d1e9f9b471c7c5834b06fe3eee95f92069db3325c1ff85930b223b6229ed6691182175c29e853b270d3b6676c83c49f4b4be49a04a779f9a175253aca7714ea00aa6a6c4172015347e20c915e999b18948424bf389ce068a52dc3db0aee0ffc82e983494b329647dd8d1e94b333345f98a5b14b233eeab483e7159133366668cfb1f4a040c6a6505d8b225e427d2d05d17e63e949cf8d1ea18b07cc80c50638bae4d4c4ee505d9f764da468f4fbb99f60f247dd4fcd863e5ad27ddcfcd1a9a3eeca0d8bf2a0a70c7c9f84fcd9f9a33ea821c1e120313f363c997eb19993eee6668fa51a9a040c67d4fa5a56a0f44666816707362aec67d4b33a6820e8ca1d4b3196662cc2746c2431d193dc6acd92c49eaf4b6c2ca944294630f8c5184f35a6fe10da799d4491cf135ce0228224988f084c1068f6e988b090c86c4ba39da2429c12d91fc940f4c0c3d74897912e0ea41cd8b2c912f306c1cf8b2e8df33d5c8ad837322911aa62bb94308a173f347d282ad1fc513de79a838520e907f6503905320c642720ddc1bb076607f21cbc0c70136162c6b995cd2d3106ee06481ba86970d2c1b091948697469c1bb8f7086533e9c7fb97ad25de40fc1c38f3283771fa40dd804505235bb4a9987ae837706ec44b81f706963e520ddc8970df20d2c98a87e90522434c88283f10dce042c62381bb025204b408b841f0e523bec17c904304924e0a0ddcc4706964c543f486f90522434c882889707e21b9c0858e7106521be41a593150fd20a448699105188e225c738826128163c1c3548c45208601bc1cb872909fa0be424792b503762e8c82d43978d260d2c3f4850b0a1213dc37e81310846107c1cc83d1072d311e1a593150fd21be4a05829121a6441478386a9112e31141f886e702160abc6238e7904c20ca48218fbb02623e6a7ddc06f06961fa439482f909fa4ad40dd9099091e2e8e6268ba318390ca613083291195311e1a5910507e21b9c0858129025a045c20f87291dfa0be482195c12705311622e948d188a0abc84d8463213a04b473c4c45a0ba118c503812d1ce1225e98a834b0fd21be414890d31e0e1aa4882940b112e0ae41568c4508ba52348908463140e04b474d4c458fd21be414890d3112e0ab415c834b262a441478386e7188a14243948c47218a01bc17c841f025213f42474c4784aa1854085904711aa4aacaf98f05022e3a6c01893a0988b1be41a593150fd20a448699105112e095415682b90c2a3c1c354940b0dce042ca469121007231143948c47218a4e848238e9b11aa045c95595f31e09311e60e82f9256a06ec88f8c4d17470f945d14c4582623f0244bc6f906964c543f4829121a6441430a8f070d521a4ca0586e702164e4c7dd8e9900624e9c285850909ee1bf4098948d0846107c1cc83d1112e118c9d08396912f45841599100872f312c6238b31188a307424c85b902ca12d444b93bb072e51d43a993af18994e9e1a593150fd21be414890d31f763a6401891052726185478386a928161b9c0858729274e4e8486282f92ac94e9e22e8463291a45da9d0c0550c6e55827ddd315069604a40968fbb20a70acc82953938696090c12d90c527263a6675382b31d31434e1a5821f27424e9c8c3824304b6434c9c98eb2a74f) (q (ReplayFast.packedGroup 6 0x10ccbdc80888d8304ccb7e804723d6117416e92050e3a1444265867b05b60b5c78b90ef1e8258045a0884880af0b5c8774053a4060b74902867b0c3200c410285cd1c5e38cc8fa81332dfa14542868043008e1b9c38e84cb1f1647ac8fe8427291a118c31a88d511ae52dc2f588bb110e014c02b86c1070e10d43aa879106de15bc3984ba3a14e186476885cd23ea04cc5d181ef19aa20ec42286cb008e22ec45e91fd2dfa44b4648845d29ea48140938f17305a5422648d1f50b9a145428686e70e16132c92e92049747429c7688e311c6a08ec5d1824104ae1c7487791c70a22145432287811922113c3b8856a99ab47ac21391f50266186476880310b9a086441d8843108a203445e948d0a2a117456390c5019e010c10f8f8b29da47f4a7a9205024e0b7478b8cd5225953d63749602a9db09cc14490ef238e0154c2150c5a3d647d409985cd1da2186410c8845117a523428a845d2dfa43148964cd580a260f4043814919a943165639249119a208c10c883b29da4314b1454eda58e0c2ca7690ef05c2583478b54edb05a0442a46c6e70e3a1c2c8fe920508c6580a862c05100aa4312a35c62b059e088aa31c6fd2ab94bae9758218a89b049c1718f1721de5106121943bb05a20ec10c5431858a0b74b479710a85f22f4b029204a7df0aacb764123824602929c9c03f00be567414280a4a70718fc1429440a6ff0bb478b535185d23c5a09bc1370a294cb6314948ca4d704a480c52578d6e1a247f2513782624062862cf1705c243ba821c24323f93dc63b8806c90030e244004e3da26e481266acf8b0382406262bc0b31e2d2c461c38f8a93f74814877867b1e7123b647691ea93eb1174286491587524e4a31ec57328bd017631e805d045d103604e953b0cea5602204c40918ae34d418e8c3e88132c449bf8af681c310244fa8409122a495c204840d20863dc49ad91df26a23dc40708ae915b62c4c71e8a9481c33c5c7b8938322da1b9c18c810d23ea3b4401d93ef01c2028c286823309961b54877920506063ce4934867b240503869c1916d203207047c5810d1da200ec7b8935b23ea0c643738e311c6a1174935847d090e47ac3f891fd084e00dc99690c501c21e3caad949c81c360d44fd8cdb19aa19740a480e101ba53b2862cce11aaa05941d1857321894cb65ad8b6b172e1e4c9c9932ca7df31646128c311c7a2cda7b8d01903ca3dc2821d04308114e1e15580d6a7070cec19b8331270e0b948ef92f726b64e0a9c3c331066e0cecc319383270e50ba9c1caf7187e2ddc03d8ed1302a4ef29a8c1d52031495e20493ef081943169a8818098970aac1a64abfb01247f2206c409081a27d60f39018881b1034625891508111036204840d122b078c80c440d881a06ac48a8d0f1ab21e4c69a97eb095d24568fa81ab081a38c428a810730c64314bfb901924ae4d6c8ef81d3289a24546888cad074660d48e3878f0ed61ea248ac75313ea1e4cc1a87b515b6518c48a49f58ea633845898abf13ea21da9add43b26b6344292bcb6b16b60f4c9c99256a6b70f4c670525796d62d6c54a8b9726b65092862c10730c63dc66758cbb16ee2ed469b41ab836606aa625c51123e910360f29018881310342048c4a9a0b2a345b8807f165d312e9c6946b2a9a545a338d3f723d510269cf840d1a0a0cec80c81f303ee45b4998970f0822102433886730dba1cfc62595492a7259a408188271152333c6628adb16b623a42bc807d02c6336c0bd857f1ee250c2625d3490ea65524a9c81032d822d6a338cc4b269219c43a991fd04be30c459b96c118b134169988bd7180a0cec68281f32a562c9a682c42317920ecc5da8b26989702a4768825d157a2cdc03e8c4a881b431420692572a4e550ca3588932706341454b93dd15d534169c192b507a253d49ee8d04a9eb25bc4b69876a70752843a6873f18fe1d7c2c2879527064a3498d92b507a2224ca7a834711ee224c48d891930ed550ea9395432a99553e0de85b4aa9b0fbcb0791deaa8752843af85851c6a5eb4c2a9877234e28241a889e8aa4f549ca3595270b0a1e543af8c7f251a4e0c98d954329ea26744cf9876aa87224c48e891f30ed549ea8b8985130e61daa8bcbe907de2f04b0991dea9eb0c7c168916ca4af495ca8b54e5829e15cca935257a9ca1e5463f928d0f521a0c3a59256881b53d49cf90c5081a3564a96cd0f1806040c257440da03207dca96970f081a1044a9c95432a932dac1cf8cacaa87040c5ad8adb2d820c743a991f5184a07ac28a5539972e0e7c670552d964e2f5c602952b976a2f22a84c2e321dd43162c39509218a545ea8b973b2a21545e5f28bd7180a0f5ca88c3ef23bd54262c3858d18fe1d7c3ca87ab0f52574c3a293712f5a286c9b9d37313f9541e5908b2508622c7a682c3a902c60ffc43b887b2f864e2c6828c0f2eaa33daa7ec3d7154133f69ee8cfca9f753f4a7d97611a7153f65f38c0707ae2f62a7dc3dd07c633b2a7ac1fb203153ae1719492a9cb080c80c54e18dde28c63079688921b1e4c2df890d1461271603e857928664e2c4e254df8556480c8d7982ea9b70aac3d6971d1e0d46e695e90129a9b5e8495d8049033d104620884099a9a102c20444119ff2471c20891b8a9b30dcc1bf8394a9ab0f94be64c37986e2adc0408aee986f01f403d8c369a9b) (ReplayFast.packedGroup 6 0x954340c6150c6e411c46a88d7255620f41178001246d1876853916d00761a4c2e6812d02a247f412a88252dd2035c8968fe5015a187490286fd26361454ada845d0d0120962e6812d02a247f412a869305560b2c896861d240a1bf4aae85151e2e117423e80af0d0347ac9d98ac70a9220ec2db9249258e230c15088990d0212d230ec15123fa185412a861d08ba11f4b0291eb11ae20f49d9461d82a247f437682550a1a599426591eb24ba5da49d941518e1e507202bce311c6a015c0a880450c5647d4138c2d102661c5c9f980d682a347d476890a700ae0b4418586930b9a04cc38b85150a2211742279431225a09c48fe861502a21ae409386ff1e2e56d48f584910ada0b8c877984119021bccae395a282a30b440a88627240e1ea42d784e30166035c0218b1082a30b447188e3502a21ada138c2d11c6238d49798151a5c206f480c4057a712015a044c0330c26407caaf960480af015c06380c923ea042c768916d214e094c018811d1e2e02248fe861502a218a4a5f845d0a12407c98d942f101d054685386151da201448b68253006247acc04901f2c5220244078fe5255622f46f6960521de0bbc9024089a14e45b430f870f0d961adc98d91eb0d12481430e912d1fca58c4af04057a3ea3b448b690a70b9a015c8fe808908ba054493782ab1fca5ba400980431f163d0c1c38fba82a3185412980311086211440688bd203e581478b94632409022685386151da245b412980310a2a1bf4902932d23d66024b0288d511ae236c955883d101a086480f8fe502a23c5a02bd0a722da187c38780570556495a02bc6cb23d618742e6870f0a2a117412980310d26577c56385491076210c2db924925564b1c40688c3203e226478b84b528c6127490296092f060224896400981c2002402b972f214e09c42e690a723ea0d0611d812b007638c471a871d23fa096412191c721de5df4b298063033a5cd2138d2030b9a47d401d812b2dfa44b415a86190cfa1c748fe827108ba11f48f5944d0432481442288bd29e909c638e91fd007604acb7e912d026e1c2c902863504e2500c0528f1700c63b848774271807604acb7e912d04e20d0487780d71dc2315a38ec71d090e04da02bc009007603848b68057104a08eca6e91fd0492097c87791c700c6239406492ba91cb239480c49fb886600dc7c548edaefa02942429734904b17348fa916d0076480c09695dd23d6185cbad912d120623b422e8487104a47f478b86ef135a57a442b92c721de236442e80632032581419188e5240a0be49e448ed825a480c28a850d09964e4c78b97670dce0a14360870300c627ea02bd16d0012429c02b8255047a47f4b1790ee8d8300ec096963e80af0024935920322da429c00480e100ae47d422e82bb0c3211f424391eb23fa08643778845100622f432c85e90d35015e02b91f48d431a844224057a40645b4853803b0b9a145428684cb2ece1b9c15d95cb0e0647ac90282190cf620ec45d927721de018c586400981c200240228057059a1b04420c23b25751b063f7820d1da2480c2e686c1108204bc099848f08521b7c2be96ef26c1210690187ef23fa0b3402296fd01ae44b4059867d1e2e210459f90ef2bd623b259fc2cd008a099c95d4841843e099c92a90ee8d831b0409991f48d834b3c8f587ef23fa183c02296fd225a19f48fa85150a1a1b9c385948d0996481446a8635306d015e00480451da203848b680570476098411291fc80af015c34ec2ab235e240a02bc5cd0d3a47d490191fd0c1e45b43778ed10d8211744128f17021a4abc93290ef225a0bbc9029605247a015a412d20323fa183c8b686ef008a02cc08e80d7058e44b433e873121de0bec90287232c0a18d428888d5099660da398c6370cb222f490d46c1a2da480c8fe86ef1da24b3cc0486c11e2e0434957873124ca43bc064912d05de1c8c64546c1823a567c28a469da40647d48b680451da2173436591eb006644dc34e845d104a3c5c80f8809258e26b436048258b9a3b4434e848308e61b2c8f58617008a40a4902882521de09b4be248258cf61bac3fa97828f2322fc34d469d8d3a3c5c398c0450a2a1b9c93286c1aeb644b234ec625008a047428a850d20521b9c26592050cf6014c877826d1ca5014ebc1979b24ed0026768920301c2429c018861900a645b412982bb03de210c422880d117a002422e901f1e2e1a748fe86ef2c0a411c71e469da3ea00c415d825303de210c406845d203e3c5c2e6811d2052481437592b682a35e0c044c2ed21dd002676880e100a617348fa80092406429c8b682bb04a607bc41e885f22da480c8fe86ef2c0e5b6c28a400981c2429c018916d04a6480c15d81ef108620348fa85cd0012407c78b811d0a2a1b9c38192b724090026c0891eb01c2429c018916d04a6480c15d81ef107a217c8fa884510062104412883b258e18642e68089225a0b5433e89ad1e2e02cc08e80d70a2a010c37387031f161a7490284312c120024192807d02a1022689b916d0576094c0f7883d10be20ec95580e10b9a14543738703240a5e0c877937f00af04341924053a14e3b449018ba3056a44b4029824100ad014e90190a717460ad489682dd240a0c2c30c8ed100621734029845d23ea04ccb7e8043008e3e2c8f586c123fa53d446b88db296e221c59f880d00a2))) (q (ReplayFast.packedGroup 6 0x11dc34f4b0d886e2c34835453f8ebe14fc62e4e7f98fe0b9c95a4e458a265f5428a4e3d9ee638426b3d11723820ad48454ba39746359c8df823f213d38d685182b52251335666a91f69c6739e476582b51d3538be70c907b06ca3cea70cc36306f63d9a6b3cd6717452d065a091ee9c03447c84c82b523b5359e12682432115322e6458e18967f2cfc8744cd5a13e0ad48924c8b9916090c1278e7899233bf415a8f049917427c764824121cd315e28c97f09747439c824825921b12d0689182b521392cfe82482b5218d2c461d98422961b090475349fb833206242b548eda33e42741b78f8291cf172c75b48e3a8aa39fa46fd45503bd228e9ce954e9113222430d4137826e3b1a2a6c54d1de5223ead581c12e2d210e1a987ae908300fc70048118212019c47347f9adb2290238ec16727851c0e87690e30a463d12350c55309cd1a7e05280a90b1a57ea033c06702111a762a987828cb30754101463b9c5638742918d868c3b4b1c90845e7a5625e0a2a6c10d1cc1152632287811ee1133615d91f68913018c01d812d11d911a62348e7904c2427a234c25504a63b2221bd36b04a608f4747438f89961174287428f8c6a18e4873428b88ba1112044c463011109c605e954e826f043478841218c723c74b0840e1a3420dbc7c3405d8262404a004d1f501c2048402e8009240604dc8fe8271214e0114166884104e2429c16e912d0cfa12b41458ed105c643bc31b82cd04fa4ae48f59731240e0b8c87782dd225a60941738f17015e4a7442492d7110e0a8c76991b11f7a3e2a145c2e321de47d425684c3190247aa138c2e321de090c17190ef0c6e0b7489682b50cfa3b849a8413782420174004827121de18fc3829203095a1fbc85382dd225a19f415a828b047653ac1208ed105d23c5c02c80af11a2215c09b828f23d504de01c8136858312242a4428b8fde429c16e912d056a18fc38282e91e2e60b441d81ef04323b448f5828b051f12049f0427182420b8c02e4121851e048209bc889040a109c21b87fb0a4204ec0a58feb1f15048602e920302420aac09b822f225a0ad4b70422f855646ba09bc12105564814901805d001212b411780450fde47f43078271108204da138c4c323e908be85394df024104de768827123d5048690292030cf6017400484ad045e47f431a86e91c8a237c47192c71176222409b838f1da209f401f82c1225a4a14b0486c51e2e02b42658120858309f4aa982c10c5e18c490391eb1da65e3c7c5438f826e481400484ad1c8a238c44488df2556354c8f5838f119643ba1c7c05d04ce0b3495c4137a40a00242568e4511be4b1c955805d214e04dc89692851e2e0b848778243242104de00484ad1c8a238c41f90a724de3b4446c88df25561ba402e8211026e43bc1219047084a580410c845d006a3c5c8f5812b016e3e2c02f84292656522a117c22f0fde0172117d203240a01741178ed1051619ec7188e3502560e3c896846921de18e42668f171dc2524c24491f50a93121c36080a90ee257ea266c05f0d8247d2234c32123e90e3e14582c3043e0b5ca4991f502560a2c243983f076602a2117d0a70c32481402e8009071e44b411784ad05c23c5c9519284871f186409b822fa1de0904c2f413785ae0172000c001045d017602e91f481db18dc32c88d511ae4aac443822f000210ca058d4ad2c09017607091f5071e01740588009240647f4307916d0dde12b426180ed026e240c17782f521de3c5c230c2490ff104de307916d0dde12b422f90ef049218dc1a0912d058e04dc140821e826f0b1c179813688bf018c1358d6681db47ac90191fd22da481422f90ef0d3a092431a860f0dde03b4722445f825a00fc901916d00c609ac05280a108ba5f7c30792711c8a097c47191c71112064c4fd438f80ba5374058412380be048a02bc48700ad0d0633e9503243503b647188d90cad01768fa920322da429c15d86190162002425684c323d600e402e91fd0dde0954350842480bb429c01c920322da0aec30c8651064243bc11e84250a923cd441d88450ae24aac4019813240a0174076912c80bb01cc7178e3305ea3c5c02c95fd00ba08ac31d8469111e1d941c782f323bd0c8603182790d8102c6058828fa3ea038626280088163480c058916d01c20aac48191f51da2002425684c323d60a3c90282ef21de3204bed91fc851f47ac30b8ed1001212b4bed91fd04c209c6c048d53295a53d2070d1f5240602c4768916d001212b426191eb0c2e0384bed91fd0dde0984c0485e71aa504de8b693c908360392076c67d0c2e2114401869e8163002405884c523e902c68fa8009095a45b490190a70c320aec768803104a6109442288033026481441e885f1086222c41d8811258e4aac7178e33098647ac219846108be038409b8f17021a01444d6912d05de43bc17995fd04560c848ef863b071e0f642a680e901da228c05884cc826f429c8b682bb1da2094c10f8031084a20ec96392ab05ea0bec89690ef051e19f402a83b1053e08ac07282fd2331038606a800880af1c0c9c1400981c2002402b861d026e51ac8534137a3ea18741688057007604ac06b80b31e2e02e4b7e912d0b9a38c471a87170e3a0d0413881370a2247f4306845d09c60b8c87786372afe4a7230ed3890c39239626589f48c3b015c30e91f4904b) (q (ReplayFast.packedGroup 6 0x4aa47fb498b98ca0f640b3839b157631ca45ac30b116a48924bec903055e0af48a34975b06225d486082b720c925d615982bf228d243e4e4892e92033b9412090f891cb45ec8bf917c916b1bb4914415b82b65042435c2b71df521a643482b9057e3f7a434cf95057a3e8a433cfd304c2397a416cd1f22a91e16a0c84e6859f0b3c42145e5af5a4d641ac45c3abb238641bb83611e6d143e3b0905c88373dfc7b483611ee9104635a96d310090cb62f2950b0a1d016e16887ae80931f9402d832d08360f442e180492f5a070420840498b8607cc3f2805b065a106c1e887af0f521ad4353879706b21e1425b8411041a012474989cb0cee4c24bf243c78b561694321943686973f341a583c6900b50dca8d47bb8b02392cacd96e7304d1b162c894d48b87016c549454182c6531a0a6c8e50d8905260a681490ff5125e9d49336888b12dc977839288230d2c20883c7ae1a3df21a1c42b0852122a0e7c0932ddd023e047919482ff05fc2b38457120105fe40284e70b62237a02dc0c900b61f94067817f076606ccab481e50e9a441cbf28027092905fe3d782d12b49016e02d83430fd21abc81087af0f2e0ec43bc874b259503ae2dc85b714b1016e1d98399273e0ec499887e501aa016c07585210afe1d34aea9411222615043d795b5009611140458997128e25d448e898b15ce25f2075c3c701d630145938ba715562f245fe93b300f61d64945817e81d70f1c07581cf283e125c5ce8bc5178e01ec2dc814f0d51125e2bb93b521a616dc5d243c7977e2a820e7cb1b16422c949f085b90ade4ed2075cbcd16524f245d4405b876203543f29331273e0ecc1cc82ab00b61d34aea94111c964bbc861408b8d4e494c9928cd880b7016c075970f078e06c4416808b263220cc434882f13be336a045c79303625c3c2e18b8917224f840b3875906a20e54433886b10d216fc0459301121e2e3c24b81cf258a1eea416cb9718b228546aa43c7ae1e34246888c3116d632b4208934300f6058c2b9875906da4c5c0c040eb81d614f407583c702c620b461485cf19a520b62bb826f10664a649c588c13092568c62843c783622e4c53693e081d703ac1e397cf10590f1e61a940d196103ae5a78b6515522dba02dc5c3068e36bc28b93f3160a2ba45898a9515b606c43c981630ae61d641e3935f10ce21ac43485bf260222d448781cf00b603aa9f9cdaf0ade16dc9f981b1105e2a6466e93e0a7e72a2c55a93f315a1507e5da8a9ea83b0e047ca4bbf973e2efc58d540d96de2bb467f81650b9d2efe5eb8bbf15ce2f4a9d4c1592a0a4ea21e3c79306a21d641e3935ea7e705949e18aa12f9e2bb29f0cb5b16322d7c29e8b4ea78715dc03d941e905b2d3c5688c1919562efc0b1882ca7534fb493a5349a5de55041ab471d8f261d6438e52cba74e4b2c3915135a26a46b21e3c86710de0f1a869d42521a6243a796d349278639541308fa09e433c841248f2c8b9f16e42e746bfa7521afa9e4cbf915ce2aba72bc2491cad4f0e9a4825504a639a29d0d09906de466a59ad0192dea3e9c91c8b3481d703ac3dd49c5938a231293dd7850ba521ce43994528d8f534c8e3446b80fe11aa22dc58d0d8e1d7c368940d08b61e0a24ac3e7092945fe374917ea35f46bc7f252658eee3d0a7ddd5b90f8d1a0693d92648bcf091c2f345498fa63eea244c27509111036121868084ef09dc2a4434986921032412c2ad10490e5e0658396a05304748144f7182523dc28ccc51f233138661ba8e188113098404453338c1e53d2420c26b10814cb6263932c97e718245f9473d8f2e1cf222dc66108b546de8db93329407093c9d04397acb20e5a334c7e10cd124e62568a0287d30fa449c536587924d928a6c57f2299321e08381a3190d4e761ee939c880b15dc20253bda76a12ba438c3dd10e14ed6a399424a7670f841f18bc8a75f1924394539d880221c643b887125324d142c985912ccd4e4e18993d8a6df15cc9b75383a60a0d1a1fdc3d507f54a2e945935ea6eb5364474520b87de482a982c57926093a5e1218e96a60b16ec0a78431260a517a983c57900fa517297cc1b1105d22861d492fa8bb322849ba85d8a2e7350c8b98cf6a563521c958529b87ae4be229bc53725364c1a9bfc6e12b2524360d8890c840306c4100536b96f64d8e1cf8cbea6a32d84a128b50a693396c7ee825b1f294aee5d0961718554ac62e89637197d4abe57d9265a4ca2a8a951cbe307c633a22e8c5d125451256ab3849494e7145c53952a3ac262f0293dc3dd29f949c69ee8aeca4d719dcb5f526587c62b827ecce5b1fb2118c7ee524783ce491c2ab85e08e5f1cbca415257818249d40e0958aa4ab034c9929348a47b131428a523780c648462c695b69a0300cc68049c782d2271a903c37b2379467e16590c4a33306d42da414382860d5a89bd73b17c943b68f68ec708c647820dcc03f1ca505be0b781b8a19b10ac2169460a18b02dc9de502985a602cca55501f802a009c0af469d8d3a193a7dec74526b13eee86693ae81a7189c0694b0d81864cac6414437961a10dc8654f738d664ed27b8c19726c511a6234906b1d4e096c8b24f67826e458a7a0c26d090e00fcb654f358cf6532278ec5692d853ade78a82b11e0915362a68fd498bb117428a406180c249ea3c0c03f2dcd11de3b887812efa) (ReplayFast.packedGroup 6 0x60c6498a931685060e0b580e507462b3c0b5834b02ca2c3c6468577181a087a0bdc17b02d607640c18c69175626fc4de81b307d62b620c1c17b03d6060c1a58577043d07ae1a5857703d6087ea7b80f883ef0594a6b41eb82d631e40bd857f26923d441a88e2d263a1ddc19441d982f607640f580f90afe4d247a8874d1c59060e3ee857f030640620f5c34b2492230494c826f02d64e7c63c41d982f605ac1a58c6918b61f7480c81d901f2492446092992c8a0f441dd82c9083e0b747e741d982d631a43ee857f03073d447d38369065105ee1a5857702d607dc0bd818318d2316c56181b1291e3184a5286f118c5060e0ba83f1030607dc0b581d9159e1d345d741d982ea0fc40c1834b0aee05ac2eb88c1118a4a649c5826f074a31e44e189c1043e15fc1d883e882f707dc0f2816b06962a745de8bab02ca1d7c3ee839f161e2ec40f593c3043d05ae0bd829903b205ac1d983e682d705ac07c857f1ea207641a78f1f02b20f9e59d8103167905ee0ec817b06965f3c56181d906965f3c0b1816b01f20f9c10f83ab0b9e2c3c6308c0d18bd0f9e0ec834b2f9e26f414c816b01f20ec450a95d4853307641a580e507ba0a64be889d48533039414c873f07ce25340bd8a8703b20f741a5887102d603e42bf8f51069e2bfc9258b4b0732277214cc16b01f203941f3817b150e07641ee834b10e20d3c3a6903f0fc22d2c18f829908050f9e0b5947f01f10d1643883dd07fd07660b580f903b20d14a3f8b16868b07640bd8a9d02d603e41a58345176201f4ae888c528664e2c3e6434583b205ac07c8345181a2eca1a2c1d906960d140a38bab073e2d121e0d2391c590d3e0bd81d902d603e41a585cd0afe5044a3f874d1ea2055410187e506ae430a0bdc17b068b05ac536429981ca0e6c59d417b83820f9c0b580f902b205ec14c839916761ee41a7857f1ea238b43bb874716690a660b580f90afe3d44254417b87ce0f040a3834b0aee058c3de97d102f601cc1cc816b01f20ea41d580e5043e0d14c2982990afe3d4214cd24b0ee60a621f3c3c102d603e40ac814703b20d2c58b857707ce174c46088c5268a4e2c24a878f2fc2149c0be81651755149e0b580f9073212a63a6924a892b07643da875917550f9e0ec834b0b7212521e0c34b03b205ac07c815907822c5c2bb814701962ecc2dc85d3118a4e2ca3d8baa87830f8c1f28c5a83b307643d8852884f3078c0d98caf0386253c4a6815524c1076613c80e503b205ac07c8caf1676229c59e427983b205ac07c8caf1315076613c816b01f207640f281b32a96068c60a427984f203940b580f906965754a08842f028e2b141e0834b18da0ea421c8c5b168a31ba13cc27901c90f064e295d084f30ea454a41d993822ed44de416b95520f9c072834b0ade16dc2e988c1118621b49a2865f03b21e4c1eb87b50f6e1d4c3ab875516ca16345d2816b079212ec1cc83a72676069c10f814711fa149c39f874306fa0d9c21387890782590413c82090cfe234c7c841d986960f9c07281d917222cf20eccba9175a06cc4e089c3069615bc2db85d3119a220455483e701ca1ec40ec83d10a522b145a38c7709522d225d4c34b0ade16dc9ae93d518b52aa65548b6503c22e961a5856f0b6e174c460934526ba4f9a554cb6503c20d2c2b785b71552316a5a3c56f0b6e174c4668881063e2d1c53b4b6596ca2cf45b2834b07ce03945c8d3c718b52d961a5856f0b6e174c4609345284a0f9c07290d116752d2610f97b325e92d1ebfc8402960b0ea40a7955495cf15bc2db85d3118a18f69c5863c892b032c5d943e78a420fc46db849515ce0d2ca668bad036614841f38e3f2ace441a573c495268e0d2a24acc5b069616dc9ae8bab036626fc4de8521092a38fc009910695534f545d64829a18650a47a1434b90520d2a48ad26d18f6036435c8ddd2f8123fe3bc88fe869724541a580e518ea0f4c63349158696039463a83c915522d2448a8c6707fe21dc9dd935f0a762a4c9a94aa995ce27645544ae79772319c63a834b01ca0f540b3839b15752aa66508c7518ce0d2c07288a78f260f24bf5434b98ea0d2c0f28bb9273e32840818c668697319c1a58b4918ea2ed41a893492b5e32821a5cc7507660d2c0ab87e526920a444538c6686970ecc99d816902861f941a54a9587ae1e4c1e484d11527051c0a78a6da82203e250ac4290fca56d4a4f49df87465baa4ebc905281d16462c985910789275631e9471282603e24e4c39b1979265e2bb95bb27ad03ce07993609317253c4a68c148b374a7c26195e481f303e44148c988aeb0f6c94740f998e603e45a38c650aea2ed464e457593162edc2ba936901c915d62ba83d318c915d607c8b470aee5efc07c8b4707920ffc1d18c6481f3262c5db986325ee05ac0f080d907a2265c07280f9068e15d4644859b192a27244ea83ff08020e6493997b293ab265c1e480e4939321dc43f93fb272257ba2cdc98b17962eda2bac98b176e618ca71899701ca574446093fb0aea262c5db986301b252142cd858f1392327493c8c649393262c4ec8bb681f3262c5db986301b2275c4ea92f1019603e46448a5901d643d464a4997931638fc5db498b93163274632810318e5262e632898b01ca31cc3ee8351132e060c7fb92a10651265e4c580e518e60d443ee83b303e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac04d8291043e09e6498895b147228a47dd9242843f005c00f81a3300a132427480a30fd6002401480252c9e026c14885c7085210b428d91b904060704aa7878f0f3e087c753969f068e293403e8968843f087c04d8291034610a421594f105ce0a6413c8347128a4fc4b4e4299885225a44ab895307a65a7213cd67d0bae230446693451102208c1c597510f8e0e8c4f6421f81360a444b5893f14fe294498a89fe83b30afc83b419f8092005c0148025003e1f94b27819f03b2012404d9389235d07663f2804901361ebc96a8f06833f0ccc0249805003e00a401280172c9e1f9404d885512ea068c21584c52dba0ba486640d78c0a00a41ad80d70fb6068c2c680d7033e035410f80170c0a18242f992d3053209e40ec937118fd07662f980d701aa005c969801f005244340ec81a30136087c216842b05921f9420e8975098a5482164d2b107de402c7ce82b31f8509e60d185c70bf6007c1cc83b5076659b43bc8279069a08e40c688ce853317cc06b80d5002e4b4c00f8029221a07640d1858d033e087c28d85fb053206fc9e98795096e24441da83b3032609e41a6823911c24ac41f78ea8853317cc00b92d301361b341da83b3069a23842858fd106e63c8a0ecc1d901ad0a463fc8317062a24c20f5c97d1206442c15b918a83b3146c21681a30b8e553c0e080d5002e17cc969860500520d6c7b7879f1e85067e0fa976a81af087c0ec84df004a005c06b804908525724302802906b6067c9a78c7f25620fbc148829923be1f843bb87730a2a49640f542998792279c50e8983144a533450c42919472261c4f58a352caa282a13cc9b7137225dc4d489210b4226c20cfc6050346171c014835b0b1a146c21585f3033e09e41da81872e4e15ac3b790c284f3067c0e0860500520d6c012801701ae012421495c9003e12dc16696bb0a8a09e4148963a833f1814014835b043e076426f8025002e007c7b796bb0a8a0ed40cf81f50a2a1f84867419f8b1a067a10fc01700521824643986283b3009400b81a30daa1814014801f06b60764866821f076a5aec14c8f6f0346171c21487772cda1de42c3818d30150a662c681a30b8e10a428d842b030e064c2b5876f0ee2161cc0542918522502c7f4429185223fe41b6900685230d841b3901684f33fb47fe8367204d087e9a7821e833f067c9b6914e843f009400b80d703461b8c02483ef25620764866860500520d6c36a85150a8a07ae0128029003e005cb5d908f0b86070460b41d9804a005c06b84290092068c37184db05fa0bec17486d50b1a005c01480250bf617cc00f92b103b20ed4b5d81eb0cf2029490688cf2526482423189b283d7068c2e38429002e146c215834308ee12320ecc60500520d6c8d4417b81d617520b5c935068e24fc922893281f3472c7c6837723b903c61e9835107fe21dc43f886d272216442e940e5a0a6490a04dc21f02d6026c492892328f22b3a04dc16b0696026c07880e513c231e4ae680f92492230494c829881cb0d2c078879502f603e492488c30cbe07ac07289c303b107ae0f8834b0fae031c9a4829110510766078879501ca27049ed40e581ca07c41e4839082f707c40ac9329266e1d2494883a481e305ec0b58b4d03b205ec59e809b06964924460929904de2cea04dc17b02d6026c1f38b4c813703c40b5809b13c20fa44bc40f182d6278cb2e897a8137026c07881ea81370d2c0bd827901f205ac5de879507d60d2c0bd827901f24924461865f03e2032c04d8bb305922ec213cc27912f257321f3d86d162d026e0f8858b01365b1a10fc45b043e0f9c1f4817b251a2534b2e87a52911116e9bd83e687d7051c47e873f26f10fa63ca834b03c232bcb4180f9028e5f849a48dd111f90f9e10f817b02d6278c4f0868d16990ec61cd85a0874b54f49c492d50f59087e1d2817b043e2c5c59d984707b20e6c55d8b3c843f0ec45d683a507622eac1cd858d043e1d7c2e4810b06960f4c1a883c91db24d5c9aa8bbb01f22ecc66b87d90a323d44994976d01a21a7c47f91c687630e9410f834b07620f9c07c8c5b13820f645a38c770fa2116a1f3c159265216347a88c5b2f5a3d0ca9e839b229a57621d8c1d907aa0d2c2db856f2caa0f245a393d9095e335cbd943a5843e03943ee83a503e60eccb6743a582f6087c1a58b17167a2cec1ef965503b10e463e89018859314844748431248a4fdc1c2900c843f05ac10f8bbc853309bc634421f82f62d3410f88c1253205aca678c68843f05ac1a592491826574407c8c932eda32320ecc0f903071d349bd417b82f6039414c821f03060f64c3a418382f6060c0ec8299043e03941d1834b0aee0b244bc897b153a5b348318bba85930e8c0b2834b0aee5f44482818108060b241a7c10d2b790b2655d8ac48533316c0bd80e5043e4f745d5421fa836060a0ecc18302f6076462d821f30da2eaa10fd3dd01c907661a5857729ee0762105c20704160e420f5c1b3193507660bd80e5074605940c1834b0aee03e406581d90366078c0e1814702fa4e2c46285d30b7259744e880f283b307ac07c80cb02f603941a58577176616e42e988c5271607620f5c0f9069605ec07283a307b2504c3de41d9a82654520c1c17b01ca05ac634818301960d2c2bb816b192616e42e988c527162a4ca8a418382d603941d181650696) (ReplayFast.packedGroup 6 0xe96502834b1486084c51183ef26c90d861a5821307a20d845218a2326ca28121b0c34b06c228241f089e886c30f6c1eb89e4861b0d2c51b8a7d061a0f6c4fe430d869628dc1868a7d022e0c2c1b0839113fa3e941fe43918792286a1b0c79314350c361cd89fc822f0d84108820d05aa0d2c51b820d041e286c1e483a50f4a0f2c1c8809b06260c3418a893d136a29e437d870d2b52045c1494391842208341c843a5842208347f2916d01360e46a9780c914f20c7c49e4361841a084416a8391038206fc1b083a487970834109914b20d60dc48b543a5841a084c7164391841a084416a83910f4a311a1c8c20d04263d0a1c6c20d04260e2e2e18e2e86c3009c00a81c30f4a3c9216ac2d51e0e026a1a6c211041a084c8449115055a454a1a5c34b04220834109838b0616103c203834d02d60dd41b090888717012404d8211041a3c1c7f2820d0426102c1d2434d8092026c108820d0426429c8d3912d1fca0d8c15684070d8d0d2e1a582110092026c106834d06763c1a1a6c1bb002a008ca8e434b8092026c1a6834b07160adc159838d06da0d84024820d07220f2c262971e8797012404d8211041a3c1c4ba841521210e4685890b50f4a42da1c6c049041a084c841971f098a41fa1c5c049013608441068213071a415415c8217071643ea1c6c211041a083c1b4905b071a41021a5c211256a012404d820d041e0d2cb4382ff247e136c0fe434b8696012404d820d041e0ccc4d58217213241241c6c38d13c90d2e10882130092026c106910f20f60d2c10b838b866626aa1a6c049013608441068213079a0d341c5839120f60ad488891b1082a0e963d284b687230e2c024809b079a08341df908f082a477a1c5c04901360f34108820d0426443c82c8363222e10548d8434d8092026c1e68211041a084c783834d221e41648db8371038244ac3d2841e869b0844106834b077e41b4156909886970834109956a8183030404d4343802e33ea164c1e72a7d0a4643d938b10ee4d1494c943d0dee501a10fc1f1043d09e6064809a843f005c61341c78fca2c420d1d2a7256648e20cfc01718fe1d7c3e887950b1a032436c87a70f06032c9c2417382ce0f642b789d682d7012404d90970d8e0acc88e411b802e1ebc06985850c8104662bb816307b20e8cbe8818081af0f3425040298fd25982012c9751e0e10647e4401f865e026a00bc0d7085a10ac0d1811b002e035c0b5904e802f035c06480170052009400f964f0136035c66f8131023243320b5d33d01af05cc3ed81730522035c10f8a5102d6297c0e3819f14724c4c4c7421f82e6470c0d1416b81ae05cc0d191c3127d035e0b981a302d6035c368894481af05ac0b987db01ae005c00f82910146071c0d184292baa1b443f08a651dbe295a0b5c173034610a4a8084292baa17340b98291038e087c0b58346843f09e40e3857701d6174c462938b02e60a4410f8a47160a296210fc21f02e60b245f989928593071c2e680d7002e007c0b982910146067c21482c900fa10c47328bf304050b2613c81c702e60a448688a0e8523068c214941484f3087c0b9819f17e6261a10fc1c70aee05cc0cf821f0fb628b4ad188c125324c64505421f8aee0f74be993b712261edc35c87cb01b220e42eb41c782e6035c0d18429238625ac0e389492baa1b443ed80eb12ae4d744b941c797e605ce0cf80d7085205cc4ad81c7038a575458489db12d2255c537896a838f05cc06b821f038e03544b141c781ae05cc0cf895b129225bc48d81a304f21f8cbaa81c684f3255c1ea84292baa25a45a3896a838f035c0b984292baa25a410f819f12b625bc48d831f002e007c051895f08623b6c8bc807f0656071a0b9c0d70052007c13c817304f22c2421481a304f20a44ba6819f059224c4514807d252613ac4c381630852068cba68a290af22914aea964b14163b1498c883327164cd2164c2c90852068c13c82912e9a087c1a18933123e51dc27589352baa4e0a1a1c42903465d343f1831f0bf617cc1a1898900fa3acc19586792fd225da1a1c31f02c60d0c3e580d90752207452b83dd27950d0e18f86b90686228452b43438d720ea40b1831f25f6303c4139299270228920b9c75f261a548c0f381728593250413c8291033e2904a3b8807034613ac53084292e9a4c4c52942918b0a035c0d18017003e028405184ef0cee0d0a13cc279100e09e453d819f148216dc92488c1253228849c0899f2cba12bc6388a8284f30a441648521043e03541a5831f033e068c4f9827886970a441a582c90ae6175c4668823022a0a441a582c90ae616dc1c586b924f619442eb88cd104610a4039980b069a43321c5c29106960b242b985d7119a208c3e5834d81b204421a5c291033e28e418f89ff143a05941d196b307a6266c2018877268a50944f842c9931e067c2bb85d711824d1494c8429002e00a4012801f2baa28d450c93811326596cb2e89f90f1e4d0453a4291885224fc1488577249223149c581f712510a46aea834682d7053c0b5421f8136068c300842b0be6087c35b84c52dba4334174819f0522068c2e3842d0a363f6c8c182998f42553a13cca35141628e452285b718e227aa10fd3c1033e026c14880d7034660143f584c909d24a3410f82790796255c50e8a0f125a28647dd9248843f068cc0284c909d2)) (q (ReplayFast.packedGroup 6 0x125e00b8496878f005c1e346a1802e2012045c017011503fe00b80fe82ff005c0bf40c5802e0312346c01724ad19e600b92548cd3005ca164549802e1522320c0171619182e00b88e68c13005c4714607802e237a302c0171ee5180600b8a068bf7005c8ac45f3802e19a22e7c0172649164600b879a8a97005ca154545802e60ea2a0c01728a914fe00b94948a53005c94b4527802e5dfa28dc0171275142e00b8c0a89ef005c94a44df802e5a2a266c017289d132600b96cc8977005c56444a9802e51f2250c0172355125600b96ae88b7005c4e5442d802e52ba215c0170db110a600b8c82883f005c36b4419802e20aa208c017286d103e00b932a8817005c9814407802e2b321fec0170ec50fae00b927487d3005c92943e7802e182a015c01700550f8e00b89a4834f153c2ae81a6878b0f1485c82b322810f1615f82b720c10e9e1d3825918890e9e824824d21150e7e1cf909f099a45921cfc39f05720afc8c2439fa1720af4838438d855e39c21b0d0a5217e0af483a434d89ee41aa1a5c897073a0e9c1d58b50865f117433c432d8b1a1e22194cdf9288e360a186c04901360a4680c8fa705663f3a0fdc1fb0522464c1b991d2852307ec1bf8365236907ee7c78f6d06ce3de208bcdc51b8e16d2064d26703f61a841964023a57a40b200ec34b003a045c4f48a09004626140648a330ade16dc14892f707a2276466e8a4285230d2c00e8023130a2564a0d89e914122ed452140c98696007408b8a0913d251fca08895903060324521417d8d5e026a064c165073e15dc0a3933e804700741a58a0913d2045c0118a3328fe25641cf817c8047282401181b1038a27a41a8820d04260c34064829114860fbc3c9871d20fa0f141be887281930c344f481671412008c0e283510422083410983cd0136032452183ef0eb2570c1ba8383278a0e52064ca09004631fc35c86e30192243c517430d838a27a45048351042208341078213028e053c4ac832914220e0418687792b86411484083b507de26bc73f824920cd0ca65048023038a27a41a8820d04260a4452183ef1fea1c72148c2130fa2469a0bec02303624e94417814707cd008e1e883e3256a290a00ec01d02ea05f410682130fc20fa41b0401d82fa0d2c01380150046084c00e83eb0fc20a444c0897f07a60d448d6938d07dd0a460be87e1022e0834148838d12aa078497b947f07a2285c194951926ad0a46148817d0fc2045c1068213065e026c203834d12325dbc1f4887907fa259a1a6c17d067a25441a8834c880f026c106986325ee0b948d7432f82fa084410686af065d0fae1f483eb022e05f43f0820d0426285c92488c307fb197c41443eb82fa0f241ea87e1271a07141a5951087d305f43f0820d04261d3486143a5aa5e026a197c33105a9035606a809a85230f441e983d705224bdc4b8429193b225420bec17d07920a441068213065e38b48c78ff8865f0834109832f03823d0c3bb830c87231e94004432f8382311a148c399061a07041068213220505f60be8291022e287c511898110e20f74197838d87362792197c4032e920c7c04d80c9125505f60be8a1f0522045c51189e50aea2554c318caf01b2041c50b8ca3142505f6148811702fa0e6c1d48951140a0f5c2578cc7124e32bc5a389f682fb0a4408b832f071a0f5c3c983c91bde4d5c1ff932f0b7221ec43f854b0a764e2c9c883912822051c0be89612ba230344ae4391a486259a1c6c32f079232bc1c684bb14e10e366579863071a331c06c83471946041c49b438d87ae0c7c64b8cbd12ca4d5c0758a4b29f2299a197c3c915020cbc4b892f7140a331c1e883511db2250a197c3c90aee03c45024291802e1f443ca81170b9a181c10885fd0bea084ca0d89f30a7e0cbc1c6818308220a44064831f0a225a4c495438da2da083483b821306d2454a197c7d10f2a14fc108820d1fca026a148c99d095e287c4d08a70822f0cbc08b8a1b05220e4410987d126e50d8680f8f42865f0cbc08b94a10faa4c8c0fc873f2b7e1e54bae82910ebe569c95a81832e5a0f441b0896d12aa246418f83c9036220dc4a8436191ee29c450b8347063e0fa2197c1170faa4c8c0fc832f2b7e1e54bae82911302251c48e83c90ebe569c0c1972d1322407c4ce814f063e39fc7ac432f804e005416481e71e490c36106821307190a461a58291125e28dc08b975d12b20c34197875f2b4e0d8451592b52942060c50483d10e7e28ccb22930f29c90d862c284f909d6289c2ec8a2e865f0d2c08b87d5146d0c361a58027002a261416481e70faa3c92148c34b146e4e3c08bc34b0522045c1868361074a0fac197438d871a5762197c98514120cbc49783fd14561e4c27f8a3d269e2564b60853b03961504517807d122a289a1fec3fd269e25621fec1632d8214ec2a385412d6e01cc03d807d145e26bc9358a26865f180c10685f501960cbc19e83351456026c35b8a3d135e0f3410b869721410fae1a58a090f0e0d2c4ac8bb513d10f9ea088a3285230c34584829107ce4d3c4a343e7841a084c0ba87e31e86430c3a6901e85230e941b0811706160a441f343e987520f241fd42918752083410984030522051c7b792652bb10f9e08b830d074a4d3c185895507970f24a1c432b8656026a1d2c30d06960e945118a4303ce281410983c92125) (q (ReplayFast.packedGroup 6 0x1f9c988858716a614e41ee87e7262226042c387b107e213fc4478b552e562d64218920a8a731f9c2cc856d0bbe13d42e093110b0e13fc447853902ce0f7431e88ad0ae22964b5b8b8c915b2df4b5b8b7e8c7b040cc35857319e51666a0488ad2982040c0b3875907ba1f9c988858709fe165c8e1888f0b32059c27f8b63089a2e1c5c69375282d16661d192fd13bd165e45b85990b2e53522e0c7e7130e4c444d1898109fe1704552888f15aa0d1c31e94088b831f9c4c385792622268c4c085c109fe470c44783470a2e26245538a9f089a1d640b2924d03ed26262bc8989029e277a4c4d30515ad22de2e08759116e50224c3d311134626042c385c109fe2a3c54291c3111e2a445448347089a1d640b38a73281117660be87228b37223c1a344d58af2058c2ec844d01c61d4c26a41f583ea166a4c2c01d03665ce4a988608930714fc304498183ce4a224bfce991ce525f66c0897d055e0adc701497d9bea0ac4713497b84863a424adc95b1d5525e672482b71c8d25de038802a92e719149d7496f986e34124b6cd6712da415c15f911892db0acc15b909092d725a46da8dcd057a36fa4b4c96905720afc70149699c4e0aec6fa49679bd6360471382b51b7d258e7ed8ef7021a399a4b0c07f2525257e4af917c92bb25844b1895d1ce5258e15d82bd1cf125867588e8305723b2a4afc2bf20dd257615f8ea692b70ae473e4957857242b24a9c67f015e0a8a4a7c14f010d03c61e480f08957135c255494d88560fba472cd911b3a0d8c6cc48b5876a0cb23fcc187032a19323f4c2511d5d1f1e45887c704b641a22a2c157081e57ec2a247cb8aa2158c0d04135832e04d410147c784c222c23cdc4750c151d8e1a891b2880f15fc203939a8da3051401542a98d1e0aa2366c6cd0da245c415791328da30af436846cda3b6447c158915e83af15040eb44a391ca22d43779224866717dc251842c83e7173c62b41e98c26118c501416b82d62e643e8879512da071e21587a882d72db4257816b114e2de20b5c7e50ff22db2080c10103e61f941d981c7083a12bc2f2830b07661f94024833305b21b34624816b079a0e746194101a69e07a43e5810083d34d3c0f447438eba1d841f4c41107d21eb20f4c1e90f361f343a1947f07921d8c689474383d251fc3cd87cd095e0f641cd87428ec71f1c685474387fe4d5c4388d5683d3161c080c7cd03d251fc25781010e86342c689856f0b6e0f6c06580d515d60f3c9c94743895e04041cd947f07920f4c3a193571aad1d0e08088a7095d0406257947f020107a63e6947f095e07a4080cd391a6233b41a881010bca547a0f4c7cd095e51fc07587630fd2342c2b793d517b21d0c0d9986303d2041cac147e98f9a12bc4538763895e0e6c6a88d1307920f4c9aa410199da12bc51e80c102022f9c0d8816707c2468a080d8632d060404207408b8fc6022a04dc7e901351b5e3b1809a85570aac36b494985564c7a4a2c2ab2615016e02d809a859f0b3c04d40c5818a026a4a0c2ab1a990126024809a913b0aac44e493f855646ba346c68d013524f61558e0492770aac862434985560d22302c605013524de9d6809a926b4e9c04d4933aac6026a19fc2ab067d24c61558f4a91c30aac470492d85565c42494c2ab2f1d249e155986e844f0aac113492585564bca491c2ab26351bfe15586fe84470aac1114921855660fa48fc2ab25bd246eba9809a922b0aac968491185565c7227bc4f70135243e15597fe920f0aacbf04905855654ca481c2ab2f1123feba3809a91fb0aacaa348e785565c7a471c2ab2dd1237e15596a891a70aacb2048a18556586a44bc2ab259121ce6f9809a90db0aaca9a48698556327a432c2ab25712156155925a90730aac92f483785564a821f4c3e901351a9e353809a85a70b4c04d421b8436026a417c2ab25a50b1e163809a859b0b3404d42d185a2026a165c2cb0135033e067809a858b0b1404d42c38586026a153c2a701350a96152809a84430aac11043318662026a154c2ab05511ace359809a843b087404d46ab8d56026a414d7b501351ad635a809a8fd31e5c3d187e88117525c2bd94110e9a575488988290f521ebc0258799098252fc04589068d431a8404d4829ab6a1d44b39481d903a1f344498828905750441a3482995f22bac9a78b09152e4f7455640cd819a026a40ed3310f99201e31383e6900b0ccc36647f98092026c1e680088fd70ac415691db271242623e6c7cd1ab21e549bc87cd1ab229e421547e98d66022a3eecc870c111f363e68b951a1e1f6e5da84ae8f9b1f34a9647d78736526c9f2416f90ca0f6cab8401781ee078c0b780168f9b618c53c87a68f971f8c3f287b91a6a51fc3e88d311a721f1ea6684ae8c83034432047b98fa21e6e3cd8c0730c62a043d3d68302ae054c643479b8fc603ec601947f17fe16dc2b793bd17b103eec3180fb020200743b8c40f2d05166e99495c902b2125c2cd97fc8ec70e4c10e82d30f5a116e3cc879708b61d5e2e787888e8707845ec471d9b021c7415782ad1b7d1c766fa82b31b691bdea6d80b705a91bc616492b08db3438476191d523b257ac8ed46d7808606fc973949c8da30adc87f46cd8092215230ed2ab0c391b1e29192008d6f47bc84e82bb22c51abe43490131f360aec7ea4017802e4982079c01701e5) (ReplayFast.packedGroup 6 0xadc6c082d7016e0b6c4bb4223834e07043f793890446137c28c804f259a38ec70b8e411ae23634231817717010ce611184df0a32013c9668e1d1ad238f471184631701069e02284df0a32147c0d3815f0671088e9c482cd044621b420e42238446360416680450a32013c966854f120a35b22a7c2cd056e153a111c2cd008a083416b80b711ba0b6c2f7822312ed153e16680450a32013c96689050c75137e13d88530599108e21380371a0260f444240c58c1e18dc1a0404f89be0314211804f0a321b7c2d587731265031626f804f0a321b7c106851f0a9e156c2a880c5039e0d4a2a8c04f009a146436f820d0aa1156e28c804f09861b7a2a8c8650a3e153c06184c3039e00aa26fc04f2fe6146436f85ab1051108ebf9804e883b16ac3d6438d84da225a19cc5ad03850ca6060802a861b0c3418c831d1a610c3661e831f18a9013e2ac854f061a013c3f782cd2b661242186c0450a32147c2ac855d0a9e057c0e0830d013e49cc1418490861b146428f804502be08342ac854f10a65f140608091081d013e18685590a9e013c0248853122a1894248809d0671013e02285590a9e013c24886772f89013e18685590a9e5374245812d06725ef46c0820d1f1201cc9c480450b5a147c2ad81c3018200ac02780912e120d4c729860d065217749fe4329840607141c68d6d0c760ca42118d8b1aea1bbc20e442386ee0edc6f0438d871a360c6fa83851c0d0e361c68e271b1a0e14721438d8a320e34373841d1aea35dc1c28d7c883b19f44d6841790b61056401869a871b0d1c2888409099603ac2ea88cd1046043c4d680af301e03ba19cd7bd11910c36106851f0a9e03540228853122a1894b8489d48523374c6ea85b483cb0e4c0a084b6805300a40f28415082601249349389052106ee4bf82b90375079693493890092079401484171fc907960249389238906ee1c68e7280531f94934938900520e4c0e0830c8053012431387a50f4600a421198532e5207940de9269067210742a884df03751546487851d1be106ee02487a50f4600a4c29842303825d6400980450376002220ec7a5005249a4024842303ca06f4c29890f0c4e1e8cb948339083a137cbac80451fc9137e9c48db2883b156c2ac851d0e3a152caca8690867324f4491981f13260ce4afb889d0b8e011438e85b48673264c88091f506724b846fe82af1bd10ce66c082af1bf500a63d187a5009200a409781bd067608bc9c4899313b616d4064c0c91c6106ee95f85c2819336041598dd28053189c02480290676607a014c1bb038616c42d680290f4a1074934862700921bfc3d186a306725d641728045019244044e141bb80521e94934862700921bfc3d18043037e21b40dd86870d464b843258e311b020acc26f81331b89137e44e91011b8906ee024886d008600a43d292690f46189cc0f81bb2eb2268471840298f4a1e8c31380490aa2157c2d185a70386007448380430f1a2774492981f037600a438b893d2a3a122c05284df2a62444c91c88e493bb49a402486a313b604cc4e149db8b4e168c6b78e21022e0acc6f448f584c623d24ecd2e1303e275e3d092e693ab030c01549d18a2226a24e5cdab1b1e0afc6cf408f881e163404749c588c6354c019972293873f1480782b31f3d270603080a0937f470412690e8937b42bc15f922293733e7c81682bf201d26de48885b492ef15742ac851f12ed26d67cc9003057e3fe24d9d1bd239e0afc846469f890e1db434f49b192e63802435ceff19220afc43549a9968226a415b82bf20bd26a689d82b32161269673882b71d0521ae4358efe934336041598d8e933f450c8ff82b32179266e25d82c893271a1c8428627303d0f161e28cd480430084009938686bb5f7c110801306b9262e4c58fe48fd71fac15c905a92e725cc15b82b3215525ce82d82bf22651a764c983f10cc21b3c4b9869c93271d143a585391be251224c5d38903d517de2fb898a87e31ea41f887ae93230f6c201887710fe4d149c895292681263e2c687e10be661642f7898b8bfe14e24c4c3dd293621dc96e44f78fc205f43d787ab0e961d143cc85fb09ed261e05e958f05a925f646f86ae81ef078c00e80bf018e03dc30448ff87464df2464c71d271225f245bc689303d071e3ca87d1038d22be3ac94c482f305e420148ada8223422452c93d28ad167e0b183dd08064f3443b887b0b3e4d149c592c30f69165e0b3859691370924a7043338bde0cca34ec7610d391fae15787ea8eaf00743ab411b8fc6046a0f4c03303d107de2b981f681e7078c079488f8dfa582a1f1c0492c3909d60229028812b09d47b8408d83e2025404683eb07c6070a398c2130e6e0f9a346c3eb0b690b0609682c086830ac41a0463d84921cc223bc0cf0d190a3614684768b8309d491b4587915e226c21885bb114915b62c287a90f5e4fac1f8c7970a9506061f887e72622161c4c08181163e15b45f68bd10b330f5c3c983a9029e0f24268456d8fce135698884ff111d06063f3931109fe223c1f887e70b0e13fc4c0931103025caca8391eb07922c6a0c0c3f10b821f9c0c084d48a73152c20887aa89ab4c444c084ff111e2f149898bc6830301f42bc83db02ca0e8c4e681810626209c46488fe87e314e41ee85c10fce4c441f891c30ada161465384d5195115b69ee83f18a72)))) (q (q (ReplayFast.packedGroup 6 0x43742108e8d1ced108612d8420882b183c33e825f0c6e105490d44df807602cc26f4327864e26b20dcc2810371077617a82f303b919be337923324621bac8c347eba1be425a0f6c5cb036607b23a8c4b9095507b60f681de8d6f37c42e7959307cd19be91a918b0dd21bbc8c646619042578c20145558aaa516a2fbd1f1057e42ca2b6cf811e8a3e14af58f868a9f130c02388e289eb19bc319437386e61f8c11743738fc63ef4991855b26620d642a781eb27122c240e084f525620fbc1b987eb20d9153ea3b932302624cc446e87e31f7a0d640e084f50ea23dba27ad3310ab62c241f792b126460704a3b87e305fe1714b9e86b7098a1e8c4c9954f1056360217fc01d0fda15b43a587450a7219842fb947709ea161494384ff0b8a24544d181c105fe1e8c45192bf0a9d268e27f89a30041272e06084950fcd25f64ba80488ea309fca614429b056001a154c03b016e1d443f282a905b249a44be42a9807602dc10884290552237413e82871e3d1d4693480b70fca06fc3a888dd04fa24ec48889cb1ac25ebc4dc486d90aa26da3a8d2691b5a1abc4369269037e1d4405b852f136d1d464ea8d928e931d243a883e693db17bc11049eb9af20af46bd49e1857a0adc7a349df93c2277a408c0b310210abe7a782af1ebd279e8f686ef22c5278e8b391f70dda47fa4efd7b713be46224f0d7b7057a0abc8a249df856e44224eec36d1fc5276e81a90251cd632047da49d59b560af46cf45b58f4216d21b0c3612e310d961c2838721410d861b082bf057645aa0fdc36503f51d1e3a397ca8f9f45bc3e786ef0dd6485a3e7c7cf24291e6e01f93ee89b3171c26c469b8cfa18f2009c01b0026147c3cd80a284b3437412c869a934b11341d480d6934315dc9d5499f9d7e3a9473b497b99da2ed469c436586ca0ac47a44979850e23724b9c05508c600ccaac80848f9f1bb490c471bac2a2e7a362d7e70b261b1237cc71b0512312a1fec3fd0f9d0d961b286f892df25bc7b5838120fd25be1b583691e7d257e05b885506cf2444aa7436586ce0dfc1b2915086cf3d841b38f5486bb09a41ae48b591ba22d4101494d829e035a092c1250cb124be80690151cc240447ea80891de50bfe10b911a8553017c03182ff05520c1a46ec2171895026e3d7809b0f511b3695883ef0d99216e8978e9d08c644c21b9cf7f23360dcc8ee437186e239e4742836d1ce90dc61b88eb907063ad21b8c36906e23b3a415cdc30566386a3fcc317062a07d219dc20d04220b5219bc33b066d1bc63b78c7c8d6f0fbc37889b08b2f1adc4af82bd057242c2226c1f5125e071a0fac1f515ee113406b85770b2e051c3fc8aef15a651ec9c588c52ba11fe62cb814703ea2bdc22680d70aee216c1a38c0d15e2304c462938b28f62b4a2cbc85b1055113642d947f068d07d649781f5238623720fac92f0ff20d1c0458af30ff20d1c99181e7154624bc0fa80d715f61fb49888aef089a15e42cb8ad28ff34d3c3fc48dda69e022c46e4919801e05743f3490781fe5b8c0154497a652572424b97fc91bb1fe41a3485b95c21fe49a78af70ade16dc57d88dd15ed1fe6570885b0ff2079c2ad8aa315f6040c56948e582ca2b2a46ed3b515a5216e9918af70b6e035c2b9885b11931e543e8934b0f51216e57b8ae1125e2bec3c9935d15460d0c1e894ff15a51fe606b8af7249223149c581f715a51f9e0e1958907d51c863ea95be8d0358e405046798fce1eba334c045113917ee3409635255d145e97092e71145137671989a5057e0acc75140818102035a1f2cd1d01c62f7a1e6cf131e0225e4af58f0e842f085c3f085ed0be217d42a585ef0c010d2e1279040867b0cf486482411d410cf612d82431d110cee19d90f304823b5219dc25b12f50cde3fc90a88663093c7c84217866e0cc41108217079e1f848fa8717045e25d210bc33b066e0d2c1db87870b1a007433c833109ba0cf410b8c1b1742059c19d83371cfe1f8457f8c43187a17dc1f285170ade49242e785fb0cd223143678d06867b0cec19b8331044220a41e68c2b06620cdc110833b06960edc4148787003a0cf438b871f0e411fe6825824f1cf51c8673f87af256225341178972867b1f84198833704420cec1a583b71052163400e833d0bee17ec33486cf0e4117ee38885fb0f5d1c8600e85f70b9e37146e3858d0f0619a439087450d5a21a483f836b1e7e064c3fc948089bb0cec19b834b076e13741988221187e085c41483cd19d520a684e871f214d19e61cc834a8be738d44cf434b803a0cc419b834b0fc2089c2f9822f12d917ce19b833106961f8419e833b0e2e1a8c2f98679238e0f3c414434b86760cdc4c7834a905302a44b79292900742ec828824f1d0d1bfe0a791048d3709341318e6e8d1f3ccc12d82431d1d192e8fb8c8123c90e2e1c595d88a9f153c3258d85070236e2325c36b06d235fa306c16d02d24f8c01545c3a2c23a9c8b28c812195156ea50842b803a10aa2a8c68f0d060b522a7ce091b7e0dbc6c34343836612ec0e140d781ae153c54c40d795160d0c54281b10aa2035c5444343951624642ad83431519156e4538a888aa32a242a78a9900922a344538a8a8a9f24640e344df80be00aa20ec5ad00c20faa19cc1471055088e2cc8346834f0b34ad984df1b62069c16687ef008a08340e083390446) (q (ReplayFast.packedGroup 6 0x20c17191fe81631c249014089a59e4792041d1ef06ca0a348b380ed1d96020c0868f150112048c874826904da0bdc8e091f723b60fdc05882c71bbe449c430885d0cfe23649638611053e4804bd6911081630d94044812321d209b48fb80ed1d960a348b38083021a3c540ce805d0cd2281c25691e51aa6184c23180b0824703b4765828d22ce020c0868f1506ca01740918669140e12b4c1c864a82470a348b380ed1d9608a40448365010601140868f15202627fc10686b900ba0b1c091818b0bce1b9c4f182832d62196430681c101aa3bb20c5c0ed1d960a348b38083021a3c54809812303aa0d94163912713fe067418f94d10f620fba091c28d04521ae41b282c7060102260768ecb051a459c809808921d25e0c424888706ca0c9402282251c960d4c8fb91e52bae4802044c36510a60d9402296e72402022480989ff033a070406a96c91f0e392c61e852323c902260768ecb051a459c041810d1e2a404c17b91db00d227fc7138e2907ee47041db818b03365cd2041d01313fe03b4765828d22ce06741b2805d024647040448ab707ee476c0e08f87005e05dc06b868521d20bdc78a80510b1a020c0d2880905d615a49639127199a0884942408993fe0a3435c808903d201740fa89e315f21f4c39141e983d20d92044c28d06ca1ae404481e913c502261b2808903d309b487481232382404c0768ecb051a459c36581c123ca3e1c01981770d0902261469167024647041fb91db01da3b2c0ce836500ba47dc14b82f71e2a02248f284c32f7a449c05797f32bb5048e0768ecb051a459c0ce83650d72048c141826913c643a4bc192ab10ba07a2091d0132d56067402e89ff156e0e6455e812301ae15dc2eb88cd11020ffc55b8ab307a62ad2091c19d00ba27fc55b8399202603b4765828d22ce389c7148175031606440cd81e11f0e2a6c01783450d0a2b04874875f284d03b61b2803f051a067435c805d0d06449c469893121d218e4091828523ee278c07694bb2972479430984ed0c3a4a92276c365041a0a3434188d309be017401f80ed297605a435c8123050a278c49880b300be389c714866907d6054c32089272d060664af384d9060213b43e1810081db0a3435c836502460a144f191f7126243a446991670d06449c33f819d00ba117423e80ec824724c487488d300be0a348b38683224e19fc1b2803f033a1ae402e81230d82117423e91f713c603b68f2861301da18f4256866892630d9410688d309be017c01f805d1c4e38a413588412d96162c50248d3851a1a0c8938365007e459c0ce805d1e2a02bcbd590e904d65b2c7a0845d08fa47dc8f286132c0a235496389312c111a0e1b282c706ca00fc146916711a647dc31a8683050209ac8e090e914063c5450592010c2223549559197287d282e1b2803f1209280e1b28ded109e22f4308890524011a0ebd28364851b06741b2868304fa09fc1338ecb23ee43a4147828d2c22213c45e8a0323ca184c5054a03afe60d92341c9ff06ca0174340c8dd05990a361668364833b0d940ce823b00ba280a0cec23b06ca459c0ce8ecb04c21a0c8fb82c7126d06761b2804522ce08ec35c805d033a2104874824923ee27f4340419d942647040ce823b00ba0d94022977d22ce389c714828d23ee092487480632e690a3650991c100ba0d940228e271c520a32509d16704be097412291f71d9658bc8744a0394060b32508c1972381283e17682d49417118c32d4a078986011c44e49b780864e1c0df84b9136d03861ab80e0940b05a4b9a42c1847e090c8e082c123ed0d9680981c11f0e42841b7836523425eb49004a0391ba27fe3f2920293fb225c16348478efe4702344c4c323dd1a1e9008365064b07047c341e983d20c92342c24700aa211a341c26104a647dc44b90a080bb01748f741e9a3ee07a4bf991e48c0716b4c0f42ab9b661c7415545ef803a0f9a2d6c6a713fa1a24a3285ef0b5a169c34286a70d4a03d4bac8047007625bc01486a318960dcc91e8677301503d634486a713fa25bc09991c50c0617bc0da84cd0d0603d434845ef92de1a9c34485ef0d0e04cc4ff92e1122a36ca4ffc96f0c061a1c08e812d026602fc4fe81c300861a9c344851f12ee1c7426682330d211a1e4fe81c300861a14343896f0d4a1a9c34186a3004235bc44e8c2f22024d3c88349fd92de1a9401486870d4e1a0c34486a30d0a180c09881bd004235bc7b292e1185e360422489fd13fe280c88085dd1ba60acc7184a0382621c74625855909be32124ffc13106e614524fec5590d0609d402793f892df1a9c34485ef122a27f44e148ed92de23b24fec1bd0d0e1a2434281171bce376c97049f9989607f24fbc55f23324ab24f8d0b723ea0acc89f49d59d6e3c224d1c0452e7a5f7cc1c91fb134609ec8df901103820dfc7c249a3b0724e248fb9165056244944cfc0b711bf011446f4973808a5f7c11d97f3307251944cf900f201a4044085811d025a24bc73082ef12e63eba4cfc045105e4e24b9e899f0be2268c1b683851fa226b691c8f229347011441793892e7a267c2f882bd06da0e147f992391e5d267e80b903b057a3f8a4c9d3cf1edd25361d983b511b9228e4af86ae90571dfc3d747cb8a32508ca0087cb0b0212a42b548218b0256242854421929a0d1a12cc25908411f1e3e3899e8843) (ReplayFast.packedGroup 6 0x5c4a192d16d03b2462a117c22f00ad0bde3488cde845f47f4374920480930aec02b402980921f9411787e505ee004c014897c85ef20143f2804913161f94117804885830b544b58dcf11450aae15580571e9a0ac47ac42afa22e0ac48aa42ab93c20aba14ed3ff24810a5e4f6894483b30af40ec40c9a3da44e415990ae811f162433292e4804b4aecaff871a8027032c00980d513e213144ba401381aa004c3d080251b661c7425f954f2389009604780130f421e9435886a5004a035425f84c706e6575437c801d129a173c064804302be05046dd919881933dbcbee93492a9e172c45a408f81aa004c3d287a107260aac00987a5072612dc0a0802501aa237400e84c70086030c0e095d5011e057a009c0d51352035406480130bba13147e440c98d5a1c7c16a4013804a035426282d512ce3f24262801d037a034406188dd0972130c00986f90ee61df4064401391ba0a5c289858900250a5e2e393d306661e7c27a84110b9e0a4622a937e80272374b84802b052225e404f80c904061d9c0094291b00e1cac2af89f7085a1e7c27a40c98f5a13d422d402581aa009406a80c90f4224fc06482910f461e5c9284291819216cc3d1879708260a361e081c2819359ec06a84bf01921f942d38dcb0521032606a84bf23320a343f287a9052e4afc1c580c92e290a5e20982972e2a0eccc274297a57e1f947a1428d897e035438e954f28c9045e6f38116850f00740e3426984d24e847bf426984d23cf41b5907c84d30e04aa84231846242341bb909c84630e0490341e9849e27120cec779105504d61dd83891dd1000631b883f0ffa0004a3340efa4d23f92074d3310fda4c449a780d7130213fc07486790e421cfc0fa85fb03022c045838aaf15da5914418865f11d2166a074d34f01ae03a40fa898103022abc9888b0109fe2c1c26a938281d326043ef86d30a92085ca7740e1ab82459411e909e8113410c8534053a3e219ec02940838cd612841fe405d881e5a8a029cec723e24394029916280af5ac44ff901300ae017422692030fa202240709167062a480c02b80830fc22072041c08901c2459c18a80e92406015c04191ff00ba04d406b80ef0f7104d604480e122ce480c02e81350fc22c5209ac08901c2459c18a920314b612bc04180ef23fd03a604191ff240601740e2820301d2476c3e0808901c2459c3fc810101df1c1c8f740e980ba03848b380892406015c04191ff01d203bc09a83dd0da62b7a09ac7d903e903a602e805701d103be5698315095d0386044920300ae020c8ff805d05ce476c07080e92d1a2b4a074c3df07b22b82070c08323fe01741748f1505ba449c05782e321d2016446e823b00ae52c40748637102a47dc3fe86f901c1022602b808323fe017404481c501de459c17382e905c60b748ed8f1521d2449c02c80af01d2205440987fd25ae234414e85e904620f4c22640ef81120784077823b2406035409a91f70ee60674765825d108d0676900805700ba02a4ae591e513760d1c2918324826b017412a826104923b2c8748841214102260779203010647fc02e8203026a1c243809167011247da09ac05d040603bc02b808323fe04d40fa81010636459c17385fb23b504d68f7808323fe035402e96fe81df03549018057010647fc02e80ef23de1c1c2888135156e2af454d8ab91826230459586e3158104d602e808323fe480c06a91ef0e0e144426b80ef040614542c58e271c520704aa7879f003a0ed436b40ef83c2015c02e81c11f0e504421040ed8e0e5572044c26104be2844765405783d203540768f150112459c0ce81e9058e449c05791ef021a3b2c04191ff00ae47dc80996b124061c1c4ff805d0a221454aee84cb08ba4794309845f21d201646f6884d102e03bc0e28135137e18dcc1688d50cb507a68f7808922ce03b478a810d1d96020c8ff819d00ae47dcb5892030e0e27fc02e830f062e238413590e91bda213c45e81e90a2a117432e41e9833a02248b380ed1e2a0434765805d13fe020c8ff91ef24061c1c470826b21d20c5c02b91f7098647943098460833b022404191ff05aa15444a2808323fe02248b380ed1e2a47bc16a80b70ea24284809810d1d965ac4901870700ba389c71480d50a2a1174243847d0382553c8fb91e51f0e0954563879f0d8d03b602e808323fe5ac48f792030e0e557426d80d913fe02248b38e271c52035418b83130f9a34ac0e68be70f7206cc0b597af132e1efc69c40e190024702058c2f505a902264ff80ed21d2020c8ff805d05ba449c80980b11d96015407091c1049609a446e81e904fe01148fb819d0c6e227478a81c1253a3e1c426802f02ee2034043845d08c602220f4d01301c207a48e04269a3820b340f4d0a106f60c92070d01300ba048c07087790d0d03860588ecb00ba048c850901301da43a48fb819b033a00840e080e0833b02c476580ed21d212b4344864a83376184937418ba69e05aa091c27b0d0102c604191ff0162480c8f78073202603b4874830b010647fc02e82e90246177408a8f1511ba228440f882304fa47dc46388fb21421bcca4c95d10f99048e16690a1010647fc16e912700ba389c71482e91e2a048c0c580a929724794160943a8317121c23e91f728824792091d0a104760a1cc1691c1107659dc1bd82191f0e479423e83c281db))) (q (ReplayFast.packedGroup 6 0x2334440840307a633e204cc279011b03cc6648a5508c20c540728bf107b2055c0d48421170a05f458081f1017e5734063808d1a8a12a404c8173189905f6079846102ae03945f88cc9076206a20abc46101e6240c079846101ca2fc49a78b8519920e8c18a83fb19f103960728b09035103960798461120611840d980f3062a332452a80e50686070c1e88147080a2e146638157160103960798cc908c2078c0f08b01170a0e8c072415788c203cc6578b471a8903ce0be80f3264606a2079c0f32486055c373846101e62334440818b07525d2410f82790801087e079846103160ea44668881003a05f41d9840317a20f441a1418b88c203cc1eb89cf08c1055e23080f302ae33dc2cc83a90792350ca09894a82af1184079817d0fc240641e48a0d15fe33cc92488c5271607dc0c540f388c205f4079815716c605ac3f0978682af03cc3d883f1020103ce10f80f309421182079c029003a0c6c0be87b108c251fc07981572692331c1f79365178503ce23083c907ae00740be831f14ee4a6c4b280eb0d7203cc3a7864082af05f4552968302ae618a18dcbd128fe116499c8cf2843f1b9c23084b7003a0d141d983c9063610045b1821f185912de23084b707925fe45b1947f19e512de014817d08c20f740e287b107de402a200c461096e33da0bec461080205f40f084a196c6229c5a9417d82fa11845e888a7178510061f8817d080212842308cf717a20c7c0f18ae2894311840be84a103520f5c4e7418b88c2329c2cc8cc282fb13340be846107ba00740c58181011645ca0c5c461075206a43de8ae727ba062a266c46102fa4f74200831f07520f7457181f903521ef4573818b828e5044679417d880211840be839b03160c7c26681f115a91336230817d07362d4a0c5c46102fa00740c581a9099a2d8c0b5961915fe2e02266c399003a1ec425fc98f020105f600e8461097e062c0d48345079e0f245b18cf7131e1f840be8191076a17944218f42897f1004230831f089a06a41a283c9097e07c457144bf88c2100418f844d03521b145a9444d83f24d3c06b4401880211841e48461097e079c0d481e116c615dc2268ca68803118425f81e7035207842008b6314b6329a200c461097e079c0d4879307ae100443b887f268a4e443da853b0bad12fe25f947f08c212fc9a781a9099a0ecc9ce934f0352134429e8cf289a34d3cbfc81a8899b118425f934f03522f441eb947f17da15bc2db83c927b112fe25f8bd1163e11841eb879307920ea42cc84d128262fb225fc4bf08c22d8cc338ca68993053c1d48178897f0f2c230411b803a046a0c5c181031512de18f8ae2894311840c081e7269e2c7c5e88461003a16640458bec890f0ea4a5444618052121c68b874d005211840d484a1090e345c6578b710aee175c462938b2f96051ca3d8cb2890f00a4672802908c206a42438d1b0ade16dc9da8cb2894300a45ee846103523394243853d1a35121e0148a27038d1186014855b1a3611843ac8cb288c300a45848bdd19ca4d3c5b8855b2d82346a22cd86301fa036422c41578166055c0a987dc88b35f5c07940fdb0c62634b4180fd081d06a60d48cf482df0f6c1d1816502dd06a65278459005234642308bef03523312230c461149e117a230cb83176a331222dc0cf065111660e38d4681e703cc69e934f16fe2c245f5845b19e103ce22c8beb149203cc5bf845f8f4e618a079c02901e634ec68a93c7198103ce014845917d6292468a8caf03062bfc0798b7f1a8234fc57e857707520c7c4c88cc088b311640148d1519e24f745bf961928fe34ea22cc4591a81116e01493dd1a29116652481c6889b0e8c4c8442d803a2bfa210c1670aee0e8cb28441f88ba12b4218867088271c3438791f487ff0384865825520910ff639d87351edd0fde4a282d487e31f8406943c3a4fa08e21e0c1d50601034e06983c110a60f0410b893e8783007427b40f981f20de41c28f7481a70f0400e80d30dfa085c34e43c181a61b24367801d0c010ede0d9860685ff0fac36840d38ce6085c00e872305fe529c36e80d30ce61a8c3a286b685ff085c3398723076e0bfc3bd85532b2600741f843b7803a1d743b0854a85ff085c33987232ba61e0c394801d076e0f0417f93df0d461d1429c86b7052211642af84512a8a133428643c1842e19cc2ec43b7842e19cc39187a30f050ece1ee83b6802f0f0455989a70766005c5ce43b3934e071c6148c1907822acc1d98c2526ba16e40658c1e878300a41d98c251836269c60c83c118520f5c1e18aff1846492446688812ede13da1e1c4af00520ecc6128c19078230a429e8b9d18360f5c5a383c9184660a46578b2c878300a41d98c251836269c95a84c903060f442578b4718450ede438840287670ecc5848b9c87670ecc4498ab2876700a408583b3183e4d3c5968c1b134e156c3f18c29030212bc045986518463084baa8c1d01525cac53543b38052306c27f80cb095e2acc5848b9d0ab651dc61484eb30ca30821b2c029076d052e0bb8fd503823d620a4c14b1eb1021616a804500ae43f405782091d4e014406c8087010a15340e08f592d3e052442b89052c550d4e0b18c0e83d301540f440bb8366070c05d80430c110cce63f87952b7e1ea43138745003a107a192c4110f510766192804983b2012485341d983b2) (q (ReplayFast.packedGroup 6 0x1a44063881320d608640e08f59012a0dec8aa4189841e0a6c10c80c70802018ca2b8199031220ec38987831ade116c28f973490770a6c2008219012a07043488483a37a42741bd8f828803031c10c838f102607040de869101ae120c107813703fa088c7108e1f016601a406780d509fa112431492e10056159c22884012e41120e0e084c50906201622486158f4a5c82241c4c50e26104e2ee980a871f023499680f30446131478c4219818e204c34880d71faa3e6c10c854d108239848078031098a1c4c3c182cb1f82104c808861528ce20ec42292ab117622f44658faf05f640543769605071e4972209c0c710263f5406b8219201e1c4c3c180cf098a21042a686911f36512c806841308ba120c2398ac7015736846cf87730eda4ee400e80ab0ad61a7e09f845a88271c4c4024219818e36846cf803b04321a7c80742198432031c054900f269e13148044219818e210c80686911f36404430a88131faa104c22e886101822b1c10c8845117a581480a88650f4a4ee2432cda11b3e403c3a887a12e29218640982a905ed210e996847d201d031e0638129025a403a17bc2f72389031e41f884304f2031c43091c505aa36cc38e81bd25c2007443848618d2221948dc81310445031e41f884304f2031c93497df10c121c606581c10262088c27e932d089211443a4972090c309e406586af038204c411194112df61bda421c279112e210c423c279112e032c423885d8ee61bda423c70d0c3e22da421d1c505aa36cc38e81bd0e1a187c4ec45578aae605a420c69108d21dfc42088431d4e095c835484384ba094473c48419d76422c1299154907f04bc099900e90572e8c3b789c11c46375c1218dbe849b097c12690ca902f46fc8aa824921b120560e1840f016e030436782d481eb09e407a981e87ff118c8b040e181c20ffc87348138d9e0b42402c7e324791f0631484c704f225bcc0f45d381e60792209cf9b04aa4042079c41301e516de0e185b5836e237a1e7c6eb0dd245921cacecd23ce118c8fc43479d1e438c23190e68673032c18a82788447123c876808c83eb0b544c385b481e3071c080409783864fb404b83ea81d35cf43d640d7850e03a4078801d04462ba406b947f068e16dc2b78ad108be4f5455040d781ae088c0fa83a901d22ba42bb80f12d0a2b443ac8a5b079e0e542e985b901aa2b92111c0f101d207d411180d707922ed43e0833915b5088e00e80f101d251fc22f8347100a088a19cd0d10672252a402c103268e2aaa111c0f101d22a7c568961915b503c607481f515da2c4c11180d70aee0ea40788ade8447088c557894308bd088e0748aed15be07d4589939710664a649c588c124920d1ca08947f028e51c406b40e983ea4d3c06b822324e24d3c06b822303ea4f74074934f01ae088c568892b2936022c41381f7068d088e99181e715422474402934f01ae03a40fa808b044520165848aae9003024c04647f9a6fa490a3f6c44f01191f9e0ac858128b21f9a0ffc1ff01191f962c1808c872b059446088c527764e2c1ca836b28f51f7e107800f003201a430347d9873603c2092c583091500a601481248fa700a44bc41238052048a3e1c02913f11f0601489a48f7f00a44bd46f980521be23d3c029226d0c36014830c87cb00a41f241f5805207d23d1c02911691e0e01488e08ba300a42e8475f80524ac2012c02900491d7601493628e9f00a49b5473580524d42398c02925451ca601494fa881300a420447218052248238dc0292c3d1c260148a3c8de700a461f46e5805228ea36ec029147d1b5e01489ae8da300a451b46cf80522372101c02904051b3601489588d9300a465f46c7805227a2360c0291a491ade0148c388d6300a468e46a580522f7a351c02919691a760148d228d1300a46904687805228aa342c0291a4d1a0e0148d2a8d0300a46964679805230ea339c02919cd19c60148be08cbb00a465b4659805234a2325c0291a6519060148ce88c2700a45ba4611805232e2306c0291a5d17ee0148c408bd300a45d045d9805230f22ebc0291885166e0148b728b3300a45bb459180522d422a5c02916f515260148b2e8a7300a465244f580522d82276c02919d513ae0148a0889ab00a452144d180522f92266c029178112de0148be2895300a45e744a180522fa2232c02916390fbe01483ee88c300a46984459805234e2210c0291a6d102e0148cee880b00a467642ad805232ea0ddc97f037639e41568e9a88031cc40a24331ab8a096c19843fb898e085c1d9d7f305810ec62c49572875f1c340774345816e24421a1c519009e4b3218dc1c32a7a06d495f4315a8ca1abc4b997bc8103023403f8080843f1b945ae86e908c90796247808c83c700a436641a988161ea20c5c7670ede173c31881e482fb027c0464173a9421c843ea86270b2103ce55f871321d90236143808d01e60fc46a441578182033c79380eb81b20eda072c0c1130d026647f9242811b0a1c07980991602118407281a9269e2e140468cc902ca0e8c18f96b319f102360798cc908c203940d4934f170a0e8c0468a5517e2079c4cd82790182033c1e88b010c120c7c06c83af0221039607980e5170a02645808461063e023466480eb07622fc2075c0f3195e618c06a8d4501d603642b7978c81cb03cc04c8b0108c20c7c66483a32486) (ReplayFast.packedGroup 6 0x3ebc730819b2021000e033800309fe1774282808d259e02aa001c0670006001426184fb018b0234055ce612022118c806400580ce1c7c06b80030a9a011438980570e0e1b9cbde889d018a11740668faf202202c480a400380ce1c7c00184c309f6023400280299d4e0ffc8b2400580ce1c1c00184c309f602341ca8347097212b438986e7000a00a46b48d6b1d360b1c04ac0b706cd00a602b867b2f06212445f800b058e268c3078698801744942319120800b019c26184fb011a0d1c3838395051e12b438980570e3e1b9c14d82b106820254058861723c5000e02280670e26015c383871f0dce5ef4062845d019a000c86590eb21ce431c33d828f2666183c10482b10382235446d88bd1e8a4b1c45d880d10c658acb2386c30646002c002879307ae17acc218755265d000e001916522d2183ca59400381ae0434014867d000500a606b810d224a44a4782889d0161000e02a82b1015647e478997831e6a3b9c30e85e71092000c40492d7010e591c0ba83d700524762055c2b1015503367538e8f1d923a6c30782b10d35031604692cf0a1a0d1c1ca84cb0cf60a3c0908ea71d3649dc43a82b1243502c633d860f0fea232a033c21700ce088c05883fb019902c611180c705264b3c1a482788157183c31e4067842e088c06b8f67008e02cc0339389041a18c439280ab259e1b7c2be84932922159c22981b502aa051429387371be102ae111938900ae1b9c25683fb058e458c87291ed018a448a04acea71d1e3b240628e9a80cf085c06b8f67052601940588724806b019402b860f01aa033c00c80c7006a02ac033806500ae006406780d5018e00d40558095028e0384bde8125049e09241268ea721fa205c33e81972dce372408f92c122d6117478486df11a245844448856824b18dc30795f1109e22f4092845d0cb5049630796891e32279a070c89b20d502ae06396fd059a41646e08f9b01561a3c1d381971b92162441540ab8cfa18dcaf88ee110923bf496b82e505d2220c84c90a30dd253241eb85fa812b02541668f9b03823cea04ac06500ae035406380950c1e019e7ea8f9b0dde0924bde95f11f82212433e8790806b090c000806710ae000c01a962b01020b0c054889b1fa902a60338035012b070444d8f5881033f040e08f4c80cf18dc121957480330194063801900ce1b3c3c1889712d241aa033c0191b3e07046c38519018e035c06780d52d2e1dcc715863b061a37d43f783871b7d006604a877f0ee63cc40638065012a1df43bf87730eda006400e8ff90152030406a8da100ae035c02181bf138239840709697015640342f08067011a020403e8b3080cf156c73080a91b42035c332974d2a4a4a042a0855700ce40547d7854d1de619ec31c824b2dfa3b847e040e1a72a1b2c80740ab812a1db406380650efa1dfc3b980191b42010c4e080a901aa5a5c05587ef249502ae3be80c70152035406b8fd50a9a0c34807851508e602aa054c6cf0f063f5200cc01d1b423cc40df8545003203044a08814812b07046b9877f0ee60e4a032c7e30432019438680950c3e07040de80c710261a4406b80a9098a48f4365815108ba1fc442080e10f060c3406780c1024a1e9431d41258e1a48f426286150f42549400e85410a16080a070cdf520d645844ec8ac70f4a5a7a054c0c71026458c10c80650e1a187c0e080c701ae1e0c06a8f830f4a14d4b5e91f3061a148c8f04095818e35bc7104065818e204c03280951bee379416587830e26388204ac065043206f40638813012a02a40708125026e03543c18df513ad04de8cf9122824b131491e848508ea467c6c087c281c3019410c80c7071e03842c4818881c3204c06b8f67044602cc2638047270e0b2c89140a984320704063881301ae0b242ed85dd01520e3c7b385552d7e038440840a9a69e515c0548453024a5d0c2964095812a1bec3898219018e204c06b838f0ba63d9c263804709fa22746f185530ace113c22982cb2bee10041e040958432031c0e08691012a065c3d2839281c3156428c84490915025601d98152a39019610c80c7026e01940cc85890151019609b80c71026025414d80e10152500c9a793b1247a388409b803b018e0384052806501524d3c4098219247a458c3c180d51c3e1f0a070c13700e6031c4098691012a038414d82190382035c0fa84c50e26177423e84751ade1fc43e18df51bae387438e8dbf08120c34a1d89168f8700ec40286158f4a1e8400e97590d661d0a0fac219038207d42279743091614b626387a52d7907d606388130d220a6c0fa81fd01a907d629680c710261a44710829b043206f43e180c11c3e07d2296c45d012a031c40986910dce14b46e08df71c4a20946ec452d826e00ec10c81c1037a1a440638615091614b42b2855908a2145c4e092e107fa065c00e88070725185609b82190382131c30a9078900b27ec4e04137853608640de80c710261a4406b838f100a20ec0c481370446124c99080b3098e378c2af81f49077031c41d8218900b031c10c838f10261a4414d8df71bea16240de838f01ae06247b38223264202cc26381f48313070426287130bba2014a364095843207040638813031237dc6fa8095071e210c200957b098e2012421c0c7107716241c74401818e08641c781bd25c2083cb9a8453092215ac31485ce812b))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc001404fafe6004a018c2170005001626386290006085c3014003800a000c26386290c064cb4224857d0a3200749c480ef0e1a019438987a10f4a13f40e7855f016a149a008c4910119000e0028003002200a4315861f044604c493491c48053032c07a401180060014079808d0a125f22001c0030446001430f8011001200148078e211c3e06f44ec4011800a1c348fa400381ae001426280310092000c014800520d613142d6981f0c4e45ac008938700860e1c7ac4011800a37d400880c522d90126262861f0e1e180a018d389000900a63898066800b013c06b80e1018e00142a6895f01090016029803100920e34054802922c2015c8b2860f1d4e013c33482fb095a45a40028d530c6a222c32a408580a643f41048ea7015245840198427006201241c68029011a4594022833b13aa01440578085095a354c44287f30276030c956872a810b014c87e89d5015e3a9c028804f01ae153410480a9006201241c6893d03820aac0768085047608842f68238810b014c753805121fa02a48b08033084e00c4024838d005245940428087084602c409e835d229503b675391610066109c8b2880910161fcc44381491a0102a6bf9803080a700c4024838d00a6013c06b8003140e130c2a789d5021a02a2063c031009e035c6fa8343018d0386018804f01ae37dcc1c97f300050126024803101c203b4bf991652196015c08e95eb22c103b6c1c803081c3015c08e803100a6013c06b810d13aa281c063d839000501260188053009e035c2a797bd095a60e400185c28063014c02780d705aa153c018800310ba0122018c04f05aa031c0768f5901c200c2076c0d703820bb42a640e181c241aa018c05705aa031c17791690cf6014c027854f22c2109c835861912ba00c410280b700520e7c23486352666235446b85eb110e34042198741095a0d84010938700863d641b792bf2295031e029804f05aa153c063808d005202dc6e7896b136e41ac7ac80e1870e0482063c95d2196015421b805720d61864029804f05aa153c8b080b708ba031c9c380432a0a3d64a5b80e10d2e411c8b280ed0c3604861b0906b06f61de441640eda0d600c4446880f070e021c1b0877901610386018843314b22234407894e818f014c16a80b71b9e25ac25c812080a7165cbf98052809f013c07080cb0b2e4b3c029d8390445013e06580e10012031c71088b3067603840298009072e03b40b580bf018e04940278339038204dc0a5891104e1052e02b811d055605dc1574137afe60a0c111412592d60b544c381219222553c35740ed81c2015c00480c70cee279a029c0e100a60fec04a822280a7038402980ed0e4e1c9433a80c681db03b416a8551128903b602980e12fe603b208ecea705623a6a076c2232a76225a029c0e10b2e4b3c02991f481c304c4066c0cb062902c60a59154812b60e42cb405381961b9c06380570676025438c87010cd6198c8b184110562448c02b8e211c3e165c1368053099602f4aa7900e812b088c08e81310e0e24ba03ac9110f59000e0858223000601d46b48d6b012a131402b895d05623a6c05b85b510d9025604a80a980ae257415897bd1d3502562d6981f24d218ac0dd4003861e042c11180951ad235ac76880030e26015c4ae82b1008a3a6c05b82ed0a9a06f44888926812b0c3c0858223021a0024001871300ae0aec1588095015219a450740a989f60bb4005808c812b3c3c78989d51dfa118cbde84fb011901d6004810d0216088c3c180a93016131425c807513aa15344f58d77012901d6111810b00121e0c054980b01a2088c0858313062e602c26280570f9a1c243c1810d00ea0234289807d015603fc0b581c1138d01d605985bd0dca1b74384810b09d2162439586832e12112c95695f7027607143dc84af02d6059403c8075248615dc46093fb09a6133c33d8595093e1d943ff87590eb623bc36140a98216088c2ee854d0156023427c86692b425192033c0d722da3b4449f810d0cd23c5a01ac0350006019c05880a905ce033406184c3034e0b3402280c5041a03842d9879501d902a60018067006a069c1668045018a015c05489a281db181c3af86d881c3011406280e8819b0b340d38045018a03a402282cd11c6069c062879f237217740e096c90dbe602a062c4c51ade1e84bac40a9afe602a2058c03500ce0b341748275140e015c4d180a98dd23b3487595eb23cd00d60338003015200d416382d300ae00140589165219643f431b867d1dc23c2406a96ad2ab902c60018067015200d41698057000a035c3778ec9021a404478985dd01aa03b201ac0a901ae0a4c032805705aa001401a86ef1d920bd40868f12806b3a9c8b290cb00aa00d2054c0d7062e02a4149806500ae0b5434b854f0b8502a606b83170152011406b8317113a281c25685c28153035c2a685dd01525fccc0540a9895a130c2e14067800609e406381310266032c18a80cb210e03d2002c3cf22d21bbc8fc400380ce000c38f85090a06031c14992cf02620312001c0670e261c7c001800505820352002c0670e3e000c38982c100ce1c7c3838713000600142ee80570dce02a47478ec91cf23b3431b867b00021034475814c8153015c054916521ce47e484f978325d207ba054c057015243ac95b90488153015c02a80b10152428a002c6af1f36) (ReplayFast.packedGroup 6 0x9fcb9e934d2e7a1eb43cb821702ee5754a1a81330d9e09f4133827f01624d3c2ee9107004212b40a540b1811a011441781330d9e09f4001826704fe08342898f0d018606642b48565016206241f783590ebe00ac42d8145056e0704a348ed6833312b4367827b04ce09f413f820d199a154c0c487a302950626a78810705ce0eda0bbc7af2e7a25d20a8c4c31095053689c9223056e47b20a5d2bd13b505263f789a8827b1574a104137826e413485b824b0efe423209bc257048243dc3bf90da824b0cd4b80411dafe60472091c7ef2fe6123a090d81f124a4efa08ec6cf04fa09fc24740ff8e3e144416d82dd09c503ce277808c815f0a9c05740ef884203b62768599176a0ab2070cf951caa043477540c7842e5d9a062c58b011902c622b971a815f16b416a40ab8f8e23d445887e91d0102a6816902f0dd63f6a03bc54103b9013e027922280b33a7c15b804e80a7123c04689bd009e0afc214404f9d16487201ac5f7245100ce395808c80630f4c1ef85e8801718acb934005a2ee118c8bd40038006001400587ef044604cc09180ab0c5e4d34029800b006202ac3178003000a1fbc1118133006a013c02b80330d9e099c11d8045041a023428a8513072a0d1c03b84ad099619ec05480591e72050407f8e4880a7002c00180050fde088c055862f067e014c25684f9011a01dc0548059269e5c2a029c00500160cfc00187ef044604cc01880450042014c9a7815e80ef0014001800b0fde088c09986cf04ce013c02b89a3006a08ec06b834700ee28c2055c915001500d602780330006002c00287ef044604cc3678267047600d411740a9809e015c0198003001600143f7822302661b3c133823b1d8a3b347648ecf1ca2185c14786e91da652b432b4059809e015c0198003001600143f7822302661b3c133823b1d8a3b347478ec91d9e3ad42138617051e19ec37482070e5d014e001800500161fbc11181330066011444e9387017244049a7820d127a0fac02780570d9e099c09181c30bba3b44029856d02ee08bc0b5404f8006001400587ef044618ac02784c50c0500ce002800300161fbc111870b006618ac26289228067000c002800b0fde088c09982e705d20b7436782670476015c1e680331d8a3a6c7478ec9084e185c104867d015e016431b95f310924b5c44388b905461cb43ce883924723b3c7288ed30d2e28c2019c00b00662452042c0b90ea1014e05491be8067000c16e800b000a1fbc11181330d9e099c1748057079a46e402882e70db2048c2f8862f13460214054803300a502a68dd95eb21b1021689095eb218d00ce057803280a7002c00180050fde088c09986cf1346099c11d88491016232c1a3984303823d12019c0570cfa268c96b888705460efc01991e9233a48e41bf856c806757ac68090d724721c0a005c00300160b8c001800b05ba001494180a90e0a021402b84dd167e01540298427006626a4099872105d202ac11d828910d60b9c2f8862112da26c41c4822b10924b5c05890590cfa02bc15187f7077e04ec1ad907a81630ad41be912a8157000c00582dd0e0a004c042890f0c7e10443d687730f55021630f80848153000c0058005044604cc38580a9098a0dccc05822281530014001800b05ba015c26e83c5167e57ac029d09b056a4482005c05300060b5c005405380060014029822302661b3c005829524d202dc004891101031ddc3d640538006014c00580811b8236fc4af8f9a81031b3c1448081009202a44da8f1f24960d8c9538fe881531b3c14481c101520dec6c48d8712bd02a67088e1312bd020680781c10905002e040800b000600140548223009e13143018627026623f44348370810f187c04340818016020400282230153187c02780878026180a040c00b009e021c00284c50c06189c04080a91f02070480640a9870e47a2040c0870016000c09984c5009e180c31388fd010221a48d2408180920014040808d08c63e140e080aa8103001402780030266020426280491e52104c7c54081898a008449e88e700920704021802b113a02e488085832a1612442ac80c48017021c002800300ae13742f982b5224244b405481330d9e08ec063886b00a202c4892800b266652dc04040b18266015c15a80b0818f015c15a82e1167e57ac1e280b18df225b41be837b06c644ac7a692a7221d02a602b82b52245021e85180870152000c73c89a90e4209cc59f823b00aa57e4426880d051225b4058845d214e5b4400181330bba004c78640b1b0863cec0e091b88153001484d808700ae185c82c8e790006088c1e2813308c618d437486cf296608ec824933311aa4b1c45d88290cfe0b8416f84af0d8621ac4d883e112a5021e002909b1cf2000c02780870446427c09984c50c6a1b3c301823b0c4e42947cd81c116063cea043c049213902160098922809f001400187170e22088a002c053000a000c0238085097a130cbf98087009e007405480c3038206f47b2801305ae0b6416d897703da553c1018563129a0692054c01d0b8a26a405b82d705b625dcaa7404f868a013c0424087810a130c8074085afe6011c02993870172227447180030d9e08ec002805709ba46e44d481c1289651bc1e2845d0c1e085c04285dd22020b8c59f86372afe232a042c04700a6238c002897480cf54dc16e89a880a7)) (q (ReplayFast.packedGroup 6 0x25400e93dd011e342c989808d0b0a026a01ac09d0f521e54080816b0e52025400185cd006a080c74a805b028e5e7c3de40a3af9e12ba04fc00301a90276215809500060354080816b27ba1cfc04e874d1a1502760b188f7090e0f742dd8d50812b02544ce81c6812f09e406b4095895e04040b58c07176a2f62049c0030c0a56fa047ccfd17ed021e401890104b63a5a03ac5592e6d019e33b808c80a7023428380d6809b13e40464041800e000c106804d0c621b7c96780411c961d34a08874325de1cf40279095011e1d34216820d0116000c13c829125fd013e00183e88083010402694451c95010610686310dbe4b3c2be80030e9a1d0c3c440299fa227747ea4007800e00a436f92cf013e1eea014c0070082000c2a180910052054c00e83288053001c02085430052065c0c6801d012d00a601496fb072500a6a3f8006804308c40108f3f06ea3e0a010c2311eed001e01080410052212c316844308e211fcbbd80070f5a013c0af813f2f761dbc222404f808200a4425862d000e17c40a240298e9a00d401080070f5a013c96080292915013e01081c10346001c7164035800609e2014c01b13250086b32847108fa41e4ae5874d005215f49cd801d00061acc3538365013a024c010869f03e500a600186b30afa1a9c0144007ab96000c31886df259e15f400386a7037200a63a687568043168c2d285a7004259aa003c6df0e9a001a010c5cb0b8a080a003d2cf0c621b7c1a1820d00061eb4b6485a5082207043b0857d041a01844e54003806a000c010802900760cec03380070dee25ac16a87750ece02dc20e886c800f00a4946802106765cf43d68345000e117c0f14007804200a4b9e87ad068a000c01d8007009e5fcc9c388a52baa0a0441b953103f5013e014973d0f5a214c00180290042014c0e0833b000e00d43f1804f0076030c2a087970f3e0a0401d833b00ea028c00d835b03f501d6049883705fd014e01480b0809f014c0274067805200846e780290b4a03a2027c20319bd00d60108035005349a400180290f36004a014c007000600ec9c3802100ea1e6c001c0030fc600a2001c003004224fa014c003004224fc001802100521e643d083f68053000c0148021058249a404380030052001c01092691b66004c38e9759008e602c0fe4003933e4e24b9e802113be000c1c282ab03825192014c02100521f8401ac7ab0f3225140f54029a7121ab40038021127e1c3438981fd11c6011c0274007800e4e2401a80070042187c1d78028806b001c01a81310252019c99684c70892011c31484fd1bc6157c2278451003a15f420880b52922563c8cc4067806a04a4098800700424e240274005891e02340028eac809f000c033848f011a000c027809512ae001204ac95b0005013e2319292800f025405c808d006a008409881290006165c10a97f3000e001415e804e812b00d40108131012902e605c802130720b540ec8677108d02e601a8021026204a41d9848e806b008401a80cc8163008466f40759b661c7405a87a11fc900d601a80bf1259016602c900e80cf42bc15c917a80b33e7c15c8fda806b4e2401091c480471304bd340218042084405b82dd1222008c06580d10d9e00d42a784b9098a252438f82d705b20b6c0f680752332019c015897700b2177415440758a9e17142af85c70a263b8c92780530e55019e0108023019600d405b84c512920b6c25c891105ae1c7c2a786cf01a20b74108868d06e6016672280932d363b8cabd4035804202dc4a4802124d2008401180b700ea032c36780d701a20b74108830b0fc239fc1b987730eee24144d982d705b20b6c01a8295076e01cc0298101013e023408a881f118e5744907806707e61e9a029c2030551008e0298133004202dc48880230f5a049409789b880a7008405b891100461eb44a4805900064e1cbde804701621dcc02940b1804202dc4a4885506e603fa02cc12b1275008e93480218042008c10b812b019601642d6892501ea1f0431580b080b3008c065812b004226a40a48059029902c600180c9091e052a011c6cf004202c401189a90292053413e8059824602349678058804702c401181c1037a1b3c01085ad124a04744f887a50f421c5429a8449024200ec3e993872c8602e408b97588243249406480030242052e949808d08c63a7c15990ac823b16b4492821504fa048c3158007011a4b3c3018715244e118c90f40b18d9e0084009827f04fa04749c4808d0296004a011c6cf01ae00840588013042a09fc13e8267023a001c046807d0045052e0a697f300b301640014023895a008c8158fb1098e07a481140b18042243c49e80b1270e0fac05c802320661e84b3540b1804201144e1402182661b3c0588717009213140108603029607040df86270c5205dc9a79673220d05de0218629098a48f428893e9089e493c0af414b81621c5c09984c50c06189c315802111fa0d6c7b740b181625fcc09980b10986011c49e890f07d605dc10b89671f9217740e089d10b8e247c3cb879f028b0d647b740b182ee02c40a285dd1f91051609980b1002624f4487802112ce05dc10b86cf1e1a27442e3844f0cee5fdcc05803b0fa6137c1f5975911e21e7c3198756816304cc36781a704fe09f41338045016217243ca9759124e12b40de814a816304cc367827b04fa) (q (ReplayFast.packedGroup 6 0xfc401a831f0ff20f440e380bb0ebd055e091800d0ab632c40c08035063e2c242ad87e30ebe0fbc1959174824714e4006c3f1003a072c0ab855b001a03ec0fe8bdb0ebe0fbc09187e30116477c04f8bd506da2f4c2dd88e483fb072c58481568397003425481cb161200da0e5c0fb0aee490c462938b304207f4a3d400d81f6003401b81572f9e0a1c205400d82d600d407d81c50ab61d7c006840b039619cc105821981e651da105c0fb001a07142ad875f0816526c41383ef02ca0d4c9bb8377274503ae07b80cf018203ac50042078256001c04641cd9c963c6c29840538fca014a0cfc063014903ee10380fb269e00da07dc20701f6073200ac581002a067a0e6c5cd039a055c0b5947f07e20a1c65580350ebe2d1a0e6c20b095205ac11081cd0ce627cc10c4221841612a435c8c7f0433102c3628538842b147c22d420d8fce4ca40ac87bb0635082e275845e841305143b8420783b6081c27a8157169d023e001808f038504c63a68130840f13d42ad8b6f264611345848b1b063e081c3eb8b4e840f255427a83d107ba266c58d4203863e076a0fed4130c8107ee3f696de826318b409841f9816a15aa0d7c44b28ba1fb20abc16b035e51fc00e815708be06ba0abc03703f22f541f882870ade0e6c01a875f063e055a0fcc03703eb0e6c2d081db87e200d20d7c3f1006e076c01a81af16de060c95a8b6907a22d1a0d7c0370736168458d81b30b96255418f800307b661cc65e8b4716ce2da43f680c1020e575428c852911e203440b881f2835b03541454079a9d221f201bc03700f105de33084030a762422032c06522d901e6276816b1a2205dc618807917ae2624656407989da05ac0bb8c310632286c22f807916d505de0bb8b6b02d613b41f88079063e00d20bbc17717ae286c22f41779a2205ac276970f076a05dc18f87d7195905be001801e824700d40b5831f02dd01e61f884ed075206bc20181ad10ee01cc03e807b1862048c68880791959048e03380a3277613b41d483f1006a000cbec8d030fda00440468123008232b40b2947504520cac14941af89da0f4495a935a835b13b41d481790992051c456407983b600de50d81c6801b0f6418f83a3080621dc94c97c101be4eec105887b271621e444c9773035e06b42ce8593139a619c0018037280e05e42b98079001a03540fa400d896a12c430b8427001900de06a81f5096a12c430b8427006e1fcc44281f7086907d62ad8cfe80a7014c2f041ed834e4c8a0edc10102d7000c04b41579322100cbc58c008203000c0b2803507464f0c2bb831f132202641e992430202233441183d128a217340ba815702722e7c19580d51fa63f6c08881d901b21b8c18383051fc208cc58582cb03b5055e01a831f01320f4c92188cd10460f440b283a32786055c08889ab01b20caca21410187a200d418f875f144602ee0018156806b02ec0f687cd006a04040b58577095e07d43ec8d1283eb12bc01a810102d607b43e68575017507c605187ed011900d6a0d803483df0234b4b812883db2c2401a40bb817604040b587bf095d02ee05d818308c102ee2028709006a07140f687b903c212bc1a88e0f0b961e5404f8093028a02ea0f6c1ed0f9a23240b541ed8e1200d49a7816b133610141f687db08b107ae3f684e08217042ca5e40a5821602920f4c10b13e9078e0858c5c8143042c05041dd82164e1a0ecc10b0a2104260858108839f042c81e41398216080a06bc13901ad03d607a80d6803f007c06b412d825a035a0ddc1f101ad069e0fc80d681ef03dc06b4137826e3b720cfc1590f9504d615b81348337157c3234199837a145a03bc21100ed062e039833080bb06d402e4027804e062a0c4c521083d05de00e84be82bf0ac41934001848600020a8c00309ed0536023815082970a5c1634015802a2462045caff0115052600183a4828b000c060413f80061aca052c45d014904ce22e844082631174223412f88ba110a046c493011904ae245808c825312340464125887e0232091c4e901190486278808c823b11ec046411988fa023208bc439011903fe21d808c81eb13cc04640f188de0232074c46d0119034621e808c819b199404640cb8cda0232064c4810119030e23c808c817f121404640918122023205cc57d011902d6229808c8163114404640a38b12023204ec0030e85026e00186a0812b089c167408f84f2080a01ac095006a023c04d845902022074051816a8137156c04d816b0f2a00d43e687d103061ea49a584608137023c06b80350e12067a047c0350e1203c404a8035011e1e543e8855b0f92060c3e683d108c25c141998682811f02540b58163011e00d4384809d1182026c058878f080a1ca40d89645106221bc3f1808b08c2027c34e85bf0d065d5441a808c816300d404a816b013a22a4460809b0e12000c3f1808b0f5224cc230873f29ca1a7204ec9d308b1026e00187cd2482035434e408fa71623144138035095e026c2ad808e813700d404a949b08b1023e0c187cd2492118202dc455121500d604a8003006a016c080816b095e023c3f187cc811f0e8c1ec81630aee594408c834f012d016e3e88035813a00d43e6808f2e9e016a047c09d006a1f3402d87a90f2e000c3d786b50af64e5491c80412185016e04e87a90f2a00d440e87cd020205ac00187af0d6a) (ReplayFast.packedGroup 6 0x38c89a40e18426084400691b101c2038e1dd83b9222903861098211001a44d48d840d78062003205cc003017102fe635801081730b0c1668012816f1f943f681ee815b0bcc16a40a982da07e2052c0b90a61020e0b6818080ef12943a440598162023202ac66f0e4600d2024c1d90059011600182d0805b40cc0168f9f201e0e0c1ba90310eee3ffa01dc3bb001900b600182cd00060b4c7ed8003008a00b47e2902d007609ac14282811f6240ac8ad84151ffd00ee0168fc50cfa00ec7ed8003008a086c014900f0092399c17e82fb20363ec41dd829f00aa215c09a87fd1ffe232c84a902a80773f6c00180450436403c81782d30152055c84a828504da3ffc75e8fb107f2179a016c0771fb6000c01482cb205a0b1c7cf8083005a109441e885f00760bd40548058810701dc7ed800305960b1c022803b042202bc17a82f10a7e02a40ab901b006a020c3af403b80ee02dc1088da3201e3694024800300760b1c7cf838306d20e041ba90311fde3cac7ff81412a1e00ac7f5852b00c101de00182c280b3000c014805906450116001802901aa025c02280590dae0292022c04500b300341e4900e808b00a402e86f3008a05ac02c80d50d6e304c466882300ee00d405682d50676033c06080bf1dee043c17a902f05da179c7d840bf81b218242f480e303f619e203bc045015a0b540148059019e03040b5831f01520bd417980771dee406c2f480e3004a1b8c33c40ad8052016406a804502d6017434982cb015a00d418f86f30d6e304c2dc8f9f1f8a230c44c891b0966126c24e92ea815b01641658045029101660228058814b1adc49c85d9092e15240e78c1080bb1f942f04045808a017472985f1252248e40e1405d808a5b9c807903106da3fba014c0290476029417b893704761a4402e80290efe035a02ec0ad00ba03d47d640a5814a00a405f80e10efe03d605694051f31038605280d780ba3ee205fc0a500ba3ee401480a5015a01743bf8fac815b01740568fa904a23e42056c245047e3e52052c029047627f202ec029007e08ec6b9403f807e00a47ca805d1fa6095c72d83211fb50176014803f1b26365413b403f805200fc02e962f00910176014823b0c8a5dda01fc029007e0b5430f823b0c8a0c843878035065e0c7407a80a32eca1db43bf8d6500ba155c1aa405d9ab609746cd404992c6035a01fc23b00520bb4322803f00ba08e400d92bf279e012416587ac809300a4357830f0092035a02ec03f05d608ec17692690d5e025c070854d04a60174731403fac5e00a611d803f0052029479680ad30a2083c03180bf05aa1abc01d82eb016e03ec015851f0e36048a05fc029014a02b4c288f2d007e08ec93482f7017e09546c88d8f024700ec03180972422028205fc0a51e5a00a40569851007e36a46d38489205502b6124823d1f41017600683b900b9029605f80ad014a08ec1638122817f08ec49485b705ed02b601f8029014a02fc47c8161015a057c1b68ff082bf09241b68faa814b00a401f823b02be02fc47c80a502c33edc124903682bf04b47bd40a58476392c01480451ca617b4052812d017f02fc1308e56825b17c42f683c2817f3ecc1238e68814b1cfc014803f04760294b168f21070a02b67d78249202102960a096751fd500a601f8fd51fba02946688fa904863e5447c8fe3005206e42f88385135900a601f8fdd014a33447d482431f2a23e401440a59b26365401f823b014a01bc72583650b8216347ec8010814b0294791941d1fa9029601f823b014a3cb40c98364814b5c9c2f68e4b00de58b41b28fd9032a004201fc0a51fba3f4c131803f1cb5029611d950d0d22029201fd50d047600fc05297a505a500fea86803f04763f547e996e706f23f8a052c23b02f202fc12f82490dde219c7d680a5025a0bec17c82ef1de20fd40af8fbe814b543411d80bf04be219c01f82491f5a018c6cd8d9d02f21bbc3078161057a028405280c5035217b42fc86490c9a40140b4867b2c7a21cc0568fbf082e58220d4c23b017e097c43382492c5a3eb205fc16102f20af4a86900104ba09147348fb300c602fc11c412d825a055a05fc03f0c92055c096864902ae018c6d38da90676028405280bf0c9a06060b4845a82f3400c12f903482af128c0ab41619ff2097c80841238246052c17b83e3001a55f40b08e5904ba09840bc8fc71b0209dc7df4179877a3fe46cf827720210586006962f02c25ea48084161801a097c12a81611f7e0ef47fc4161ac5e0be40068161077a367c244900e82c33e4c6c08fcb0d22122437681578e4a00d2091c00d024655f20a5c89f0019048e6cc8d9702463974b178ff104be3fbc2448fe6824736646cb825d04c23f9c13b8ff080bb0bb4107812300c600ec0a59269016e00ac357805d0142025a091ceef1fa23974086814b24d21abc04b40fba03a3e7412a8fd6817717bc24a8746801b00340b54053882206a201bc1a700a5003600680fb017600dc03d8016806f02ec006801701f6048c18c8157006e4ffc921415781f6048c1d68319003a05840bc855b003a03ec045814f02ad05e607d8123075a0c6400e81610ab61d7c0bc41618592266c0a38adc82af03ec686859f17a9044e2bb8319075a490c3fc88c5119a0f449c5882327ea044c0b08e4c8177000c07d812302ae00dc00689e50752)))) (q (q (ReplayFast.packedGroup 6 0x30c04b802b00760a9c15280d1024a045c0258211007e0764074829309ce16bc038878d0596015441087770349016e0638117012e00fc0ec85c70082030c08c811d005600ec15382a501a204940258519042203a417682eb09ce05fc2d785b100d204e40e182cb0f1a14ba01fc0c7022e0494068803b0056025c08e80e90232030c0208121054e0a9402582a704220b2c02d803f05da021c047403f80b60b2c05e8519054e084405583e7007e193c2b08f1d0d1900fe1528211046e00fa055c2110bf2023e3a487ac80b70a9c10880ab00b60bac04740ab854e0844176808f811e17e4208408f87ce021e3b0864e80b7169410b8519054a0a9c10883b7060e1e5c1f382370c9a272c04181388097084416e82ef05e60bd42558293076e012c38386d31be23be401281bd038238e41fe8c2e8097076437080e28077012c02084c3012e016c0ec86e10db6135c2e380c7018600ec28c80d1003a10443a497152735016e10b805a8077010404b84c30096021c01d80ab05ce030400e8047029a0edc2f88359011e07040a5408f815e06d4b51808e8157112416a4087826a049c02dc6fd05a9012e01d84c30056025c217805b06160cac10b808701b2012c05581111036207c44c88c702f6313c5d38c531c1616eca5140af86ae09a2055c4c3012e016c10b81d9010e041402580c701d25a3c08c80c30a3200744e5849502724e6c04184d90ed60692043c01d018e03a402084c3012e016c10b81d909ce16c42d780752fc65a3c2e3832b0232030c04380ab029a0494038878d038602bc41081f2815f04e42e7860a80e34e6c994849500e205c407d8365249502ae06380e90986025c02d821703b202ac2734087818e03a4261809700b6085c0ec84e7010e02ae314862d0a5d021e06380e90986025c02d821703b2139c2d782df00ea5f8c2e380c3029a0494034808702724d240a54069a6522084326856b0e660f9a02dc05b2b520c0c02082d5089218a405780c7023a046406080692e0e08d405d406980820b542248629015e031c08e80c30e9a4ca41b2875680b7007406380410186130c16a8449012e016c08281d90e2601042618097018e030c16a844900b6041406981d880b702cc01fc4950a6500ee02080c701860f4401d803f00b60b541828301247e03042248069092a0e449cd405b842e0cac0158097001a016c02580858062005a02dc3d1007e130c04b821703b20cac184820f015500fe01d83d10082130c0158097018e046401f84c305aa1bf44478449010a0764004854d0a32171c14c403b87a201042618097018e030c01d80d7015e0b5431486fd111e112404281d92886016c071c5c708221d2461781bf2735035e01d83d1098600ac04b803f8656085c17481d90dc600740128f0b01c6603201dc03b07a200fc00e84c3012e085c0ec832b07a202ae02380870056035c00b4087842e012c0bf403f8082031c06182d5060a0c0491f80c1089201a424a939b0f4a41941c08f528057031c08e8119008200fc4678c8b00560b74173808700760cda015c0c7023200fc08e8041119e00ac172833719160b6c01d8087867a39c41a59060805700ac063811d0232010401f88cf012e021c38f8d5f04b203a40a48139015601d43b78af48057031c08e8119008200fc0a48041012e031c08e8119007e233c043871f0096357c12c80e9018600ac173813d1e161dbc00e856b01c705c422d404b820e130c0ec402b818e047408c8041007e233c04b80870e3e357c12c80e9018600ac16c81d30ede004c2b5807503b100ae063811d0232010401f88cf012e021c38f825901d20c247858211058a0a9402581d901fe00ac2a080708097139c3bb852e807f083c02582e105be00fc78581b30fbe116a01fc0e50096031c061811901d2025c16f82d705c60b8410b820f007e08ec06a81d90b8e139c2d785b10386003402381390a16069457a835f0ede038a072c04b012e0b8c170821700ea02ae06a81d88097031c08e81190082061c05580d30082031c061811901d2047405581211b7a130c107803f0476012c07280830ad606841af954f0f3e3dba055c041018e046408e8dbd0156083c04b80e9018600d418e816d030241dc025876f010615aa0c0c041018e046408e8097006a0c74234803f03020e0472741818082031c08c811d012e00fc01a831d04b611a41c08f5c809702ac11d8364807f00fc0c08097018e03a402582e105c603543c681d909ce16bc16887ac8097012c11d80c7023a04640208365015500fe0c081c10082085c01f41879aba05b66ff8db504b6358a025c0d50382031c08e81190082012c81c92ed1cd9012e0ac878d0096008c063811d02321bc4196818702d906060e080c7023a010408c814882db031c07480c302d35eec3d64149ab8a062c7cb40c7812e057c0c08149098607a40b6804102d2011c06086cb02c217c42fa86ab05aa031c0c98107130607049cd85530a5e5cca0c9c0470daa06149948139051906162d881b5120d060610b816c82f303d409c416d829203540f141698c5a058602381ac829305240afc0d5008e04ba0a4c01d0115050604f828a826b136c0ec410f8b96043a020c09f0081048e00e809a821f171409c40fb830a04e2071c0e3236103d607a81c10976084c0a540f5842212ea071c0e30019027610e809c81c7) (q (ReplayFast.packedGroup 6 0x262019c03100461fb401940998fda05fa047c7ed0061010e0d981450386010c08880d903ad02160158c13119a220410197fb00c30f4c006402b81660184015800d07a6080c04c81f5024a023a015d41b001a00ac453808508be026a059c0b900c2080c05980bf017a039406180d500b22cca061c9f3001a1f449bd80312f5a1d8a05fc0b3018602fc0e380d4817f0f6410187d68173156c05c80bf161203c205fc061114e003205cd34f0ab6018410180b90ab601841ec820307462734c33840310ee51dcbe180f301c502e61ec87d70135018603080bf017102f69a78126817302e49a780bc817f01842e680bf017a0404069812783c203f40124101850e04041ee8125a8fe05a406440ad83620f54093406180c202b401880030046575406480b913e60404868800c815b0184101855b017e0404584808b01a603241ee8125015a03cc03e84c8813f027cb7c4035813e00d40ed4181813e0772018c1db013e00c2015c02b03b500960ed809f004904be04f812e8267027c099417f813e081a0bdc09f03dd006600c81da82f3087c0ed4171813e0f9200fc01f03b505b645781da82d32d1c0ed416188d6076a0a8c96503b50536ba881da82975f5c0ed4149921a076a09ecf5703b504d62f181da825b29dc0ed41278392076a092d86503b5048623381da823f5f640ed411d992e076a08cc09f2a89045e7fd81da8227027ca22410d863a076a085c31103b5041635d81da8203027c66940ff8d2a076a07dc69703b503c604f8bf881d3027c36040e5813e2e22071c09f1a95035e04f86b081ab027c6a740d3813e2f12064c09f14b1031e04f86a48187027c5fa40bf813e27ba05ec09f16a902ee04f86a28173027c66740b7813e1a22059c09f14b902be04f8686815b027c66540ab8ca6076a050c09f0b35026e04f8b8a811f027c59040878dea076a042c09f14c501860ed8175005a0c7ca3b813900c2000c0068071865601be1e4916280c3027ca3b8061199d01aea798745019a026a034c1cf25250186089801680bb041c32c405b82fa02fa02cc7930019012e04f8f02809301243f5915c809341cc83b824520a100ee037962d002100d637381e280631b9c0ec402b8dce0402012c6e7009100663738018803f1b9c0cd401380c2042a003c02b00960b6c0038001008e008c009828b025e18b4018929e802700042e2802b00960b94023832b003e008c3f28013269e491c02e85df023e00d404681ef0a3200943b6806a806b02d4012c0b30211004e015804b00461fb400087e50bc2177c08280470656007c9a780a1011a02dc00081c10ee65d3a003c04100250006011802d0056085c000804b05ca0b6c02080230026001c0068047006a007c01282d100b500963bf87732d2e0074be5802502f10006015804b05b60b9401d8023008242dc8fa90f7245a484c89f923b10ae1ff4000822d244e47443bc8383245d00860c781970041013609c802c8097012c026803b008e00ac10b832b00460164034807106120214006802d0b96008c0e980870c460ec406080d502c207044bb80f12d8a1da42b540878c46084c2fe9693065e028c3b6877301e205a2042c023003e00b409c801d01aa5a5c0418ce30ef24ca2038c2c3005501a6168802a80b3008c0238059005a03540e094111095016602c80230be217d401680a3011a159c05a835908ed0166011802d038205840af862d2f9500ee01582d705be011c10b80350656007c01182d10076067c064805b001900ee01582d105ae0b7c10b80350656008c006805b0c46191419780230076016202dd53730020eec89d91390dd244f202cc02b008e083c16880b90822212c3a687ac8077028c01d404d804651da018c1c12e9d00ae01880230056011c06a884a80970354003403f813e001a018c0230062504201dc64500b100c60e0802c805718a43118156804f0b9c05640238046009c063802301864c9c026804703825044bbd40278bba4c8a012c08319c5008e01d82cb098600fcb7d87ad007e0104025814d0be2130cb7d8047018e047401d802305ea015408c82ed05260bc415282a7042200ac04b80e9018616ac012860b004e321a012c5a50b560154006801700621f3c01a812124a204243b7806a804700ec0638119023a0104025802305260bbc261803f012e03a401281d909ce16bc0a686290c5a1eb2012c03b04220542011c4c3007e025c023806903b2008c383977a804700ec020804b098601a404b81d9007e031c023884b0c5a17c401182a504220474074811901860154038802505d625dc1f792510ede182a012c041018e030c08c803b009600ac04b803f0986011c425862d00d2076403882a504220c1c1db802500b607040968f6e80e3084428d4069807e031c26180470046212c31680e900d214bc2734069818e00fc02584c3012e00ac01d8047109617c4152821101d2046417782f30dc60edc012805b038204e4b50808306b20bfa02dcfd71cc6043477a404b858600ea01fc03b0586031c08c811d0082016c1498117012e00fc0ec8035018600ac01d82a7054a0344092804b001a0b2c03482f1020e02143e74069818e047402080c30232025c015803b054e0a940688125022e012c1658055042200fc0ec805b030a0a4c28c80e900e21e340e1806902721d9c30540698082031c08c811d00b6) (ReplayFast.packedGroup 6 0xe2a01dc0130bae020426a800d0f321e5c04c80550f3e49440488e4b08221894364835900760d441ce90d5232209248a440558c0201ac2878054813300ac001801308620274210934f28ee1f8c2a5802307564732040c02b0026175c001819d0102028401b8421086202aca3b87e300464882040c0810f5500de01585bb001a004c3c780a108424d3c58480370132152c25082010d01028600985d7249223149c5816b01421bfc2a540a18026135400686c908be532c250409d8056492446294330ade000c2188161012d02462f680cd0ead016e009805b0c965044a3f81470a961d744d081650d91016e0158067014616e400984d50ade4924461865f0136024439f852528a65394217814700b6152a04dc013076a1b24049d8210a95024603380a300061e2404e8444811f00d4033803280eb00ac2dc80ea80db042c086809680d300ac00e801308424d3c2c28b0901161f8ca3b81a70f52152c250864b00461cfc0b185bb029e02bc345404f806a023a023c02b07be4d9c60940138006011c00987b103c20fbc2e8804f2426008c8ef80e100ea031405c85e5031e065c8d6836b0835013e0018047002607842e887b107de06ec9a7947f00d201b4011804f0ede1db43b38033031e03e4b4e404f80da004c03a804703760244065804e812301b4009934f003a000c04d85c700ea031402381bb01220cb40198745031e05f43c083590715013e00e934f0ee60334027873d0a3a050c00f406d8056011c00987b128fe01a42dd807501361fb42e381e10ba20fbc0628e3702fe1dfc3b680cd00ce47244fd806d01264a4c12590f0813700ac009947f00d216ec04d802b00264d3c02381e1001a052402e84d08137004c9a7804703c2003432c935d0ce1024e009934f008e078400686f326ba17a203ac02b0f62004c9a78047037600d400181e107de1744a3f80690862057c9044013801a004c023807503ce11940d8879329aa164203ac02b001a004c2cc85b918e21642023c01300ea011c30993230b32492446093450e69011e00980750b22024c0098075008e05540ae86cd028a1f72049c075001a004c0818464808f01d40b5800d0026070c0db81b308ca14f42cc929f008e579203ac075003a083203ac00d00d201d429e924911824d14a12801d08be133203ad34f0da20034156845f02061342034d34f001a183429e805d096e2f2c342405d805616e424c8116804b04fc3a587ac803f00d40ff8030802705ac01580a1003e00d403e857902ea00940878139001a1e4c05b809b00ba16e4ad193b5118a50cc558810700d21ae403a84e50aa615940d7801324fe1842034c02b014205d40128139003e15e40068793016e026c02e85b9276a041cad188c5286623049a286c700fa00d403480170366043c3db87b307a2151c07a9591260e024c2038610816f00ac05081050d7a04f4156409b8056028432c865d0b724ed2034c23b00d1007e015801f00ba16e404d801718e2003204dc02b00ba0434046c07b05390176050817501d9004604680230021007e03380a300ba02840ba8025027206cc3d88003006607940bf81f10ab2007c000405d900201cc0508175004a04e408787b100ba02dc1e881d3001a1e4c04d87ed014602ec4899391248603ba05dc7b50f6e1d4c35c8784813704e40d9810f0062000c195803f0146019c09585590136007c0ab87a1033102de0018f0b003a116a02ec0a102ea009409c80d903a2075405b8819103e052c463924300b902de0d993d103bd0286050800c815f01cc03e80b88143000ca3b80232baa00940d381e70f62028405780bb01e61d7c05b40bb805601f4b7984cc816f00ac01281e7015e51dc00180232baa02843c98671020a02dc41393fb268a2e6c9cc40b783ee1332057d4770006008caea80a1003a1f8c2c28025034e058c98c88311066197c9c580af017201cc60440af80560d4c47483990e7e046a050c793004a069c0f384b70e62058c98c81b1106220cc090886f27161a1441a80f281271d843338290804b00942e8817526461ec4077802b004a00343c985b90aee14047068759099900960d981c30006033c9918093130a041c01280f68127000c069402b8006025c0498b090056030c05080b7248623049a280af01d202ec05fd425001902be01580c3014202dc05d9821017d024e01580c30142031c04980b72486230494c800d04de02ea049c02b0186028406a80c9018e024c05780e881271f5404940af8ae600ac05d92630019024e01580af01261b8c01580af02e6024c3e294a10e7e0f443ca80c30142035406480c702c605c406b97c3296a22a42c7936e81ab00ac057808b0186000c09c80d3805a008caea40c3818651fc06440c380564d3c05b80af24922304461865f0186031c06981c701d1034e01580b7299a02ea061c02b269e02dc057968301fa618c0a380d701b2514c0a5873f26f603a205fc183019100ae015816a812300c401987ed0122063410a856a8097012c0a0863100ae48ac1c190b0814b00d401180a4806700d401940478046011c0c040538b5a014a05ec0bd07020e0c7b187a51ec102f683b87a5069901fe055807f0ae210c444880e702c20e1c44a885104c902e605c806b80d6032c06683248173026c00840b384060eb403d817681374b64058874b0e8a048a04cc7e501e6))) (q (ReplayFast.packedGroup 6 0x12004c175000f001c016800900160044591800f043100460168009000e0a1c594800d00164c8c0d3803f002601c2007c02d0012001c00689470016022c59287e300260202005c009005a001c58c8003001200b40038b27050e2ca40058b23000a008caea8b25249223049a280be801701240048007005a013408292e300fa2c62004cb090012003c00180f7007e012400681ab001603ac1e880050046001caea807b0071002e0038951001625c2007c009035600340038b5b00ee2e5a004c0f700120214001800d01ee00fc003895116ae01d402e83ed16bd002607b8031000e2e3c006800716b600ec02680f7007e506c5cb806d0f26041408f875901464b6c479844b010e19440bf4007805a000c04b8003269e009400c800f0036003400380c5016a004400e80310b8e004c00480a10ee61db43bf822524a21474054401d818a05ec094932902b2010495f88ec800f4d3c01a8027269e00d40028019001e00f45fd800717fa04bc0154019801a010c9a7803d003a08240128013005e00d400c402f800605144cc8995007e001494991631f062fec084802f1e22116c16182d100a2037409d912300ae1ffc42c962a8033000c062934f004a00f400e82090026010c01f8023009e02940088bfd019e000c004801d028a106404184770032069414497ad2d3d010e001801d02a6116a012c01d004a618cb41814500be103a012c03d269e01cc5e48025007e045440f887d008500ae025857100a601fc02a802b070a1492021c061002900f60b580490baa2334411803d050e00343af801300d500f601f81e1003a010a016c16b005a00340098092805b003401e802d02d600fc1438099172d00b604f8167050e05ac01f80a7005a3164023805b001900b604f816b007e00b404840a7800605ac01f809f076a0cac050802522ad0286001803502fa023a04fc28702d63384006803f013100f62ad800d007a07141f780132745027601f809b80265ab2000c0b300010216042800080c30184000409987960002049c0ad000102463eb8000811b05dc000402b8b0e00aa040c189005501fe0bc802a80fb05b4000407b82d2000203bc8a7000101c60a8800080df0534000406d805604d4000406b825a0002034cb33000101964e6800080c70474000405bad66000202ad4e70055014e218802a809b1264015404b8b7600aa024c5b90055011e1d08000807f080c000403d87aa000201dc3d3000100b61ec800080530ea4000402587360002010c3d7000100562018000800b05ac00a8107000a000c0674005800a07ac25384a50b5e16a400e8541004a173c0ff4015805200143f680c5002a04a409594dd004200b200ac005018a1fb400a809f02fd005600180c1000a03449948519018a1fb42e3817f007e007400a8083037a190c1e38077185d009e0f0802c800b27cc0024007a65257240ad8130800b00740b5800701fa4d3c002947f0006057c01383d1000200ac101803b086205a48bb8bc906560e6c03f8ba6807700041018bfd13922f1a013c00d000200ac1e491d723c20f5c2188c00800f05ac0148007000205ac0148003040606ac0068071004d00e600081ab001a2e4c4538b58805351dc0264027839e4a4c4b0807d1672005c59b800b991e00aa003c1e7005900160b5802d0382002c003800500060b32002c0010056080c8b1917d1eb603ec02080cf06ee0e148ab9181212a23e4002400ba712001e00380450051001e00080030016001c013800d07aa0f248eb4029800200b41019163005241ba01bc001040601ba005c0010406002c8379163005a00a60e083811eb5002e001800b05a200ac01680030052478484e8f1100ae109c102803901be036c07f81c105863e0c89182a110ae1fec1c3813b11da4afc8f94029801a004e1e480008017000406c8203001a0f540d88e0a800300040058787050e002c9a7800d0026108425080470d91002e015800b00020c2c009802900060cac14384210a9602342eb4029800600ac009855b0a96135400580010616003419585d700f64c8c0f384a10a6e1a04a3b87e30116008c079864b039e29a2005c16f00030a1c015801309aa000c000813f0076175c00583990052173499187e30116069c03480530c96043403f80cd006d00a6015800b0732012c0a380130076175c21085b9005206442a586bf0d52128403d80f68053004c01d80290bad002e02a80010076012c00580130bae135409f85ad0b9e012476080530c8a00f403180a70f150156000803b0096002c3d284448097004c01d85d70002000c03682d3017a019201dc001027e1a4c01580130076108402d804b0c964914455837f00a9012e00194110e9a57540ae8023009501560158521013610c492288ab02660e148dd403b80261354006934f1612022c2a5874f09421d7c97c864a8003004c00680010c9600ec9a78b090a961d3c250875f25f100ee00984210026000432584d5001a1b24a6584a108be024a000c0030076033c00984d501165754020803f0002044cabb82d48077000c00984d50bae00ec325808b0afe50443a695d5039a068c011803f00020b541b882ef026d00ee00985d700761614051809d084100ee015801300061354040803b004a1eac3d687e30e7e1d143b9893508420a9c92488ab07ce230c058865f0022514c3c081472f5a) (q (ReplayFast.packedGroup 3 0xb7c04a80290026430ca89912d21de481478b877901120a3cafa4009813a0002002c00d000200fc04d80010fc6000c0038005073200fc07080450f5e004c03791f50ef601e401180ae800b003400580010026544a000c007001200340028001001e004c00883651c2900460038003001a00040b5800f002600fc01d806500160054195807900ce01cc0199162801f002c0b5828719c2012400980628003000c003800d02d600fc00780210f26000400b832b0022023c03980290119004601b816a800b00240b593492fba0d641ab8143021e17fc39c873b000a0462007c00702d600fc02c8068801700a40034005803e) (ReplayFast.packedGroup 0 0x81ed001a00043f18009000a1794003800100060cac17382e505b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37140 : (runProg 6 (evenMask 217) (s37140,get4 s37140 0) p37140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h40 h64 h70 h78 h87 h90 h91 h93 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R Z7357 u16 16),(R u1 Z3 1)⟩,⟨Z823,(R Z4498 u91 91),(R Z7792 u94 94),Z823⟩,⟨(R (R Z1649 u16 16) u64 64),Z5302,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6476,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z161,Z3619,Z7439,Z161⟩,⟨Z1029,Z4718,Z1029,Z1029⟩,⟨Z1879,Z5467,Z1879,Z1879⟩,⟨(R u49 Z2700 49),Z6788,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3861,Z7571,(R u87 Z343 87)⟩,⟨(R u87 Z1196 87),Z4875,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2090,(R Z5732 u93 93),Z2090,Z2090⟩,⟨Z2871,(R Z7086 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z590 u16 16),(R Z4210 u93 93),(R Z7676 u40 40),(R Z590 u16 16)⟩,⟨(R u26 Z1324 26),Z5023,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2272 107),Z6182,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3098 124),(R Z7258 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,(R (R Z7376 u16 16) u64 64),(R u65 Z28 65)⟩,⟨(R Z931 u90 90),(R Z4540 u93 93),(R Z7826 u64 64),(R Z931 u90 90)⟩,⟨Z1676,(R Z5356 u91 91),Z1676,Z1676⟩,⟨(R u113 Z2550 113),(R (R Z6580 u40 40) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z188,Z3683,(R Z7457 u94 94),Z188⟩,⟨(R Z1065 u23 23),(R Z4773 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1918 109),Z5502,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2760 u62 62),Z6813,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z385,Z3988,(R Z7598 u94 94),Z385⟩,⟨(R Z1222 u23 23),Z4929,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2155,Z5763,Z2155,Z2155⟩,⟨Z2887,(R Z7174 u16 16),Z2887,Z2887⟩⟩,⟨⟨Z613,Z4252,(R Z7701 u94 94),Z613⟩,⟨Z1418,Z5198,Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R (R Z6260 u16 16) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3186 126),(R Z7302 u16 16),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,Z7398,(R u65 Z65 65)⟩,⟨Z992,Z4576,Z992,Z992⟩,⟨Z1778,Z5378,Z1778,Z1778⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3758,(R Z7485 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1122,Z4798,Z1122,Z1122⟩,⟨Z1981,(R Z5673 u91 91),Z1981,Z1981⟩,⟨Z2808,(R Z6847 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z440 65),Z4036,Z7623,(R u65 Z440 65)⟩,⟨Z1240,Z4957,Z1240,Z1240⟩,⟨(R u43 Z2217 43),Z5801,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u26 Z2956 26),Z7200,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4326 u93 93),(R Z7737 u94 94),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1487,(R Z5248 u91 91),Z1487,Z1487⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6316 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3246,(R (R Z7323 u16 16) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,Z7418,(R u65 Z116 65)⟩,⟨Z1008,Z4636,Z1008,Z1008⟩,⟨Z1852,(R Z5446 u91 91),Z1852,Z1852⟩,⟨(R u124 Z2659 124),(R (R Z6770 u16 16) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z307,Z3811,(R Z7531 u94 94),Z307⟩,⟨(R u87 Z1180 87),(R Z4849 u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2044,(R Z5701 u91 91),Z2044,Z2044⟩,⟨(R u87 Z2832 87),(R Z6872 u40 40),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z512,Z4090,(R Z7653 u94 94),Z512⟩,⟨(R u26 Z1308 26),(R Z5002 u93 93),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2236 107),Z5976,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7236,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 Z804 78),Z4366,(R (R Z7776 u40 40) u94 94),(R u78 Z804 78)⟩,⟨Z1585,Z5270,Z1585,Z1585⟩,⟨(R Z2483 u110 110),Z6410,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u126 (R u124 Z3301 124) 126),(R Z7340 u16 16),(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R (R Z7361 u16 16) u64 64),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4514 u93 93),(R Z7797 u40 40),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1657,(R Z5315 u91 91),Z1657,Z1657⟩,⟨(R u113 Z2520 113),(R Z6498 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z166,Z3635,(R Z7443 u64 64),Z166⟩,⟨Z1033,(R Z4739 u91 91),Z1033,Z1033⟩,⟨Z1883,Z5475,Z1883,Z1883⟩,⟨(R u113 Z2714 113),Z6793,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z348,Z3880,Z7576,Z348⟩,⟨(R u87 Z1200 87),Z4883,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2094,(R Z5738 u93 93),Z2094,Z2094⟩,⟨Z2875,(R Z7109 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z596,Z4220,Z7683,Z596⟩,⟨Z1365,Z5031,Z1365,Z1365⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6200 u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3102 124),(R Z7263 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R (R Z7382 u16 16) u64 64),(R u65 Z32 65)⟩,⟨Z936,Z4556,(R Z7837 u40 40),Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5362 u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6588 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z192,Z3707,Z7463,Z192⟩,⟨(R Z1093 u93 93),Z4778,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1936 109),(R (R Z5656 u91 91) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 Z2771 126),Z6821,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4004 u91 91),(R Z7602 u94 94),(R u70 Z390 70)⟩,⟨(R Z1226 u23 23),Z4936,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2178,Z5769,Z2178,Z2178⟩,⟨Z2891,(R (R Z7179 u16 16) u94 94),Z2891,Z2891⟩⟩,⟨⟨Z617,(R Z4268 u91 91),(R Z7706 u40 40),Z617⟩,⟨(R u26 Z1425 26),Z5207,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2322 109),(R Z6276 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7308 u16 16),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R Z7402 u94 94),(R u65 Z69 65)⟩,⟨Z996,Z4594,Z996,Z996⟩,⟨Z1782,Z5384,Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z6739 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3762,Z7496,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1128,Z4807,Z1128,Z1128⟩,⟨(R Z1990 u110 110),(R Z5679 u91 91),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u87 Z2817 87),(R Z6851 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z463,Z4056,Z7633,Z463⟩,⟨Z1246,Z4961,Z1246,Z1246⟩,⟨(R u43 Z2223 43),Z5813,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2978 126),Z7216,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4331,(R Z7742 u40 40),(R Z747 u16 16)⟩,⟨(R u26 Z1520 26),(R Z5253 u91 91),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6330,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3260,(R Z7328 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z7424,(R u65 Z126 65)⟩,⟨Z1017,Z4652,Z1017,Z1017⟩,⟨(R Z1862 u40 40),(R Z5453 u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u124 Z2665 124),(R Z6774 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z321 u23 23),Z3818,(R Z7535 u94 94),(R Z321 u23 23)⟩,⟨(R u87 Z1184 87),(R Z4854 u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2076,(R Z5711 u93 93),Z2076,Z2076⟩,⟨Z2841,(R Z7044 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z542 107),Z4100,(R Z7657 u94 94),(R u107 Z542 107)⟩,⟨(R u26 Z1312 26),(R Z5006 u93 93),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2240 107),(R Z5994 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3080 124),Z7240,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z808,(R Z4474 u91 91),(R Z7780 u94 94),Z808⟩,⟨(R u87 Z1607 87),Z5276,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2495 49),(R Z6428 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u126 Z3305 126),(R (R Z7344 u16 16) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R (R Z7365 u16 16) u94 94),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4524 u93 93),(R Z7805 u40 40),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1661,Z5321,Z1661,Z1661⟩,⟨(R u49 Z2524 49),(R Z6534 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3653,Z7449,Z176⟩,⟨Z1037,Z4744,Z1037,Z1037⟩,⟨Z1887,Z5484,Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z6798,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u40 40),Z3884,Z7584,(R (R (R Z377 u6 6) u16 16) u40 40)⟩,⟨Z1214,Z4894,Z1214,Z1214⟩,⟨Z2099,(R Z5746 u93 93),Z2099,Z2099⟩,⟨Z2879,(R (R Z7139 u40 40) u94 94),Z2879,Z2879⟩⟩,⟨⟨Z603,Z4230,Z7692,Z603⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨(R u45 Z2300 45),(R Z6236 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3117 45),(R Z7293 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R (R Z7386 u16 16) u40 40),(R u1 Z38 1)⟩,⟨(R Z962 u23 23),Z4564,(R Z7845 u64 64),(R Z962 u23 23)⟩,⟨Z1742,(R Z5368 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3715,(R Z7475 u40 40),(R u1 Z207 1)⟩,⟨Z1099,Z4784,Z1099,Z1099⟩,⟨(R (R Z1965 u6 6) u40 40),(R (R Z5662 u91 91) u93 93),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨(R u126 Z2777 126),Z6825,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u70 Z394 70),Z4012,Z7607,(R u70 Z394 70)⟩,⟨(R u87 Z1231 87),Z4943,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2203 u110 110),Z5775,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2916,(R Z7186 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u45 Z634 45),Z4276,(R Z7720 u40 40),(R u45 Z634 45)⟩,⟨(R u124 Z1457 124),Z5213,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2326 109),Z6298,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R (R Z7314 u16 16) u40 40),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3515,(R Z7410 u64 64),(R u1 Z89 1)⟩,⟨Z1000,Z4604,Z1000,Z1000⟩,⟨(R u107 Z1818 107),Z5396,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z6755 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3767,Z7507,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u70 Z1137 70),(R (R Z4838 u91 91) u93 93),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2020 u40 40),(R Z5683 u91 91),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2821,(R (R Z6855 u64 64) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z481 u14 14),(R Z4074 u91 91),Z7641,(R Z481 u14 14)⟩,⟨(R u26 Z1255 26),(R Z4992 u91 91),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2227 107),Z5834,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2989 126),Z7225,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z755,Z4338,(R (R Z7758 u40 40) u64 64),Z755⟩,⟨Z1572,(R Z5259 u93 93),Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),Z6344,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u126 (R u124 Z3291 124) 126),(R Z7332 u16 16),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7429,Z139⟩,⟨Z1021,Z4678,Z1021,Z1021⟩,⟨Z1867,(R Z5457 u93 93),Z1867,Z1867⟩,⟨(R u124 Z2671 124),Z6780,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z328,Z3825,(R Z7540 u40 40),Z328⟩,⟨(R u87 Z1188 87),Z4860,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2081,(R Z5718 u93 93),Z2081,Z2081⟩,⟨(R Z2863 u40 40),(R Z7058 u16 16),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u107 Z556 107),Z4118,Z7663,(R u107 Z556 107)⟩,⟨(R u26 Z1316 26),Z5012,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2244 43),Z6014,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3087 124),(R Z7247 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4484 u91 91),(R (R Z7784 u40 40) u94 94),(R u78 Z814 78)⟩,⟨Z1625,Z5284,Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z6448 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u124 Z3309 124),(R Z7348 u16 16),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u65 Z24 65)⟩,⟨Z906,(R Z4532 u93 93),Z7812,Z906⟩,⟨Z1671,(R (R Z5352 u91 91) u93 93),Z1671,Z1671⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z3672,(R Z7453 u94 94),Z184⟩,⟨Z1041,Z4750,Z1041,Z1041⟩,⟨(R u45 Z1892 45),Z5494,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2755 u62 62),Z6806,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u70 Z381 70),Z3974,Z7593,(R u70 Z381 70)⟩,⟨Z1218,(R Z4925 u91 91),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5756,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2883,(R Z7152 u40 40),Z2883,Z2883⟩⟩,⟨⟨Z609,Z4235,(R Z7696 u64 64),Z609⟩,⟨Z1413,Z5053,Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z6252 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7297 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R (R Z7391 u16 16) u64 64),(R u1 Z45 1)⟩,⟨(R Z986 u91 91),Z4572,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1768,Z5374,Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z6628 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3721,Z7479,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1106,Z4791,Z1106,Z1106⟩,⟨(R u70 Z1973 70),(R Z5666 u91 91),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2787,Z6837,Z2787,Z2787⟩⟩,⟨⟨Z404,Z4026,(R Z7618 u40 40),Z404⟩,⟨(R u87 Z1235 87),Z4951,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2212 43),Z5785,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),Z7192,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4300,(R Z7733 u94 94),(R u109 Z657 109)⟩,⟨Z1467,Z5217,Z1467,Z1467⟩,⟨(R u45 Z2331 45),Z6306,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3236 u64 64),(R (R Z7319 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R Z7414 u94 94),(R u1 Z100 1)⟩,⟨Z1004,Z4626,Z1004,Z1004⟩,⟨(R u107 Z1830 107),Z5411,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,(R Z6766 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3795,(R Z7522 u94 94),Z300⟩,⟨(R u87 Z1176 87),(R Z4843 u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2029,(R Z5692 u91 91),Z2029,Z2029⟩,⟨(R u87 Z2828 87),(R Z6863 u40 40),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z498 78),Z4082,Z7647,(R u78 Z498 78)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),(R Z4996 u91 91),(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2232 107),Z5865,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3018 43),(R Z7229 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z773,Z4350,(R Z7771 u94 94),Z773⟩,⟨Z1578,(R Z5264 u93 93),Z1578,Z1578⟩,⟨Z2479,(R Z6368 u94 94),Z2479,Z2479⟩,⟨(R u124 Z3295 124),(R Z7336 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z152,Z3615,Z7434,Z152⟩,⟨Z1025,Z4694,Z1025,Z1025⟩,⟨Z1874,(R Z5463 u93 93),Z1874,Z1874⟩,⟨Z2677,(R Z6784 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z335,Z3831,(R Z7560 u64 64),Z335⟩,⟨(R u87 Z1192 87),Z4864,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2086,(R Z5724 u93 93),Z2086,Z2086⟩,⟨Z2867,(R (R Z7067 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),Z4194,(R Z7672 u64 64),(R Z586 u16 16)⟩,⟨(R u26 Z1320 26),Z5017,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2251 43),(R Z6136 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3093 124),Z7253,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4492 u91 91),(R Z7788 u94 94),(R u78 Z818 78)⟩,⟨Z1636,Z5291,Z1636,Z1636⟩,⟨(R u113 Z2512 113),Z6466,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,(R (R Z7353 u16 16) u94 94),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R Z7358 u16 16),(R u1 Z4 1)⟩,⟨Z828,(R Z4500 u91 91),(R (R Z7793 u64 64) u94 94),Z828⟩,⟨(R (R Z1650 u16 16) u64 64),Z5303,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6478,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z162,Z3620,Z7440,Z162⟩,⟨Z1030,Z4720,Z1030,Z1030⟩,⟨Z1880,Z5468,Z1880,Z1880⟩,⟨(R u113 Z2708 113),Z6789,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z3866,(R Z7572 u40 40),Z344⟩,⟨(R u87 Z1197 87),Z4877,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2091,(R Z5733 u93 93),Z2091,Z2091⟩,⟨Z2872,Z7087,Z2872,Z2872⟩⟩,⟨⟨(R Z591 u16 16),(R Z4212 u93 93),(R (R Z7677 u40 40) u64 64),(R Z591 u16 16)⟩,⟨(R u26 Z1325 26),Z5024,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2273 107),Z6186,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3099 124),(R (R Z7259 u40 40) u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R (R Z7377 u16 16) u40 40),(R u65 Z29 65)⟩,⟨Z932,(R Z4550 u93 93),(R Z7833 u40 40),Z932⟩,⟨(R Z1677 u94 94),(R Z5357 u91 91),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2551 113),(R Z6582 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3684,(R Z7458 u94 94),Z189⟩,⟨(R Z1068 u23 23),Z4774,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1924 109),Z5505,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2762 126),Z6814,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z386,Z3990,(R (R Z7599 u40 40) u94 94),Z386⟩,⟨(R Z1223 u23 23),Z4930,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2175,Z5764,Z2175,Z2175⟩,⟨Z2888,(R Z7176 u16 16),Z2888,Z2888⟩⟩,⟨⟨Z614,Z4254,(R Z7702 u94 94),Z614⟩,⟨Z1419,Z5199,Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R (R Z6270 u16 16) u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3189 126),(R Z7303 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3495,Z7399,(R u70 (R u65 Z66 65) 70)⟩,⟨Z993,Z4586,Z993,Z993⟩,⟨Z1779,Z5381,Z1779,Z1779⟩,⟨(R u113 Z2604 113),Z6694,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3759,(R Z7488 u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1124 70),(R Z4801 u91 91),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1982 70),(R Z5674 u91 91),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2809 u23 23),(R Z6848 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),Z4046,Z7627,(R u65 Z446 65)⟩,⟨Z1242,Z4958,Z1242,Z1242⟩,⟨(R u43 Z2218 43),Z5803,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2966 26),(R Z7201 u64 64),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4328 u93 93),(R Z7738 u94 94),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1488,(R Z5249 u91 91),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6318,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3250,(R Z7324 u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,Z7419,(R u65 Z117 65)⟩,⟨Z1009,Z4646,Z1009,Z1009⟩,⟨Z1853,(R Z5447 u91 91),Z1853,Z1853⟩,⟨Z2661,(R Z6771 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z309,Z3813,(R Z7532 u94 94),Z309⟩,⟨(R u87 Z1181 87),(R Z4850 u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2046,(R Z5704 u91 91),Z2046,Z2046⟩,⟨(R u87 Z2833 87),(R (R Z6873 u40 40) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4092,(R (R Z7654 u40 40) u94 94),(R u43 Z519 43)⟩,⟨(R u26 Z1309 26),(R Z5003 u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2237 107),Z5982,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3037 107),(R Z7237 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z805 78),Z4368,(R Z7777 u94 94),(R u78 Z805 78)⟩,⟨Z1588,Z5271,Z1588,Z1588⟩,⟨(R Z2484 u110 110),(R Z6414 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7341 u16 16),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R (R Z7362 u16 16) u94 94),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4516 u93 93),(R Z7802 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1658,(R Z5316 u93 93),Z1658,Z1658⟩,⟨(R u113 Z2521 113),(R Z6500 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z167,Z3639,(R Z7444 u94 94),Z167⟩,⟨Z1034,(R Z4740 u93 93),Z1034,Z1034⟩,⟨Z1884,Z5477,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z6794,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,Z3881,(R Z7577 u64 64),Z353⟩,⟨Z1201,Z4889,Z1201,Z1201⟩,⟨Z2095,(R Z5739 u93 93),Z2095,Z2095⟩,⟨Z2876,(R Z7117 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z597,Z4222,(R Z7684 u64 64),Z597⟩,⟨Z1366,Z5035,Z1366,Z1366⟩,⟨(R u107 Z2277 107),Z6214,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3103 124),(R (R Z7264 u64 64) u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R (R Z7383 u16 16) u40 40),(R u65 Z34 65)⟩,⟨(R Z957 u23 23),Z4558,(R Z7838 u40 40),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5363 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6594 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z193,Z3708,Z7464,Z193⟩,⟨Z1095,Z4779,Z1095,Z1095⟩,⟨Z1939,(R (R Z5657 u91 91) u93 93),Z1939,Z1939⟩,⟨Z2773,Z6822,Z2773,Z2773⟩⟩,⟨⟨(R u70 Z391 70),(R Z4006 u93 93),(R Z7603 u94 94),(R u70 Z391 70)⟩,⟨(R u87 Z1228 87),Z4937,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2197,Z5770,Z2197,Z2197⟩,⟨Z2892,(R (R Z7182 u16 16) u40 40),Z2892,Z2892⟩⟩,⟨⟨Z618,(R Z4270 u93 93),Z7708,Z618⟩,⟨(R u26 Z1427 26),(R Z5210 u91 91),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2323 109),(R Z6278 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7309 u16 16),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z7403,(R u65 Z70 65)⟩,⟨Z997,Z4598,Z997,Z997⟩,⟨Z1784,Z5385,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z6742 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3763,(R Z7503 u94 94),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u70 Z1131 70),Z4808,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1996,(R Z5680 u91 91),Z1996,Z1996⟩,⟨Z2818,(R Z6852 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u26 Z469 26),Z4060,(R Z7634 u94 94),(R u26 Z469 26)⟩,⟨Z1247,Z4962,Z1247,Z1247⟩,⟨(R u43 Z2224 43),Z5822,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7217,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4332,Z7746,(R Z748 u16 16)⟩,⟨Z1521,(R Z5254 u91 91),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3261,(R Z7329 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7425 u94 94),(R u65 Z127 65)⟩,⟨Z1018,Z4656,Z1018,Z1018⟩,⟨(R Z1863 u40 40),(R Z5454 u93 93),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2667,(R Z6775 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R Z323 u23 23),Z3821,(R Z7536 u94 94),(R Z323 u23 23)⟩,⟨(R u87 Z1185 87),(R Z4855 u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2077,(R Z5712 u93 93),Z2077,Z2077⟩,⟨Z2844,(R Z7053 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z545 107),Z4104,(R Z7658 u94 94),(R u107 Z545 107)⟩,⟨(R u26 Z1313 26),(R Z5007 u93 93),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2241 107),(R Z5996 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3082 124),(R Z7242 u40 40),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z809,(R Z4476 u91 91),(R (R Z7781 u64 64) u94 94),Z809⟩,⟨Z1608,Z5278,Z1608,Z1608⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u126 Z3306 126),(R Z7345 u16 16),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R (R Z7366 u16 16) u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4526 u93 93),(R (R Z7807 u40 40) u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1668,Z5322,Z1668,Z1668⟩,⟨(R u49 Z2525 49),(R Z6536 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z3654,Z7450,Z177⟩,⟨Z1038,Z4745,Z1038,Z1038⟩,⟨Z1888,Z5487,Z1888,Z1888⟩,⟨Z2734,(R Z6800 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3885,Z7586,(R (R Z378 u16 16) u40 40)⟩,⟨Z1215,Z4897,Z1215,Z1215⟩,⟨Z2100,(R Z5749 u93 93),Z2100,Z2100⟩,⟨Z2880,(R Z7140 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z605,Z4232,Z7693,Z605⟩,⟨Z1382,Z5046,Z1382,Z1382⟩,⟨(R u45 Z2301 45),(R Z6246 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),(R Z7294 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R (R (R Z7387 u16 16) u40 40) u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z968 87),Z4566,(R Z7847 u64 64),(R u87 Z968 87)⟩,⟨Z1754,(R Z5369 u93 93),Z1754,Z1754⟩,⟨Z2574,(R (R Z6599 u64 64) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3716,(R Z7476 u40 40),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1100,(R Z4787 u91 91),Z1100,Z1100⟩,⟨(R (R Z1966 u6 6) u40 40),(R Z5663 u91 91),(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨(R u126 Z2778 126),(R Z6828 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u70 Z395 70),Z4016,Z7608,(R u70 Z395 70)⟩,⟨(R u87 Z1232 87),Z4944,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2204 u110 110),Z5778,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2921 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4280,(R (R Z7722 u40 40) u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 Z1458 124),Z5214,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2327 109),Z6300,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3232 u64 64),(R Z7315 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,Z7411,(R u1 Z90 1)⟩,⟨Z1001,Z4608,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5403,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z6758 u40 40),Z2647,Z2647⟩⟩,⟨⟨(R u70 Z292 70),Z3774,(R Z7511 u64 64),(R u70 Z292 70)⟩,⟨(R u70 Z1140 70),(R Z4839 u91 91),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2021 u40 40),(R Z5686 u91 91),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u87 Z2822 87),(R Z6857 u40 40),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4076 u91 91),(R Z7642 u64 64),(R u78 Z486 78)⟩,⟨(R u26 Z1258 26),(R Z4993 u91 91),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2228 107),Z5842,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R Z7226 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z756,Z4344,Z7764,Z756⟩,⟨Z1573,(R Z5260 u93 93),Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6346 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 Z3292 126),(R Z7333 u16 16),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z7430,Z141⟩,⟨Z1022,Z4680,Z1022,Z1022⟩,⟨Z1869,(R Z5458 u93 93),Z1869,Z1869⟩,⟨(R u124 Z2672 124),Z6781,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z331,Z3826,Z7541,Z331⟩,⟨(R u87 Z1189 87),Z4861,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2082,(R Z5719 u93 93),Z2082,Z2082⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7059 u16 16) u94 94),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4120,Z7664,(R Z559 u91 91)⟩,⟨(R u26 Z1317 26),Z5013,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2246 43),(R Z6027 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3089 124),(R Z7248 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4486 u91 91),(R (R Z7785 u40 40) u94 94),(R u78 Z815 78)⟩,⟨Z1626,Z5286,Z1626,Z1626⟩,⟨(R u113 Z2509 113),Z6456,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,(R Z7349 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R (R Z7371 u16 16) u40 40),(R u65 Z25 65)⟩,⟨Z921,(R Z4534 u93 93),(R Z7816 u64 64),Z921⟩,⟨(R Z1673 u94 94),(R Z5353 u91 91),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2530 49),(R Z6570 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3675,(R Z7454 u94 94),Z185⟩,⟨Z1042,Z4768,Z1042,Z1042⟩,⟨(R u45 Z1898 45),Z5495,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2756 u62 62),(R Z6809 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u70 Z382 70),Z3976,Z7595,(R u70 Z382 70)⟩,⟨Z1219,(R Z4926 u93 93),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5760,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2884,(R Z7160 u40 40),Z2884,Z2884⟩⟩,⟨⟨Z610,Z4236,(R Z7697 u94 94),Z610⟩,⟨(R u26 Z1414 26),Z5193,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2309 45),(R Z6254 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),(R (R Z7298 u16 16) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3488,(R Z7393 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨Z989,Z4573,Z989,Z989⟩,⟨Z1770,Z5375,Z1770,Z1770⟩,⟨(R u49 Z2590 49),Z6638,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7482 u64 64),(R u65 Z233 65)⟩,⟨Z1108,Z4793,Z1108,Z1108⟩,⟨Z1975,(R Z5667 u91 91),Z1975,Z1975⟩,⟨Z2795,(R Z6839 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z406,Z4028,(R Z7619 u40 40),Z406⟩,⟨(R u87 Z1236 87),(R Z4954 u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2213 43),Z5796,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R Z7193 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4312,(R Z7734 u94 94),(R u109 Z659 109)⟩,⟨Z1468,Z5218,Z1468,Z1468⟩,⟨(R u45 Z2334 45),Z6308,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R Z7320 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,Z7415,(R u1 Z101 1)⟩,⟨Z1005,Z4628,Z1005,Z1005⟩,⟨Z1833,(R (R Z5443 u91 91) u93 93),Z1833,Z1833⟩,⟨(R Z2652 u60 60),(R Z6767 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z302,Z3799,(R Z7525 u40 40),Z302⟩,⟨(R u87 Z1177 87),(R Z4844 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2032,(R Z5693 u91 91),Z2032,Z2032⟩,⟨(R u87 Z2829 87),(R Z6868 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z500,Z4084,Z7650,Z500⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z4997 u91 91),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2233 107),(R Z5966 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3019 43),(R Z7232 u40 40),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z774,Z4352,(R Z7772 u94 94),Z774⟩,⟨Z1579,(R Z5267 u93 93),Z1579,Z1579⟩,⟨Z2480,Z6384,Z2480,Z2480⟩,⟨(R u124 Z3296 124),(R (R Z7337 u16 16) u40 40),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z158,Z3616,(R Z7435 u94 94),Z158⟩,⟨Z1026,Z4696,Z1026,Z1026⟩,⟨Z1875,Z5464,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z6785,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3832,Z7567,(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),Z4867,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2087,(R Z5726 u93 93),Z2087,Z2087⟩,⟨Z2868,Z7069,Z2868,Z2868⟩⟩,⟨⟨(R Z587 u16 16),Z4196,(R Z7673 u40 40),(R Z587 u16 16)⟩,⟨(R u26 Z1321 26),Z5020,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2269 107),Z6156,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3094 124),Z7255,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4493 u91 91),(R Z7789 u94 94),(R u78 Z819 78)⟩,⟨(R Z1646 u16 16),Z5293,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2513 113),(R Z6470 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,(R Z7354 u16 16),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z7359 u16 16),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4510 u91 91),(R (R Z7795 u64 64) u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5306,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6480,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z164,Z3632,Z7441,Z164⟩,⟨Z1031,Z4734,Z1031,Z1031⟩,⟨Z1881,Z5469,Z1881,Z1881⟩,⟨(R u113 Z2712 113),Z6791,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3868,Z7573,(R u87 Z345 87)⟩,⟨(R u87 Z1198 87),Z4878,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2092,(R Z5734 u93 93),Z2092,Z2092⟩,⟨Z2873,(R Z7098 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z592,Z4214,Z7678,Z592⟩,⟨(R u26 Z1326 26),Z5028,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6190,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3100 124),(R Z7260 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R Z7379 u16 16),(R u65 Z30 65)⟩,⟨(R Z933 u90 90),(R Z4552 u93 93),(R Z7834 u40 40),(R Z933 u90 90)⟩,⟨Z1678,(R Z5358 u91 91),Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R Z6584 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z190,Z3686,(R Z7459 u94 94),Z190⟩,⟨(R u87 Z1071 87),Z4775,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1930 109),(R (R Z5653 u91 91) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2768 126),Z6819,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z388,Z3992,(R Z7600 u94 94),Z388⟩,⟨(R Z1224 u23 23),Z4931,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2176,Z5767,Z2176,Z2176⟩,⟨Z2889,(R Z7177 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z615,Z4256,(R Z7703 u94 94),Z615⟩,⟨Z1421,Z5202,Z1421,Z1421⟩,⟨(R u109 Z2320 109),(R (R Z6272 u16 16) u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3195 126),(R Z7305 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3496,Z7400,(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,Z4588,Z994,Z994⟩,⟨Z1780,Z5382,Z1780,Z1780⟩,⟨(R u113 Z2605 113),(R Z6732 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3760,Z7489,(R u70 Z283 70)⟩,⟨Z1125,(R Z4802 u93 93),Z1125,Z1125⟩,⟨(R u70 Z1985 70),(R Z5675 u91 91),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2810 u23 23),(R Z6849 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z455,Z4048,Z7628,Z455⟩,⟨Z1244,Z4959,Z1244,Z1244⟩,⟨(R u43 Z2221 43),Z5806,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7206 u94 94),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z724,Z4329,(R Z7739 u94 94),Z724⟩,⟨Z1489,(R Z5250 u91 91),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6326 u40 40),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3255,(R (R Z7326 u16 16) u40 40),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7422 u64 64),(R u65 Z118 65)⟩,⟨Z1015,Z4648,Z1015,Z1015⟩,⟨(R Z1858 u40 40),(R Z5448 u91 91),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u124 Z2662 124),(R Z6772 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z315,Z3816,(R (R Z7533 u40 40) u94 94),Z315⟩,⟨(R u87 Z1182 87),(R Z4851 u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2047,(R Z5708 u93 93),Z2047,Z2047⟩,⟨Z2834,(R Z6877 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z522 43),Z4096,(R Z7655 u94 94),(R u43 Z522 43)⟩,⟨(R u26 Z1310 26),(R Z5004 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2238 107),Z5984,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z7238,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4470 u91 91) u93 93),(R Z7778 u94 94),(R u78 Z806 78)⟩,⟨Z1591,Z5272,Z1591,Z1591⟩,⟨(R Z2485 u110 110),(R Z6416 u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7342 u16 16) u64 64),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7363 u16 16) u94 94),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4518 u93 93),(R Z7803 u40 40),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5317,Z1659,Z1659⟩,⟨Z2522,Z6528,Z2522,Z2522⟩⟩,⟨⟨Z172,Z3641,(R Z7447 u40 40),Z172⟩,⟨Z1035,Z4741,Z1035,Z1035⟩,⟨Z1885,Z5480,Z1885,Z1885⟩,⟨(R u113 Z2719 113),Z6796,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3882,Z7578,Z359⟩,⟨Z1212,Z4890,Z1212,Z1212⟩,⟨Z2097,(R Z5742 u93 93),Z2097,Z2097⟩,⟨Z2877,Z7129,Z2877,Z2877⟩⟩,⟨⟨Z599,Z4224,(R Z7686 u64 64),Z599⟩,⟨Z1371,Z5036,Z1371,Z1371⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6218,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3104 124),Z7270,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R (R Z7384 u16 16) u40 40),Z35⟩,⟨(R Z958 u23 23),Z4560,(R (R Z7841 u40 40) u64 64),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5364 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6596 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3710,(R Z7468 u40 40),Z194⟩,⟨Z1096,Z4780,Z1096,Z1096⟩,⟨Z1943,(R (R Z5658 u91 91) u93 93),Z1943,Z1943⟩,⟨(R u126 Z2774 126),(R Z6823 u40 40),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4008 u93 93),(R (R Z7604 u64 64) u94 94),(R u70 Z392 70)⟩,⟨(R u87 Z1229 87),(R Z4940 u91 91),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2201,Z5773,Z2201,Z2201⟩,⟨Z2893,(R Z7183 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z631 45),(R Z4272 u93 93),(R Z7711 u64 64),(R u45 Z631 45)⟩,⟨Z1430,(R Z5211 u93 93),Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R Z6280 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7310 u16 16),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z7405 u40 40),(R u65 Z71 65)⟩,⟨Z998,Z4600,Z998,Z998⟩,⟨(R u43 Z1789 43),Z5389,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z6747 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3764,Z7504,(R u70 Z289 70)⟩,⟨(R u70 Z1133 70),Z4809,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2017 u40 40),(R Z5681 u91 91),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2819,(R Z6853 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z474,Z4062,(R Z7637 u40 40),Z474⟩,⟨Z1253,Z4965,Z1253,Z1253⟩,⟨(R u43 Z2225 43),Z5827,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7218 u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4334,(R Z7753 u64 64),(R Z749 u16 16)⟩,⟨(R u26 Z1524 26),(R Z5257 u91 91),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨Z2435,Z6334,Z2435,Z2435⟩,⟨Z3262,(R Z7330 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z7426,(R u65 Z128 65)⟩,⟨Z1019,Z4672,Z1019,Z1019⟩,⟨Z1864,(R Z5455 u93 93),Z1864,Z1864⟩,⟨(R u124 Z2668 124),(R (R Z6778 u16 16) u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z325 u23 23),Z3823,(R Z7537 u94 94),(R Z325 u23 23)⟩,⟨(R u87 Z1186 87),(R Z4858 u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2078,(R Z5713 u93 93),Z2078,Z2078⟩,⟨Z2847,(R Z7054 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z547 107),Z4106,(R (R Z7659 u64 64) u94 94),(R u107 Z547 107)⟩,⟨(R u26 Z1314 26),(R Z5008 u93 93),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨(R u124 Z3083 124),Z7244,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z810,(R Z4480 u91 91),(R (R Z7782 u40 40) u94 94),Z810⟩,⟨(R u87 Z1618 87),Z5279,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),Z6442,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3307 124),(R Z7346 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R (R Z7367 u16 16) u94 94),(R u65 Z22 65)⟩,⟨Z883,(R Z4528 u93 93),Z7808,Z883⟩,⟨Z1669,Z5323,Z1669,Z1669⟩,⟨(R u49 Z2526 49),Z6542,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3660,Z7451,Z178⟩,⟨Z1039,Z4746,Z1039,Z1039⟩,⟨Z1889,Z5488,Z1889,Z1889⟩,⟨Z2737,Z6801,Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u40 40),Z3886,(R Z7587 u64 64),(R (R (R Z379 u6 6) u16 16) u40 40)⟩,⟨Z1216,Z4900,Z1216,Z1216⟩,⟨Z2101,Z5754,Z2101,Z2101⟩,⟨Z2881,(R Z7141 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z607,Z4233,Z7694,Z607⟩,⟨Z1383,Z5047,Z1383,Z1383⟩,⟨(R u45 Z2306 45),(R Z6248 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7295 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R Z7388 u16 16),(R u1 Z43 1)⟩,⟨(R u87 Z969 87),Z4568,(R Z7850 u64 64),(R u87 Z969 87)⟩,⟨Z1755,(R Z5372 u93 93),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3718,(R Z7477 u40 40),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1102,(R Z4788 u93 93),Z1102,Z1102⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5664 u91 91),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨(R u126 Z2780 126),(R Z6830 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z397,Z4020,(R Z7611 u64 64),Z397⟩,⟨(R u87 Z1233 87),Z4946,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2206 u110 110),Z5779,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2924 113),Z7190,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4294,Z7728,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1459 124),Z5215,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6302,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3234 u64 64),(R Z7316 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,Z7412,(R u1 Z91 1)⟩,⟨Z1002,Z4618,Z1002,Z1002⟩,⟨(R u107 Z1827 107),Z5404,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2649 u60 60),(R Z6764 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3793,Z7512,(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1143 u94 94),(R Z4840 u91 91),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2022,(R Z5688 u91 91),Z2022,Z2022⟩,⟨(R u87 Z2823 87),Z6858,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4078 u93 93),(R Z7643 u94 94),(R u78 Z492 78)⟩,⟨(R u26 Z1261 26),(R Z4994 u91 91),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u107 Z2229 107),Z5856,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),Z7227,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z758,Z4346,(R Z7769 u94 94),Z758⟩,⟨Z1575,(R Z5262 u93 93),Z1575,Z1575⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6348 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u126 Z3293 126),(R (R Z7334 u16 16) u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z146,Z3613,Z7432,Z146⟩,⟨Z1023,Z4690,Z1023,Z1023⟩,⟨Z1870,(R Z5459 u93 93),Z1870,Z1870⟩,⟨Z2673,Z6782,Z2673,Z2673⟩⟩,⟨⟨(R u87 Z332 87),Z3829,(R Z7552 u40 40),(R u87 Z332 87)⟩,⟨(R u87 Z1190 87),Z4862,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2083,(R Z5720 u93 93),Z2083,Z2083⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7060 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z565,Z4190,(R Z7666 u64 64),Z565⟩,⟨(R u26 Z1318 26),Z5015,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2247 43),Z6102,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3090 124),Z7249,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4488 u91 91),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u78 Z816 78)⟩,⟨Z1627,Z5287,Z1627,Z1627⟩,⟨(R u113 Z2510 113),(R Z6458 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,(R Z7351 u16 16),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3394,(R Z7372 u16 16),(R u65 Z26 65)⟩,⟨Z922,(R Z4536 u93 93),(R Z7819 u40 40),Z922⟩,⟨(R Z1674 u94 94),(R Z5354 u91 91),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2532 49),(R Z6574 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,Z3680,(R (R Z7455 u40 40) u94 94),Z186⟩,⟨(R Z1063 u23 23),Z4769,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 Z1899 45),Z5498,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2757,Z6810,Z2757,Z2757⟩⟩,⟨⟨(R u70 Z383 70),Z3982,(R Z7596 u64 64),(R u70 Z383 70)⟩,⟨Z1220,Z4927,Z1220,Z1220⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5761,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,(R (R Z7162 u40 40) u64 64),Z2885,Z2885⟩⟩,⟨⟨Z611,Z4238,(R Z7698 u94 94),Z611⟩,⟨(R u26 Z1415 26),(R Z5196 u91 91),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2310 45),(R Z6256 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),(R Z7299 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z7396 u16 16) u64 64),(R u65 Z63 65)⟩,⟨Z990,Z4574,Z990,Z990⟩,⟨Z1771,Z5376,Z1771,Z1771⟩,⟨(R u49 Z2591 49),(R Z6656 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7483,(R u65 Z239 65)⟩,⟨Z1110,Z4794,Z1110,Z1110⟩,⟨(R u70 Z1976 70),(R Z5668 u91 91),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2801,(R Z6842 u40 40),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),Z4030,(R Z7620 u40 40),(R u1 Z414 1)⟩,⟨(R u87 Z1237 87),(R Z4955 u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2214 43),Z5797,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,Z7194,Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4322 u91 91),(R (R Z7735 u40 40) u94 94),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1471,Z5221,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6312,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3238,(R Z7321 u16 16),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,Z7416,(R u1 Z104 1)⟩,⟨Z1006,Z4630,Z1006,Z1006⟩,⟨Z1837,(R Z5444 u91 91),Z1837,Z1837⟩,⟨(R Z2653 u60 60),(R Z6768 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z304,Z3800,Z7526,Z304⟩,⟨(R u87 Z1178 87),(R Z4845 u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2038,(R Z5694 u91 91),Z2038,Z2038⟩,⟨Z2830,(R Z6869 u40 40),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z503 78),Z4086,(R Z7651 u64 64),(R u78 Z503 78)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z4998 u91 91),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2234 107),Z5970,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7233,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z775,Z4354,(R Z7774 u94 94),Z775⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨Z2481,Z6404,Z2481,Z2481⟩,⟨(R u124 Z3297 124),(R Z7338 u16 16),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z159,Z3617,Z7436,Z159⟩,⟨Z1027,Z4706,Z1027,Z1027⟩,⟨Z1876,Z5465,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z6786,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z3835,(R Z7569 u94 94),Z341⟩,⟨(R u87 Z1194 87),Z4869,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2088,(R Z5728 u93 93),Z2088,Z2088⟩,⟨Z2869,(R Z7073 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R Z588 u16 16),(R Z4206 u91 91),(R Z7674 u40 40),(R Z588 u16 16)⟩,⟨(R u26 Z1322 26),Z5021,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2270 107),Z6162,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3095 124),(R Z7256 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z820,(R Z4494 u91 91),(R (R Z7790 u64 64) u94 94),Z820⟩,⟨(R Z1647 u64 64),Z5298,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2514 113),(R Z6472 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3322,(R Z7355 u16 16),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R Z7360 u16 16),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4512 u91 91),(R (R Z7796 u64 64) u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1656,Z5309,Z1656,Z1656⟩,⟨(R u113 Z2519 113),Z6486,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z165,Z3633,Z7442,Z165⟩,⟨Z1032,Z4736,Z1032,Z1032⟩,⟨Z1882,Z5472,Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R Z6792 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3875,Z7574,(R u87 Z346 87)⟩,⟨(R u87 Z1199 87),Z4882,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2093,(R Z5737 u93 93),Z2093,Z2093⟩,⟨Z2874,Z7103,Z2874,Z2874⟩⟩,⟨⟨Z594,Z4216,(R Z7681 u64 64),Z594⟩,⟨(R u26 Z1327 26),Z5029,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2275 107),(R Z6198 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3101 124),(R Z7261 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R Z7381 u16 16),(R u65 Z31 65)⟩,⟨(R Z934 u90 90),Z4554,(R (R Z7836 u40 40) u64 64),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5359 u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6586 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z3688,(R (R Z7460 u64 64) u94 94),Z191⟩,⟨(R u87 Z1072 87),Z4777,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1931 109),(R (R Z5654 u91 91) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2769 126),(R Z6820 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z389,(R Z4002 u91 91),(R Z7601 u94 94),Z389⟩,⟨(R Z1225 u23 23),Z4932,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2177,Z5768,Z2177,Z2177⟩,⟨Z2890,(R Z7178 u16 16),Z2890,Z2890⟩⟩,⟨⟨Z616,(R Z4266 u91 91),(R (R Z7704 u64 64) u94 94),Z616⟩,⟨(R u26 Z1424 26),Z5203,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2321 109),(R Z6274 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7306 u16 16) u64 64),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3498,Z7401,(R u70 (R u65 Z68 65) 70)⟩,⟨Z995,Z4592,Z995,Z995⟩,⟨Z1781,Z5383,Z1781,Z1781⟩,⟨(R u113 Z2613 113),Z6735,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3761,(R Z7492 u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1127 70),Z4803,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1988 70),(R Z5676 u91 91),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2815,(R (R Z6850 u40 40) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z459,Z4054,(R Z7629 u64 64),Z459⟩,⟨Z1245,Z4960,Z1245,Z1245⟩,⟨(R u43 Z2222 43),Z5810,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),Z7215,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4330,(R (R Z7740 u64 64) u94 94),(R Z746 u16 16)⟩,⟨Z1492,(R Z5252 u91 91),Z1492,Z1492⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6328 u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3258,(R Z7327 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,Z7423,(R u65 Z125 65)⟩,⟨Z1016,Z4650,Z1016,Z1016⟩,⟨(R Z1859 u40 40),(R Z5449 u91 91),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u124 Z2663 124),(R (R Z6773 u16 16) u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z318,Z3817,(R Z7534 u94 94),Z318⟩,⟨(R u87 Z1183 87),(R Z4853 u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2048,(R Z5710 u93 93),Z2048,Z2048⟩,⟨Z2840,Z7042,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z531 43),Z4098,(R Z7656 u94 94),(R u43 Z531 43)⟩,⟨(R u26 Z1311 26),(R Z5005 u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2239 107),Z5992,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3079 124),(R Z7239 u94 94),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4472 u91 91) u93 93),(R Z7779 u94 94),(R u78 Z807 78)⟩,⟨(R u87 Z1606 87),Z5273,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),(R Z6426 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u126 Z3304 126),(R Z7343 u16 16),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R (R Z7364 u16 16) u40 40) u94 94),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4520 u93 93),(R Z7804 u40 40),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1660,Z5319,Z1660,Z1660⟩,⟨(R u49 Z2523 49),(R Z6530 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z175,Z3652,Z7448,Z175⟩,⟨Z1036,Z4742,Z1036,Z1036⟩,⟨Z1886,Z5481,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z6797 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),Z3883,(R Z7579 u94 94),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨Z1213,Z4893,Z1213,Z1213⟩,⟨Z2098,(R Z5743 u93 93),Z2098,Z2098⟩,⟨Z2878,(R Z7138 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z602,Z4228,(R Z7688 u94 94),Z602⟩,⟨Z1377,Z5037,Z1377,Z1377⟩,⟨(R u45 Z2299 45),(R Z6234 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7288,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R (R Z7385 u16 16) u40 40),(R u1 Z37 1)⟩,⟨(R Z959 u23 23),Z4562,(R (R Z7842 u40 40) u64 64),(R Z959 u23 23)⟩,⟨Z1731,(R Z5366 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3712,(R Z7474 u40 40),(R u1 Z206 1)⟩,⟨Z1097,Z4783,Z1097,Z1097⟩,⟨(R Z1964 u40 40),(R (R Z5659 u91 91) u93 93),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u126 Z2775 126),Z6824,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u70 Z393 70),Z4010,Z7605,(R u70 Z393 70)⟩,⟨(R u87 Z1230 87),Z4942,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2202 u110 110),Z5774,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u49 Z2902 49),(R Z7184 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z633 45),Z4274,(R Z7719 u40 40),(R u45 Z633 45)⟩,⟨Z1456,Z5212,Z1456,Z1456⟩,⟨(R u109 Z2325 109),Z6296,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7311 u16 16) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z7406,Z88⟩,⟨Z999,Z4602,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5392,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z6752,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3765,(R Z7506 u40 40),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1134,Z4812,Z1134,Z1134⟩,⟨(R Z2018 u40 40),(R Z5682 u91 91),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2820 87),(R Z6854 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u26 Z475 26),Z4064,Z7639,(R u26 Z475 26)⟩,⟨Z1254,(R (R Z4991 u91 91) u93 93),Z1254,Z1254⟩,⟨(R u107 Z2226 107),Z5831,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2986 124),Z7223,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z750,Z4336,(R Z7755 u40 40),Z750⟩,⟨(R u26 Z1530 26),(R Z5258 u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6336,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3263,(R (R Z7331 u16 16) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z7428 u40 40),(R u65 Z130 65)⟩,⟨Z1020,Z4676,Z1020,Z1020⟩,⟨Z1866,(R Z5456 u93 93),Z1866,Z1866⟩,⟨(R u124 Z2669 124),Z6779,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z326 u23 23),Z3824,(R (R Z7538 u64 64) u94 94),(R Z326 u23 23)⟩,⟨(R u87 Z1187 87),Z4859,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2080,(R Z5716 u93 93),Z2080,Z2080⟩,⟨Z2853,(R Z7057 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z551 107),Z4108,Z7662,(R u107 Z551 107)⟩,⟨(R u26 Z1315 26),(R Z5011 u93 93),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2243 43),Z6012,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3085 124),Z7246,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z811,(R Z4482 u91 91),(R (R Z7783 u40 40) u94 94),Z811⟩,⟨(R (R Z1621 u91 91) u93 93),Z5280,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2507 113),(R Z6446 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3308 124),(R (R Z7347 u16 16) u40 40),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R (R Z7368 u16 16) u94 94),(R u65 Z23 65)⟩,⟨(R u26 Z894 26),(R Z4530 u93 93),Z7809,(R u26 Z894 26)⟩,⟨Z1670,Z5326,Z1670,Z1670⟩,⟨(R u49 Z2528 49),Z6554,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z3671,(R Z7452 u64 64),Z182⟩,⟨Z1040,Z4747,Z1040,Z1040⟩,⟨Z1890,Z5493,Z1890,Z1890⟩,⟨Z2750,(R Z6805 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u70 Z380 70),(R Z3926 u91 91),(R Z7588 u94 94),(R u70 Z380 70)⟩,⟨Z1217,Z4922,Z1217,Z1217⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5755,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R (R Z7144 u64 64) u94 94),Z2882,Z2882⟩⟩,⟨⟨Z608,Z4234,Z7695,Z608⟩,⟨Z1385,Z5050,Z1385,Z1385⟩,⟨(R u45 Z2307 45),(R Z6250 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7296 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R Z7390 u16 16),(R u1 Z44 1)⟩,⟨(R u87 Z981 87),Z4570,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1756,Z5373,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6606 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3719,(R (R Z7478 u40 40) u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1104,Z4789,Z1104,Z1104⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z5665 u91 91),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨Z2783,(R Z6833 u40 40),Z2783,Z2783⟩⟩,⟨⟨Z398,Z4022,(R Z7612 u40 40),Z398⟩,⟨(R u87 Z1234 87),Z4947,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2210 43),Z5782,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2928 113),Z7191,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4296,(R Z7732 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1460 u90 90) u91 91),Z5216,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u45 Z2330 45),Z6304,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R Z7318 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z7413,(R u1 Z92 1)⟩,⟨Z1003,Z4620,Z1003,Z1003⟩,⟨(R u107 Z1828 107),Z5408,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u60 60),(R Z6765 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u70 Z296 70),Z3794,(R Z7513 u94 94),(R u70 Z296 70)⟩,⟨(R u87 Z1175 87),(R Z4841 u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2025,(R Z5689 u91 91),Z2025,Z2025⟩,⟨Z2827,Z6859,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z496 78),(R Z4080 u93 93),(R Z7646 u40 40),(R u78 Z496 78)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),(R Z4995 u91 91),(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2230 107),Z5859,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3016 43),Z7228,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z772,Z4348,(R (R Z7770 u40 40) u94 94),Z772⟩,⟨Z1576,(R Z5263 u93 93),Z1576,Z1576⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6366 u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u126 Z3294 126),(R Z7335 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z148,Z3614,(R Z7433 u64 64),Z148⟩,⟨Z1024,Z4692,Z1024,Z1024⟩,⟨Z1873,(R Z5460 u93 93),Z1873,Z1873⟩,⟨(R u124 Z2674 124),Z6783,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3830,(R (R Z7556 u40 40) u64 64),(R u87 Z334 87)⟩,⟨(R u87 Z1191 87),Z4863,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2085,(R Z5721 u93 93),Z2085,Z2085⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7062 u16 16) u40 40),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z579,Z4192,(R Z7667 u40 40),Z579⟩,⟨(R u26 Z1319 26),Z5016,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2249 43),(R Z6134 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3091 124),(R Z7251 u40 40),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4490 u91 91),(R Z7787 u94 94),(R u78 Z817 78)⟩,⟨Z1630,Z5288,Z1630,Z1630⟩,⟨(R u113 Z2511 113),(R Z6460 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R (R Z7352 u16 16) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R Z7374 u16 16),(R u65 Z27 65)⟩,⟨(R Z930 u90 90),(R Z4538 u93 93),(R (R Z7822 u40 40) u64 64),(R Z930 u90 90)⟩,⟨(R Z1675 u94 94),(R Z5355 u91 91),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2549 113),(R (R Z6578 u40 40) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3682,(R Z7456 u94 94),Z187⟩,⟨(R Z1064 u23 23),(R Z4772 u91 91),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1905 45),Z5499,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2759 u62 62),(R Z6812 u40 40),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z384,Z3984,(R Z7597 u94 94),Z384⟩,⟨Z1221,Z4928,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5762,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2886,(R Z7173 u16 16),Z2886,Z2886⟩⟩,⟨⟨Z612,Z4240,(R (R Z7699 u40 40) u94 94),Z612⟩,⟨(R u26 Z1416 26),(R Z5197 u93 93),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2311 45),(R (R Z6258 u16 16) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3185 126),(R (R Z7301 u16 16) u40 40),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R (R Z7397 u16 16) u64 64),(R u65 Z64 65)⟩,⟨Z991,Z4575,Z991,Z991⟩,⟨Z1772,Z5377,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z6664 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3756,Z7484,(R u78 (R u70 Z275 70) 78)⟩,⟨Z1113,Z4795,Z1113,Z1113⟩,⟨(R u70 Z1979 70),(R Z5671 u91 91),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2804,Z6843,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R (R Z7622 u40 40) u64 64),(R u65 Z434 65)⟩,⟨Z1238,Z4956,Z1238,Z1238⟩,⟨(R u43 Z2216 43),Z5798,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,(R Z7196 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4324 u91 91),(R Z7736 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1477,(R (R Z5247 u91 91) u93 93),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6314 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3239,(R Z7322 u16 16),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R Z7417 u40 40),(R u65 Z115 65)⟩,⟨Z1007,Z4632,Z1007,Z1007⟩,⟨Z1841,(R Z5445 u91 91),Z1841,Z1841⟩,⟨(R Z2654 u60 60),(R Z6769 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z305,Z3810,(R Z7530 u64 64),Z305⟩,⟨(R u87 Z1179 87),(R Z4848 u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2043,(R Z5698 u91 91),Z2043,Z2043⟩,⟨(R u87 Z2831 87),(R Z6870 u40 40),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z509 u90 90),Z4088,(R Z7652 u94 94),(R Z509 u90 90)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5001 u91 91),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2235 107),Z5972,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7234,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z776,Z4356,(R (R Z7775 u64 64) u94 94),Z776⟩,⟨Z1584,Z5269,Z1584,Z1584⟩,⟨(R Z2482 u110 110),Z6406,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3298,(R Z7339 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z160,Z3618,(R Z7438 u40 40),Z160⟩,⟨Z1028,Z4708,Z1028,Z1028⟩,⟨Z1878,Z5466,Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R Z6787 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3854,Z7570,(R u87 Z342 87)⟩,⟨(R u87 Z1195 87),Z4870,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2089,(R Z5731 u93 93),Z2089,Z2089⟩,⟨Z2870,Z7078,Z2870,Z2870⟩⟩,⟨⟨Z589,(R Z4208 u91 91),(R Z7675 u40 40),Z589⟩,⟨(R u26 Z1323 26),Z5022,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6174,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3096 124),(R Z7257 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z822,(R Z4496 u91 91),(R Z7791 u94 94),Z822⟩,⟨(R (R Z1648 u16 16) u64 64),Z5299,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6474,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R (R Z7356 u16 16) u40 40),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37140 ok37140)
