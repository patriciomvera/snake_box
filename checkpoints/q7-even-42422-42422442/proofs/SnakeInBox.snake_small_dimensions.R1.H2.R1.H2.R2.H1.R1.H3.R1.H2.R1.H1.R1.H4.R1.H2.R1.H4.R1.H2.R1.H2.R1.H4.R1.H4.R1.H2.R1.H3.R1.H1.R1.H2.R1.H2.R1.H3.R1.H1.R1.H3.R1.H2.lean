import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s19307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855193839290336739344) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 8855446074954330406990) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523156041) (lf 1153055656032239652) (lf 44535523156041) (lf 44535523156041)) (lf 141303419347177)) (node (node (lf 7379382255801213173892) (lf 8855337958876459368472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132504104607913) (lf 639585917903945736) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827015) (lf 1098982770468175932) (lf 1827015) (lf 1827015)) (lf 17249018049)) (node (node (lf 10268876947) (lf 9150449844055423057960) (lf 10268876947) (lf 10268876947)) (node (lf 8120705049) (lf 7674728318260832927758) (lf 8120705049) (lf 8120705049)) (lf 1925349) (lf 3359067)) (node (node (lf 1026915284316102818) (lf 12214435894) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670170696942895236) (lf 12751192124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835670185) (lf 13087637548))) (node (node (node (lf 1597587) (lf 900799095412162576) (lf 1597587) (lf 1597587)) (node (lf 15906218155) (lf 1071979316391034894) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192777) (lf 1153019372550635562) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515)) (node (node (lf 1417355) (lf 136349643374616) (lf 1417355) (lf 1417355)) (node (lf 417829) (lf 8560027915313891016712) (lf 417829) (lf 417829)) (node (lf 5973286937) (lf 140753461166140) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 12282159239) (lf 131952670539816) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 7010564470111323176980) (lf 4362575931) (lf 4362575931)) (lf 7047258181) (lf 3244397)) (node (node (lf 1035927981061849222) (lf 9150666026733141884986) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877768) (lf 129756331606096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787) (lf 12483584058))) (node (node (node (lf 2617319431) (lf 8855446040869469945872) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 15973736558) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080978823360086160) (lf 8707908131370195288106) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1117028513516142774)) (node (node (lf 113810124955783) (lf 7822284265248361283614) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236837) (lf 1044909887320457224) (lf 7852236837) (lf 7852236837)) (node (lf 2056415) (lf 9003083079038570184784) (lf 2056415) (lf 2056415)) (lf 3195179)) (node (node (lf 1269899) (lf 864791188308672558) (lf 1269899) (lf 1269899)) (node (lf 106115691405471) (lf 114360215797796) (lf 106115691405471) (lf 106115691405471)) (lf 7449944167) (lf 878288798419763216)) (node (node (lf 7046766629) (lf 9150512907644345892928) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443753096) (lf 8560054952304818077732) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192090831) (lf 1080973874818842696))) (node (node (node (lf 40134926082057) (lf 8855211858086892765208) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446957) (lf 140752455024682) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109380) (lf 1153051258790969392) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2056435)) (node (node (lf 1225023082331250696) (lf 900812289283047464) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 532535) (lf 9529950222) (lf 532535) (lf 532535)) (lf 1827023) (lf 3375437)) (node (node (lf 999903581552459926) (lf 13825065006) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17181450430) (lf 134151828045866) (lf 17181450430) (lf 17181450430)) (lf 66527500509225) (lf 107212987285534)) (node (node (lf 792726454291169416) (lf 9150539933640156676168) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 61028331806735) (lf 1071946878650122276) (lf 61028331806735) (lf 61028331806735)) (lf 62129722695729) (lf 15033983072)))) (node (node (node (node (lf 1138821) (lf 94567664025616) (lf 1138821) (lf 1138821)) (node (lf 33538393350187) (lf 136353669906516) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412361) (lf 882796790993616934) (lf 53331750412361) (lf 53331750412361)) (lf 141303419347121)) (node (node (lf 7379454317793767399556) (lf 1008889885857775640) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1080969475564863656) (lf 93467615510536) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1630359) (lf 1071964470836232252) (lf 1630359) (lf 1630359)) (lf 141303956250849)) (node (node (lf 14295408773) (lf 8855337967672552390696) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 9932603412) (lf 34638710399019) (lf 34638710399019)) (lf 1925351) (lf 3408225)) (node (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 15838576700) (lf 15503794375) (lf 15503794375)) (lf 9150666052579047833768) (lf 131954482479150))) (node (node (node (lf 4630814725) (lf 9150485859658302554128) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 14161362986) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 1062942977796046890) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121131093)) (node (node (lf 94567664795780) (lf 94568603549726) (lf 94567664795780) (lf 94567664795780)) (node (lf 4094058517) (lf 747672308961034248) (lf 4094058517) (lf 4094058517)) (node (lf 14564368537) (lf 8707908142365311565886) (lf 14564368537) (lf 14564368537)) (lf 3473695)) (node (node (lf 1677910025) (lf 102266124582956) (lf 1677910025) (lf 1677910025)) (node (lf 1423172670715281452) (lf 855765297222090772) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 6778560549) (lf 3457393)) (node (node (lf 22542605918217) (lf 7600959383852160712768) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 129757942218856) (lf 128106595147913) (lf 128106595147913)) (lf 1941613) (lf 107215269232704))) (node (node (node (lf 11208302727) (lf 7084261376612771282968) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 2097375) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 1044931877553012784) (lf 696403) (lf 696403)) (lf 136905775554793)) (node (node (lf 927828394321764490) (lf 109961766567966) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3691405351) (lf 8560172030501967134728) (lf 3691405351) (lf 3691405351)) (lf 1728667) (lf 3277117)) (node (node (lf 12550660251) (lf 12482723886) (lf 12550660251) (lf 12550660251)) (node (lf 105565935583414) (lf 17181212708) (lf 105565935583414) (lf 105565935583414)) (lf 16577798375) (lf 107212048007184)) (node (node (lf 57727649128457) (lf 116561118134336) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996939) (lf 1153018272636338212) (lf 5167996939) (lf 5167996939)) (lf 1080995317913796814) (lf 116561319460940))) (node (node (node (lf 110510650499207) (lf 10200924184) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695639569) (lf 950373882396278832) (lf 62125695639569) (lf 62125695639569)) (node (lf 729159) (lf 1071954575231516722) (lf 729159) (lf 729159)) (lf 16846250171)) (node (node (lf 114908697059465) (lf 1008898681950552104) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362526761) (lf 130851414065166) (lf 4362526761) (lf 4362526761)) (lf 12986944728738600517712) (lf 3490125)) (node (node (lf 303139) (lf 15033172014) (lf 303139) (lf 303139)) (node (lf 565315) (lf 104465416306736) (lf 565315) (lf 565315)) (lf 132506789404873) (lf 878307491057238046)) (node (node (lf 1044931881915957384) (lf 131954818023496) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929432590) (lf 7674728330355460833316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577312605488242360368) (lf 16644595832)))) (node (node (node (node (lf 1138823) (lf 9664053264) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 1004392885984198664) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412305) (lf 140748628918310) (lf 53331750412305) (lf 53331750412305)) (lf 132506789224625)) (node (node (lf 1269899) (lf 9150512885654113337368) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 114358336749576) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 1071971067906097212) (lf 6510288981) (lf 6510288981)) (lf 1157561459784024256)) (node (node (lf 10268893331) (lf 1080956277062467624) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 738671706776043540) (lf 105015911276715) (lf 105015911276715)) (lf 1990891) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 9150485882748046737466) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 107764890763326) (lf 15503777927) (lf 15503777927)) (lf 7315742763) (lf 1008906383028650038))) (node (node (node (lf 13221568645) (lf 1080943082922934288) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 1728572) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353743) (lf 1153025969620500522) (lf 132506252353743) (lf 132506252353743)) (lf 16712114389)) (node (node (lf 43433863553039) (lf 10603577374) (lf 43433863553039) (lf 43433863553039)) (node (lf 7852154901) (lf 7231889363602151653384) (lf 7852154901) (lf 7852154901)) (node (lf 16711885001) (lf 1153049061109858372) (lf 16711885001) (lf 16711885001)) (lf 3195173)) (node (node (lf 972861642219094152) (lf 11543347244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244511) (lf 140747420958740) (lf 35738356244511) (lf 35738356244511)) (lf 15638241445) (lf 3408249)) (node (node (lf 57727649128487) (lf 927847081589702720) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 17181802604) (lf 128107668971721) (lf 128107668971721)) (lf 15906726061) (lf 1080971125838446656))) (node (node (node (lf 13355835527) (lf 86871619387416) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 1044957720103157796) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728659) (lf 8781505959779352690736) (lf 1728659) (lf 1728659)) (lf 136905641238745)) (node (node (lf 26939175854089) (lf 113260301500446) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841239) (lf 1153035862943596552) (lf 105015642841239) (lf 105015642841239)) (lf 1126021966727823514) (lf 3547567)) (node (node (lf 1302559) (lf 1116998268757737518) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 127554489745446) (lf 1581121) (lf 1581121)) (lf 16040911015) (lf 1116971880478695440)) (node (node (lf 128104447402149) (lf 131954281152576) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 8781451909986754379812) (lf 59928551710789) (lf 59928551710789)) (lf 1974385) (lf 13826023502))) (node (node (node (lf 84122371432581) (lf 100065759117336) (lf 84122371432581) (lf 84122371432581)) (node (lf 91882494649641645491159056) (lf 116012436029500) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038938879508502) (lf 8707718984583891894322) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17248985325)) (node (node (lf 936845489248256136) (lf 7379535391378320605224) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8120623129) (lf 7010510423617259749390) (lf 8120623129) (lf 8120623129)) (lf 141302345441489) (lf 3490127)) (node (node (lf 1368227) (lf 837769591349788726) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 129754184122416) (lf 1613893) (lf 1613893)) (lf 128108608430249) (lf 1080971123556745246)) (node (node (lf 90068884532267570048622626) (lf 13825065036) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 113813078204559) (lf 8707800041680603316260) (lf 113813078204559) (lf 113813078204559)) (lf 132507192107217) (lf 7084261372214724771856)))) (node (node (node (node (lf 1204363) (lf 7600923328666862616592) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 14966439950) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388905489) (lf 7010555475006696325162) (lf 44535388905489) (lf 44535388905489)) (lf 9445818464107209818288)) (node (node (lf 13624270987) (lf 116558433779736) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 6272631650169745866760) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 140753058463804) (lf 6510288969) (lf 6510288969)) (lf 3326217)) (node (node (lf 10671546515) (lf 116559507521576) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078634) (lf 9002749779680795328532) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1990819) (lf 3211625)) (node (node (lf 819747502366670982) (lf 8855392020763685584954) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259970569) (lf 127556503011396) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 900827140340645946))) (node (node (node (lf 11074183301) (lf 8855364976076177129488) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 14966980688) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178546321) (lf 1153029268155433002) (lf 132505178546321) (lf 132505178546321)) (lf 16712130791)) (node (node (lf 87420906365063) (lf 100066161770526) (lf 87420906365063) (lf 87420906365063)) (node (lf 303125) (lf 792708305234821128) (lf 303125) (lf 303125)) (node (lf 761883) (lf 1153049061915164752) (lf 761883) (lf 761883)) (lf 3162407)) (node (node (lf 118757524668552) (lf 123156845821996) (lf 118757524668552) (lf 118757524668552)) (node (lf 34638576148511) (lf 96768029491236) (lf 34638576148511) (lf 34638576148511)) (lf 16443547845) (lf 3219847)) (node (node (lf 3288670245) (lf 12885524544) (lf 3288670245) (lf 3288670245)) (node (lf 7969930299079227113608) (lf 1153012775078117412) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1080994218402152620) (lf 13087801408))) (node (node (node (lf 1122313) (lf 7379454317788934766616) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 1004396186532397094) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762089264516544363790356) (lf 9002947953457562779696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1121531563521933528)) (node (node (lf 1225023080250851336) (lf 131951999451166) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220161190) (lf 91268994875406) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 794719) (lf 3375433)) (node (node (lf 10551960982613777367054) (lf 123151745384494) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575921) (lf 11408998442) (lf 4362575921) (lf 4362575921)) (lf 1908841) (lf 107212584878104)) (node (node (lf 97318121808009) (lf 1080973869248512072) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124497688531386436) (lf 882795691481989156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856913489) (lf 14228676692))) (node (node (node (lf 110511187435657) (lf 7600923333064909127704) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766673) (lf 17181696060) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 1153051258925187122) (lf 2023641) (lf 2023641)) (lf 16779215084)) (node (node (lf 12013723795) (lf 864783492532666408) (lf 12013723795) (lf 12013723795)) (node (lf 335897) (lf 882783596854083598) (lf 335897) (lf 335897)) (lf 140752589668560) (lf 3391829)) (node (node (lf 88255274378863047984037892) (lf 9150449851752004452406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 114361155321906) (lf 117111478853765) (lf 117111478853765)) (lf 128108474212521) (lf 878301994170105896)) (node (node (lf 129205167038635) (lf 16107044940) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 1153049058962374692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192074417) (lf 7084306408210998558736))))) (node (node (node (node (node (lf 90117) (lf 92368640737296) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 136353267253326) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412365) (lf 792724797909237798) (lf 53331750412365) (lf 53331750412365)) (lf 132507057856721)) (node (node (lf 7379454313395251101828) (lf 9150485864056349065240) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030800529) (lf 8559928836122088685576) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023647) (lf 140750239547452) (lf 2023647) (lf 2023647)) (lf 17248952545)) (node (node (lf 14295408787) (lf 105564391079976) (lf 14295408787) (lf 14295408787)) (node (lf 8120508441) (lf 8781587005880947834894) (lf 8120508441) (lf 8120508441)) (lf 1990885) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 113261912113206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 13153894460) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9150666052579048063176) (lf 107214597963822))) (node (node (node (lf 7158066364012550996100) (lf 7600959357463881646096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879686309) (lf 140752454795278) (lf 11879686309) (lf 11879686309)) (node (lf 53331750363153) (lf 882798990016872490) (lf 53331750363153) (lf 53331750363153)) (lf 16846315699)) (node (node (lf 1187973) (lf 756691601904173086) (lf 1187973) (lf 1187973)) (node (lf 417813) (lf 8707601867903835865096) (lf 417813) (lf 417813)) (node (lf 15101272277) (lf 140753863868476) (lf 15101272277) (lf 15101272277)) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 136350717116456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738222026797) (lf 7674647256766074994708) (lf 35738222026797) (lf 35738222026797)) (lf 7047258149) (lf 3162479)) (node (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 130855843250256) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155) (lf 13087752250))) (node (node (node (lf 2617368583) (lf 123154966773776) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 16376291444) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080987069898670224) (lf 8781713122063677227050) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2039929)) (node (node (lf 711647915559436422) (lf 8265006123018195828766) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852236821) (lf 1062924286098374664) (lf 7852236821) (lf 7852236821)) (node (lf 1826971) (lf 1153055658985029712) (lf 1826971) (lf 1826971)) (lf 3326251)) (node (node (lf 1532059) (lf 954863182198259758) (lf 1532059) (lf 1532059)) (node (lf 106115691372703) (lf 127554355527716) (lf 106115691372703) (lf 106115691372703)) (lf 7047274535) (lf 107212047761424)) (node (node (lf 57727112224777) (lf 113262583201856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1153014974101405732) (lf 1663051) (lf 1663051)) (lf 132507192058063) (lf 13423108168))) (node (node (node (lf 79791760533807327459983364) (lf 94568200896536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695672337) (lf 116010288382000) (lf 62125695672337) (lf 62125695672337)) (node (lf 972894631594852500) (lf 855781789896507442) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056427)) (node (node (lf 9731956873) (lf 92364077383720) (lf 9731956873) (lf 9731956873)) (node (lf 450601) (lf 107761669537806) (lf 450601) (lf 450601)) (lf 1826975) (lf 3391821)) (node (node (lf 999903581552459918) (lf 1080980466318344238) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922736) (lf 17181261866) (lf 140750441922736) (lf 140750441922736)) (lf 108807751488355205487820872) (lf 819744752982736926)) (node (node (lf 1044931881915957412) (lf 116561655005256) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929465414) (lf 1098968476816998436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129722499121) (lf 16107462768)))) (node (node (node (node (lf 1204357) (lf 864770297587679248) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 131956428636256) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434569) (lf 936839987327369254) (lf 62127843434569) (lf 62127843434569)) (lf 132507057660081)) (node (node (lf 1138699) (lf 1080947480969445400) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 96766150443016) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 2023575) (lf 140750642249788) (lf 2023575) (lf 2023575)) (lf 141303956250817)) (node (node (lf 954846693886673028) (lf 109962437656616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 67624193466427) (lf 114359142055956) (lf 67624193466427) (lf 67624193466427)) (lf 1990887) (lf 3440993)) (node (node (lf 88858040197222780681601030) (lf 7822284280641524072506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512007) (lf 15972810812) (lf 13490512007) (lf 13490512007)) (lf 9150666052578913616040) (lf 1335342))) (node (node (node (lf 1122437) (lf 109960827043856) (lf 1122437) (lf 1122437)) (node (lf 26941189349415) (lf 14966669354) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573321) (lf 1071950177185005610) (lf 123709085573321) (lf 123709085573321)) (lf 16712114419)) (node (node (lf 1171471) (lf 864777994169073694) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 8560036922513145774088) (lf 7852236851) (lf 7852236851)) (node (lf 15101272265) (lf 8707800059272789360708) (lf 15101272265) (lf 15101272265)) (lf 3490079)) (node (node (lf 10330573011789929414664) (lf 105564659515436) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 936830091722719252) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3482023)) (node (node (lf 57727112241189) (lf 7822320312737077985344) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 130857453863016) (lf 128107132035269) (lf 128107132035269)) (lf 62129722466349) (lf 954870336271843392))) (node (node (node (lf 13355786375) (lf 7600770210677578252312) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365777) (lf 950356289404665892) (lf 26941189365777) (lf 26941189365777)) (node (lf 1745107) (lf 1062946276330930224) (lf 1745107) (lf 1745107)) (lf 141303956300009)) (node (node (lf 927828394321764486) (lf 1116979577060163614) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228309031) (lf 8707745983091911983112) (lf 4228309031) (lf 4228309031)) (lf 2056395) (lf 3350935)) (node (node (lf 12550627467) (lf 927847081589604398) (lf 12550627467) (lf 12550627467)) (node (lf 105565935583390) (lf 96768163708966) (lf 105565935583390) (lf 105565935583390)) (lf 15638257863) (lf 1008913528579162128)) (node (node (lf 7046766601) (lf 9150593972437638709312) (lf 7046766601) (lf 7046766601)) (node (lf 13893197963) (lf 801730897652367396) (lf 13893197963) (lf 13893197963)) (lf 131957436268750) (lf 131954482479180))) (node (node (node (lf 92919001325703) (lf 7084369463003828371480) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446929) (lf 1062965522348212272) (lf 62126769446929) (lf 62126769446929)) (node (lf 729111) (lf 1098976173398392882) (lf 729111) (lf 729111)) (lf 17249034485)) (node (node (lf 11879456905) (lf 1080956277062221864) (lf 11879456905) (lf 11879456905)) (node (lf 4362526745) (lf 17181032462) (lf 4362526745) (lf 4362526745)) (lf 1585320401457348696) (lf 3359055)) (node (node (lf 319523) (lf 16107044910) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 107763951239216) (lf 1614019) (lf 1614019)) (lf 132506789404841) (lf 900827138461597726)) (node (node (lf 1044931881915941000) (lf 136352864600136) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405666967755) (lf 8560172045895129923620) (lf 131405666967755) (lf 131405666967755)) (lf 13577312604388730732592) (lf 684626311284719632)))) (node (node (node (node (lf 1204359) (lf 8264961079325340647440) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 116007604027400) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434513) (lf 1153035864956862502) (lf 62127843434513) (lf 62127843434513)) (lf 141303419117745)) (node (node (lf 1400971) (lf 113259898847256) (lf 1400971) (lf 1400971)) (node (lf 133603213631667) (lf 127552476479496) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385289) (lf 140751447654460) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 10671562903) (lf 11274911784) (lf 10671562903) (lf 10671562903)) (node (lf 105015911211163) (lf 7010501419716539875348) (lf 105015911211163) (lf 105015911211163)) (lf 1925315) (lf 3539297)) (node (node (lf 100616656707719) (lf 109963645616186) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 114361960628286) (lf 1646665) (lf 1646665)) (lf 7449960491) (lf 1008913531129298998))) (node (node (node (lf 1220741) (lf 1116971880478769168) (lf 1220741) (lf 1220741)) (node (lf 61026184060967) (lf 1826876) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595473) (lf 7674728333653995716650) (lf 132505178595473) (lf 132505178595473)) (lf 16443547861)) (node (node (lf 43433863667727) (lf 6863008537417445982238) (lf 43433863667727) (lf 43433863667727)) (node (lf 499749) (lf 7674611221371986198536) (lf 499749) (lf 499749)) (node (lf 14564270233) (lf 8707908152260916215888) (lf 14564270233) (lf 14564270233)) (lf 3227941)) (node (node (lf 118757524684948) (lf 113261241024556) (lf 118757524684948) (lf 118757524684948)) (node (lf 35738356211743) (lf 1153035863748902932) (lf 35738356211743) (lf 35738356211743)) (lf 16443613413) (lf 3424633)) (node (node (lf 2751782921) (lf 1008911876090331200) (lf 2751782921) (lf 2751782921)) (node (lf 119311039013001) (lf 6494001601647080685604) (lf 119311039013001) (lf 119311039013001)) (lf 16175177957) (lf 1116998271643877440))) (node (node (node (lf 11208417415) (lf 756688303369289752) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 1062965521542905892) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 8560226095687728234544) (lf 1744981) (lf 1744981)) (lf 9445854497302812360920)) (node (node (lf 44531361898505) (lf 116558836432926) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322675) (lf 8707908112678497615880) (lf 135802505322675) (lf 135802505322675)) (lf 6510321749) (lf 3195205)) (node (node (lf 10551960965571011592206) (lf 12885426222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592317) (lf 129753513033766) (lf 4362592317) (lf 4362592317)) (lf 16577781927) (lf 10939924496)) (node (node (lf 97318121824393) (lf 136352327729216) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 9002812838871671652388) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946281) (lf 1008922875703066708))) (node (node (node (lf 92919001325701) (lf 8855274908481676066840) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751766697) (lf 122609505796156) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777875) (lf 1153025970157371442) (lf 1777875) (lf 1777875)) (lf 140754267570412)) (node (node (lf 10134659219) (lf 837761894768394280) (lf 10134659219) (lf 10134659219)) (node (lf 532521) (lf 765690006005432334) (lf 532521) (lf 532521)) (lf 1153045214564909264) (lf 3539279)) (node (node (lf 1400995) (lf 7822257256844736544822) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 130853695766576) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803301) (lf 10940039198)) (node (node (lf 90068884478223274941366282) (lf 14227767372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 1153035864822644772) (lf 131405532717199) (lf 131405532717199)) (lf 132507192107185) (lf 8264852992934283558928)))) (node (node (node (node (lf 1335435) (lf 8265006115321614434320) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1004396184921784334) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 1153018273038991402) (lf 62128917192781) (lf 62128917192781)) (lf 9445818463007429755056)) (node (node (lf 11476885643) (lf 9150593950447406153752) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 6493992579054663139336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967257) (lf 1071986461069115452) (lf 8120967257) (lf 8120967257)) (lf 3375377)) (node (node (lf 12282159251) (lf 8855446054063609479208) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 1153011674492731412) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1597603) (lf 3309929)) (node (node (lf 1035927981128999074) (lf 9150539925943575281722) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874249) (lf 129755526299716) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 107214866579514))) (node (node (node (lf 13221666949) (lf 9150512881256066826256) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 15570985064) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353681) (lf 8560226092389193351210) (lf 132506252353681) (lf 132506252353681)) (lf 16712130743)) (node (node (lf 113809185431687) (lf 7084387480700872769566) (lf 113809185431687) (lf 113809185431687)) (node (lf 958501) (lf 8560081958509419560968) (lf 958501) (lf 958501)) (node (lf 614427) (lf 8781713142954398154832) (lf 614427) (lf 614427)) (lf 3211559)) (node (node (lf 3959676955) (lf 131952938975276) (lf 3959676955) (lf 3959676955)) (node (lf 34638576082975) (lf 97867541135396) (lf 34638576082975) (lf 34638576082975)) (lf 16443547813) (lf 3416479)) (node (node (lf 26940786647049) (lf 7822347334334842257472) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 765702100633337892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1957999) (lf 109964249628744))) (node (node (node (lf 22541666230281) (lf 8855193843688383250456) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055115281) (lf 1004399485335765034) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 8707908134668730171440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153058410315186392)) (node (node (lf 10035389090457605750792) (lf 136350046027806) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1107989974220161174) (lf 93468018163726) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 778319) (lf 3408201)) (node (node (lf 105014032031887) (lf 622638) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047702576) (lf 104465013653546) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 66528037642313) (lf 10939990040)) (node (node (lf 128104984289445) (lf 13422395464) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124504285802504266) (lf 936838887815741476) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 62129856913457) (lf 1080987068958376032))) (node (node (node (lf 110512261177481) (lf 7822284261949826400280) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607917) (lf 1004417079266902084) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777815) (lf 1153055656971763762) (lf 1777815) (lf 1777815)) (lf 17181868268)) (node (node (lf 7748434236364146507923) (lf 7822284270745919422504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 991273) (lf 936826793187835918) (lf 991273) (lf 991273)) (lf 1153045214564909264) (lf 3424597)) (node (node (lf 95119098552453) (lf 105565330604086) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276696404162) (lf 129754318340146) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 136905372803273) (lf 864783498371137576)) (node (node (lf 837764100167843978) (lf 16643981388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125265038) (lf 8781713118765142343716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363537) (lf 7379454313390888255504))))) (node (node (node (node (node (lf 90119) (lf 8264916043329066860560) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 7010555472807673069606) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856689)) (node (node (lf 7379454317793297612932) (lf 109961363914776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607889) (lf 90169080578056) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826967) (lf 936856480001851452) (lf 1826967) (lf 1826967)) (lf 17248952513)) (node (node (lf 10268876933) (lf 900812289551695912) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 90169885884436) (lf 1531963) (lf 1531963)) (lf 1876163) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 123157516910646) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 13959299132) (lf 5302198343) (lf 5302198343)) (lf 9150666052579048063144) (lf 105564055535662))) (node (node (node (lf 2483101701) (lf 8265042144118633463824) (lf 2483101701) (lf 2483101701)) (node (lf 15906250925) (lf 14161313828) (lf 15906250925) (lf 15906250925)) (node (lf 62127843385361) (lf 936842186350624810) (lf 62127843385361) (lf 62127843385361)) (lf 9224480056519836713138)) (node (node (lf 1417361) (lf 7084306415907579953182) (lf 1417361) (lf 1417361)) (node (lf 958515) (lf 1153011673687425032) (lf 958515) (lf 958515)) (node (lf 14564368585) (lf 8560172060188781084734) (lf 14564368585) (lf 14564368585)) (lf 3359007)) (node (node (lf 1253401) (lf 11543101484) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 9002812830075578630164) (lf 4094124077) (lf 4094124077)) (lf 7315693637) (lf 3285391)) (node (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 134154378182736) (lf 114912455614661) (lf 114912455614661)) (lf 15772246187) (lf 900827140743299136))) (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 2097235) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 1153051258388316202) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8121131113)) (node (node (lf 7600770206283894702214) (lf 9150449838557864919070) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852040213) (lf 1071931485487333384) (lf 7852040213) (lf 7852040213)) (node (lf 1728715) (lf 8781713156148537688168) (lf 1728715) (lf 1728715)) (lf 3178801)) (node (node (lf 10671579283) (lf 12214255662) (lf 10671579283) (lf 10671579283)) (node (lf 105015911309471) (lf 129753378816036) (lf 105015911309471) (lf 105015911309471)) (lf 7449927719) (lf 878301992559493136)) (node (node (lf 3288670217) (lf 8265096213702441074752) (lf 3288670217) (lf 3288670217)) (node (lf 5302231115) (lf 792723698397610020) (lf 5302231115) (lf 5302231115)) (lf 1080995317913796814) (lf 13423370312))) (node (node (node (lf 79791760605864921497911300) (lf 900803493190025240) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 950363986791481392) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098997070630109332) (lf 936846584397135922) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2056379)) (node (node (lf 11879456911) (lf 927833887449923624) (lf 11879456911) (lf 11879456911)) (node (lf 450585) (lf 114358739402766) (lf 450585) (lf 450585)) (lf 1843297) (lf 3440973)) (node (node (lf 999903581552427150) (lf 14227767342) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140750441922736) (lf 97868346441776) (lf 140750441922736) (lf 140750441922736)) (lf 108807456308923179341512744) (lf 878301993499017246)) (node (node (lf 8560081976655523119240) (lf 8855446071655795523656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100948774286038799349235726) (lf 140748494700580) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129454063665) (lf 16107724912)))) (node (node (node (node (lf 1335429) (lf 900799095143514128) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 136354475212896) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523123217) (lf 1044926379994873894) (lf 44535523123217) (lf 44535523123217)) (lf 141303419314385)) (node (node (lf 2885804043) (lf 1116976278525280280) (lf 2885804043) (lf 2885804043)) (node (lf 1080969475564863632) (lf 9127297032) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002143725928598) (lf 1044949469739221052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303956119745)) (node (node (lf 2080579607) (lf 927833887450169384) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487979) (lf 134150351650836) (lf 33539064487979) (lf 33539064487979)) (lf 1892547) (lf 3473761)) (node (node (lf 88859811120685952419553314) (lf 105565599039546) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503843527) (lf 16375513148) (lf 15503843527) (lf 15503843527)) (lf 1925227) (lf 1597486))) (node (node (node (lf 10000343173) (lf 927820693310636048) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 14161412144) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595529) (lf 140748897353770) (lf 132505178595529) (lf 132505178595529)) (lf 16443662549)) (node (node (lf 25840603766799) (lf 1080950779504082974) (lf 25840603766799) (lf 25840603766799)) (node (lf 3422855189) (lf 1153012773199069192) (lf 3422855189) (lf 3422855189)) (node (lf 16711950553) (lf 1153035866970128452) (lf 16711950553) (lf 16711950553)) (lf 3522847)) (node (node (lf 84122774184073) (lf 8855337969871575646252) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244535) (lf 1044916484390223892) (lf 35738356244535) (lf 35738356244535)) (lf 16443580645) (lf 3506545)) (node (node (lf 3288670247) (lf 8265042170506912530496) (lf 3288670247) (lf 3288670247)) (node (lf 114912455598217) (lf 17181769832) (lf 114912455598217) (lf 114912455598217)) (lf 13429734148749317144620) (lf 1008911880586788928))) (node (node (node (lf 10134610055) (lf 8264852997332330070040) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688749) (lf 116009483075620) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 1098975073886765104) (lf 1728707) (lf 1728707)) (lf 141303956283625)) (node (node (lf 927828394254614662) (lf 10603823134) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638307680295) (lf 1153029265873731592) (lf 34638307680295) (lf 34638307680295)) (lf 1663131) (lf 3506497)) (node (node (lf 1269909) (lf 954868679756480558) (lf 1269909) (lf 1269909)) (node (lf 105565935550622) (lf 11140562982) (lf 105565935550622) (lf 105565935550622)) (lf 15638257831) (lf 1080971122617221136)) (node (node (lf 97318121824421) (lf 123158187999296) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772246155) (lf 7010564478907416199204) (lf 15772246155) (lf 15772246155)) (lf 131957436235982) (lf 1597516))) (node (node (node (lf 110511187370119) (lf 8264961083723387158552) (lf 110511187370119) (lf 110511187370119)) (node (lf 91880723694654925561987088) (lf 1071979318672736304) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 974919) (lf 140749434224690) (lf 974919) (lf 974919)) (lf 17249034477)) (node (node (lf 14026940553) (lf 11274666024) (lf 14026940553) (lf 14026940553)) (node (lf 8120705079) (lf 738668408241160206) (lf 8120705079) (lf 8120705079)) (lf 1585320401457348688) (lf 3440975)) (node (node (lf 352291) (lf 16643981358) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 114361021104176) (lf 1630403) (lf 1630403)) (lf 136904835915977) (lf 107212987531294)) (node (node (lf 32438747504683) (lf 1008919572671742028) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300559) (lf 8707745998485074772004) (lf 114912858300559) (lf 114912858300559)) (lf 132507192107241) (lf 9150269686876188377104)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 122604673794056) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 1153049059096592422) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464107210014896)) (node (node (lf 1663115) (lf 8855392002071987912728) (lf 1663115) (lf 1663115)) (node (lf 837769598262853778) (lf 17180983304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901717) (lf 1062977062656868412) (lf 8120901717) (lf 8120901717)) (lf 3514795)) (node (node (lf 10268893319) (lf 113260972589096) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610987) (lf 7674584206371291693076) (lf 138001528610987) (lf 138001528610987)) (lf 1925283) (lf 3162467)) (node (node (lf 127005875314855) (lf 1116994970222952506) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 129755123646526) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 12215148598))) (node (node (node (lf 1351813) (lf 9664299024) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 14966833214) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353737) (lf 8560172049193664806954) (lf 132506252353737) (lf 132506252353737)) (lf 1117027414004498644)) (node (node (lf 87420906365067) (lf 7084369466302363254814) (lf 87420906365067) (lf 87420906365067)) (node (lf 499733) (lf 8560054936911655288840) (lf 499733) (lf 499733)) (node (lf 16711884953) (lf 8781695128555888640080) (lf 16711884953) (lf 16711884953)) (lf 3260709)) (node (node (lf 972861642219094152) (lf 8855392013067104190508) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356146207) (lf 91270471270436) (lf 35738356146207) (lf 35738356146207)) (lf 15906676933) (lf 3449251)) (node (node (lf 7046766631) (lf 1080969471202000960) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035209) (lf 747687702123823140) (lf 128107132035209) (lf 128107132035209)) (lf 16175177901) (lf 1116999922857476160))) (node (node (node (lf 13356032135) (lf 6715371531134182948888) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 140751649669156) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 8707800048277673082928) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284712)) (node (node (lf 44533509398543) (lf 9150593953745941037086) (lf 44533509398543) (lf 44533509398543)) (node (lf 135801968418983) (lf 1153049057083326472) (lf 135801968418983) (lf 135801968418983)) (lf 6510321741) (lf 3227973)) (node (node (lf 10551960982613777399830) (lf 1080973869248479278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 17181229094) (lf 35738356260913) (lf 35738356260913)) (lf 15503777959) (lf 13087408144)) (node (node (lf 128104984289447) (lf 927851479636213832) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 1153019372147982372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856946257) (lf 1008922877850550356))) (node (node (node (lf 110511187370117) (lf 102264782405656) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390276241) (lf 129756532932668) (lf 97318390276241) (lf 97318390276241)) (node (lf 1827033) (lf 1153035865762168882) (lf 1827033) (lf 1827033)) (lf 17181917428)) (node (node (lf 12013707411) (lf 102265856147496) (lf 12013707411) (lf 12013707411)) (node (lf 532505) (lf 792711603769704462) (lf 532505) (lf 532505)) (lf 123709958062288) (lf 3244369)) (node (node (lf 1466531) (lf 9150422830154240180278) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 17181311024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835899593) (lf 13087522846)) (node (node (lf 90068884532267569981440010) (lf 1080987063388209228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 8707908128071660404772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419363561) (lf 86871082516496)))) (node (node (node (node (lf 1597579) (lf 8855301925681393827856) (lf 1597579) (lf 1597579)) (node (lf 11879686315) (lf 1004399483456716814) (lf 11879686315) (lf 11879686315)) (node (lf 53331750395921) (lf 801734196187250730) (lf 53331750395921) (lf 53331750395921)) (lf 7986913395)) (node (node (lf 13624500363) (lf 123155503644696) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 738665109706276872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288921) (lf 1099008059235991612) (lf 6510288921) (lf 6510288921)) (lf 3408145)) (node (node (lf 10671546503) (lf 9150593959243499175976) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998013082) (lf 792714902304587796) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 1035920284480454790) (lf 116560715481146) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877828) (lf 17181474884) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 954870335869190202))) (node (node (node (lf 13221798021) (lf 8855391997673941401616) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743823) (lf 15571083368) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080987069898670280) (lf 8707800044979138199594) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16577880247)) (node (node (lf 113810124972175) (lf 102265185058846) (lf 113810124972175) (lf 113810124972175)) (node (lf 958485) (lf 882780298319200264) (lf 958485) (lf 958485)) (node (lf 104576584825608356753915930) (lf 9003074071839315427408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326247)) (node (node (lf 1302683) (lf 136350985551916) (lf 1302683) (lf 1302683)) (node (lf 34638307647519) (lf 11006345252) (lf 34638307647519) (lf 34638307647519)) (lf 15369543845) (lf 3383707)) (node (node (lf 57727649128485) (lf 8265069192104676802624) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 7231889378995314442276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856700463) (lf 927851487487967304))) (node (node (node (lf 40133852274697) (lf 9150341748868272947224) (lf 40133852274697) (lf 40133852274697)) (node (lf 62125695672361) (lf 1004417077522071594) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771141) (lf 8781695110963702595632) (lf 134704738771141) (lf 134704738771141)) (lf 1153058410180968664)) (node (node (lf 1225023082331250702) (lf 94569274638376) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1107986125593821334) (lf 96766553096206) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 778271) (lf 3424585)) (node (node (lf 105014031999119) (lf 1080977167783411758) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744817) (lf 114360618450986) (lf 141300197744817) (lf 141300197744817)) (lf 66528037642281) (lf 13087473688)) (node (node (lf 128104447385737) (lf 8265069196502723313736) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802504260) (lf 1044925280483246116) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 62129856716849) (lf 1117015865977405536))) (node (node (node (lf 110512261243017) (lf 9150449835259330035736) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833297) (lf 1071979320820219984) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728711) (lf 936853181466918972) (lf 1728711) (lf 1728711)) (lf 17249018097)) (node (node (lf 1220629) (lf 8265006128515753967656) (lf 1220629) (lf 1220629)) (node (lf 991257) (lf 1062927584633257998) (lf 991257) (lf 991257)) (lf 106994141370981130044981282) (lf 3473749)) (node (node (lf 125905692598437) (lf 109963377180726) (lf 125905692598437) (lf 125905692598437)) (node (lf 954873085387358340) (lf 134152364916786) (lf 954873085387358340) (lf 954873085387358340)) (lf 136905372803241) (lf 13087604776)) (node (node (lf 1053944578930204834) (lf 9150539936938691559502) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092016033906830) (lf 9003074047650059616292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419363505) (lf 756683907336044560))))) (node (node (node (node (node (lf 1106053) (lf 8855211853688846254096) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 131955623329876) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523155985) (lf 8560081975002093977638) (lf 44535523155985) (lf 44535523155985)) (lf 141303419347153)) (node (node (lf 7379454317793767399558) (lf 927825091357147160) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 864788446778294416) (lf 91268592222216) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023623) (lf 1044942872669356092) (lf 2023623) (lf 2023623)) (lf 17248821441)) (node (node (lf 14295441557) (lf 8265042157312772997160) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 97866467393556) (lf 34638710399027) (lf 34638710399027)) (lf 1876131) (lf 3375457)) (node (node (lf 1026915284114751620) (lf 131953610063926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 15570108476) (lf 13893181639) (lf 13893181639)) (lf 8855486620552901755048) (lf 107215269134382))) (node (node (node (lf 4630585349) (lf 8855337954478412857360) (lf 4630585349) (lf 4630585349)) (node (lf 15906218149) (lf 14966620196) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192721) (lf 1044928579018129450) (lf 62128917192721) (lf 62128917192721)) (lf 2007157)) (node (node (lf 1417349) (lf 92369580261406) (lf 1417349) (lf 1417349)) (node (lf 4094058533) (lf 6494001586253917896712) (lf 4094058533) (lf 4094058533)) (node (lf 16711885013) (lf 8560226103384309628990) (lf 16711885013) (lf 16711885013)) (lf 3440927)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 1153019371074240532) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 3342703)) (node (node (lf 2751782949) (lf 900825483691229248) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035271) (lf 17181573200) (lf 128107132035271) (lf 128107132035271)) (lf 9224444023324234301610) (lf 105564055633984))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 2097363) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080987069898621072) (lf 936845484885508144) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 13872496543863466164312)) (node (node (lf 927820697673220230) (lf 105563719991326) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1499191) (lf 140746615652360) (lf 1499191) (lf 1499191)) (lf 2056403) (lf 3211569)) (node (node (lf 10671579275) (lf 864793387331960878) (lf 10671579275) (lf 10671579275)) (node (lf 864796144299327646) (lf 134151425392676) (lf 864796144299327646) (lf 864796144299327646)) (lf 16040927463) (lf 878307490117713936)) (node (node (lf 7046832169) (lf 9150539929242110165056) (lf 7046832169) (lf 7046832169)) (node (lf 7181279307) (lf 8560081973902582349860) (lf 7181279307) (lf 7181279307)) (lf 131957436268774) (lf 113262784528460))) (node (node (node (lf 84122371432583) (lf 1080947480969199640) (lf 84122371432583) (lf 84122371432583)) (node (lf 62126769446953) (lf 1004407182319927344) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 1062947375842558002) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846315707)) (node (node (lf 14026940559) (lf 954855485616799784) (lf 14026940559) (lf 14026940559)) (node (lf 991287) (lf 129751902421006) (lf 991287) (lf 991287)) (lf 12986944728738600517712) (lf 3457357)) (node (node (lf 8191210140077751713934) (lf 1080987063388209198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17181450416) (lf 11811651632) (lf 17181450416) (lf 17181450416)) (lf 136905372803303) (lf 878304192522305566)) (node (node (lf 1044928033423917192) (lf 123158724870216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 7674701308757696561188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312605488510795824) (lf 16644333688)))) (node (node (node (node (lf 1597573) (lf 1080943082922688528) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 136355548954736) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 1071947978161750054) (lf 62128917192783) (lf 62128917192783)) (lf 141303419314353)) (node (node (lf 1171595) (lf 10201169944) (lf 1171595) (lf 1171595)) (node (lf 1080969475564830864) (lf 107761266884616) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777753) (lf 1062963868517138492) (lf 1777753) (lf 1777753)) (lf 141303419248833)) (node (node (lf 3691241495) (lf 1008898681950797864) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 6567779561946705330196) (lf 34638576115755) (lf 34638576115755)) (lf 1892515) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 8855337977568157040698) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893165191) (lf 2097212) (lf 13893165191) (lf 13893165191)) (lf 7449976939) (lf 878307492667850806))) (node (node (node (lf 11074084997) (lf 1008885487811264528) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060971) (lf 14966718512) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858284177) (lf 8707718980185845383210) (lf 114912858284177) (lf 114912858284177)) (lf 16712114405)) (node (node (lf 43432789811215) (lf 1116979577059917854) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852154917) (lf 765686707470549000) (lf 7852154917) (lf 7852154917)) (node (lf 15101272217) (lf 8707908145663846449220) (lf 15101272217) (lf 15101272217)) (lf 3178789)) (node (node (lf 84122707067016) (lf 109962706092076) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738356244527) (lf 1098959680723976212) (lf 35738356244527) (lf 35738356244527)) (lf 15638241477) (lf 3252619)) (node (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 130857722298476) (lf 128106595131529) (lf 128106595131529)) (lf 16175177963) (lf 1008913531800387648))) (node (node (node (lf 11208351879) (lf 9150296712871999160344) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 1004417077119418404) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990867) (lf 140749300006960) (lf 1990867) (lf 1990867)) (lf 141303956283609)) (node (node (lf 1187857) (lf 9150512888952648220702) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 8707800026287440527368) (lf 105015642841255) (lf 105015642841255)) (lf 2056347) (lf 3522881)) (node (node (lf 1261716) (lf 1080969471201902638) (lf 1261716) (lf 1261716)) (node (lf 105015844192414) (lf 114360350015526) (lf 105015844192414) (lf 105015844192414)) (lf 16577847527) (lf 1116971880478433296)) (node (node (lf 92919941079177) (lf 9150666030031676768320) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576127045770) (lf 7674647265562168016932) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 131407344877774) (lf 1008919579315667022))) (node (node (node (lf 110512261111943) (lf 9150404799263056248856) (lf 110512261111943) (lf 110512261111943)) (node (lf 91882494649641645491191848) (lf 140752455090226) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 581655) (lf 7674701316454277955634) (lf 581655) (lf 581655)) (lf 16846332141)) (node (node (lf 14027202705) (lf 100066832859176) (lf 14027202705) (lf 14027202705)) (node (lf 3691323417) (lf 8560027918612425900046) (lf 3691323417) (lf 3691323417)) (lf 1585320401457315920) (lf 3457359)) (node (node (lf 1351843) (lf 7084387493895012302902) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 127555160834096) (lf 1663171) (lf 1663171)) (lf 136904835915945) (lf 954870333990141982)) (node (node (lf 90067113590792198824411146) (lf 1080977167783411788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405666967695) (lf 8560226089090658467876) (lf 131405666967695) (lf 131405666967695)) (lf 141303419363565) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 102264245534736) (lf 1597575) (lf 1597575)) (node (lf 59927477755949) (lf 1044957718224109576) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843418185) (lf 792726996932493354) (lf 62127843418185) (lf 62127843418185)) (lf 8892402629997261095088)) (node (node (lf 11476787339) (lf 9150539907251877609496) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 6125057697579801018376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973385241) (lf 1071984262045827132) (lf 5973385241) (lf 5973385241)) (lf 3293449)) (node (node (lf 12282175639) (lf 9150539916047970631720) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 8560027921910960783380) (lf 855786745484361882) (lf 855786745484361882)) (lf 1990851) (lf 3178857)) (node (node (lf 127005875298439) (lf 12482871354) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 114362363281476) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 13087719478))) (node (node (node (lf 1613957) (lf 8265069165716397735952) (lf 1613957) (lf 1613957)) (node (lf 34637770743847) (lf 14161674320) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085524113) (lf 8707746001783609655338) (lf 123709085524113) (lf 123709085524113)) (lf 16712130803)) (node (node (lf 113809185431691) (lf 8264961087021922041886) (lf 113809185431691) (lf 113809185431691)) (node (lf 958525) (lf 8707628889501600137224) (lf 958525) (lf 958525)) (node (lf 761931) (lf 9003056057440805912656) (lf 761931) (lf 761931)) (lf 3326245)) (node (node (lf 118757524684936) (lf 116559775957036) (lf 118757524684936) (lf 118757524684936)) (node (lf 34638576148527) (lf 93469494558756) (lf 34638576148527) (lf 34638576148527)) (lf 15906676901) (lf 3187075)) (node (node (lf 57727112241161) (lf 1116998268757835840) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 8560036937906308562980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906676909) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 7084306412609045069848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 140752454975524) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726248130400632900) (lf 8781587024572645507120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058410315284696)) (node (node (lf 44533509398537) (lf 123155906297886) (lf 44533509398537) (lf 44533509398537)) (node (lf 855784546461073558) (lf 90169483231246) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241820749) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 13422362670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592305) (lf 96768432144426) (lf 4362592305) (lf 4362592305)) (lf 9076870068535266164902) (lf 878288798956634136)) (node (node (lf 128104447402121) (lf 1008916274136842312) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094493458500) (lf 855774093315112996) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 62129856946225) (lf 14228414548))) (node (node (node (lf 92919001391241) (lf 864774696439644184) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030833321) (lf 17181597756) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777863) (lf 1153049059901898802) (lf 1777863) (lf 1777863)) (lf 17181917420)) (node (node (lf 10403111059) (lf 7379562412976084877352) (lf 10403111059) (lf 10403111059)) (node (lf 991297) (lf 7010555459613533536270) (lf 991297) (lf 991297)) (lf 140752589668568) (lf 3375445)) (node (node (lf 3020234789) (lf 102266795671606) (lf 3020234789) (lf 3020234789)) (node (lf 97926681115941660810297348) (lf 11945869362) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136904835899561) (lf 92369915854888)) (node (node (lf 102815948431499) (lf 15033172044) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 8781695104366632828964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192074449) (lf 756683905322778640)))) (node (node (node (node (lf 1335443) (lf 105562780467216) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 1004417075643023374) (lf 11611234469) (lf 11611234469)) (node (lf 62127843418129) (lf 8707664936990316838954) (lf 62127843418129) (lf 62127843418129)) (lf 16577896691)) (node (node (lf 1187979) (lf 131951596797976) (lf 1187979) (lf 1187979)) (node (lf 499763) (lf 7231862342004387381256) (lf 499763) (lf 499763)) (node (lf 8120901705) (lf 140753326932028) (lf 8120901705) (lf 8120901705)) (lf 3457297)) (node (node (lf 12282224791) (lf 123156577386536) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 801722101559345172) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7315726437) (lf 3178861)) (node (node (lf 8486322021408760414342) (lf 123157785346106) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 127557308317776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819) (lf 1008913531397734458))) (node (node (node (lf 1006706695) (lf 116557896908816) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585067) (lf 15839518828) (lf 61027123585067) (lf 61027123585067)) (node (lf 1008921229322158224) (lf 1153035865225297962) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577781943)) (node (node (lf 113810124955787) (lf 7600923336363444011038) (lf 113810124955787) (lf 113810124955787)) (node (lf 4093943829) (lf 936823494652952584) (lf 4093943829) (lf 4093943829)) (node (lf 1827019) (lf 1153051260938453072) (lf 1827019) (lf 1827019)) (lf 3162411)) (node (node (lf 1269907) (lf 837769590141796398) (lf 1269907) (lf 1269907)) (node (lf 106115691405495) (lf 104464611000356) (lf 106115691405495) (lf 106115691405495)) (lf 1892455) (lf 878285499884830736)) (node (node (lf 2751766537) (lf 8855365002464456196160) (lf 2751766537) (lf 2751766537)) (node (lf 8560262142083443769480) (lf 7674611236765148987428) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 110620845065368920025317422) (lf 1008916280780783688))) (node (node (node (lf 40134926016521) (lf 92369177608216) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737416605713) (lf 1071979318270083114) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 8781713125362212110384) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 10035389090457605750792) (lf 864783491727212584) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1107989974220062870) (lf 97866064740366) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1843423) (lf 3457353)) (node (node (lf 999886538786652302) (lf 1117005965339246638) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953567408) (lf 129753781469226) (lf 12953567408) (lf 12953567408)) (lf 62129453998121) (lf 878294296917508126)) (node (node (lf 128104984289417) (lf 8855365006862502707272) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 1062939679261163556) (lf 1695823) (lf 1695823)) (lf 62129722695761) (lf 15033720928))) (node (node (node (lf 6198790635083801870468) (lf 105563317338136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751733905) (lf 78074452492296) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728663) (lf 1062953972912341052) (lf 1728663) (lf 1728663)) (lf 17249018081)) (node (node (lf 5704458261) (lf 8855301938875533361192) (lf 5704458261) (lf 5704458261)) (node (lf 4362412057) (lf 140747018305550) (lf 4362412057) (lf 4362412057)) (lf 1892581) (lf 3359063)) (node (node (lf 774711505958748292) (lf 1008906378532192310) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1026930679425286276) (lf 17181327410) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789159081) (lf 11544059948)) (node (node (lf 1053936882281627786) (lf 116562057658446) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 1153051257985663012) (lf 1712209) (lf 1712209)) (lf 132507191877809) (lf 8264898028930557345808))))))
set_option maxRecDepth 524288 in
private def p19307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6720cdc171033506660b8819888cf112c23344638896118a1e7c36f079d0df61b5837c86ff0dac1bf43f789c20fda27dc4df09f5080e0b9820283fb05cc0fe420182e608020ffc17303fd0fe627083f887eb13841fa43fb89c20fea1fec4e107f90a6e0ba829a853b05d414e429982ea0a6214ac175052933260ba8cc89ba7045c66f416589c605920afc4e302bd0586271816082c7138c0b14d3982e634e2392c1710e493746051809f1b9f008c6a981110261373626f843b0d0613e26e5c03100fd059e271816692f3138c4bc4dc9871212326e3c15309760f926e2c0130215370e258867d0af6194a6e0c50b0b0936fe0a781090206358604f80228e23138c6b043a987521232374c7110dd11b6e1c283d7073e1b6c3714dbd822e04d237cc6f9073936ee1dd83b90a5a152c2c244eb89b213aa6dcc4dd021a05526dbc6630cc2147236ec7350db936d62d985af0a3913de26f868309ed36ce31d865a9b2f137c6cb46d98dd61b6222cc44908b136c627184af09ed36be375869a85b3129c16c4dad8cb6152c2464dab86e60e7267fc17319fd36a619a89249b4f072c5524da5891204c2368c58917591a8636886a08dd71cf4375480784ce09944034d0d82e63432394c68309e50b6622582d888cb1cac39442d98c62119216bc2d709160b626c1cd830c8d368e0838117095204ca6aac4e31aa936860388067004503a6342828506cd02d6271813d02be02e405a80e91aa604c2397c44b0e5d367e25981329b3b11241b984568dff00ac0544471870a1cf437f84709b37112c08384a908c913ce26f8435095613ca6ccc4d30c52352a367c6d10d9d1bbe39586ee9b2f10ec27c4d958d0e13da6c9c33f06bd364609e8d629b1f113c2684d71889635c26c6c05d1521362e66680229b13019c6c3c09f1aa5361633086749b0711b41d04d818c76195a6bfc373172d35f62d786630ce5334e271834119a51ab636886ac9af72e3415d8b3c9af30b045ea46a38e6a1a8a6bbc6390c6e14726b3c6650ce935961298b749abb136409d84e90e0e1cf4086833b1ac91a966b386a48b930fbc2e446ab8d5635741ad4d75889611926b9c35916d1118622584608e1f1c443874d71820e11926b7c0f5052902261c5848c810f021c00380889adb156432d4d6b80ba0e7a6b4c4b50265359e39e87069acb1a940aa4d6389c60d0c08f81609a8f12d46a340b9823a02e26b0c147016a057a6afc70f1abb1c443664d5b896215ec32d468d89be12b43464d5981fa053a6abc107029d35561a2811f19a5354e08281010045354626f84f69a87137c6a14d4f870e0efa346c68d09ed35361d186f98df21b6e39d86da8df71cd437d4d4b8892124422d8d4999ca33426a1c4ad1a85351e08b81329a8b18ac317851c9a8719fc27b4b2d89be2cb20bcc02902f1350625284628aab15542a9848c9a7f16842e34d3d8a56161269dc52b0b7134e62cd80930442080204dc09b09a134de2cd81fc9a3f05d468f47258a9a075469246c98e4a1b2269ac09703fd34ce35f86ae9a6305d431082989a5f1ae43574d2d87120efa695c21d012607ea694c21d040113f62e984fc99db0e2c0114ccb82ea004c14c471f894a123232ec03b19d9195632a84790cb91b162d184d084e31b14138471582de332a27ec58f0a8213f20c2c16f030913f62d684fd0e3e1cdc38a41858a620612693c16f03090e0e1b583829a4b013c0ce4d238332066c00885090405348629d818182de060214bc16f052d347e07a8d028d731cdc35c4d1d82de00f429e81849a37151c32685848d271ae4349871f0b5934662c881f09a2f165c2cc84d09a2b188c33c426f84de1b1635c87370d89344e1b784d09a23147401181970a3a008c31f812105bd343e35d86c18e721b02686c59b03fd342e0a1831a830f05bc0c34d0986d600f429e837e87030dac01e853d0701341e0b7853103011afe39b86be9a0b11ec16f472f894a119236ac72f0da9340e310829a82ff05bc0bf472182de00f429e81828d671c8439786b299ff16840ff4297852a0a5c0058503030d2cb625184f481971cf435240c9819200440654823904633fc5968417080220e2411cd03165a209c20288229a07340c4ec840713bd340e20f841313a934060ba813f02860a6a67fc425083210344f74b2d905a20c42058820962f2cb458b82c317b92cb616082c5165933f60208543031d33ee0f481e10a62160a67cc09d09a11b7e39586de99ef137c255843709e902e605c8cf08b1718342c4c58b09fe162267ac613051d06960d881a5154133ce26f84ad0d1213da678c13d02bd338e2708ce299df168c0ff4669863e0f0633486670a390eee1e08477077533b61b5845f0a720e0a675c16f0a7a061a2cec59f0b3a1342674c13f0282008a673c4b3026d339638486f18e761be21ebc3c507ad1a5634a86f099c70e1c1fd4ce18cca19e22e6c5a10405172e2e685090b95337e25a8136863307ec0ff81398286168c2d284d0825f04e423d812e862f0c64267831699bb15042c985be99b714b42c14cd98a1213fc66bc0a50b7133562d885b70a39334e0a4816099a3136424884d309d525e609e816090df21bc17a82e512f121be43e82e110dd333e26c8427093a13ba273c4d509b2107424e84e6999b024404a84d0999700e40c34cc981ea0a62663c16902f1) (ReplayFast.packedGroup 6 0x106c3dd47cb884210543e547cf8fb61efc20587ce9a6f124469b4edd81c23b6e35087129db300d40bf4ed783da2d8a76ac1b717653b4e29b8714830314dc0c04ed189463542767c4d509d13b3626a841b09d13b2e06080bf00450fbe30d83ef0c293b260b8816f03c93b1e01c803d08c539c62528e709d8b335433b4ec38796008a760c599079d3afe25283be9d7b14242c14ebb806600dc2314e0d863a383418b4dbf99d236fa745c0351d153ae604780c69d6f1ccc0f24eb5893a13aa759c7050d6d2d965b28b67061a2d5a72dc47b09120ef26ecce5b1bb13ac62918cc71a5e063a757c5110c693a7e03d8e9e9d433abc75082ad05522cf2757cb0716ee0afc59d4d79806a35e26f7c4d31bdd35860518d608e3704646694697823225e2032c56500ca1a5c38d4ead88063aae1e283e69d5316d433b4de7823a379a590c2a7164111c626d84709d4f14442dc4ea5827e053a751c13d029d3a8658482a716093a7e2bf843907753a761038215042630a2625c20d041e312a091c0f302453a6e28586349b8b001c6e24e9980723a5e29d81869d2b00cc05480090032042a749c62914093a462da82289d1f00ec1c1445b89ae116a746c3b1074e12322a5c54b0a921232740c4d308b5399e20b8d4c9af33a2c33b867b0cc214ec31a4ca38a5a399a63dc20d0426306a600cc0118f635e46364c7b85560abc5f24c01980231ec6514e7b9cf63a0273fc5b5015139ee73d82ab1cfd3a2e29b8227030d3a26271834e9d032e347408b7c9d0f0dcc22c4e858c423322741c6650cee39e418f4e81854e2d1a73fc2c1167539ee73d8b769cfb10c427c4e7b855e2cf273cc2211a1939de332831e98f70a9c63d4e758066042a739c4ab1aa11b1e1cc8b9c8d831b043634e71870e10b41df4e6f884e13b2736c07d022e339a1bcc3790212350272fc63b1cbd39ae258857b076d39a6004808087ab124c1ea4e678a5619ea732ce191251398e04981fe9cc3017c06f4e5f8d16356a72ec4d309d1396e3528cd09cb3095c05680de9caf0cf405681589cab134418e8e538b4a02740ff4e518676055a727c5371c9b00d40c345798ae215e428e4e4b815e0362724c0af02a5391e36b86b69c8b14d41bf4e43828e02fc0af4e41815e360a6f6c4d707ae37b422b4e1b9c36054a387c70f09d538fe24383be9c7b045c09b4e3b870e0fd271cc115026138de03c812e897b0f1425e4e3588f2122c0984e33806e0df2718c48b02650f8e1c283e29c5f12d4716c57d0cb537ae2698491082a0dcc6f540bb8176008a6f7cdef08b538ae674814e9c531a942744e2780ee04ba388c1130e2202e46a94625852618926d2c4771b49389629e83829c47044c6784e21891604da70fc6ef0e19387608981369c3711bc1f24e19867204ec6ec4e17822a373a70ac3870885384e24880fd1a9502d608980b49c2316542dc4d4d86e6135c6a684589c1f00dc1bf4e0d8c463322705c0c119e1382604780a89c0f12ac27a46a7870a02bc35386dd07413816250862708ce0dc432283a29c07065431f85569c0300c404045778b0215dc1bf4dff828619946ff40898dde1aa2026c04d011137fe33b867509a214cc2cc85b89bfb127407f8d4a9bf7121c32d4df9999a02a227dc4a309f51ce604b8cfe8d4f1a9c37687389bef129c16c863101fa1184095837108de0e7a6fac02b0152004404043f38b3a0fcc1e74b0381622c0a6c1c38507c904862ad8d828237048408d4df3895a1a2427d4df181961c1c2754ce599ca115a6f7c6f10e1213aa1eac37308b20f546f6c6e70df9352e2698d4a9bd302e4073809f014637a26f5c4590de21c2427446f989ae0dcc37c84588d2b1a543964de999e2379e08c80229bcb03d45bc4de38a720dfa6f0c68309f1377e25684f49bbb0f141f244bb89760f926e3c523198d35760a1814e9a9713a438486f11a3134de2748ce508b5191e297837e873b0e74323446d8ab60e8a1cec46d073934a6065870706e9348e332831a87c70f141f14d198c52116a67ec63108c133ae31d8658900f0e1c1db473d805a00c4231473b8096123208dc11b00451ce626d8dc6863305cc18c4737893a357239ac4d31a951cce01a8cea8e57096440341798a5205e2393c1731a451c8e0b98d3689df05cc69441a5835e069226cc1b719f905b60b68d1882af13740ab418b82d6062a1bac4d909dd063e0b5818e831b05ac0c641f382da07ca0f7c16d03dd07c60b681f083eb05b40fa436986d20dd21bbc36906ed0f9626d83e488b7112422d44578892115a276c4d909d9054e26e815282b313740ac43e989b60fa21f1c4db07c50f9e26d83e68da71ce436946b18e721ac2373c72b0dcd1a7e395869e8e3b1cd439947038e761c0a371c73b0dc512f639e84bc8d971b2c39347058d961c7236bc6cb0dad1a5e38286968e031cdc39144bd8e0212f2381c7030979376e2a1819182d606426ecc10f02ab13740aa4dd7893a13a626c84e89bab0c440fe851103f6006414d4161827a044c0b04db3896a36ca6b7c1751add35062258d409b2b137c6ca4d3582e634d2692c1711a4902e627180b899e3138c6784d0382ea340a677c17319dd17360b985cc86f70dac1bd4625889e189207dc45101f5060e0b78182833f05c40cf41a182e206820fdc17303f513e626f84f889eb137c27a419d82e2)) (q (ReplayFast.packedGroup 6 0x307a633c30f0612319a7a2c36d089a1232764c5070a1e160c7644d71954e12a46f18d709c2f11ec70b4f4388e611fc0994e3188f238c2658c3730ac232c27a0c17502e20b7279fc29b05b93cee08b8f3b026d35ce1988d729e7b0efc1dc8f378a5e0e0a79ac4a91d5d2016022802b01051f4e08387d30faa354a3a5c74b100a029c6744f09987e31d41868c92906f107c20d8405106d3c0e75586950bd134de20b855b1a6d3ba63cb87951aa51d9608b8077026d1d8e3b1876500453b0e08a806d02613abe5538d710c66383a743c5011d5d399e255842b09e9395e26b8e86823b0474079802290b315742ad88589ae70cb445c4d4d82e23c0a6a0c4931ccd34de2498d4c8df3124c37c4a5981a22962695cf091241346e528895293bf27544ef440b881e102a66bc52d1a35334e2698d36825b0af40964c4b840e312a65fc10f1cad17b62a385ec8247011c0914179812e07ea0b4c16902f132760b98d2a9863044c6694aab895e36521fdc3fb07f20e3c761471f88961c7a1f9c09907e529b60a4815e8fbb0f1477447c186a635ca3c1c33906761e0a136c6871da10336074851b001e0dbc010836d0a0a02945558f21030e033413687dd0cf60d9c0858c310c6229b43e08c93197e2fcc10c878084db03340748aab0a361a0479b826d14db0dac1b6850d0a0a129479a426d81d2033466b80a51e4229b4289801d04022aac3e08c9c819b141400780a51e42061c5368513003a08040748aab0a36033c1b7836d0a1a03b407780e706ce1a0479b8abb0d020d441b5836f0a2611341b6850d0a0a171421e84a51a820ef4230814d0b0a19ac26881a3147e03341364f37801e145c0108505021618d479786789e431a1c27c80ef06cd335e1b7851306da143466b4c9d96ba2e145d082110f0129b607481430cca0294555867714da144c00e835d03fe0c72536c1430a26145c010801d1b260a64790451b86d6145c2828aa701d2146c3328aab0cf219dc34086348a3703a41b58aa70a26145c28d850d0a0a3cdc31a84b50d021f741b3836114da03ac09b8113069d2ff65fe82b7193a0aec5ef4f3b88f20b725fecbfd0566327279bc505001e3cdc10281870a2e008479cc29b1cf53cde05287809e6b0edc1dc807b0b093cce2708f28996b32cc62985d71969352e24d8d4a99af171c1fa4abb8b8e0ff2555c5130a0a335a3eec5130a0a3cbc66b86768fb71f940e1c5bd0f1906ee3ee87da834b070c55d81a5176e06ec5554f3186d60db425983bc9e5f133c0a74f2d85020d9a189c31309a13cae33286769e530dbc22687c78286199426847bd8f8e100c20a87bc8f8f1f1c20487ba954f12a45534e6b86de113409e84d098d30dac1b6807909660ee255dc1c315762f1c0d48c0697a30dac1b68e6a95bf076c6834463894e118a536c4b50c76195c19f81171b66374c68f82dd03ae3c0a52dc4b5089a0db431d8117091928be0578ade945728ac150829f17c128ae5e882b318d128760c382731a4d28663e687c506e61f62277c09309dd201e216880684db28bc50c8a2b1482023413640cd819a296c536824114393c9e0038011015129ce01b89ad8a6a0e0a40dc81b136610644d64a4f949e29741068a7294c329841068a789e4b138426f84429e4701640704f2183fe0c7a73cc17502e60c7a26cc0931cf105ae0b584d89e3f05cc100851300453c7628081829e333c645134f1b812607ea78cca2f040e28aa51fca27147e08545174f178a9a066a697cd2f031536e609d8db89e2b153469ec6011a793be633a8ef90cf13c4e19888169e2302bc50c4a5192ba138c463833b131928862a8819a942f013c0cc495d9442285a456c4e109c6203c45680af12b9252e4a580af1015285e4a484e3066222c2508ca11039606fc5284a11942e07045084f0f80920672116c04903310336066822c9e1b01242a6819c9e1713047544f0991da13842de89149e0f145c01149ab893226aa782ca3306b228ba781c19d002e14720cbc19705b93bfe1a582da9df7010477d4a5f89c60d2a510c4e3066a0cbc45e419180820642116ca5f045a288277bc4e109c63bfa52cc4e109c6033c06b8ef69437176c11ac5410ac9033627084e3045e08cc11a8a591436013c04780cc9e03010c1218efa9dff038c0644efd8092008a77dc545031d09b62c9826c9df316d434845cb8bf6172a2e6c0970b993bde0648a1e9cbb124472e4ef58aca1c1435e46c1808a0312136c6c104d93bce2e885ca9de315446924d339a6607ca777c4af1aa13bb625a865a825b0ad415c8be2824704b409145f1804a331a2e4c5950aa217c42e44eeb875a3422360c6c103e53ba61c2840907c90f9e2de840f07cd277e4ef89d9081227ba4eac41b13a9102e202840b13ad2756207842113a9277e201841513bd33f62538cfc9c97101c7254ee789320dd227ec51f09f93b96234846f09d21a940aa4ee3820e12a42318d750a72028c04f837f00f2385c0984ee18126080a1d7c0310a5e0ebc1bf4baf8aba156c4834bab975e2dcc2f08baa90ab0bec17382fd10a93b7e17382fd10d93b5613d85c6954f041c2314a9b88ca1c3254bc28506c5072629a85390cf5070e0e181bd0362072454b41c39536070c0d58aa695373b5454d4c3181ca03bc1fb45ed8bda34f23eec7dd0ab61efa3e5c30d18611f063e787cb0f82) (q (ReplayFast.packedGroup 6 0x330c68f8c7487970d9c097814f1e8600ac07584c3099e37e4112867683d7141c287858483771d2c3c881eb06ba054c0dd81050fbe1a146bf827304fe219c7b88d6f0fc21efc259807d19ce11fc24284890a323cf400d8443079637e404786610cc60ff42bc85c71cb613fc74747bf888e3da463e829f18dd1e4632181531e9206ec08081eb06ba045c37486851afe1d2c13f8e6d039a3d5c2238f6917ce0acc63e41eb83d61d2e17d891e8a3304543f0879083d714640a981bb020a04043428d7f029a07ac02c807d00d62184332874b063e05d46b98cc901423c1a3a5c105020203f40b9809300461f4c69b87be83d714640a981bb0d0a190c3a588610cca19e474581eb03c2153429581a10b0604546734791820a040401182e70f2121861af851912111d2e0a681010d0a19ac698874b063e21840f581e119b615c467381150341218610f8e988e9724241af451982a61f7c749815303761d2c3ef8e6d020a040407e86851afe190c430835f1cda364c08b8685026e11dc49685191e76111c0ca89350cf2132c33185c707ea20dc6608cbd0bae316249ac47508e619b47458f39199a3d62496c29b059e142c67d474b8fbe1a140808d931a0639b407e8d7f0c861d2c430c059140a34dc4f3474b9cda04140808cdb1e763b2474c853b0326028478386348a33146c04f8f590ec906ee0a986851afe05443218d5d1e5e04bc0a78f430056130c09f85190c4e19e474588611bf208941af81bb069e190c08b813309662ebc2c48b168a33054c0a78141027e1334261812f00563d0c7978d5d0fbe1a146bf8643125a0d740758df904e608943a5867910ce1f847b7893509663b0c01185070a3218d249ac643088e2ebc2c48ca9194a0f4c653492d82a6053c09f84cd1e5e35743428d7f0c8606ec3a5892c90c304bc0528f8910c124b61af8d5d121305441a7474b825e00ac7188643022e04cc7a08477096621842238baf0b12201404183f7009220dc16e8d03196d06ee261812f00563d0c713807d00d637e410281bb0a0e143c0b8816f0b06078a0ddc447028204fc011874b0a0a14340dd841f0b062e7a3efcaa70952041c6ab8eaf06d60de476187df19d121ce1fe85fb07ed219e4b4898490c3146c04f8da090b30b9c4c246e985be0b5c31e829a82a73e1c7ad815305fa1a1c6ca84ab0ba2190c43086e910b21b42374c6871b2a12ac41e8f95048a22142ad87ef1132135c1b986e910c521863438d95095607242e8864310b616247bb485b84fe3e5241ec27306cd0dee01e8e2482a7137c3218f9502a620f46ca868708e612ac0e4885b112a22041b9837b04e621846ff8867193a30e4439485b8d0e13e413d860b0cee133c74a814e907b190c1428cf704fe2254440885b0b121a1c0e48cb082a73e5426f8d950d0e11cc25581c9125a24d40438153107a3e844848a94907b20f44138f9b1001054e0e484f90c1619dc3328152926b1a1c07784f8925b072414082731bfe327449a898f125a3b5c4aa4935973a2d8c1b9899912c607b449a4c3983da30e21bdc85b0b1232c20a9c4f907fe0dec73e8f9f02a63e6c4158fa180b62a520a9c10d133a20fc4ff815313c53e7e401890b1f3b017454a4f9b86e601845664f9980c22b527cbc08715290dee3218589124227a46588a06839307241bd4f958d0e0d9a7c9c5010a1216121c7c38f00453dc63328143063a35740198f70863719940a1833f063630a206dc05901b53e461da85889f1f023c0614f8d81ea0a6a7c5c63f0c7a335279cc5171e713e2628385150b713e1e1368f5a8e7b06640cd80530aa90dfe1d6873d06fd3e160a684d09f070e2c38f4f818ce239ea753c5031d4d0f761098bfe87b30f6425b83dc99b707ac0f0854d19b5191e1d58646863703d418d4f7f815a095c06e4f7d87da13427bdc27b06cd3de623c847b05b53d6623d847905ba3d047ac4f779132217c65888849eeb02bc1f24f73808a01fa7b8c21d01753da620b8f689edf14e47b6c037070539260868e4885a30b4c168848c9ed711d42684f69883e20920a9c13b02a53d9e1c583be9ecb136418f4f638a6e061a05dc093015102de05b80ba9ec313fc6934f5f8a76349a54bc685152d3d5e7ab899e88cf1cbc2334969867a25a27aecc2d1836084c5e14f5b85fa22720a9c38502a53d660c980229eaf0cec4b44f55869e0d7a7a5c49b09aa3d2a7a9c33b1b713d4617e88509a0b11e46824f4f9e9e205a7a6c32b1b723d340ac4f4f9b720cec4084f4d815a25224dfc403137d3d2e3148ce49d5736444c3411d827a25e40b1808f023938561de8e150775339620a837319ca13a2484c80100ba2422233cd0908cd35fe6bf8eaa9e8f10544134d7f9e8e368c08b8a0b09aa3d2c07e812f026612cc7198d7f01da111a7a5c49b09d61c243788d19140d3d266d181430cca0cfc6c9831d0636024c10e829309b207fc33c85010c6935fe4f48a07082a35fa7a3c2e7130d3ad61c58f3c80d301a41df4eab85fa227a73ac4d51d6935ce6648d310a0614442dc867892ef0ccc198897698ff35cc45e45e78b7a31c434a85e698e316f47554c67800e002406148dd8e56097c46e4153878a02bc0a9808907c930be133826111b91cb6081810900451ba620f85ab07ba17ac374872c985339d40a74c1f983e30bc638830d18fd307e6338c29060e) (ReplayFast.packedGroup 6 0x16e2214c5d507c210a2158c6111d1a1622157c531006a349a155c2ab0d860abc16082a716490aae1558b0f17c60ac45e54b0f85520b0c5e942ab961e2c441558b18855f1b0c58f82af165d1b0e16282bf055a31aa35ec6bd0d8607ce0c7800503e52a5e3428f2b1ace199454b8d5d067e3a1471b4f3b819e01747cb4f39808a3ae270ac14502bd2a3e22983731c662a3a598c6831cf92c9e0838d5c9017202c70a844696372cc45938b1b05522f52593c2bf054e2c9a598cbe516620ab46364f1d958e0e646454f0787120ef200dc01d001e02a2006c01b001a02a2407c5391c1d202e25884ad088d099e133826504d2253a133c80f04ce202a76dc0130032031a740c16f02e2078272bcd1d1a4e14c41de4a3989b61b4e76d80dc83df395c740418d83de343c0c6469582de1a5469346bb8a3e150c1cd85df0ac911be290816b06d21b4c35d43a1967a081c5ac4129894211bc09483a08b47168c1004a37946e28e42684e3782863d9250ec16f1c6e2872735c4e31cd5077e0ef834e9dff1c447514ee389360dd276bc13d1c12057a2b9c6390c6e14746a285729d9333fc008819c9d8712d432b4e8f805e0612021c0430462063a740cb39038e2d0a730c13d02c5395e0dc81c116dd38a61a882f710dd32fe2d181fc89b7135420e84ec897b136c26a84bc8e370d44217423f883a38a465f4109827a0d0438d8d5d1852042408e41f18b2608fc0f84e55811a07ba0efc4b5022e374c6a3863b1b66360468f81df1e1a0b726fdc6651ca936e609b835f0092074c0ce4d5b822e18ec7a04cbd8cfa356a0acc15902ae11ac65e4d2984ca398225dc411011312ec383808898ff34a46dc4c71880a31c24bbc97718fd0fce26683f29b7f12447404cf9892233e2312c63d0c49346e2498e56900b038c4024cd789663b0a4aec95d1a3517d62fa8cd692bf028c6df46db88021b6a25cc0af12c112de23b8dfa88d302bc056895e811302bc2088e8f06ea12e425b846902ae02247ba4eaf820e0b626f7c491056a0adc6f745798af21c4a74ac41109753a4e2118ee69d1f104427684bb0e0d334e07f8cd29cf318e432d4e51997e1a942764e418042003c0854e37801e1472712c5310e2938862b6865a9c373a6476986789bff114422782989be3189c39a4dd78af60eea6d5c017003a0db406183f68ae715cc32a44bb8dd6032c057815902ae11bc25d4d8f821a05626afc4271abd33ee24d8cfa90d70bf4173886a9abf357c1ba4955815a2552236c37308d930e601a8c389b170cec4b74d7589aa37c458b4d13889a344a6b9c42706e934de08b8efe9a33141428b863499f7134c68c4cf989a6115a676c57f076d336e7bf894492b7256c58b8996824301740904b1782762c5a65bc41109aa13a438380cb0dd632da660c51d0782363a65ec4b909d132de1e280af1c3531f63838dd6962f02b472845698ad20eea314c62906fd1cc623f81151b1510be17b89b9085e054a21dc38d091910be17b89b909ca10bc17b843b1e96272221dc4e5085e0e4c79a8730885f0bdc63e8cbd085e0bdc21d442f85ee26e458b873100f212cc08b813101fa0bdc082842f139232dc4e14b17962e1cc265ec2f7135d26fe20d89be996f100c6a54cb188f23882654c1431cf1329e0a989b885f70bdc17e82fb10ad32961078b5898fb054c4d94c75864e2e3a637c691171d316607a8d7296ab0cc44cb470f8d961af2366c70f0d990cce0a9888e83532a545a481a916a9043e087833302b117a654d85e8985f15fc348498f835e3bea1a9c35306ae2d9a4b4c72d0e5d1f063e08b8091ef05d40b9831691bb00e47af476580b203f4097439f870a10041cf439d8b7a0e72034c90900d11cae022802283eb09040fa46ab806a024c10f8f1d03fd1a5628280228af31b3c1ad450f8e5623746178800886f33341e743e9809e030a0aac6ab02a90f8e20083e283770de40dd872c873b17a434a83e886ff105c1ce415382a625a42bc84af09ea0bdc21b8aa7020e35d41b5853906fe04c40a78eaf02820de43db8e16886f054c17b89c902a60bdc21b843b85ce25ea21bc2f712d215e425784f502a6045c099813701fa016428784370eca10ec47b8d37131d143e17b81530a1e207a4c7c2fb11fd23de17d88f68a1f18a40a982f712d215e425784f507fe143c4e8839d135e39b417d89028a1f10d421889af13860dcc496850f18b10e7626b83730ab60e72478c8f10aba263a62cc49509ae115a2bcc2f70af130e610f80ba97cf094c13288e8975f08146fc439d893e0e7258bc1071c6d2aee553836b1dc5281617d88fc885f0e1c2178f3c926b0f1405789348e630bdc398496985ee25a24c2c4171b5525a60a9873185fa21fa36fc2290b520f6a1cec4570dfa1bc436f8731073916962d283ce92c7101c1eb495584a6037249ac40707c924b620c83c51c8124261b68cec90cf097c49248618d36037a2f3c41f04ae179a3efc5a907b11d2e3a5831e8a3336dc28c47d38142046a3dfc33b12a51e461038be48e9733e418c4583880a02cc638457982a6273228cc6770cea18b466a450f8dde1bf2283c0351ebd06ee08d8f8282a7054c55581ba8913143428b86411e890f2e282850d0b050a06286836d0a260dbc55d41bb90b2054c0dd874b07960d9c3218f49050209fc7368d7f088e3da464982b7053e)))) (q (q (ReplayFast.packedGroup 6 0x144c28685050c9a0d9c50e829118ee2f4a0cfc135033e122c3408eec833f04d46ec8089060a0b1c6d0834f1e7904d669b87b88113376425a8d370fa2007400b80890e8e1e3c52d86b30ed2031478840899bb212d46a183050fa2144c00e850d002e04d40d9808914b618ec359819f018a080c2e78745088a070c3e784090822103c413474580fa160479841c394fa287c52e81c3048222b2044c32b0fa2003c2898021003a143400b87930e8a10443bc898701121d8c08986d90b8a207406381c316051de63458f2c83670c143cb8517004206ca0cfc68b1c5d04d66ec83050a2e008409a8783033e06ce08b863b1dad067e28680170ef2067c0d94783803a005c0898e2c83671d146a187930fa2003c010801d002e03143b18783015e10445788e95036606b443041359bb235343cb868b096a003c2868017022e18ec72f8d81010606747d281349a9b350c3f08dd9060a3cfc3cb85130a2e143428281170c76353416f4f3f86561f4400785130042007428680171e7e261c3a2841301121d8c36c85c5018e070c0588ae89e7f145c010850d002e045c31d819d1e7d376669b851b0f711dbe1b58cfd0edd34de6a187e11f5e1dd47d78fb102760cc42728351060a0dac28b802119fa376431d829b1a6d3ec617a875c9f5f0bd43ae84e306a20c1452d8c6a9f0710e45e846c78d8e2eb2581c445160537663f087d91bb21e5a7a2c36b19fa1f623eac36b19fa1f52747c13b1bb1344e3328d129c5b031c0b24d1389c6052468946d78dae33c26b0c1dd1d1d34ee69d8f828d6718ec271811f1e8916b62c785270b5a1acc2f84c798da613a24a2c9c30b7a254a353c10d0d4d238614f8c78830700e40c146d98686251436c82e712d91b661a189450682252414886811d4635bc5bf43e588f635421cfc38506e60f141cf86d907c92196432885300ba2382432c05b00be219263bc2b317a9305663b82c918292dce0898d608b971e043bf85cb12563bfc17a88628b971e043bf8d911dfe249c172886285db150c0c640b5816a172c4938aab1256350c176893c8b9702d46a1893d124e0bc443140b596e6139405a892b1b2238b445440b58efe1e045b98faf1152172c1c980b50602218a7d7c4e51c5b054c498463d8c7638b2149c63d05260b6a7d6c0ab0b3d3eae257868f1aa135ae1b98d6a9c5b12b43448e2c96e7350c49e45cb925e3ebc2558fad19ee39cc73384f5126624ac404826b0ba224942e5828d1f562dca7d7c72912753eb649784ab1b293eae2de893a9f533b1c74b46a7894201743534fa7876a111a786c2dd03ae3c327d2c11705ba0cfc68f4fa38c72159c32d4ef58a1618fc76bc29b05b508fe26a823e8db70dcc36d4d2188a2112c2648c28994b3574751834e96c304f476b8033029d2b261b98ac88b570604690867a8a5f16542f985b88473329411c85a91f0511be2978e0e847308e45b08211040a1ccc5c140638a82159438b86b9047605aa01fc03f004e14941cb836901a6018a11ccb610416084465285a9040a3e0c5b380351f46068c0ec81db039a2a345c38b4d08de08e4570808f01ca02a2237c5430732009c292846f02d616ac77a4fa38b5232947cd8f829f4308140bf4b61994a2cdc7c38b6116b13e7e102873296c30adc5b04f9b840a3b627cbc02f02fd3e26077828c9f0f081429d8e4c9f072cdc5a2821116793df626f86909a7734ec652c219194934ee5af820d17112d5e3028d3a8ca700c47224487890e194a4a3cf7d07432d5c4a38209074128b6516820714492d5e7be8b57166e084c5ac4f7d9d16391e7238f7d16be08245c44f7d842e082c5ac4f778c460a6a723cb5716e208445b34d6180ee337a05cc0b91ac135c66b8837c86ef14a41bb8e4702d11c9639286549eeb00ac04043e387c6346a754c6851d513dc602e840d01b13da66f3848c9ecb041c25481349d73094c1ad4e05827a355a6d0ccf1002e007406340b59d1a12bc05a84f7022633c422087f9017e354c75143e38dee1bac1f1464582921342095c68709f104a670280fd025619140944b9787260dcc20c8e33172d161e2a585868b3f1b4c27643cf8b3e0f3a6b4c4b5013e028c70580671b42354c0888d689c17385c09b48a791ea0cec4534c3382ea05c416b41f38a8a164c11d81f2956730cc1cc8ab297d30e645f4494796ae2d9c1068b38928316d433e8f2a903b01f467347f9822a382a1cec0b10739096612c88ea8a1f143c495881d11fe098c3fc481d84b6097440e46d781ce3ae204cc099018d1a6605180a51e3d018e36b869900c524fe08a873a886f10dc2684339928e22ac19c8940859b0c3c11b82cd127d0d1e08b8113068d1cc608887309d3b184c146415b82b63df2625c0e502bd2f7e5ef8e9d1896305a5efcbc517be082c5dd4e379c6e35720a3c14702bd3d6e07a8cc9067e0a6a7acc2330b7d3d5e31d82da823b00cc08e431b863635727a4c41b09d93cf634083609c6f1a043328f2b1ace18ac6648e3683bf0d840ef83668d9b1b341ad405580aa0672746c4af09e931ae1a4816097c72c7c6a945498cea195432b85491b6d2f4e3408b2598da0a845f24b1f822a01b46734b0f993e2f941078c2c8f8314ac32a44bd88063b3c25e870686a70d4c3e04b0d8a9a3492361c6c316120af45c646c3856a0adc586436987a60e5c1b44611840a) (ReplayFast.packedGroup 6 0x1d663ac80d501ae29fa3acca8b01a62b723abc957066a23223a6c4a709191d260968f8d1cf51d166418c6d061e30b20c2c03903091d0e59e82a116ed1d060e78f0e8e7f11fc23981368087150c021472b806226b237ac5230356150c2b246d98726021a36bc233131d1b5623f847301d604da34dc607088d1a66015844d08a2023c39543d388e63daa1b4c0d307a60da2345c5451e0216fe38785be8ccf0c544dc465f89fe14042e346258846109c4ec45e7889613422ebc017003a030a2e7c4931b39172e2e5841f083620922e5c821084e275a1f8c4e108fa0fc4268452d99260adc661431585ee27ea096c315025a2c4415d8b2e885314b431a4315825a0acc15b8b1883170e4c722416d8316343c0b64313862a0c4a1b4c369072e1b5437a84288b8b017456645a5886237ca2c1c399159d149600e801701860a0228dc6d902c11316799808488db11b43d8878704ae1d1a236c46d0f12094c3a6446d84aa09ac3a1433992ee0ce21bbc41708d900a6014837686d314941b4413589aa04d20e1c4d5038511161b7844485030a0404243f3898a0fca277c22315bd06061138180813b02742d24121893e048225ec4a11bed12566198d1088db12542364489880a3c0a235c0b10bcd0f5626b83d4888b36ac04244098c721534776435b883a28e20acc69b0d3e032c386815882ab09ac0aa835b08d6357a1f3c6670c4900161a486d9069d000e00280031a5e331a1e5c03714e63afc72243638a4e331a186c30d034e06b40da8bc6861b0c340dc81c1180d0c365d981c7176d0ba62018838859b149c2f8429d97560a742eb85db17510a765b885d316dd0a4625980750261069608f86e8833f2d345b382331715058e5ca8b7b16be0b345a9415d8a063702062c4b51c3902160d2808502a21f4400e801702c6067c0ae829112563ca405280c51e221d1a148c68514923ca20aec163034a02140ae8291040a006a148ca97085d067e1a881a5010a05440ae87d1003a005c794842f018a3c443aa41638a2614342e281a50fa23ca43ed8a40810b02143ba8d130f4505763f48d430fc21fa40cf815d0522058c0d28d550f2e0bac3ae8b7305d21df20b1c1a502921f441e2829d0fca1ee4618834102c61d743c680ab093a0f9c70f8ecc853b1ee41a082850d160d8a148c0851a261e6a0aec7cd02ba1f943e8840309aa1dd427687070dd6160c3c641b3867e3cf20aec7750fa21fa40cf8f830f7a3e0c3e687c51dce1c1c375815d0fb9067e3f481b30522005c00e80c50eaa139404287d106d60db414e843f096215ec1de8059033e0c341e58766861b0dac67e830d079719f45118f28861b10443cd879d1cba1c4c3508e4a853b0dac67e841117a20a740578b01143e3ca43cd879d06e61e6214ec36b0eda1d9c3b7876b06e629ec79442918fa21d540cf84e50886005c00e80c50fa21d542088085143e3ca43d1420189620ef20d9cd130349067e057819e834b1e8c042c0850ec50576059878c811306943be4085836602240ae80850e8a1a140a98201001e005c2048d9701021eec3ac8f9d0e9108063f081b3811202143a287d10d0a126c09d8a4503663aa432f84bd0f9906ce18285130a2e008400e8201053606ca044c7e5011203343a240898fa20a742078085011205740a8801d002e03142218ae5015e1cfc2078ee30e0e032c1868290853b1f84044c7450d0e022473983cb175a1f942ad87c482bb1d1428d815d010a05443e88513003a143400b80c50b8a1d5405787db15d105763a2815d0a361d520aec7451f561f8400b808502a2007406780c506d62a9c09d87d1093632dc0ae80af060a145c010829b145e0c1c570415d8fa2104474a87071cba1f22042c775010a1d14342801d1b22144c18282030042145c14e81b2810b1d1400b815d010a1a1c6ca84f908f61b5a042c77101121d140ae87d1001e007400b8aab0d0e1d5c739876b0796156c042885b0e820314040805d1506067e0588760810b1a1c739876b0ab62aac3ab800f002e1d7c0428f9882bb1dd40cf87451b22022427187cf091211141af815d104d11163a280cd002e007406383050e8a144c27780cd06d6364404484e30f9e1224282850d0b96161400b800f00fe396c22280210a2e0a743e88e610fc20d742e78f088b971d146c8808909c61f3c24487d106d61e4c2308e6b0cd619bc2e583610db205743ea45cb860a003c010801d0a0a005c13f80a50d32061c2e5832517bd209e06685130a1a17143e88e610db21d543f280b10b7a2ba23eac75501622baa3e7c745003a005c23d8cf1019a031a3c9c021001e042c751419f8e8a146c0cf47838c6a0aaa2e7c411081e1d32204ccf706d6003c1b680170956102421a85ce865b0cb474747799aa219ac735476381121fa23a2c7b901120bdc3f446b3985a313c1058c9e8b9f01fc1dc440986d60db4255843519d904d62488ce481131f4469b8d43011204d4182836b001e145c01087b90eba1f84208829b1e8a33f43408cd30216189c1558e8b0cf50c3609d8e48826b04d43aa42919ea61d0a09ac0cd0269070e26b87d483672e3c5b1830d16fd067e0898da0811304d4044819f03660c140108517058e0a740e18d611cf5070e289850d026a02240cf81b3060a008428b82c7053a12d42828e1d1cf628747aa41b3860a008428b82c7053a)) (q (ReplayFast.packedGroup 6 0x163c121454181ae2e120f9c6bf03e509be36b823304dd11060688a8c87d30f7c1c9844082f315042a28c0c829305e469a83e902921b12456c0d701a22bea2dfc5450b7e3bea2d0c5a10de9229e075828a91470e6c03146f5843a398a1d5c0930631075e0eb819c831f0eac68440438bca010a000c1bd0456148c2a186f50e2e1c6435c86b1031e000466348318c063e9a410c8210c4b107431242e985d220c2436c22b0a86159438286bc8e1f1b5c3878640846b174c11a486783b23472430c2051ec52086410841b1e8d208641884211041217629a8e0e85970b2c6ed424f86a2093a16fc2f705bd216e1c9843e8ee30bd43b8484f80f63a7c2bf8eb690730814054481980563dca20bcf1d1931102e20589dd082e27b2406c417105d1fc640680610fed02ce3f8894b015a02cc40c47f18fe222fc05888aa904f27dc0a98a0c9047054c417445b81fe125c22d4807919a234c1b988c890032d544dc47dd911221340a9889a82c708e40b147db84722e22146c20505191f567cb817f007204ba130c2611a3512e605684b88d5302c41e240bd810a02f42198280873b08141038e4f1679099e209855b0739093e12782668ce719cc35446bb80ba017c42f46418a8a3d621fdc3f507f50da61a88640828b35540a24027804e0da224fc1b70d750fce25f83f28253127c09447d188a62e5a3e7c393151d1f261c98f3a8e63050c6fd4121884a0482031c1b700c51bbe242873082b713840ad46a7881a1a9a345c909077d0f866d488a884870f84121868a8ce71bbc1e2446988d222bc05888ce8c7f0f146d78f708877138431f843a878b0f143e4416586da0dbc0b2403b8c620b6433e8d7d0cca00ec339479784d61e5a24cc49909d51f262008d828807100c7568e1f09d91ef64c389670312246a3ddc95912fe062448744cf87ee02121cfc49308020e7a16fc2f5109d07de2678ef8832f07e40fb851d004618fc0cb405580aa0b7a3cec26504a623b23ccc79904a6219a3ccc809049220422bdc57b100d04de2bd84b1100d045608a8067026d0156246855500a91e5e12a88108f2306540f14789870a10043758ddc8df30e1420086f88f0f14d41dd445596122e0c22a8b8c8efb0abc11445078a0e08a23b8c2e110d91dbe07e8df08ed713240af47639c86030401140df80ba103406f473381560a921cec38507391c9608a81368e4702ac1ad439d84ae0e72374c117096a374c31d8d470d023bb432b8d1f1e1919162138e508c470cbc75c45798c763b0a1f8c3f11cdd14ee3ec87d70045096612482588a6314c429d865886cb1364352416587fa02120a2c11f068618ec16f8f571ac605140b2868106ca340c392410998620422296c52d19260acc15a8bf311ba2cca1f8c26b0af10d062da8ce0821304241a088f68133014423e84d107e2026214cc4e305320a546ff86230c891b4e6a2867a8c830bec17a82f310b9187e30f86408d87028c03c84b31ba22aec75a403b8b6633f46bb803b1b863912138c03504633d8c74b867a808708c4138804280cb01042a1806488670dbc21946a59eba1a943c88c4e8d4b31ec1048bc887eb0db41b783f50109168e69c85a30ced186e3328cbe890f11dc24345cf89ae173a30cc723197e19da2a3c6190a8e186a34bc6610c5a19d2219c36d010a10cc1fb4573896a3e8c6a285731d8517d637482df01ea38c22b3c2390bea159c5b845f584722d7a2b3c207168914a624d84e8899b1ccc7d484608997159c6a243d5878a0f521e0cba917360e545d0438f80060d7a176c14306390a8e2a68f0f0545055e19d8156854b109c3698cce8547045c6e98ce70b1109ee21385ea800709e4001835d0ebd09e6139823d846e08f43b38d1f0ed908f63618237847a2ddc11b82b3056e2cec46e8b7c847b0a84152829f05462e3459e88dd161108de5bb82b5160d07c60a181a58cca087418e4003834a000c34b8d5503e2086c18b8d310ed507c60d280031aaa05243b6821d1c19000e10e876304e60d840d2876b099a1db474282c70cba1a94182820500060acc59b81f1166a08dc47641f186c206943b184cd040a09cc18286a50ed61db432e8e85058e000c1598b3704f22b5c11e81f084f309e405083e883e30d840d28763099a081413983050d4a1dac3b6865d1d0a0b1c00182b304f623ac13c87f711c6107c5a088a30f1a289c51280f511ee2b5c05788e503e2050c18e84cb07fa0284053838e83e315441f5865f07823e12001cb59167a2e0c29481690d5e1afc0f88b8b0bea2e1c0018b4d1de22b8411e8e54800708dc00182ec8edb1db459e82b916111db615982b516091336139876b0c4209e413d821b11ba3d7c29d8c670d021a1c3328635063a3b1c1bc84cd08ee111c1fb8823170a0ad4585476b84461d9e6bd82b705662d1a3b1c1a5043a0c5a3b0c7611002106c3fe4761884e107448841a584460692361c7610d86340c0058f5e8ec300e47c685031a4d069613986a50ec206943b1476589662c7c6a9813285772f5c3b282bb0572320468f8b288d4b2e041598b3e82af02b409d81570d4a3b8a3b2cbd70542318a0d2c697023e05940d28ef51a491d8e45388ec8ec323b447a833711dd1d7e1128f2a867b1c1c26d42618eca0dda12cc26104b1052e0ff8e5303fa052c268433992ee0ce43af8337067a22ea3afcd8b1169) (q (ReplayFast.packedGroup 6 0x39cc139800308e611e423d82b1010e20a456a81c104462a92084caab1419017e002833b1146042455e84df1f2a36540958aab0d0e09b47398273000611cc23c847b0562021c719830300bd0426002810d0212098426f8f951b2a04ac3438e7304e6000c239847908f60ac4043855d0446195a130c10d000a042446b8d911dbd042655581091b222162084caab11ad00161308ea301fa029c0848d9101420cec4518005067a283c3f487e704ae22ec05582a5114238146a98b1f13a90cf66c88ea30212001427288a3067a208a002c78d0f16001408e433d9d46029c213833d0142228c12b838f05021ccc3ae438f84ae36441c782a501560bc43ca88ba871f095c7518427067a1d6c44788bb09aa3eb219ec49b01fa146c7118e0502260404055856109d2352c38387d90fae27cc375876318e227fa130c10d11b60cec08688a311b2109c19e85251ea21dcc45188d90142045c6d188d31cba2334384870b0de21b74130876511910cf608682e7117104262628108867704343fa88471b221892086c10d0d0209e40d2c1b31c6d043632281a5021a0cec4b689a5067a28347ca8aab0d0e39cc13988a10f9227aa19ec33d162d0cee423810d821a054c45189f70da227e2086c33b093619140d281511146124c6b984210e0e032c4b3810d06063d341c7449389ca208a210c6451b460cec24d81a51ae61c1c384870b01961bc436e842112ca124c4768e6d12ae09844ad44938c8a06940d1823c8843126c6b987130d421c1c0658427162e39644ce80591c2604ba19dc49b0c8a0694451884506761fbc7a780cb0e0e3b3441a433b8c8a20440d28817067604ec4518845014205442928125022e368c3af883f1056134c66884210ab61c2c77286dd092620d23afcaad1b3d069619f8143034a364a368c8a30d0e39cc54b883d0da119160a886451f2a1a1c1b0875f069d1916322881514190cf6065833d13f5191640a88a313f613543224815902a3e54555827310a9205641388150936228c1738987084e0dd438986a11146336c4c34815908e189617388148b9718942e549e5895e1c946a945cb8b96279420c89f48fa7029c3e94abd9afe27d24b3c7ef12ce2142368c55d0da12ab63f7875317c50de61bc8d5684f309e41b34a9780060d9a547caad037e2ee2510ce7b1ade04b250bc56f1cf123760378f668e4b01ac39245d786da0dbc04285d710e5204e1718812909f12c442748958c7212c4710465797f206fc56a4587896a237432a86571ac232c21d4c3a90b0d222e0da8b4a9103209c46b456189aa134c4f9405f91162254440805f0ac22b22411cd7f13f11fce41187f286f3041c1bc8cd719d10a566b78ea5052923c65c285e5170d1f2e77085068e4f068c47844298f9631ca120cc050e4e288450b8c1918a2090457b43f9982606dc65c415d82ba10a21fbc3f707f20e3469f4333866622824ebc19b0332142c66549d593d628246f589fa855b2f5c1568c628c8b283c4c488470c8a25b2478c56111e117a62f484ea92cf21d458b886891bb23744b3812e930b09a44c245c78a1a144c2e383f4930b095c46f43a98c960ea2451c6851ef51dae2e98c568e7b138c50b876b0e79213e31c8dc88b83170c2e086d284df176445141af835e09ba17cc1a305f1081e141884e8003081c000449389262612435ce2910d5102e20589d68b97033c2e5481988a2275211ac51f0469038e0718818832f05cc0cb4065836e0192361cc690d8515ce33e857285470a8c78b4a838c7236b23e4c1250f91100e26a84028133120404c4a1f882226c212eccf1143e3982126c24d04ba237a4d5c4911355269e2088c788e3b108c20e89a68253071c0d68b508243109402e871d0dba1a8c094812094ff054c4484a7b89fe3a6a3c4c7890dc11b6e24986da94bb18ec4c04a4981560372353cd6d0d4d22d67a08efd116929060548df9011e11fc6784015802a005c7ba40159eea0fb40038015008a22ea51cc87f10df0b944bd433386662142435c86b10dd220e44189d2945f140475e4a23865e22c250fc11f0691258e26b89628db7135c36d4883994e231a414c82900b6017c4414829905201843f649ad8d76242a3fdc41d0ff525664ac89ac943b0ba442049df880e10744de49dd81c63ce24ecc2210dfd275e4ef89e513ea100450049d5827e134207cc0f9052926b66468abf07323212205c9d50815046608c8e14899f0db41b784ce87db0044734409d87da027237fc0930dfd22be115816a8f8314cc3e0402d805a22ba456c41d11f1034e45680d31571263e2a88ec892ff08140ff497795fa082c57940d381a6311a220c44116cd127e1668eb3093d1cee1c98446808f011c39d4967805e3d7a324c6490ca20ea436248659816309411d8c908b9710942e542898512029414747f197c2083c61547eb90ca1fc43f5495992b2321c1cd8abc92b30e541cb8ac09297106420e890691df23bc64a491b953a2b0c1078aae92233c9c0478f8f015200cc75148eb91d6323a17cc2fb06d20be443e48ef97ba083c613474d88961d32475cc25041e2f6a069c0d315e923966328bdb055a2caa467c4e31ed122ee6f38cf082cf379c0b348ad915a2afc06a8a808883110457044e7883a139c02d8edc916b046c16e48af9b8a01fa36bc49709ae017436d46c58106021c25a893e8a8b) (ReplayFast.packedGroup 6 0xc05a832502e605bc0ba8c1d05422eea044c0a1016902160078d9508f604ac0018de916c1020605280b480f3347c68a8f8c8043003c25980791c1500760078d68803707a471281e0802f003c33d87c1095a1522007c01b001e03a411f400f8a0a003c00d8003030e005c01084c5003a3c7c05a85130b7234ea00dc7b900360dac5538fb08037006c04280bd010202242188444811302f400d85248103006c3ba80bd098a006c04087e90fc21e8c3aa808907fe111205ec0cd010202f421787e8817b1dd400dc0bd0eaa006c001808502ae039c59880c30446036c7d884c50a2e12bc3bc874881b702043da87ab0f521ec431487a48187006c0018157010a2cc42368b7502ae0214598801b0b8e0ffc14080ab000611b409e814f01fa039c270844d06da13c43c98113091a32c406180da82af006c2628513003a1e34101815700061ee412984c5010202141b7836d1aca070c34888730f3e1c8c3cd41578036000c040816502ae1a420e1c253098a2d9428b80210535059600d8081044a346433d41578c2617f41fa41379af20a52073c0850e5210ac2e3408982ae1e32040c08901020a0407385c6811302142d28089010203a43dc408981023e0c3e28351010a02043c680bd1f0613841b580890eba1dd452d8aa7066a0d3450c8b90811302043c68433015602f43f08775066a363c3e680cb0386105463e40818eaa0594044800f002e04dc04082e306d633f433e8a190b8a1f1209bc08506d604da171c0890eb90596044875d1a861f9411f846d05c61f847a284971ae61c4c350842701c20b8c3f084271e8a125c26981650b7617a42ac8d730e261a841b5805910162924267416585c61f847a284971ae61c4c350842714920592171c23f05ea1d1a07fc0ff1a350a9610c8bc8847f000c00d41e3967e08345ad41a1854a1acc60d821118c102a62b084ec8113022405485d70a4902a6007801d0152000c04284e114b60dbc22682e28187003c010801d002e1a7437887cd0f8a346c29d4089803a003c05484b5010a13841b5844d06da005c172857b0342020c04480c30889068604284b506d6007400780a905ca15ec7778aa70006138452d850d002e06843c6857d04ee078c745894107de0d2471183530e8e1ebc3b4878f0f5226ac11f4089810a12d41b5801d001e02a4172857b0a1a005c2708a5b03421134010836d0d2a020c04480c3822632c42464089802e003c041808506de0db400e80c307fa17fc2fb808885cb000c04284e114b60dbc226852505c705843e38348852308e45c48b59073a2d9a118c949117a0cd44c640c58662288a05ac2e510c6031440482310522050c6ab8937016a357407e8cd10e121bc467d80b5052203140a18d57126e357407e87350cca189c4048e1b020224f473d82e305dd0a460628809016a0a44173877f12522aec49b8cd10e0e1c2406586f11c32249c171893d19f603f4713823c85c702d43c0877f157624dc668870701960b8c1c742e785ca218a148c2e510c608c63c0877f1dfe22a2062c0c5125608c406782e5016a1e043bf88631c0a388c0898ea3126e02ac080810509a612443b189330f32269a062c23105ca364475187810efe218c4938101020a388c089876313ba0b9c062893c84630b94431834312621c2437880b5046224bc1488f35126d0a4622985cf06e637ac71982c3170508c645482e510c60d0c38380cb0efe1e041bc893704620b944318cd70efe1e046ae814f125233a470c8291022e249a118c0b5092212cc49884d506861c2437888a901fa041439a845919f60dc449e823112560f8425d8303126615ec49d438f85ca218c6a3814f124e050c7324343816a136c49842e5871e0d0c172812506360b941a183f908ea28cc26682b3144d0fe6225833f0e610e3e17a892a86870bd44958929016a0d0c73a893086870b946c888a90e0e032c7a98924867b0c8431142e585ca249a19dc7df19c10c0e2698def07e108c631381a50d0200141188a20816b02d449c42ef8cca34c462c867d1acd0b8e6c48dd285630c840aa426d848a09b413942a58d66082410b8c44852b2c3c14a8bff04222f0a14ac20d0432311213cc27918a6316c2ea8c5c84f309e42ef85d918bd09e63b58c5484e732d42ee85e3198909b62ed85e519750986130821304322dc2130cb39042e2d120efc76d0ede1d9a0d9cf1b0acd05164d68802821b045c2fa82d68007029400141098b962084412880d1081017e26384c10a9636da016cdb71d89007e1738a0e800704340018d430d020d84084801f0686235a00fc0030d020d9c6a183610212017c1398a97021a228c0a28ca5027a0894111867b0cee18c43178e411b8a00b46148199151e007c40987bd0f7636dc20f8895088e14b20a2c84d05de22da084c05f00061a041b3827306c22a5c6a188a30212138c0a28ca5027a3484112867b0cee18c43318e411b8a00b46148199003e03cc369889515062084223865107f22b42084c0030d0204240d982788213000c3408361034a0d3a02fc003000a12d4340836704e60d8454b88a3014206940538e89052a161c02f8ea31c46044c062873d044a20140228c0117a619dc4708895098e198c3248ed5145604241718eaa8213174c60a8ee880bf1a040d281de800b06cc3744003800a017c0848a0d09be3e546ca812b0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc0d282ba85bb0b7400e41a58a6619bc31a844f0409001600e81a50d02001416ec36108560d3a00ec9d1003a350c21041d78c6e18e40d480770cf100760eb8691141600741708986822b045401f41d79dde0b740eb8c6e85bb075c505832d06d2359c7958a0f05ba050c33388d90e3621146ae8d57083a03f46a58a0686d30c844d1432d936a35fc4e741d793a2282c1b481d71d5e261c50389a3065a31ac46c436993a231d46b3862b1e56282c06d807719b20da44108447174d0da66b3862b1e56036c44a807685bb35540a183691d45075e31d8db3022e15e46a38dd3020a040468f836f05ba004420481d6840b08141fc455f840a168a0fec20503f90eae10283aa8abb081430d4549840a3e220f8c205148105961028164816b07c405a41b3840a06ca1f7c3ef016914ee3e580b487c30f8405a4003800602d2298c2051c1114be102898e8a5b081437f4149840a0522103c205040d07de0fb80b486830d0405a4197832e02d2292c2051a1914763be80b48a0f141c05a451b840a18620a5c205029514661028f1a8a1f08142874517840a16aa289c20516ad14361028e108a1708142974505840a2d8227fc6df016913c64a080b489db081456f44e9840a3932267c2051d3913361028cbe89970814729400d840a0032262c2051c35125e1028ed2892b081475340bb840a02ea171c2e30169124e1028d0688ef3c2c05a4471840a1ce2236c20519fd11661028e9888a708146fa444d840a3752224c2050e2911161028720852f081414b4433840a33ba03bc077016910c62d880b4844f089c05a417b82f602d20c3c205030d087e10f80b48447088c05a4225844a02d2110c2210169029e05380b48437086c05a421d843a02d20fcc1f901690a1e10282868517081414541fb840a07ea13ec27d016909de13b80b487f716dc05a417d82fa02d218cc205063109d613a80b4805b00b405a40b7816e0fea093c40106e6135c22486db07ae1b8437284710df6049c68d408594161a345078a0b010a054c4fc408581b6021446c4411840a3c6c60b43699d0a136473b401d8d020da4757801d0822281a00ecd5b0039104642289d112d60cd4129849109a610421b4c36911b22744215ce230006006c488436991b23a8c08087e31c46044c082836913ba337c210c2f7141d104e06d819a86f3366c5538379101d10466f786cc863b050c6ae8665063a348c26c8e8519c10c3606d830c828f051c01043fd945a28a2138c20504e10fe60198df887eb000c76c41f38d7207ca130c26117122cf410a8b66801f003c4f240b9801e02e21bcc00f06f10fbe00787d280bf003c02f43e1801e1462016c00f00590e760078eca871f003c2e0436f801e22d21b6c00f119d0dae00788ba82cf003c0b3403b801e00ea0cbc00f032d0da6007876286bf003c2654351801e15ca1a1c00f1aed0c3e0078db4861b003c77f42fb801e382a05bc00f016d0bbe0078de685d3003c4b442e7801e1bba172c00f198106ee00781ba85c7003c7c5411d801e047216dc00f1c2d0a8e007872c8237003c08d41ff801e257a0efc00f1c5507060078dce8353003c6db419b801e354a0c1c00f1a8905fe007849482ef003c67440e9801e19a203bc00f19a9008e007851c8043003c011401b8036003c010827f06be03a403b873f1d02389c00181050e22027c1a78e0b0cca050c23a8c590e95006e010827f00ee389c001801b1d02064c01fc00f1b0d008606d801d0006028c0bf8aab01b62aec010803f122e077c48e402181b6027c051802101b62aec01f8919007e03a4490803f121600fc3148912824b08dc3b38e850ed900fe00182a3007e12d409781a319620494074868103510496298818280af015c5fa820d1881015e10c8211178100fe00782e301b60a8c0ff80e90346049400180b501ca03bc76c8b8f06ba32c40978033013e2aec36181011ae2385c6a98e0b0b1211dc0e0805703360b6c7c68d031d4e05dc5fe8a9d17b62bb401f8bd88337066c27f850b0c6a1d22171c1a300063b640ff80ef01b61b0c17282e301d2000c05a832505ce07060ff82a30006070436a8a1106ba1cc2173c7271322157c4d042e581d2068c2c481ff01b603bc36142e38546000c05a82e3041a08640df8ad309b22ad2171c00303461f545a142a381d607fa0d4c1a303520a8c0e0c6570382369a0ffc1a300061f541af80e90346000c17280a5012607fc280850905ce1614186819b067e0b8a173c00f02e635a2172c0e906ce19c41af80031cf604b47538f5a85c7000c0d980b48577000c69d80b485431efc46342958aaa0b72140c2fb06d2240211fca57054229ba114c4b50cb1080e0078de712f1078600180b503872e3c5a4820d16c50596453812e82af05940ab81c3080e10444fa41c3943a059641b8165081e104c4174165906e20b421389ec82af2804174841d13dd04ae2da80b4814302843db40db8142036c3db40e79d2202d206dc0cd064205bc0ba8742819b02f43d040c387a613d2052c2290ace02d2050c0a102de05d4061835d014a0acc14f8bd48187000c05a817302de159c352816f02ea3e0205ec665195102960b7817516490286050817302ea0c5c3d040a1800602d40b9816f02ea0c9405080a51796083c60f8f810e8902960508003016a0c940b98175062e05bc18782ba8143) (ReplayFast.packedGroup 6 0x13240a1809a84e7112c71a8da504e612a416d848c87ef107c20e8a0a879b0bbc53642bb8056023c15d42a381d60a1a00bc67f07ee328c00b429d88f238fa09bc137001d0a6e04482a3028904de001813709d2002c0fec12d07c504de096850100061a340058ed11e5607f409b406797d22a4200dc62d0c66008a005c01b0126002c001840104c200d40338501030d0a4e2538658846f16441ea407388fa113c039420993be26ca0bfc39d06d505762c08c2e8283050459182bf179d050615482a7162904960a083cd0bcd04561a68e851a15005e2568a17002e18ac016400f81b6049414d8101020a008400784af09ee04541468088824b12bc06d800f053604547778e8d0e4a33d2007c4af09ee350c77784df06f20a6c082811507f219ac1048089001e057477783f90cd619c46a1837905363a1c25781150202041427b800509be0b9c1048089001e3d7c283823d024a0a7411b83110526197c0bf4209817608245d743f985360fe4265807999c201e2265ce8b0ecd0fe614d8e7b1d16338411e800f0112024c4a3429b895e137c0a78f431c6204bc1fc829a892b05bc0b980a488e7356467d4145829e3aec0bb4061929610ac20a87fe80b70514030882b00b62212230c0350a6110ae48387fb1209104648d842b0432083455b4061828a1aec03087ee87ef18ec256865a87eb2f6c3098be487d71fc4208435d9e56157a18dc41d01c21a7c38684da862f1c7440d42d7915a23f212ac00b099d093e6b0865a83a7093c12a826b03a50aee02280208537011c0bb42979b3220fa142c0890041042e14280350896114423f810b103a112c2288035021605bc23e84731f36395c044806d03350a16264814e84ff295452b84d083c30eec53983cb071607fa0d2caa1041a2ad20b1ce8b074104b626c801b09b23a2c0f0401b8016251c001400b8d0204b4790827f00360a14005835d000603ac07780e502c6132c2ae85a10a321bd426c83f71f26338418e8d5d029a0c6c32e83d30bce36ec508840b1a5629f20b1c35d036e002c096828502c60aec00184950e91058e00580030ce234ea0abc157097104b60d281630006002c0a68d3b0ce204b20d2c35d02c606dc0018685001606947c08d3a834b06940a741638812000a01cc19b096a1c9200ccad31582084455a400b801600d4430800280170fd40e684f906ba000c01c800b1aba0a5c0b1400b87ea09fc001829b0032002c41c429b80060fd40e6835d05ae00e46ae829b0a0613a201cc3f5039a07641ae800308b200e418b82d71a0a03d471e8f9f08c2042a18bc4f906ba000c27e83eb062d13f61ae84f900060fd40e68d6f02c513e600186f5099b140427444c58ec2282c487841f0ffd12e65ae8b85041a2d0224ecbef043232ca23acb41174208645c243b5876a3e4432586c4889323ac224821104322efa224cc3d041a2fc2215ca9904222a8a210c157146d10466218c9b041a2fea204c51902860f5a189c4b911a202c445841fb89960c4c04d405780ae23ba04dc4cb099a026c0fd44018b36019a0d0c1a10d490fe60158033025d0fae22485031991068674581a087cb3cac28d42498a1209221f1cb8f176208645a44369812625fa191c4b50cfa0d447d18501049314441b441ed84920c8c0f6841084130ff4745820887af053c01980ba864b04ac13b857d0cfa18520d8c4d51e91005e33f8016808706c402142cb8ade1e420dac1b5059501c60b8832480cf25fc001403f80e2019c0bb803f029d05260ba86210045025e04b814887ab06c443641f7800607da1e7c40706e61b6c068878907ad0dd637e86e706e6258a17cc37305f10dbe3398d8e865b170c1964369861e06a433b41278d06005600a836f05ee0da200acea30066354423d8cf10a6202ac3948eef002a13e41ff848f1cfa3b4407e8cf306ea0f941e788330fda20ec3a7875106e6049c37c83d507c637b430e84fc87cb1ca467989ea879f0f3c7ce888c879f346c37b86eb078a224402e87ce86eb20fc44b89e113e618fc4fe436f80061a3c1f2850486d30da43418ed113910da640f8729135e1a0c6d88b3110fe270c36b89b886cf26a402e8878841328a41b38209042229aa1b3ca63041629d21b0c39507362ac41068a9e869f0d3c5258a53042e29321a7c34f04260864535434f94ea0854531433f8eb22db457280d115210cb61c6856b1c0507d62c9808d03e90c96047804f00410be62008cac80ab045c31d84b500a90bb631d822885bb0fac1e7428185f20a02167c95d14690a4616789d6851704140cd893f05f509e65288a6684e711d4242813084db282c4df89b4847f127463f40fb81f600820e9c0810fed06de33282ec82cb147c2a181b70ac9057e2f58a9b06e90436177815e810b09e413685e104e501ce2ab8022803f18143048654803b352467c4005803a000c0028073164e19946ae84c5003e261c19f82ed0126000c3b38e8712fd01ce0028073003e261a039c01d1b4601cc0028085000604340b280fd03a60c9428c829083a726846cc899882cb006c001814f025e3d0c79784c300562eba086c00306ba043411f812f03a6059211fc11702023bd408680031b723de40d2c079092a3e32039c005003a006c06d800305ba368c1b083670a360a2c6bc81a500e63d6c68f8d8480e704bc039806b03bd06960018b1b1802)) (q (ReplayFast.packedGroup 6 0x50c0a78e8501760c8c0a1814f1d0a02d42da80bd012a0fbc07a82c3011218c42788c29096a001401c8cdf163e0a3c0e9804b088e04247828a6905a102d61918095016a0d4c2da40bb864635540a1814f108e1fcc14b82fd0fdd025604a828d0646050c05d814f02ba0f4a04ac0950cfa211c17b85b4812b0c8c0a1814f0176116401986651e5639fc26c8095018502ee1918143029e00cc3328d6719c2134c30480bb092e058a269c32319c20c8c0968143029e00cc3328611017614dc1468162829719940a544159ace0d04264429781fa041c14b433b882a04d41b9862706750c8e2da85d906461fd43a985b502c2388c7518101057608146e984d2864716d419184d385ee211a191c5d3102e175c3f785b51e26210c3a98eaf064620fc42284d309220c843cb86cc8bb30bd43f745d785ea16d22e9c1370fde16d46a18301108d173e733800e8b9701bc00745c7870e003a255c4ab001d171610281608b8700bc7b087408b8303ac05245b98e52003a02dc13700b5000e0018a5e8547000c151431780060c5a0a6c003029909660018258859f000c16745b78006261216bc00305ad16d6001881e822b000c08a436780060d9a140c003050109e6001827884db000c136450f8006143a2a4c0030a910a8600182a08463000c11845b18006281212ec00304b916ae001886e8b4b000c51c45a3800621aa2cdc0031289166600188828513000c14440b3800602ca2cbc00310010ce600183388b2b000c333459380063df21a3c003068d162600188fc8b0f000c3c2458580061dea2bec0030f6515ee00187ac850f000c143428f80060a3a2bcc00312f515ce00189b88adf000c47c456b800626c22b3c0031369159600189b28ac7000c3d3455f800627022aec003137514fe00189c28a43000c45f4519800626f228ac00313911446001898a8a13000c43d450780062712282c003138d13f600188a489f3000c47d44e98006240a268c00310f9133e001887e899b000c42b44cb800625ba264c0030d210d2e001834a8973000c46f44af80062532253c003129d11f600188c488f3000c461445380062302227c003115510f600188c6885f000c424434d80060d32215c00313a5102e00189ca8803000c4a943dd800627421c0c00313990cf6001898c8217112c0858380865f0cbc7cf8766865f3e7c32e830d829e3a8409f81431a05086e0c382608343000c143821a80fb01f4007403f882e181c4ac403b80062542007c1a1001e264c01f89e900760c344f5403b85ee0682007c00f00750ac66e681268077068401f803b13d107b60558166807f068401f82e112f900fe0f689930562355446487c303421c6c4f5803f07b90ac60d0882b05620cbc00789e705ea221475789e30eae0c0a197c1a105ee27aa158c1ed1aaa264a0f6c2b1119207b4415800f13ce06844ab832f08020cf444244018342381418189e2867b333c38986cf067907b608f81a103da255a158c1a1001e279c198813b08020ac441544018342003c4f383310f861c6c4f5803f110a08fc20d89da801f000c00788850342350c18089ea83db04f41828c4b03da02021a4c32117090c3633e8321171d0816001834883eb16a433c41a1800626ba01dc665061a174418280bd13d600ec33e84f103923cac6b385af06be060c29f832714f229dc6458c99029614842b18c2d03421c5c2f986bf194207d457f8d5d01ca0812186c643061902fe71187f91d4602fc0cd43d388b20982186c30d13d6279c41581431aba03f418a841d060222146ab8d4b13c50c364f583d3061a0f7617a888487a7000c21788c88587029c142428d80060a3201fc03f1ba505263008603058503a60a480e88587322c56383971925059e09e816681f705dc07d42098006082420e8a1e80d3129403441c38c12070a152c33505ee25b213fc03306d509c60d4867483fb04d41618dea80170d9413f4003801609c40fe800284ff09fc15283d317c90a9615283dc84ff313c1528c608187030c13f84d087fb060472343f9812613344bf43d3842a2e22138c003001609c2152c21705490afe6468c3b041a2fba156c2ad186e08345f642ad843208445de427f8986298413f40c3818628a2154c2a9055a2ca2154c2bf16260aa45e642bf857e2c821b4c391091a014c2ab42b985720ad45ed404381aa010a14ecbe11922325c24f8ac484b326dc17e8876849b021c2298276848f124c10f41e19a120dec14e871e82c73c641fe820482bb19c422c8364825b10c40ab812d0b5e0a342cd89470861055e2cd8431016e03bc0b1414d84b209344a7824711fd030e52a820d14ed02de2cc8597016e030c745815681870534061415782ae02dc6ef85110a022cb43c141578b2e166405b85111a02030a05bc599086216542cd85af0a0202dc71d84e902ba055a0a0c14111c90576218850109d205740a685111a023a820aec5af0862166405b850109d214543618d210146165c04f8369025a166c1e9814f1a2e3c6407581e10772197433a815d051102de74585150b5e16542cb85990a0210c42cd83f9103212e405b80a3021102de20580b702110fe626f84e1087a102c2748a4e86d3120440c890885b72fcc649820d187d0186030842b0ffa108c48741ff92ee2bd20c3c035030e14041b4894680d307fc081801100d10aae7bb82aa8137) (q (ReplayFast.packedGroup 6 0x45c483eb041e30b401a80ef04a900d65c4820f00020cbc2088c2d01823094307819701ca0a3200ac32f0002182c30280c08013068c0e680148003086c0048535011e217453984a50896036c74583650c020004303866d0ce20f2c46e8481199a0ba2005c3bd001d002610d80090016057429b802589b20e82005c009043600fc00784390ad2375c0438e9f018234f400540098012008c546854116cd0026011821b030e025c012806104362f1409686110a663134004883900660b1458e40098436298c0048035189d025e2958603011f04b430840618c0e0182043c0c11d3e124a031ca2f12fd0096131824b04be129c06080251426285456386071712082c1d58aae804b096c06780c101a22e3c0128607171208540318461014a0d3c51f809d012d018e0ff8c3915d901860118c4f158e002c068846115fd00d6792866d175d00a613585b6804b018401286130872058c03181e4804b018430385fb0c2600d41308b3d169a2a340cf8b87004a00a201ac061006a10d4031c00f1a122a345c38399170500d603086130046110401a8607171217ec2e88c390a62021c1c9808f169a067c5c38063171501961058064811f2ae45548ac1155e147c1058236810f003c684843f018604241ef858f02f2021c55c8aaf04661904365820b0d79021e2df870f0476305a031c58f0a3e1a4c0b5406180c2018c060816303ca3424103808080cb147c1ea406380c2030401180d3006e023c031816f1a120dec73884a51db61a2a031c06103ca000430b81e50046000405280d30b9a2e2406080370a620fcc0318a13142a1f1a031c06301ae296453887c680c731246018c47093e2f12030c5fd0c12021c0328287171201841c9814900ca0a1c5c48063169a0444111829c8223044404c8bdd004a0d8c10e86af03e6309a088c49f0231018e14385d118163244646851f046a018c38c8c250d62068416683f480c3051c03280c106fa018427d811080c303040a3837d00ca35c414385fd043a2cb40308abf10ca1faa0a3c037018104460308c9280cb03041978276802b01340328111018200541438f9f03cd0056026801500ca04445c78609171217f42e88277028e2e141c98060828f051c0a4caa915822b1411a871703e608745574147828e303c60682350e321ac411182cd1769051e5c381650e2e1c6435c86b102d60b3408c886503422f6a08cc51f0446087414e826f17750446032804d0ba20ffc309860b0bfe32645638c111712328402085430a3e044413b8119046a018c38b8c2d0d7206440da82c9190611346364119865e105a088cb89158e174414382230b5a0fd2032c0ef050609f4067804d0ba20304222808719322b1c6088c9317ca0e6c291802500c9021e1418162802b005414181631b2d005600a85b880b72aa45628abf0a8a2a0200ac015009a184c0608689072634240f38137050100560118b31009a005427980c9001e021c68481e700b60c4c5404087882e01363078b8e805301042a181ab1d6100060b181490302008c5b38b3d000211040c18a8d0a820094303850f04422d640148b870a46371c35786b70d721c0438288af169a17245c585db045e286c1f48cdc8053058c0a48b670046000454685410c0e143c1108b59014e060c2208181167a191c5c181690d5e021c1c983b1074e00a402685ed1e2a2e2c0f98b4c809b28cc518864d0c96115406d804d091a03cc16140878c0e051c2c5400182c605245b38a331462008c01580010c02021c57080d5076a2e12043c601005604447b940018232058c000800f010e045409b869a8233058c0008b8303022cf45c3852302922d9c08c839303a6022401481690d6e1c1450d8b8b03d619c422a41eb8bde28cc518816303d60b743368f8483d72e1470384c483a7052429681bc80032e1c0158181167a05245b3802310ba1cac4ec8393075a2d645c288f1000203545a68ae102e20de47b9416382c602040de81d309b209820e9c08101463e820dec3fd0741065e611802715e5060e0c08183157206fc5e24183838a06e454e4163813e02041448a331462182418c87da8177004404780ba82bb02040ab8610822320142598ef7005614ac0888d3d03d619b4173854a822320142598ef70752036c08882ba82930a1c11241478cfe111a05bc535010202dc3084119967a06f45c34115970a2e0c1ca8b86807f052401f4109958a32241cc8c9681872aa46048399181903061dd8959001d02e604f80a30102138c060836b040602e4072845103f6251a060c13d02e605bc0ba80811cee0e84072825c817704640a340b5965a0dea04cc223050e111407780eb0776003c04c80b5072e2e6205ac223050e03bc5cf409984460a1c0758a92812b0d3418e404b826e350c2d140238ba60c8c04a8143029e02f40258ce1068210c41fd8221044a089c73b81b701ea0b0c04c83ef07ce0b4c01185b5082a3c141c882cb0e9a30a425a800505da337c58f82d103a620c40848a6881330254191804b19c2088404c834d036d026604a8323017a050c0a7804b19c2088473b80f5058602240198d55079a030476082988097025404483230286053c0198665017a012c73b8e8303f2087405a85b50c5618bc1a1864f03063c1405d8115079a02641b68d210d321cfa05dc3ef052a11440cb40b5908e02ec312404b8646) (ReplayFast.packedGroup 6 0x19e426081a9071234b438f80f3006e13242fd8369058500de233816f000202240dd804a806b000431881d70cb1009e0008222804b0054097810706f5005600a8031000235c403680250202036c1424025802a00c46b8806d01b6077a00cc2b9162a0acc5954015802a00c401283830a72006467085030e91009600c8031004e009432e8de308ba00d46e580131d42357468140358002036c037829a804b009c00a80190cf2338401a872f004a380201ac01500f2006473d402780020202012c0130555005632983ad0e5600643b386310b46036c252800102560b8c00a807b0501005606d844b004a005200cc001044e0062012c4df097e130426184e10841006668480191a3a01bc32e837b094a05bc0a2401990ce342429e8eeb06f6042c0b783af000219ec33c84c1035202d400c86390a9e185c2644019894a05bc00ac0470535000600a8001004a006400a8001069e029451f8139002a00040528a3f069e052c00cc015000206cc00a80011a720e8200ac3f90002251a006cb4104262db2000c00101de00540498433003219e47c3800d08e9000600a809300320d740138001001a20e461c8037006a021c307828c806b00fc00a402781d614b200cc0150126149200ac00d006a015c00a80eb003204b4289815d016e14dc030401980ae03ac01a800d08920064026802680c3000415f83bb001e2acc106806680af0a1c01a800d00ae112400c802703b20136059800f1a12013202bc287006a003402b82db0c120a3202bc12d0a2600340ec80b30a6e2a440078d09011e182465c8399195901360398000806b00d43058548806b152430980bd0cf5009e61d8cb30422323200cc4ef08910036006800f0032008c20c842313ee0ffc006800f0032008c20c84251bbe026418a85668033006402680270032003400780350a5614d4075800100ae01841cb8beb041a30d2030c1a50001015e1b08000806b00540ae8018804f3a2c00cc00d001e009c01a8d0909da03ac00c4035801e17040008411072e0e6c02b846f055900660008061003201a41cb82111869009e013809f08663e1c33c4027801a003c07580e50126168400084330cf2203c0138015086619dc3268062801b0ffc0068023002a03ac01a8157013500d61ff800d004603ac059800101ca027c67b8015006a338c2368d3a816713bc7cf83ba813718442898786806b00d4193826d081e10142b24035864e09b42b5841b0a310036067809b027a138c0a7800d0066047441c81f10176199401a409b819e0a341ff80c109c202cc04d81c31a750306067828d0e52007c10482f70181026e04d83d68183033c064828d08d22bac3048ae7081208e2059c38709c20a1c05981d903b6078423d8d4e81670a1c0ec81db0775028e057892d06de1bcc1ab86a101bd02660938023026e2cc4394800f09ee1a0c25181c901460264469880711a2214426b83cf00ba2dac12687ce813302cc051872909ee128c34181c9001e33cc09381371662030404c82f5113103064498301140502ce051872909ee128c34181c9091e37841ff800f19e6049c01181371662030406183670aba0dcc3e783ed0d8202cc57140c38046030c04c8508818724b437686dd070a0bf46b585048183003c011842f08a6148402e80b3073d028e6798137062a096204cc023015e0dcc0648ae280b72ce454280d115ad007e060808100b60304051867d003e036c315862f1e560924016853b0a8e2254192838f087d016e33e80c108ee028c00f80db0c5618bc318801504ee3dbc79580a70cee092401684c706860d7c04c800f0d8a016a060c0a30cfa007c05ecf8707c5028e00f80db0b5e0d7c31783430c560c3c095867d1d1613641b28015050e142c305802306a20b6c65e84b7001e0c5c70184230ee1007e33e867b02563a2c00f8364813b13640de40998c72029c04480db0962213c78383ef05de03e4091824f040a0ce415440978966003a02dc6c71529005600a86130c1e17f4304827d050603940b18097013205cc64e86f50a02016a04cc0150c1209f414185fd0c1e184c0728163012e111469d409785460eec0078097004e1aac0308098812f0a8c1dd800f010e1aac04c80739566084403940878776003c24e80730432019a039c5831955009e013839b072a2a7c10c8aca804f01a410c8beb17ee2a840138aee80d32b4c1cb8cae80c30e6c1ca8acb04222ac202dc0a30286383c1c18069029d005600a805b036e02e41a680151e5616cc2d786050be6359c33280bd02860a0c02d831f01d20a44169855700e612041c6843680b70054795827d009b027c29240158172005413e851b009a0d2c141851703c5005600a82a1046101360758000806b047c1024015818a08c2004c201001d00061978001002a13bc06080ef051a000400a832f09de03040778009050d005600080150b4200d42fc87db0a56143201ac001002a0cbc06080ef0bfe0a3200ac001065e00d406080ef002a00fe26c825507c900d60008035009a0a3201ac00101ca03bc00a803f0346075426c8b89006a016c56285d5157d00d600a800101de00fc37a858d09b22e240ea81a301ca0cbc5c58035190a2be460485d5048500fe0b18b8e806b2e2407280ef170a009c5704015806a0054000803f051a0cbc060852b002a057201fc035002a15240004035967a)))) (q (q (ReplayFast.packedGroup 6 0xa7c5d28b0b16f203d468f8e85060a0b1c0c6808b011a00840228ae480932d041598b8480872e14000821f05662d02015c06900090036000800d005e009c01584230086094c2c2805a8087238c3bb87d111ce0de405e8d8d10a500ae015825317ce238c59687d111cd00ae2c4856f165a1f4427c400d808600bc03080cf00920294006825300560194471841d11d101961a480168057094c47188e9083a2e145a0835517260c441538b78801b010c0248495005e00340538089019e01842c4856f05ae136c5a08ba10e26149c350802b060a12e403280d9015602b41b584fc80cb00bc03082d7170a17c435a86c9065100ae01780610b12010c067800d0ade136c38986a10e0e032c16b80650092029424a80a70112005c0398ae501b217340158ba3161a06bc5a7407381560dac27e8b170971019601480ce809300bc0068043019e01842d482210092001413582570b1215bc16b81b109aa2d045ae87090dc613fc1ec83c7079234cc0b44049801a0884021808e801b010c067802f00c2003412f82d6808700bc0c0804317122e841ac804900c20b5c01386ab037901260c08ba10092009c20c856e8093060424984450781010e0b7802f008601240138493088a085c08a404980922e141ac805b8ade1f4427c8379099a02f46c640498bc61064211840d000a243c598890c808700bc0218049004e016c03082af173e0d6416b4061895613d202dc2af170d01262498217170d010e0c08559005601240218027013e11b40de4043805e06042ac802b00b606f4297821708e2097c5c28b4d00862b8202dc21f16b22d741ac80d701aa0b5c544806515b5012601781810ab200ac1058049004e018402d8b4f06b2035c06a82d7150e2b64032c13701c5016e778855100b501865c28b4d01aa3bc457040498b220192017c02f034601840de851d03460604024406180c201260248073169606e459a4073835a069c59c4061805e068c1234049834600bc157802f0a9a068c0248b39037e3c3c545405b9e1e008e19f80228093068c024809d04c101260d1802f161a15340138f0f0372016a017c061005e2dbc0e58049151500be0f781a3030200ba030c12911162dba024c09b03dd00be0d181c703de07140d68a9316a201240ce802f0aa200ac05c85510056012451d8a3d00fe01e40308555022e08b2015c0850c2e001200bc0cf002e23d401582ff0679005e4cb802b05ea01cc06f8559004a1064015805d094202cc2658073002e267c26d870b0dba1a8c25e83a306e6144206fc0730166132c01580df00ba106400b899f09b61c2438586f10dba1a8c25e80ff0a21037e03980b3099618ec01f865b0cb2189c039802b0cfe19f4318899f07ee334c28840b380560bac19e4075816a029c04481ed0b3d01ce19e89a5060200aa02fc403078a16ec0348614806300c403a402b90ea00ac09b899e805721d402f823d0056016403e80cf1d261c4c3508423067a1394067801f000a09ac070402b80560392035ce23017e2772015c0db0106037c2728cd10e261a8402c833d019e053c015817700ae01ac21180e104ca23cc039813480bf21d402f833d05c202cc17b8974816702cc073812f01fa36644ca40e78166045c4d28d991e9603f404b81308167020c06d899d09523aec05940e581b60cf41bc82f71335017e43a80e701ca045c0698f6501fa18ec08b80cf09ca036c19e801f000a09ac4ce84e5003e001426d870d08ca12d46f587350c4e08a42ac806300be07d413d40e581ca0cf41708dd30b8a22ca073c875067a0b846e9897081cb139400f80051d5e054419e82e1019e0ce4181897281bf066c035823c80ef01dc319867a81a712d46de4091803e0012039c627012101b603685c700e5034633c867501021322067c001004d03263fc8412801f003c79b806e80f3033c03c40c7819e216a062c0cf0e7501fe067807e8187033c22140c1819e031a05ec0cf0db102ee067828e804703c401140b981da008a05bc2750045027e04f8022816b02e401140b3820e09ca006c00d1709026e0e785c28133000420a40658bc20192049c63b0525024600081f6802f000400b400380060b3a047c00101cd021e17b857280ef000403b408380020222040c001025501ee00083fa80f30e4c041407587260df2007c3bf001d01ce1db800e80df0ee4007406d885a003a034c57f001d019e2b6800e80c715d400740618766003a02bc06d001d014e03a800e809b1294007404b8716003a023c389001d00fe258800e807b036c08e403781b60bea01ac00103ad00b6000802c800b0f7400282f5113d009e0408022804b1604007401781b6005a00dc435001d005600a818f007a14f4684837b02de000468e85770afe15c41f080b509910056684853d06f605bc000801b07c2129401a8027004a005468e81e9032a168a00dc16f06f6342425280370cba347400d88dd0289006e00a8027006e34740f4866b0ce20dec32e816f0a7a00f468484a5006a00940858001074a00fc02385a3032a006c025848d097e087c2d3404b890a049408d40478aa217ec00d85930b3a1c7c04880f700a6008201fc1e9094a154c00d8483091619ac01a81250c3e064c16a80fa806f05bc29e803d004e005401b8e8b0cf206a42a981e91a4d00de00a837b1a1214f40858e8b08ce05bc25280350002) (q (ReplayFast.packedGroup 6 0x26c026c7130d4202a2016c033087a011c05a808b00c60e04050806109aa14a405f870b099e015c057844b009a1a5c1788579023e10ec03b802c815f011c1c080b500c6028405f84cf011637f428a4057808e1b7402e80f501c21452019c04700c6139409b85990856028426780b51d4603f401985cf010e017405785150106015a051c4ab0015018e03184e50b32011c0418063016a3a8c019842b014214fc20080f106d603b4058806d008a030402884ab017615640054063819e011c061808b0019014e00280d28093011c04580c30146315a005c0650015011e0238572801f025c0074047800201240134009800a0022018c1371a860bd4018402f808e00bc031806704e1011e0058487008e18bc31580528013030c03285c70011034e2e380c2815304f400d8083029e00cc06e80ab0219012617082f50152034c024888881a704dc4fb40a993020bd4048801b111e036c06a808f1b4627cc05484910e261a8404c80f90c4e1cd407e8f2301a5026604284e50002018404c80a514f63a1c03d822101d103566d189f301aa03fc0b040d59b4627cc07b80d5119903e627286750cf201842d484b519d6156407c40e782760cc407340ff865603da024cd430b29001602480048187030c002402380460012077c0ef000900a6014800481f706c400240f982be001207bc303000903d6090800481e3166c00240d781ae0012076c267000903ae1f8800481cf055400240e186ee0012064cf7f0009031e1bf8004818b11ac00240bb89120012057cd41000902b6737800481473bcc002409d84d2001204dcccf000902461358004811b106c002408b883e0012043c55b000902062de800480ff0944002406d84ae0012030c07f0009017e00d800c805f328c31580670059006e002841f084e10941ff806113ed001600d8091000a00bc215400585fa001202bc10302fd00be17a8004803f044c72180c8803b00fc2e580650189001600e8005099d0076002802f003a006c0678e05003e145420e80911d46384c2154005803a01b471180ab019e00bc00d801f083a136c00687070dd6020404180651d46036c064819b06b6031c02b804b048a094c3ce8097000a017c4b0406d80360244018c2f7114100be00d889d003a021c01782f700362832017c01b081600bc04b8e1d00fa16c2017ce050036141c2bd85651c46033c75180fd020a040468d839d06ea146200fc01b003d0076017808b010e007401882f711b500ae03e8040803b036c1bc8031011a189c067801b01220a9425d859505ee0bcc5018a09124604d400e809700560dc4036408d819e006c04882a50976020400080db013219e433082f705c20bcc0708a031312248c0be80eb0351022e043801b110100c600d803101f2021e00d8090806300c400d80f68063100421e80cf093600c42b084eb0e121bc438380cb0c86006c58b85150132189c6df80fd013900c624d80cf06f2355c2c385631aea0212017c4cf003603d4067802f083a223a017c85110d20cd406780ad02b2255200dc1370036026c07384e50666006c04d80cf01ce1394018802f0b2a166405180f08063006c04d80e70062021c465403181e2006c073802f019e101c02e808b09f62b44469803105f100be073802f11a2006c04d802f1406023401784e502a60c042b5408d8036026c09b80e7005e13944258a7f110d006e09b802f0036224c00d80e7005e234407d801b005e023405780bb05d6260a057c0fb003600bc17f8914811b006c272808d02a600bc501408d803600bc4f8401b81da006c07d813701ce0b7a00dc01b070a03ec1ff813709ca033c057808d126a054c05186f30d5a1a840878d2901fe21c405d885e81ff04dc450408d8b2a03ec00d8137019e0234256888f0d4e0bac52e40fb8ae600bc07d84e501ce14840a98d430abd03ee00d80e7019e03ec49686a9089d03ee00d81370de61a8407d84cf019e017472540fb81ce10f207cc0f308f103de048842a81e703cc2b240f581221f72079c15308150316012804b001501262e880c4800b012400240c38ba2030a02fc05f000901b6036800481e316e400240178676005a04ac095002d026604c801681d303a400b40ef8ba20532001c305000503b6679800481d70cb400240e785620012072c30504f1038e18e80168103020400240e1860a1d2206fc30514410366182824081af174414440d5860a165a05ec305067102ee31e800481730c141a340b399c2005a052cf2b002d027e1728016813b357400b409b9be60012047c665002d0236344800481171a0c00240858286005a03fc5d1099101e6182834a80e70c141024071868a005a034cd55002d019600a876700ca005422f830c80cb00547b685390ecd011602280c080b71f1c00b405381b600b200dc01b00090126063860d001500d60be8034808705d40b988f7002e1d140218309060e3082021c17502e623dc00b84290e8901066d2800a8043014c010402f96620012010c0570041008e2e880ba803f001400f8594801b0124000822316da000402d822717422a44006817b005e010c5ae8b85004607445a7822b00820adc15a829f174a2c2c5bc8d1f1d0a0c14163816c8047008c5b6800d170a07a403882b5053e3794585405b96da0004006817b005e05bc0218b5d170a073c0ee8b4f173e08ac2a182b7056a) (ReplayFast.packedGroup 5 0x11a019c091002100b6046804680570bcc008402585ea004200fc2f70021006602f80ce802f0c84008c02d0022006400f80db096a005c08980230266020c01c4017808e007c09b8019002e0e0421e80fb0e0e032c58b8400803f007c1c0804700220064011808b005a133c04d80250e16017400286dd0d462a4425e81d90a2a0ae46f540198022006400080b709d1006600881a301ad00460168019008e1004008802d09aa009424c870b0dba1a8c01584cf1d5e14546f582bd026900ae023808d09aa139400b802d0e6e10f405a806d000a017462384bd03fa1452012c02d004a00ac28a8eaf0c62133c04985aa8057011c0168025007e023426a80a10922397438486f10066189c22b8dbf08b60dc407e802b099d00ce0168025007e000400b8ceb0cb200d406f4009800a0094004402981f6011a008c017002201e40168019016a00a42728033008e13a405080b5017e139c267403381e20122008c00101421004274807f003e0e0400e8047005a0044274801f0702023400b840100fe0394150843d14ca08fc02a84ce803f350c01640118066004200ec047011a135403a4011802e01cc00b801d02e2066402780070022007c0b3840105420362019c40109d206242bc401f805203bc013401d802e100427480730af201fc19b8c04802f005c01680199a860e0200bc04700321394046801f005a010423185151cba1c243718017007e028401d80010b521354042808f00f604b401383db0186014c1e184e11032027c16180670016007402c80328033011c00f803b0002023411380188083007c01d8a7305b200b200bc03b0002005c053818a802f011c26a84990e121b8c00f802d08c6005c28a401f8002009c00f8401008e03ec38986a1087a0234064401f808e00ec2d480b5007a01c420080c50a7e007c2d2403b808e023401680a50166189c318864d0c9e145472e81350e121bc46df8cf908b603f41b884cf0082033c02c807d00670c6c04e84e8805b00b401d84e5006601840524033808e00042d4842b0076023424d8ecf0e121b8c26a802d00c6138411383db0786016c5188a25148e19c41608a42805b00ec2728061008e10ac01d808d09363b3c384802d09aa0004019813b09ba133c11f8b8f148a0c2c18480650e062d8c5ce83d104422ec201dc02d02a21662019c047085600b409b80f3093600cc06d80cf06f235d425740338066036c023842b005a04dc04180f3011a135429487090de211cc6a5813f01fa00840974033808e00b409b80f3085602841bc85151bd600cc07e8f2e8067011c063862701a100b60318033005a11f4205857d016a02fc01d84d100da))) (q (ReplayFast.packedGroup 4 0xea003c033000621a401c8892800b0044002800100c202d401980030086007400f889a800b0cac03480b50006005c44e80350075000e0148001004e000c09b80050031000e0108013000e003400d80970096000c007806f1b36041c6d180151a620502001c0210096003404b800b01b6000c09b8065018602fc011801f11aa0024017864d030a1d9a011c0971c71008609b8019000a000404b800d014e036c04181c0801b036c0358003026e235a001c035019e02b438986a10066000c06680a9001a000c04a400d819e000c6d18049019a0262001c0cf006600b409b8083001a000c0028097004211fc2458117022602e405e8b69004601f406d828b025d00860678137005a00340028097006600840988059008100860678137005a003400280970106040408280db004200da014c02b0052011c0678031009200fc0668da30131012625a804e807f0334024837901c6250c195803e809f000401980a70112010402c8036808f00a44344031802e011a014c02b00521c4c350802d0192033a015c0310056013a01cc081007100ae0a888810032033c004802b123d013e018889c8013001403e80088063350c272813702a20cca008c031002101261708010808f039c00840418636011a01fc0f7002100ee0758010807302ec023403589aa) (q (ReplayFast.packedGroup 2 0xf40418d43000a02d40018073019a09fc0558001008a030402880070ab2028c04388a0800300040418ea3019a09fc04780a7007a00640bf845102b50026001889d016a036c0198035009a02b2002c0051a86000c44e80b500160024034400b8002001406d8d43016a00cc001832b003a2272004c035002e) (ReplayFast.packedGroup 0 0x94014800100062142000c0091d46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19307 : (runProg 6 (evenMask 217) (s19307,get4 s19307 0) p19307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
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
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h70 h78 h80 h87 h90 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s19307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1093,Z5843,Z1093,Z1093⟩,⟨Z2050,(R Z7488 u64 64),Z2050,Z2050⟩,Z2877⟩,⟨⟨Z189,Z5025,Z189,Z189⟩,⟨Z1245,(R Z6739 u94 94),Z1245,Z1245⟩,⟨(R u107 Z2235 107),(R Z7774 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u78 Z486 78),Z5379,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 Z1432 28),Z7152,(R u28 Z1432 28),(R u28 Z1432 28)⟩,(R u113 Z2507 113),Z3733⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5686 u63 63) u102 102) u127 127),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1781,(R (R (R Z7362 u16 16) u80 80) u94 94),Z1781,Z1781⟩,Z2674,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4868 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1131 70),Z6160,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2066,(R Z7587 u64 64),Z2066,Z2066⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z5055 u63 63) u127 127),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z6788,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2251 43),(R (R Z7795 u64 64) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3399⟩,⟨⟨(R u107 Z558 107),(R (R Z5414 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1520 26),Z7240,(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u49 Z2525 49),Z3813⟩,⟨⟨(R Z988 u87 87),Z5747,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1862,(R (R Z7384 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2720 113),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4894,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1164,(R (R Z6284 u16 16) u80 80),Z1164,Z1164⟩,⟨(R Z2098 u102 102),Z7623,(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R Z3047 u127 127)⟩,⟨⟨Z344,Z5271,Z344,Z344⟩,⟨(R u26 Z1325 26),(R Z6851 u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2320 109),Z7840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3519⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5522 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1601,(R (R Z7301 u16 16) u80 80),Z1601,Z1601⟩,(R u49 Z2576 49),Z3984⟩,⟨⟨(R u28 Z1004 28),Z5771,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1889,Z7418,Z1889,Z1889⟩,Z2816,Z4608⟩⟩,⟨⟨⟨Z161,Z4962,Z161,Z161⟩,⟨Z1216,(R Z6448 u64 64),Z1216,Z1216⟩,⟨(R Z2202 u110 110),(R Z7684 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z5331 u87 87),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,(R u109 (R u107 Z2419 107) 109),Z3671⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5571 u63 63) u87 87) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R Z7330 u16 16) u80 80),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,Z2648,(R Z4200 u87 87)⟩,⟨⟨(R Z1036 u92 92),Z5804,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2006,(R Z7458 u94 94),Z2006,Z2006⟩,Z2853,(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4812 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1097,(R (R Z5861 u63 63) u127 127),Z1097,Z1097⟩,⟨Z2054,(R Z7532 u94 94),Z2054,Z2054⟩,Z2881⟩,⟨⟨Z193,(R Z5031 u102 102),Z193,Z193⟩,⟨(R Z1249 u87 87),(R (R Z6766 u16 16) u80 80),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2239 107),(R Z7779 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3307⟩,⟨⟨(R u78 Z503 78),Z5386,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1468,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1468,Z1468⟩,(R u113 Z2511 113),Z3759⟩,⟨⟨Z941,(R (R Z5706 u63 63) u127 127),Z941,Z941⟩,⟨(R u107 Z1818 107),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2679,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u94 94),(R (R Z6242 u16 16) u80 80),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2072,(R Z7601 u94 94),Z2072,Z2072⟩,(R u26 Z2962 26)⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z5221 u63 63) u127 127),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u26 Z1313 26),(R Z6797 u94 94),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2272 107),Z7808,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3464⟩,⟨⟨(R u28 Z573 28),(R (R Z5463 u63 63) u127 127),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z7257 u94 94),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u49 Z2532 49),Z3829⟩,⟨⟨Z992,Z5754,Z992,Z992⟩,⟨Z1873,(R (R Z7388 u16 16) u80 80),Z1873,Z1873⟩,Z2734,(R Z4560 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4927,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1203,Z1203⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7655 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3080⟩,⟨⟨(R Z350 u87 87),(R (R Z5284 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u28 Z1362 28),Z6864,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u109 Z2324 109),Z3602⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5541 u63 63) u87 87) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2603 113),(R Z4020 u102 102)⟩,⟨⟨Z1008,(R (R Z5778 u63 63) u127 127),Z1008,Z1008⟩,⟨(R u45 Z1899 45),(R Z7433 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2836 u87 87),(R Z4628 u102 102)⟩⟩,⟨⟨⟨Z174,(R (R (R Z4978 u63 63) u87 87) u127 127),Z174,Z174⟩,⟨Z1220,Z6470,Z1220,Z1220⟩,⟨(R u43 Z2212 43),(R Z7702 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z386,(R Z5335 u87 87),Z386,Z386⟩,⟨(R u28 Z1418 28),(R (R Z7065 u16 16) u80 80),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R Z2457 u16 16),Z3677⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7335 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2660,Z4216⟩,⟨⟨(R Z1040 u92 92),(R (R Z5813 u63 63) u127 127),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2021,Z7468,Z2021,Z2021⟩,(R Z2865 u64 64),(R (R Z4728 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4825 u63 63) u87 87) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,Z5972,Z1104,Z1104⟩,⟨Z2058,(R (R Z7538 u64 64) u94 94),Z2058,Z2058⟩,Z2885⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z5039,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1255 26),(R (R Z6773 u16 16) u80 80),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2243 43),(R Z7784 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u107 Z542 107),(R Z5393 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1503,(R Z7193 u94 94),Z1503,Z1503⟩,(R u113 Z2515 113),Z3763⟩,⟨⟨Z960,Z5722,Z960,Z960⟩,⟨(R u107 Z1830 107),(R (R Z7370 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2688 49),Z4494⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4879 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1154,Z1154⟩,⟨Z2083,(R Z7611 u64 64),Z2083,Z2083⟩,(R u126 Z2984 126)⟩,⟨⟨Z310,(R (R (R Z5234 u63 63) u87 87) u127 127),Z310,Z310⟩,⟨(R u26 Z1317 26),Z6811,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2276 107),(R Z7826 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3489⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5487 u63 63) u102 102) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1575,(R (R Z7264 u64 64) u94 94),Z1575,Z1575⟩,(R u113 Z2552 113),Z3859⟩,⟨⟨Z996,(R Z5761 u102 102),Z996,Z996⟩,⟨Z1880,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1880,Z1880⟩,(R u126 Z2769 126),Z4576⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4936 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,Z6332,Z1208,Z1208⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7664,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3092⟩,⟨⟨Z359,(R (R Z5297 u63 63) u127 127),Z359,Z359⟩,⟨Z1398,(R Z6873 u64 64),Z1398,Z1398⟩,(R (R u109 Z2328 109) u110 110),Z3620⟩,⟨⟨Z724,(R Z5548 u87 87),Z724,Z724⟩,⟨Z1625,(R (R Z7315 u16 16) u80 80),Z1625,Z1625⟩,(R u113 Z2614 113),Z4039⟩,⟨⟨Z1019,(R (R Z5785 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1949,Z7441,Z1949,Z1949⟩,Z2840,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,(R (R Z5001 u63 63) u127 127),Z178,Z178⟩,⟨Z1226,(R Z6578 u94 94),Z1226,Z1226⟩,⟨(R u43 Z2225 43),Z7708,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z404 u80 80),Z5364,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u28 Z1423 28),Z7087,(R u28 Z1423 28),(R u28 Z1423 28)⟩,Z2478,Z3686⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5655 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R (R Z7339 u16 16) u80 80),Z1731,Z1731⟩,Z2664,Z4240⟩,⟨⟨Z1064,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1064,Z1064⟩,⟨Z2035,Z7475,Z2035,Z2035⟩,Z2869,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R Z6108 u16 16) u80 80),Z1113,Z1113⟩,⟨Z2062,Z7570,Z2062,Z2062⟩,Z2890⟩,⟨⟨(R u65 Z233 65),(R (R Z5046 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),Z6780,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2247 43),(R (R Z7790 u64 64) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3359⟩,⟨⟨(R u107 Z551 107),(R (R Z5407 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1514 u94 94),Z7200,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2519 113),Z3794⟩,⟨⟨(R Z983 u87 87),Z5739,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1853,(R (R Z7378 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2713 113),Z4520⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,(R (R Z6272 u16 16) u80 80),Z1160,Z1160⟩,⟨Z2094,(R Z7617 u64 64),Z2094,Z2094⟩,(R u107 Z3033 107)⟩,⟨⟨Z331,(R (R Z5257 u63 63) u127 127),Z331,Z331⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z6820 u94 94),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u45 Z2301 45),(R Z7836 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3498⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5502 u63 63) u127 127),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1584,(R (R Z7295 u16 16) u80 80),Z1584,Z1584⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R u28 Z1000 28),(R (R (R Z5767 u63 63) u102 102) u127 127),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1885,(R Z7410 u64 64),Z1885,Z1885⟩,(R Z2783 u102 102),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z4943,Z141,Z141⟩,⟨Z1212,Z6352,Z1212,Z1212⟩,⟨Z2177,Z7676,Z2177,Z2177⟩,(R Z3102 u92 92)⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z5309 u63 63) u127 127),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z7054 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 (R u43 Z2383 43) 45),Z3652⟩,⟨⟨(R Z749 u16 16),(R (R Z5561 u87 87) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u28 Z1636 28),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u28 Z1636 28),(R u28 Z1636 28)⟩,Z2628,(R Z4092 u102 102)⟩,⟨⟨Z1027,(R Z5792 u102 102),Z1027,Z1027⟩,⟨(R Z1966 u6 6),(R Z7454 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2846,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,Z5014,Z185,Z185⟩,⟨Z1241,(R (R Z6600 u64 64) u94 94),Z1241,Z1241⟩,⟨(R u107 Z2229 107),(R Z7729 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z446 65),(R Z5374 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z7138 u94 94),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,(R (R Z2485 u80 80) u110 110),Z3708⟩,⟨⟨Z906,Z5669,Z906,Z906⟩,⟨Z1772,(R (R Z7347 u16 16) u80 80),Z1772,Z1772⟩,Z2670,Z4268⟩,⟨⟨Z1077,(R (R (R Z5834 u63 63) u102 102) u127 127),Z1077,Z1077⟩,⟨Z2046,(R Z7482 u64 64),Z2046,Z2046⟩,Z2873,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4798 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1094 u87 87),(R (R Z5851 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2051,(R Z7503 u94 94),Z2051,Z2051⟩,Z2878⟩,⟨⟨Z190,Z5026,Z190,Z190⟩,⟨Z1246,Z6743,Z1246,Z1246⟩,⟨(R u107 Z2236 107),(R (R Z7775 u64 64) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u78 Z492 78),(R (R Z5381 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 Z1433 28),Z7160,(R u28 Z1433 28),(R u28 Z1433 28)⟩,(R u113 Z2508 113),Z3735⟩,⟨⟨Z932,(R (R Z5692 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1782 u102 102),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2675,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4869,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1133 70),(R Z6168 u64 64),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2067,(R Z7598 u94 94),Z2067,Z2067⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z5194 u87 87),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z6789,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u107 Z2269 107),(R (R Z7796 u64 64) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3434⟩,⟨⟨Z559,(R (R Z5416 u63 63) u127 127),Z559,Z559⟩,⟨Z1521,Z7242,Z1521,Z1521⟩,(R u49 Z2526 49),Z3818⟩,⟨⟨Z989,(R (R Z5749 u63 63) u127 127),Z989,Z989⟩,⟨Z1863,(R (R Z7385 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2725 113),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4897 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z6286 u16 16) u80 80),Z1167,Z1167⟩,⟨(R Z2099 u102 102),Z7627,(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z3052⟩,⟨⟨(R Z347 u87 87),Z5272,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1326 26),(R Z6852 u94 94),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2321 109),(R Z7842 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3525⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5526 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1604,(R (R Z7302 u16 16) u80 80),Z1604,Z1604⟩,(R u49 Z2579 49),(R Z3996 u87 87)⟩,⟨⟨Z1005,(R (R Z5773 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1890,(R Z7422 u64 64),Z1890,Z1890⟩,Z2819,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z4965 u63 63) u127 127),Z163,Z163⟩,⟨Z1217,(R Z6458 u94 94),Z1217,Z1217⟩,⟨(R Z2203 u110 110),(R Z7697 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u70 Z380 70),(R (R Z5332 u87 87) u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (R Z7061 u16 16) u80 80),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,(R u109 (R u107 Z2421 107) 109),Z3672⟩,⟨⟨(R Z774 u80 80),(R Z5573 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,Z2649,Z4206⟩,⟨⟨(R Z1037 u92 92),(R (R Z5806 u63 63) u127 127),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2017,(R Z7459 u94 94),Z2017,Z2017⟩,Z2856,(R (R Z4718 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4816 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,(R (R Z5865 u63 63) u127 127),Z1099,Z1099⟩,⟨Z2055,(R Z7533 u94 94),Z2055,Z2055⟩,Z2882⟩,⟨⟨Z194,(R Z5032 u102 102),Z194,Z194⟩,⟨(R Z1250 u87 87),(R (R Z6767 u16 16) u80 80),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2240 107),(R (R Z7781 u64 64) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3308⟩,⟨⟨(R Z509 u90 90),(R (R Z5389 u63 63) u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1470,(R (R Z7182 u16 16) u80 80),Z1470,Z1470⟩,(R u113 Z2512 113),Z3760⟩,⟨⟨Z957,Z5711,Z957,Z957⟩,⟨(R u107 Z1819 107),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2680,(R (R (R Z4418 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4875 u63 63) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1149,(R (R Z6244 u16 16) u80 80),Z1149,Z1149⟩,⟨Z2080,(R Z7602 u94 94),Z2080,Z2080⟩,(R u126 Z2973 126)⟩,⟨⟨Z300,(R Z5225 u87 87),Z300,Z300⟩,⟨(R u26 Z1314 26),Z6801,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2273 107),Z7819,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3465⟩,⟨⟨(R Z587 u16 16),(R (R Z5472 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R Z7259 u94 94),Z1572,Z1572⟩,(R u113 Z2549 113),Z3830⟩,⟨⟨Z993,Z5755,Z993,Z993⟩,⟨Z1875,(R (R Z7389 u16 16) u80 80),Z1875,Z1875⟩,Z2750,Z4568⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4930,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1204,Z6302,Z1204,Z1204⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7656 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3083⟩,⟨⟨(R Z351 u87 87),(R Z5289 u102 102),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u28 Z1365 28),Z6865,(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R u109 Z2325 109),Z3613⟩,⟨⟨(R u109 Z664 109),(R Z5544 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z7308 u16 16) u80 80),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2604 113),Z4032⟩,⟨⟨(R u28 Z1009 28),Z5780,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z1931 109),(R Z7435 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2837 u87 87) u127 127),(R Z4636 u102 102)⟩⟩,⟨⟨⟨Z175,Z4992,Z175,Z175⟩,⟨Z1221,Z6478,Z1221,Z1221⟩,⟨(R u43 Z2214 43),(R Z7703 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u70 Z391 70),(R Z5336 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u28 Z1419 28),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R (R Z2458 u16 16) u64 64),Z3680⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7336 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2661,Z4220⟩,⟨⟨(R Z1041 u92 92),(R (R Z5815 u63 63) u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2025,Z7469,Z2025,Z2025⟩,(R Z2866 u64 64),(R Z4737 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4844,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R Z5994 u94 94),Z1106,Z1106⟩,⟨Z2059,(R Z7556 u64 64),Z2059,Z2059⟩,Z2886⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5041 u63 63) u127 127),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1293,(R (R Z6774 u16 16) u80 80),Z1293,Z1293⟩,⟨(R u43 Z2244 43),(R (R Z7786 u64 64) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3318⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5396 u63 63) u102 102) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1506,Z7194,Z1506,Z1506⟩,(R u113 Z2516 113),Z3764⟩,⟨⟨Z970,(R (R Z5724 u63 63) u127 127),Z970,Z970⟩,⟨Z1837,(R (R Z7371 u16 16) u80 80),Z1837,Z1837⟩,(R u49 Z2694 49),Z4496⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4880 u102 102),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1155,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1155,Z1155⟩,⟨Z2085,Z7612,Z2085,Z2085⟩,(R u126 Z2989 126)⟩,⟨⟨Z320,Z5247,Z320,Z320⟩,⟨(R u28 (R u26 Z1318 26) 28),Z6812,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2277 107),Z7833,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3491⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5493 u63 63) u127 127),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1578,(R Z7282 u64 64),Z1578,Z1578⟩,(R u113 Z2553 113),Z3860⟩,⟨⟨(R u28 Z997 28),(R Z5763 u102 102),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1881,Z7399,Z1881,Z1881⟩,(R u126 Z2771 126),Z4578⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4938 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,Z6334,Z1209,Z1209⟩,⟨Z2155,Z7673,Z2155,Z2155⟩,Z3099⟩,⟨⟨Z360,(R (R Z5302 u63 63) u127 127),Z360,Z360⟩,⟨Z1399,Z6874,Z1399,Z1399⟩,(R u45 Z2330 45),Z3633⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5550 u63 63) u87 87) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1626 28),(R (R Z7316 u16 16) u80 80),(R u28 Z1626 28),(R u28 Z1626 28)⟩,(R u113 Z2616 113),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z1021,(R (R Z5787 u63 63) u127 127),Z1021,Z1021⟩,⟨Z1955,Z7442,Z1955,Z1955⟩,Z2841,Z4674⟩⟩,⟨⟨⟨Z181,Z5008,Z181,Z181⟩,⟨Z1238,(R Z6580 u94 94),Z1238,Z1238⟩,⟨(R u107 Z2226 107),(R Z7711 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u65 Z434 65),(R Z5365 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z7098 u94 94),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,(R Z2482 u110 110),Z3688⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5657,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R (R Z7340 u16 16) u80 80),Z1742,Z1742⟩,Z2665,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z1065,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1065,Z1065⟩,⟨Z2038,(R Z7478 u64 64),Z2038,Z2038⟩,Z2870,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,Z6120,Z1122,Z1122⟩,⟨Z2063,(R Z7577 u64 64),Z2063,Z2063⟩,Z2892⟩,⟨⟨(R u65 Z237 65),Z5048,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1305 u90 90),Z6781,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2248 43),(R Z7791 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3392⟩,⟨⟨(R u107 Z554 107),Z5408,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),(R Z7201 u64 64),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2520 113),Z3799⟩,⟨⟨(R Z984 u87 87),Z5740,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1856,(R (R Z7379 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2714 113),(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z6274 u16 16) u80 80),Z1161,Z1161⟩,⟨Z2095,Z7618,Z2095,Z2095⟩,(R u107 Z3035 107)⟩,⟨⟨Z333,Z5258,Z333,Z333⟩,⟨(R u28 (R u26 Z1322 26) 28),Z6824,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u45 Z2310 45),Z7837,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3500⟩,⟨⟨(R u45 Z634 45),(R (R Z5505 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1586,(R (R Z7296 u16 16) u80 80),Z1586,Z1586⟩,(R u113 Z2557 113),Z3875⟩,⟨⟨Z1001,Z5768,Z1001,Z1001⟩,⟨Z1886,(R Z7414 u94 94),Z1886,Z1886⟩,Z2787,(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z158,Z4948,Z158,Z158⟩,⟨Z1213,Z6404,Z1213,Z1213⟩,⟨Z2178,Z7678,Z2178,Z2178⟩,(R Z3103 u92 92)⟩,⟨⟨(R Z376 u6 6),(R (R Z5311 u63 63) u127 127),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R Z1409 u92 92),(R (R Z7055 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3653⟩,⟨⟨Z764,(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),Z764,Z764⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7324 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2645,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z1028,(R (R (R Z5795 u63 63) u102 102) u127 127),Z1028,Z1028⟩,⟨(R Z1967 u6 6),(R Z7455 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2847,Z4696⟩⟩,⟨⟨⟨Z186,Z5015,Z186,Z186⟩,⟨Z1242,Z6632,Z1242,Z1242⟩,⟨(R u107 Z2230 107),(R Z7732 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z455,Z5376,Z455,Z455⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z7139 u94 94),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,(R Z2486 u80 80),Z3710⟩,⟨⟨Z921,(R (R Z5671 u63 63) u127 127),Z921,Z921⟩,⟨(R Z1778 u102 102),(R (R Z7349 u16 16) u80 80),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2671,Z4274⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z5836 u63 63) u102 102) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2047,Z7483,Z2047,Z2047⟩,Z2874,Z4790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4808,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R (R Z5856 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2052,Z7504,Z2052,Z2052⟩,Z2879⟩,⟨⟨Z191,(R (R Z5028 u63 63) u127 127),Z191,Z191⟩,⟨Z1247,(R (R Z6764 u16 16) u80 80),Z1247,Z1247⟩,⟨(R u107 Z2237 107),(R Z7776 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u78 Z496 78),(R Z5382 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1466,(R (R Z7173 u16 16) u80 80),Z1466,Z1466⟩,(R u113 Z2509 113),Z3756⟩,⟨⟨(R Z933 u90 90),(R (R Z5701 u63 63) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2676,(R Z4382 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4871,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1137 70),(R (R Z6234 u16 16) u80 80),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2068,(R Z7599 u94 94),Z2068,Z2068⟩,Z2942⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z5198,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z6792 u64 64),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u107 Z2270 107),Z7798,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3460⟩,⟨⟨Z565,(R (R (R Z5430 u63 63) u87 87) u127 127),Z565,Z565⟩,⟨(R u26 Z1524 26),Z7246,(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u49 Z2528 49),Z3823⟩,⟨⟨Z990,(R (R Z5751 u63 63) u127 127),Z990,Z990⟩,⟨Z1864,(R (R Z7386 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2726 113),Z4556⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4900 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1201,Z1201⟩,⟨Z2100,(R Z7629 u64 64),Z2100,Z2100⟩,(R u28 Z3067 28)⟩,⟨⟨Z348,Z5274,Z348,Z348⟩,⟨(R u26 Z1327 26),(R Z6853 u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2322 109),Z7843,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3545⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1610,(R (R Z7303 u16 16) u80 80),Z1610,Z1610⟩,(R u49 Z2588 49),Z4004⟩,⟨⟨(R u28 Z1006 28),Z5774,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u45 Z1892 45),(R Z7425 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2834 u127 127),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z4970 u87 87),Z164,Z164⟩,⟨Z1218,Z6462,Z1218,Z1218⟩,⟨(R Z2204 u110 110),(R Z7699 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u70 Z382 70),(R Z5333 u87 87),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R Z7062 u16 16) u80 80),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,Z2435,Z3674⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5576 u63 63) u87 87) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z7332 u16 16) u80 80),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,Z2651,Z4208⟩,⟨⟨Z1038,Z5807,Z1038,Z1038⟩,⟨Z2018,(R (R Z7460 u64 64) u94 94),Z2018,Z2018⟩,Z2859,(R (R Z4720 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4817 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R (R Z5867 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2056,(R Z7534 u94 94),Z2056,Z2056⟩,Z2883⟩,⟨⟨(R u1 Z206 1),(R Z5033 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1251 u87 87),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2241 107),(R Z7782 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3309⟩,⟨⟨(R u43 Z519 43),(R Z5390 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1471,(R (R Z7186 u16 16) u80 80),Z1471,Z1471⟩,(R u113 Z2513 113),Z3761⟩,⟨⟨Z958,(R (R Z5716 u63 63) u127 127),Z958,Z958⟩,⟨(R u107 Z1827 107),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2681,(R (R (R Z4420 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4876 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,(R (R Z6246 u16 16) u80 80),Z1151,Z1151⟩,⟨Z2081,(R (R Z7604 u64 64) u94 94),Z2081,Z2081⟩,(R u126 Z2978 126)⟩,⟨⟨Z308,(R Z5231 u87 87),Z308,Z308⟩,⟨(R u26 Z1315 26),(R Z6805 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2274 107),(R Z7822 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3467⟩,⟨⟨Z593,Z5477,Z593,Z593⟩,⟨Z1573,(R Z7260 u94 94),Z1573,Z1573⟩,(R u113 Z2550 113),Z3831⟩,⟨⟨(R u28 Z994 28),Z5756,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1876,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1876,Z1876⟩,(R Z2756 u62 62),Z4570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4932,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1205,(R Z6314 u94 94),Z1205,Z1205⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7658 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3089⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5291 u63 63) u102 102) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1371,(R Z6868 u64 64),Z1371,Z1371⟩,(R u109 Z2326 109),Z3618⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5545 u87 87),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R Z7311 u16 16) u80 80) u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2605 113),Z4036⟩,⟨⟨Z1016,(R (R Z5782 u63 63) u127 127),Z1016,Z1016⟩,⟨(R u109 Z1936 109),Z7436,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R (R Z2838 u87 87) u127 127),(R (R (R Z4648 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨Z176,Z4997,Z176,Z176⟩,⟨Z1222,Z6484,Z1222,Z1222⟩,⟨(R u43 Z2222 43),(R (R Z7704 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u70 Z392 70),(R (R (R Z5339 u63 63) u87 87) u127 127),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u28 Z1420 28),(R Z7073 u94 94),(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R (R Z2459 u16 16) u64 64),Z3683⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7337 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2662,(R Z4224 u102 102)⟩,⟨⟨Z1044,(R Z5818 u102 102),Z1044,Z1044⟩,⟨Z2026,Z7470,Z2026,Z2026⟩,Z2867,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4848 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z5996 u94 94),Z1108,Z1108⟩,⟨Z2060,(R Z7560 u64 64),Z2060,Z2060⟩,Z2888⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z5043,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1301 u90 90),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2245 43),(R Z7787 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3337⟩,⟨⟨(R u107 Z547 107),(R (R Z5402 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1507,Z7196,Z1507,Z1507⟩,(R u113 Z2517 113),Z3765⟩,⟨⟨Z971,(R Z5729 u102 102),Z971,Z971⟩,⟨Z1849,(R (R Z7373 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2708 113),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z4882 u63 63) u102 102) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,(R (R Z6264 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2092,Z7613,Z2092,Z2092⟩,(R Z2996 u90 90)⟩,⟨⟨Z328,Z5248,Z328,Z328⟩,⟨(R u28 (R u26 Z1319 26) 28),Z6813,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2278 107),Z7834,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3493⟩,⟨⟨(R Z615 u92 92),Z5495,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1580,(R (R Z7293 u16 16) u80 80),Z1580,Z1580⟩,(R u113 Z2554 113),Z3861⟩,⟨⟨(R u28 Z998 28),(R Z5764 u102 102),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1882,(R Z7402 u94 94),Z1882,Z1882⟩,(R u126 Z2775 126),Z4580⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4940,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,(R Z6346 u64 64),Z1210,Z1210⟩,⟨Z2175,Z7674,Z2175,Z2175⟩,(R Z3100 u92 92)⟩,⟨⟨Z363,Z5304,Z363,Z363⟩,⟨Z1401,(R Z6877 u64 64),Z1401,Z1401⟩,(R u45 Z2331 45),Z3635⟩,⟨⟨(R Z747 u16 16),(R Z5555 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1627,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1627,Z1627⟩,(R u113 Z2617 113),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z1022,(R Z5789 u102 102),Z1022,Z1022⟩,⟨Z1964,(R Z7443 u64 64),Z1964,Z1964⟩,Z2843,Z4676⟩⟩,⟨⟨⟨Z182,(R (R Z5011 u63 63) u127 127),Z182,Z182⟩,⟨Z1239,(R Z6586 u94 94),Z1239,Z1239⟩,⟨(R u107 Z2227 107),(R Z7722 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z5372 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z7109 u94 94),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,(R (R Z2483 u80 80) u110 110),Z3691⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5660,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1754,Z1754⟩,Z2668,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z1068,(R Z5828 u102 102),Z1068,Z1068⟩,⟨Z2043,Z7479,Z2043,Z2043⟩,Z2871,(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1124 70),Z6124,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2064,(R Z7579 u94 94),Z2064,Z2064⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z239 65),(R (R Z5050 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R Z6784 u94 94),Z1306,Z1306⟩,⟨(R u43 Z2249 43),(R Z7792 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3393⟩,⟨⟨(R u107 Z556 107),Z5409,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1516 u94 94),(R Z7229 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2521 113),Z3800⟩,⟨⟨(R Z985 u87 87),(R (R Z5742 u63 63) u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1858,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1858,Z1858⟩,(R u113 Z2718 113),Z4532⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4890,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1162,(R (R Z6276 u16 16) u80 80),Z1162,Z1162⟩,⟨(R Z2096 u102 102),Z7619,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u107 Z3041 107)⟩,⟨⟨Z335,(R (R Z5267 u63 63) u127 127),Z335,Z335⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z6849 u94 94),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u45 Z2312 45),Z7838,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3506⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5507 u63 63) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1589,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1589,Z1589⟩,(R u113 Z2558 113),Z3881⟩,⟨⟨Z1002,Z5769,Z1002,Z1002⟩,⟨Z1887,Z7416,Z1887,Z1887⟩,Z2797,Z4596⟩⟩,⟨⟨⟨Z159,Z4949,Z159,Z159⟩,⟨Z1214,Z6428,Z1214,Z1214⟩,⟨Z2195,Z7679,Z2195,Z2195⟩,(R Z3104 u92 92)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z5326 u63 63) u127 127),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z7056 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3654⟩,⟨⟨Z767,(R Z5568 u87 87),Z767,Z767⟩,⟨Z1660,(R (R Z7326 u16 16) u80 80),Z1660,Z1660⟩,Z2646,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z1031,Z5797,Z1031,Z1031⟩,⟨(R Z1969 u6 6),(R Z7456 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2850,Z4700⟩⟩,⟨⟨⟨Z187,Z5018,Z187,Z187⟩,⟨Z1243,Z6664,Z1243,Z1243⟩,⟨(R u107 Z2232 107),(R Z7770 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3301 126)⟩,⟨⟨Z459,Z5377,Z459,Z459⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z7141 u94 94),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,(R u49 Z2505 49),Z3712⟩,⟨⟨Z922,(R (R Z5679 u63 63) u127 127),Z922,Z922⟩,⟨(R Z1779 u102 102),(R (R Z7351 u16 16) u80 80),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2672,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R Z1090 u87 87),Z5840,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2048,Z7484,Z2048,Z2048⟩,Z2875,(R Z4791 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z5859 u63 63) u127 127),Z1096,Z1096⟩,⟨Z2053,Z7507,Z2053,Z2053⟩,Z2880⟩,⟨⟨Z192,(R Z5029 u102 102),Z192,Z192⟩,⟨(R Z1248 u87 87),(R (R Z6765 u16 16) u80 80),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2238 107),(R Z7777 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z498 78),Z5385,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1467,(R (R Z7177 u16 16) u80 80),Z1467,Z1467⟩,(R u113 Z2510 113),Z3758⟩,⟨⟨(R Z934 u90 90),(R (R Z5704 u63 63) u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2677,(R Z4384 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4872,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1140 70),(R (R Z6236 u16 16) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2069,(R Z7600 u94 94),Z2069,Z2069⟩,Z2946⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z5207 u63 63) u127 127),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1312 26),Z6794,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2271 107),Z7803,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3463⟩,⟨⟨Z567,(R (R Z5453 u63 63) u127 127),Z567,Z567⟩,⟨(R u26 Z1530 26),(R Z7247 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u49 Z2529 49),Z3825⟩,⟨⟨(R u28 Z991 28),(R Z5753 u102 102),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1869,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1869,Z1869⟩,Z2731,(R Z4558 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4902 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1202,Z1202⟩,⟨(R Z2101 u102 102),(R Z7654 u94 94),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z349 u87 87),(R (R Z5276 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1360,(R (R Z6855 u64 64) u94 94),Z1360,Z1360⟩,(R u109 Z2323 109),Z3546⟩,⟨⟨(R u109 Z659 109),(R Z5532 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1619 u87 87),(R (R Z7305 u16 16) u80 80),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2602 113),Z4012⟩,⟨⟨(R u28 Z1007 28),Z5776,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u45 Z1898 45),Z7429,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R Z2835 u87 87) u127 127),(R Z4624 u102 102)⟩⟩,⟨⟨⟨Z172,(R Z4975 u87 87),Z172,Z172⟩,⟨Z1219,Z6464,Z1219,Z1219⟩,⟨(R Z2206 u110 110),(R Z7701 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u70 Z383 70),(R Z5334 u87 87),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u28 (R u26 Z1417 26) 28),(R (R Z7064 u16 16) u80 80),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,(R Z2456 u64 64),Z3675⟩,⟨⟨Z776,(R Z5577 u87 87),Z776,Z776⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z7334 u16 16) u80 80) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,Z2659,Z4212⟩,⟨⟨(R Z1039 u92 92),(R (R Z5810 u63 63) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2020,Z7462,Z2020,Z2020⟩,(R Z2864 u64 64),(R (R Z4726 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4822 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R (R Z5870 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2057,(R Z7536 u94 94),Z2057,Z2057⟩,Z2884⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z5035 u63 63) u102 102) u127 127),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1252 u87 87),(R (R Z6772 u16 16) u80 80),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2242,(R Z7783 u94 94),Z2242,Z2242⟩,Z3310⟩,⟨⟨(R u43 Z531 43),(R Z5392 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,Z7191,Z1477,Z1477⟩,(R u113 Z2514 113),Z3762⟩,⟨⟨Z959,Z5721,Z959,Z959⟩,⟨(R u107 Z1828 107),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49),Z4476⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4878 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1152,(R (R Z6248 u16 16) u80 80),Z1152,Z1152⟩,⟨Z2082,Z7608,Z2082,Z2082⟩,(R u126 Z2983 126)⟩,⟨⟨Z309,(R Z5232 u87 87),Z309,Z309⟩,⟨(R u26 Z1316 26),(R Z6809 u94 94),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2275 107),Z7823,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3488⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5480 u63 63) u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1574,(R Z7263 u94 94),Z1574,Z1574⟩,(R u113 Z2551 113),Z3854⟩,⟨⟨Z995,(R (R Z5760 u63 63) u127 127),Z995,Z995⟩,⟨Z1879,(R (R Z7392 u16 16) u80 80),Z1879,Z1879⟩,(R u126 Z2762 126),Z4572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4934,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,Z6328,Z1206,Z1206⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7659 u64 64) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3090⟩,⟨⟨Z353,Z5295,Z353,Z353⟩,⟨Z1397,Z6870,Z1397,Z1397⟩,(R u109 Z2327 109),Z3619⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z5547 u87 87),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z7314 u16 16) u80 80),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u113 Z2612 113),Z4037⟩,⟨⟨Z1018,Z5783,Z1018,Z1018⟩,⟨(R Z1939 u102 102),Z7438,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R (R Z2839 u87 87) u127 127),Z4656⟩⟩,⟨⟨⟨Z177,Z4999,Z177,Z177⟩,⟨Z1223,(R Z6532 u64 64),Z1223,Z1223⟩,⟨(R u43 Z2223 43),Z7706,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u70 Z395 70),(R (R Z5362 u63 63) u127 127),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u28 Z1421 28),Z7077,(R u28 Z1421 28),(R u28 Z1421 28)⟩,(R (R Z2460 u16 16) u64 64),Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5653,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7338 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2663,Z4232⟩,⟨⟨Z1063,(R Z5819 u102 102),Z1063,Z1063⟩,⟨Z2032,Z7474,Z2032,Z2032⟩,Z2868,(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4858 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z6012,Z1110,Z1110⟩,⟨Z2061,(R Z7569 u94 94),Z2061,Z2061⟩,Z2889⟩,⟨⟨(R u65 Z232 65),Z5044,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),Z6779,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2246 43),(R Z7788 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3357⟩,⟨⟨(R u107 Z548 107),Z5405,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1513 u94 94),Z7197,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2518 113),Z3793⟩,⟨⟨Z982,(R (R (R Z5731 u63 63) u102 102) u127 127),Z982,Z982⟩,⟨Z1850,(R (R Z7377 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2712 113),(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4884,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1159,(R (R Z6270 u16 16) u80 80),Z1159,Z1159⟩,⟨Z2093,Z7614,Z2093,Z2093⟩,(R u107 Z3028 107)⟩,⟨⟨Z330,Z5253,Z330,Z330⟩,⟨(R u28 (R u26 Z1320 26) 28),Z6814,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u45 Z2299 45),Z7835,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3496⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5498 u63 63) u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1583,(R (R Z7294 u16 16) u80 80),Z1583,Z1583⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨Z999,(R Z5765 u102 102),Z999,Z999⟩,⟨Z1884,Z7406,Z1884,Z1884⟩,(R u126 Z2778 126),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z4942,Z139,Z139⟩,⟨Z1211,(R Z6348 u64 64),Z1211,Z1211⟩,⟨Z2176,Z7675,Z2176,Z2176⟩,(R Z3101 u92 92)⟩,⟨⟨Z372,(R (R Z5306 u63 63) u127 127),Z372,Z372⟩,⟨(R Z1407 u92 92),(R (R Z7053 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2334 45),Z3641⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5558 u63 63) u87 87) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u28 Z1630 28),(R (R Z7320 u16 16) u80 80),(R u28 Z1630 28),(R u28 Z1630 28)⟩,Z2626,Z4056⟩,⟨⟨Z1025,(R Z5791 u102 102),Z1025,Z1025⟩,⟨(R Z1965 u6 6),(R Z7453 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2844,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,(R Z5013 u102 102),Z184,Z184⟩,⟨Z1240,(R (R Z6598 u64 64) u94 94),Z1240,Z1240⟩,⟨(R u107 Z2228 107),(R Z7726 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z443 65),Z5373,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z7110,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,(R (R Z2484 u80 80) u110 110),Z3707⟩,⟨⟨(R u26 Z894 26),(R (R Z5662 u63 63) u127 127),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1755,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1755,Z1755⟩,Z2669,(R Z4258 u87 87)⟩,⟨⟨Z1076,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1076,Z1076⟩,⟨Z2044,Z7480,Z2044,Z2044⟩,Z2872,(R Z4785 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4867 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1127 70),Z6148,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2065,Z7584,Z2065,Z2065⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z5053 u63 63) u127 127),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z6786,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2250 43),(R (R Z7793 u64 64) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3395⟩,⟨⟨(R u107 Z557 107),(R (R Z5411 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),(R Z7239 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2523 49),Z3810⟩,⟨⟨Z986,(R (R Z5746 u63 63) u127 127),Z986,Z986⟩,⟨Z1859,(R (R Z7383 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2719 113),Z4536⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4893 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1163,(R (R Z6280 u16 16) u80 80),Z1163,Z1163⟩,⟨(R Z2097 u102 102),(R Z7622 u64 64),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u107 Z3045 107)⟩,⟨⟨Z341,Z5270,Z341,Z341⟩,⟨(R u26 Z1324 26),(R Z6850 u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2319 109),(R Z7839 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3517⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5521 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1599,(R (R Z7299 u16 16) u80 80),Z1599,Z1599⟩,Z2575,Z3976⟩,⟨⟨(R u28 Z1003 28),Z5770,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1888,Z7417,Z1888,Z1888⟩,Z2810,Z4604⟩⟩,⟨⟨⟨Z160,(R (R Z4951 u63 63) u127 127),Z160,Z160⟩,⟨Z1215,Z6440,Z1215,Z1215⟩,⟨Z2201,Z7682,Z2201,Z2201⟩,Z3105⟩,⟨⟨(R Z378 u16 16),(R Z5330 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1411 u92 92),(R (R Z7057 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3656⟩,⟨⟨(R Z772 u80 80),(R Z5569 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R Z7328 u16 16) u80 80),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,Z2647,Z4192⟩,⟨⟨Z1034,Z5798,Z1034,Z1034⟩,⟨Z1996,(R Z7457 u94 94),Z1996,Z1996⟩,Z2852,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z188,(R (R Z5020 u63 63) u127 127),Z188,Z188⟩,⟨Z1244,(R (R Z6732 u16 16) u80 80),Z1244,Z1244⟩,⟨(R u107 Z2234 107),(R Z7772 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u26 Z475 26),Z5378,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1430 28),(R (R Z7144 u64 64) u94 94),(R u28 Z1430 28),(R u28 Z1430 28)⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨(R Z930 u90 90),(R Z5682 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1780 u102 102),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2673,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5842 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,(R Z7485 u64 64),Z2049,Z2049⟩,Z2876,Z4794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19307 ok19307)
