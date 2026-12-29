import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29639 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 221567) (lf 16243071440956) (lf 4650039322884967428)) (node (lf 15966585310344) (lf 33317476380) (lf 15966585310344) (lf 15966585310344)) (node (lf 27836386959) (lf 16521157978158) (lf 27836386959) (lf 27836386959)) (node (lf 32409245391) (lf 14315161690120) (lf 32409245391) (lf 32409245391))) (node (node (lf 13766483841670) (lf 26220194860) (lf 8177090283216934) (lf 13766483841670)) (node (lf 50422440) (lf 21226346526) (lf 50422440) (lf 50422440)) (node (lf 114393) (lf 7471893155181622) (lf 114393) (lf 114393)) (node (lf 33353271) (lf 12939162581012) (lf 33353271) (lf 33353271))) (node (node (lf 40185479) (lf 16518487007296) (lf 8317830725410876) (lf 40185479)) (node (lf 8809175004832938) (lf 30108860456) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 49759) (lf 8458844703336520) (lf 49759) (lf 49759)) (node (lf 198921) (lf 26343409720) (lf 198921) (lf 198921))) (node (node (lf 30107057304) (lf 13764315339800) (lf 30107057304) (lf 30107057304)) (node (lf 13576213061) (lf 26876612652) (lf 13576213061) (lf 13576213061)) (node (lf 62770855) (lf 28358766612) (lf 62770855) (lf 62770855)) (node (lf 209223) (lf 13490531108884) (lf 209223) (lf 209223)))) (node (node (node (lf 68101) (lf 26212341784) (lf 11704337454116) (lf 68101)) (node (lf 8199099941) (lf 50364444) (lf 8199099941) (lf 8199099941)) (node (lf 13040392777) (lf 32260022326) (lf 13040392777) (lf 13040392777)) (node (lf 15195230801) (lf 6204150064894984) (lf 15195230801) (lf 15195230801))) (node (node (lf 37033092) (lf 30107549742) (lf 6697972791801898) (lf 37033092)) (node (lf 8470687271) (lf 26885001246) (lf 8470687271) (lf 8470687271)) (node (lf 23374409) (lf 8457468434743354) (lf 23374409) (lf 23374409)) (node (lf 33484826840) (lf 27959302224) (lf 33484826840) (lf 33484826840))) (node (node (lf 21649239689) (lf 30115938380) (lf 21649239689) (lf 21649239689)) (node (lf 8740695599) (lf 15415736571944) (lf 8740695599) (lf 8740695599)) (node (lf 54885) (lf 17070112174158) (lf 54885) (lf 54885)) (node (lf 211229) (lf 14319994576964) (lf 211229) (lf 211229))) (node (node (lf 15690632610948) (lf 33325903896) (lf 15690632610948) (lf 15690632610948)) (node (lf 60661447) (lf 32245342252) (lf 60661447) (lf 60661447)) (node (lf 33481412265) (lf 14523476500522) (lf 33481412265) (lf 33481412265)) (node (lf 221519) (lf 13076581085204) (lf 221519) (lf 221519)))) (node (node (node (lf 6907426824589445) (lf 28496930844) (lf 15964957601828) (lf 6907426824589445)) (node (lf 8468585999) (lf 25789759516) (lf 8468585999) (lf 8468585999)) (node (lf 32271082190) (lf 30115151936) (lf 32271082190) (lf 32271082190)) (node (lf 32407659185) (lf 14311925772296) (lf 32407659185) (lf 32407659185))) (node (node (lf 14177456166022) (lf 58769475) (lf 6909079831214128) (lf 14177456166022)) (node (lf 16255315497) (lf 7472852006637598) (lf 16255315497) (lf 16255315497)) (node (lf 56988313) (lf 16517672001594) (lf 56988313) (lf 56988313)) (node (lf 64346813) (lf 11704627909670) (lf 64346813) (lf 64346813))) (node (node (lf 41760395) (lf 17074693664880) (lf 41760395) (lf 41760395)) (node (lf 25954186935) (lf 33317477420) (lf 25954186935) (lf 25954186935)) (node (lf 124611) (lf 58540172) (lf 124611) (lf 124611)) (node (lf 200999) (lf 13078212672526) (lf 200999) (lf 200999))) (node (node (lf 5513169417) (lf 8458838260885528) (lf 5513169417) (lf 5513169417)) (node (lf 31327621829) (lf 15417615608878) (lf 31327621829) (lf 31327621829)) (node (lf 28628523) (lf 16246166313022) (lf 28628523) (lf 28628523)) (node (lf 213345) (lf 22322114598) (lf 213345) (lf 213345)))) (node (node (node (lf 70153) (lf 14594742986782) (lf 6696735304340518) (lf 70153)) (node (lf 90673) (lf 16522768597020) (lf 90673) (lf 90673)) (node (lf 32939281045) (lf 28508203086) (lf 32939281045) (lf 32939281045)) (node (lf 25579378755668) (lf 8388192490790920) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 76309) (lf 13219146793018) (lf 8386823738390578) (lf 76309)) (node (lf 5658706694147429402) (lf 44062760) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 128723) (lf 7895893671979072) (lf 128723) (lf 128723)) (node (lf 33350209) (lf 16790406096938) (lf 33350209) (lf 33350209))) (node (node (lf 5155429569463331854) (lf 7470652178059288) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25954187937) (lf 14180660309036) (lf 25954187937) (lf 25954187937)) (node (lf 64346853) (lf 31193897064) (lf 64346853) (lf 64346853)) (node (lf 210235) (lf 6697969033705486) (lf 210235) (lf 210235))) (node (node (lf 14105727497) (lf 21239446556) (lf 14105727497) (lf 14105727497)) (node (lf 16108059722890) (lf 25802866734) (lf 16108059722890) (lf 16108059722890)) (node (lf 63298283) (lf 16374061653000) (lf 63298283) (lf 63298283)) (node (lf 205711) (lf 13080364874800) (lf 205711) (lf 205711))))) (node (node (node (node (lf 83589) (lf 26222821411) (lf 14319999819844) (lf 83589)) (node (lf 6320051723) (lf 24979725340) (lf 6320051723) (lf 6320051723)) (node (lf 8389164252632206) (lf 17072526508078) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16524813913294) (lf 6203737748031496) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 40704651) (lf 42794028) (lf 8174891796815914) (lf 40704651)) (node (lf 15449482771) (lf 17063668111390) (lf 15449482771) (lf 15449482771)) (node (lf 108231) (lf 13768342933558) (lf 108231) (lf 108231)) (node (lf 64874167) (lf 15962819579924) (lf 64874167) (lf 64874167))) (node (node (lf 41758343) (lf 26894702664) (lf 8390123615475772) (lf 41758343)) (node (lf 96829) (lf 12529526402088) (lf 96829) (lf 96829)) (node (lf 115423) (lf 15420039413832) (lf 115423) (lf 115423)) (node (lf 211217) (lf 32785885240) (lf 211217) (lf 211217))) (node (node (lf 18979) (lf 16513104895000) (lf 18979) (lf 18979)) (node (lf 5840189336398889988) (lf 33069100) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 119401) (lf 29973626916) (lf 119401) (lf 119401)) (node (lf 216393) (lf 16789066016788) (lf 216393) (lf 216393)))) (node (node (node (lf 9710085) (lf 17068642594840) (lf 8315216164049956) (lf 9710085)) (node (lf 14642600485) (lf 55617564) (lf 14642600485) (lf 14642600485)) (node (lf 29663821) (lf 26892341306) (lf 29663821) (lf 29663821)) (node (lf 29676113) (lf 8385581150655496) (lf 29676113) (lf 29676113))) (node (node (lf 20717063) (lf 51182638) (lf 8386822664648746) (lf 20717063)) (node (lf 25683650215) (lf 30106239006) (lf 25683650215) (lf 25683650215)) (node (lf 25473561) (lf 13768892911674) (lf 25473561) (lf 25473561)) (node (lf 128635) (lf 32791140468) (lf 128635) (lf 128635))) (node (node (lf 7610840062175368) (lf 33337176140) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17062723119) (lf 8740315387177000) (lf 17062723119) (lf 17062723119)) (node (lf 6381115388755739682) (lf 8742247048732768) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 218397) (lf 16383189507152) (lf 218397) (lf 218397))) (node (node (lf 5299825134215644166) (lf 7471889128649752) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 10890808901) (lf 50364462) (lf 10890808901) (lf 10890808901)) (node (lf 33481411273) (lf 14523746509872) (lf 33481411273) (lf 33481411273)) (node (lf 217429) (lf 11704364717092) (lf 217429) (lf 217429)))) (node (node (node (lf 18616839) (lf 33337176092) (lf 6909078220601380) (lf 18616839)) (node (lf 6319525391) (lf 17068231524380) (lf 6319525391) (lf 6319525391)) (node (lf 58963) (lf 52467784) (lf 58963) (lf 58963)) (node (lf 16593399685296) (lf 6909074462504968) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 21258761) (lf 65095288) (lf 8386823469955120) (lf 21258761)) (node (lf 16257413657) (lf 7473264323501086) (lf 16257413657) (lf 16257413657)) (node (lf 47643) (lf 7472856570040384) (lf 47643) (lf 47643)) (node (lf 33618516156) (lf 13079017454630) (lf 33618516156) (lf 33618516156))) (node (node (lf 12803069781130) (lf 20412643352) (lf 12803069781130) (lf 12803069781130)) (node (lf 13219823971486) (lf 50364460) (lf 13219823971486) (lf 13219823971486)) (node (lf 28627557) (lf 29975189546) (lf 28627557) (lf 28627557)) (node (lf 211245) (lf 6696319766251534) (lf 211245) (lf 211245))) (node (node (lf 14105727527) (lf 8741137873420312) (lf 14105727527) (lf 14105727527)) (node (lf 31329718921) (lf 14181197181998) (lf 31329718921) (lf 31329718921)) (node (lf 62773995) (lf 9776991837192) (lf 62773995) (lf 62773995)) (node (lf 221537) (lf 16789874468902) (lf 221537) (lf 221537)))) (node (node (node (lf 19149321) (lf 17068644167710) (lf 8174891259944998) (lf 19149321)) (node (lf 12869161) (lf 32245342236) (lf 12869161) (lf 12869161)) (node (lf 8599858840176788) (lf 54066254) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65399525) (lf 11426528775182) (lf 65399525) (lf 65399525))) (node (node (lf 20440228996) (lf 14593536337978) (lf 15968178829368) (lf 20440228996)) (node (lf 25685227179) (lf 13216704912424) (lf 25685227179) (lf 25685227179)) (node (lf 128667) (lf 8741143242129472) (lf 128667) (lf 128667)) (node (lf 31769153) (lf 13080359631920) (lf 31769153) (lf 31769153))) (node (node (lf 25677346447) (lf 12527360038936) (lf 25677346447) (lf 25677346447)) (node (lf 25953925280) (lf 24460684332) (lf 25953925280) (lf 25953925280)) (node (lf 64342693) (lf 29972569102) (lf 64342693) (lf 64342693)) (node (lf 219451) (lf 6909212706765838) (lf 219451) (lf 219451))) (node (node (lf 31317118629) (lf 14591099686940) (lf 31317118629) (lf 31317118629)) (node (lf 11688643994620996) (lf 16519547359278) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 17075330639) (lf 6624438387743752) (lf 17075330639) (lf 17075330639)) (node (lf 200053) (lf 16791216646192) (lf 200053) (lf 200053))))) (node (node (node (node (lf 83591) (lf 13422886408216) (lf 16386952846444) (lf 83591)) (node (lf 25009407114) (lf 27669322780) (lf 25009407114) (lf 25009407114)) (node (lf 10892384841) (lf 33319088174) (lf 10892384841) (lf 10892384841)) (node (lf 123505) (lf 8314800089090056) (lf 123505) (lf 123505))) (node (node (lf 44899979) (lf 26220194862) (lf 12254898578474) (lf 44899979)) (node (lf 32664022707) (lf 12803044301854) (lf 32664022707) (lf 32664022707)) (node (lf 126687) (lf 7473267544726582) (lf 126687) (lf 126687)) (node (lf 31779433) (lf 22322157606) (lf 31779433) (lf 31779433))) (node (node (lf 7656975893) (lf 16519569137736) (lf 8601367556971582) (lf 7656975893)) (node (lf 8740166173) (lf 7894516061208616) (lf 8740166173) (lf 8740166173)) (node (lf 12391577405141072) (lf 17070110579788) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 220433) (lf 15968188289084) (lf 220433) (lf 220433))) (node (node (lf 84643) (lf 25004373016) (lf 84643) (lf 84643)) (node (lf 14595424355460) (lf 27681922092) (lf 14595424355460) (lf 14595424355460)) (node (lf 6489131342348980264) (lf 31733923948) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 215373) (lf 6696458010512404) (lf 215373) (lf 215373)))) (node (node (node (lf 43324037) (lf 83484) (lf 7330466055086116) (lf 43324037)) (node (lf 10562741395806762) (lf 64540) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 29672017) (lf 30113579066) (lf 29672017) (lf 29672017)) (node (lf 32409246417) (lf 7330462296989704) (lf 32409246417) (lf 32409246417))) (node (node (lf 10615537167) (lf 50415168) (lf 8601364872617002) (lf 10615537167)) (node (lf 13081309170838) (lf 6556821374921758) (lf 13081309170838) (lf 13081309170838)) (node (lf 59093717) (lf 24997566522) (lf 59093717) (lf 59093717)) (node (lf 128747) (lf 12254115292196) (lf 128747) (lf 128747))) (node (node (lf 14864921995400) (lf 15421668114516) (lf 14864921995400) (lf 14864921995400)) (node (lf 17062196791) (lf 15415744446504) (lf 17062196791) (lf 17062196791)) (node (lf 117443) (lf 18826176008) (lf 117443) (lf 117443)) (node (lf 215327) (lf 16799264467052) (lf 215327) (lf 215327))) (node (node (lf 12529537205382) (lf 7895063669542936) (lf 12529537205382) (lf 12529537205382)) (node (lf 14114132489) (lf 55617582) (lf 14114132489) (lf 14114132489)) (node (lf 32407655081) (lf 15349990849584) (lf 32407655081) (lf 32407655081)) (node (lf 217431) (lf 13491071125540) (lf 217431) (lf 217431)))) (node (node (node (lf 39654023) (lf 26213899294) (lf 8386821859342372) (lf 39654023)) (node (lf 14910510607) (lf 17069305270300) (lf 14910510607) (lf 14910510607)) (node (lf 124627) (lf 33338486856) (lf 124627) (lf 124627)) (node (lf 64875251) (lf 8386818101245960) (lf 64875251) (lf 64875251))) (node (node (lf 18702447680520) (lf 13426115510326) (lf 8598067143015472) (lf 18702447680520)) (node (lf 95803) (lf 8740314044999710) (lf 95803) (lf 95803)) (node (lf 38427) (lf 14182002497600) (lf 38427) (lf 38427)) (node (lf 32811104444) (lf 12254920598570) (lf 32811104444) (lf 32811104444))) (node (node (lf 9998691925767188) (lf 14588952197144) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17071673) (lf 55617580) (lf 17071673) (lf 17071673)) (node (lf 30726757) (lf 55384120) (lf 30726757) (lf 30726757)) (node (lf 216367) (lf 6626363338413070) (lf 216367) (lf 216367))) (node (node (lf 7663276581) (lf 17062864416792) (lf 7663276581) (lf 7663276581)) (node (lf 8177644761352328) (lf 17067426214958) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65920747) (lf 12113454063624) (lf 65920747) (lf 65920747)) (node (lf 199017) (lf 13079559568426) (lf 199017) (lf 199017)))) (node (node (node (lf 27017941639) (lf 13216730873896) (lf 15965226037286) (lf 27017941639)) (node (lf 12868137) (lf 6415121812836382) (lf 12868137) (lf 12868137)) (node (lf 45591) (lf 55639124) (lf 45591) (lf 45591)) (node (lf 17075377129684) (lf 12938357274638) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 28494080644) (lf 25007291450) (lf 16243326221368) (lf 28494080644)) (node (lf 33738290859) (lf 17065010289704) (lf 33738290859) (lf 33738290859)) (node (lf 25475661) (lf 17068233125952) (lf 25475661) (lf 25475661)) (node (lf 26404414603328) (lf 16241455585328) (lf 26404414603328) (lf 26404414603328))) (node (node (lf 7824008820896910) (lf 14176633772056) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 99907) (lf 16517668303916) (lf 99907) (lf 99907)) (node (lf 27577895) (lf 29967806478) (lf 27577895) (lf 27577895)) (node (lf 219457) (lf 8388193296097294) (lf 219457) (lf 219457))) (node (node (lf 23800924809) (lf 22556) (lf 23800924809) (lf 23800924809)) (node (lf 14919441935) (lf 30089975854) (lf 14919441935) (lf 14919441935)) (node (lf 17074802255) (lf 7328538151626760) (lf 17074802255) (lf 17074802255)) (node (lf 215971) (lf 25274906680) (lf 215971) (lf 215971))))) (node (node (node (node (lf 99979) (lf 13424765463576) (lf 6696460157996068) (lf 99979)) (node (lf 16105366963338) (lf 33317477404) (lf 16105366963338) (lf 16105366963338)) (node (lf 15187877449) (lf 47749174) (lf 15187877449) (lf 15187877449)) (node (lf 15195755057) (lf 6696456399899656) (lf 15195755057) (lf 15195755057))) (node (node (lf 37033092) (lf 26222821422) (lf 13491852308522) (lf 37033092)) (node (lf 16655124874386) (lf 21239454750) (lf 16655124874386) (lf 16655124874386)) (node (lf 126615) (lf 8741141899952182) (lf 126615) (lf 126615)) (node (lf 33485089513) (lf 42014776) (lf 33485089513) (lf 33485089513))) (node (node (lf 9857679021583380) (lf 26894728264) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 97855) (lf 13766463885352) (lf 97855) (lf 97855)) (node (lf 15491736383648) (lf 8458845508642894) (lf 15491736383648) (lf 15491736383648)) (node (lf 213273) (lf 15968456724542) (lf 213273) (lf 213273))) (node (node (lf 84517) (lf 27688737816) (lf 84517) (lf 84517)) (node (lf 20746823) (lf 16522768597036) (lf 20746823) (lf 20746823)) (node (lf 33483510503) (lf 15349987703844) (lf 33483510503) (lf 33483510503)) (node (lf 210255) (lf 6626776460582932) (lf 210255) (lf 210255)))) (node (node (node (lf 51714693) (lf 26221245468) (lf 12254093272100) (lf 51714693)) (node (lf 14911036971) (lf 24460684316) (lf 14911036971) (lf 14911036971)) (node (lf 32405562057) (lf 26893914176) (lf 32405562057) (lf 32405562057)) (node (lf 32409232049) (lf 6626912288924680) (lf 32409232049) (lf 32409232049))) (node (node (lf 14177456166022) (lf 54101582) (lf 13080339181616) (lf 14177456166022)) (node (lf 16930540702870) (lf 12803062133790) (lf 16930540702870) (lf 16930540702870)) (node (lf 59093705) (lf 8740317803096122) (lf 59093705) (lf 59093705)) (node (lf 65923821) (lf 14315699609636) (lf 65923821) (lf 65923821))) (node (node (lf 7616011) (lf 16522790363232) (lf 7616011) (lf 7616011)) (node (lf 8470158879) (lf 23596) (lf 8470158879) (lf 8470158879)) (node (lf 118467) (lf 28357236750) (lf 118467) (lf 118467)) (node (lf 199973) (lf 11428945218574) (lf 199973) (lf 199973))) (node (node (lf 15829951136902) (lf 17062862821400) (lf 15829951136902) (lf 15829951136902)) (node (lf 5912387943877871624) (lf 64558) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8460291869348008) (lf 16797529073712) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 215387) (lf 16377289169956) (lf 215387) (lf 215387)))) (node (node (node (lf 43851399) (lf 13424767036446) (lf 8177090014781476) (lf 43851399)) (node (lf 14914706959) (lf 15421642156060) (lf 14914706959) (lf 14914706959)) (node (lf 15725791765) (lf 58769484) (lf 15725791765) (lf 15725791765)) (node (lf 65922739) (lf 7331836686534664) (lf 65922739) (lf 65922739))) (node (node (lf 4938833749578622995) (lf 15419383005238) (lf 8601365677923376) (lf 4938833749578622995)) (node (lf 8202774043) (lf 15414402269214) (lf 8202774043) (lf 8202774043)) (node (lf 113363) (lf 25802872896) (lf 113363) (lf 113363)) (node (lf 33354353) (lf 14316504916010) (lf 33354353) (lf 33354353))) (node (node (lf 10069194215795726) (lf 7892177451498520) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17070641) (lf 64556) (lf 17070641) (lf 17070641)) (node (lf 62247653) (lf 28369819710) (lf 62247653) (lf 62247653)) (node (lf 214327) (lf 6626913094231054) (lf 214327) (lf 214327))) (node (node (lf 14107824677) (lf 13765120637980) (lf 14107824677) (lf 14107824677)) (node (lf 20748875) (lf 14594320924718) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 13487843608584) (lf 61707947) (lf 61707947)) (node (lf 207209) (lf 16378094476330) (lf 207209) (lf 207209)))) (node (node (node (lf 11565309168772) (lf 16518890971176) (lf 8175715893671974) (lf 11565309168772)) (node (lf 29647401) (lf 11566111543326) (lf 29647401) (lf 29647401)) (node (lf 36375) (lf 33348972656) (lf 36375) (lf 36375)) (node (lf 31780407) (lf 21513705492) (lf 31780407) (lf 31780407))) (node (node (lf 14430743) (lf 26222827584) (lf 8316593774820412) (lf 14430743)) (node (lf 33738815147) (lf 26887622696) (lf 33738815147) (lf 33738815147)) (node (lf 24418845) (lf 17069305272392) (lf 24418845) (lf 24418845)) (node (lf 206083) (lf 12943189112882) (lf 206083) (lf 206083))) (node (node (lf 30241275545) (lf 17062862805016) (lf 30241275545) (lf 30241275545)) (node (lf 102083) (lf 14183076237356) (lf 102083) (lf 102083)) (node (lf 62771943) (lf 16385203297294) (lf 62771943) (lf 62771943)) (node (lf 204101) (lf 12253580518420) (lf 204101) (lf 204101))) (node (node (lf 12117354301576) (lf 27669321756) (lf 12117354301576) (lf 12117354301576)) (node (lf 6020685853485730830) (lf 14596199980078) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6597710796861000750) (lf 12116138418184) (lf 6597710796861000750) (lf 6597710796861000750)) (node (lf 210303) (lf 32791128120) (lf 210303) (lf 210303)))))) (node (node (node (node (node (lf 69253) (lf 199041) (lf 16380510395452) (lf 69253)) (node (lf 15966585309320) (lf 33052700) (lf 15966585309320) (lf 15966585309320)) (node (lf 32132404879) (lf 17070915889198) (lf 32132404879) (lf 32132404879)) (node (lf 32409243343) (lf 16239307053064) (lf 32409243343) (lf 32409243343))) (node (node (lf 13766483841668) (lf 51157036) (lf 12117459623978) (lf 13766483841668)) (node (lf 63005352) (lf 14177439078430) (lf 63005352) (lf 63005352)) (node (lf 111303) (lf 8738530559816758) (lf 111303) (lf 111303)) (node (lf 65400563) (lf 13076601535508) (lf 65400563) (lf 65400563))) (node (node (lf 48050839) (lf 16518897262656) (lf 8388199470112828) (lf 48050839)) (node (lf 8809175004832922) (lf 32256352296) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 48719) (lf 8740319682144328) (lf 48719) (lf 48719)) (node (lf 200969) (lf 31175266360) (lf 200969) (lf 200969))) (node (node (lf 15418974878872) (lf 20421041176) (lf 15418974878872) (lf 15418974878872)) (node (lf 10353936901) (lf 28476217388) (lf 10353936901) (lf 10353936901)) (node (lf 64868007) (lf 14525349788692) (lf 64868007) (lf 64868007)) (node (lf 211273) (lf 15964432289812) (lf 211273) (lf 211273)))) (node (node (node (lf 5509637) (lf 14594741413912) (lf 6626366291203108) (lf 5509637)) (node (lf 14641550885) (lf 52465692) (lf 14641550885) (lf 14641550885)) (node (lf 15187876425) (lf 33333768246) (lf 15187876425) (lf 15187876425)) (node (lf 15195230769) (lf 6626362533106696) (lf 15195230769) (lf 15195230769))) (node (node (lf 72324) (lf 30115938350) (lf 6909079025907754) (lf 72324)) (node (lf 5588619561984091158) (lf 41457694) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374361) (lf 13768879804474) (lf 23374361) (lf 23374361)) (node (lf 17144231350488) (lf 31180527720) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 21649238665) (lf 32263430220) (lf 21649238665) (lf 21649238665)) (node (lf 8740695583) (lf 17065010305064) (lf 8740695583) (lf 8740695583)) (node (lf 54887) (lf 15421650026580) (lf 54887) (lf 54887)) (node (lf 212253) (lf 16244139939908) (lf 212253) (lf 212253))) (node (node (lf 30644978820) (lf 39910424) (lf 30644978820) (lf 30644978820)) (node (lf 54365831) (lf 33319088172) (lf 54365831) (lf 54365831)) (node (lf 33483510501) (lf 29975146538) (lf 33483510501) (lf 33483510501)) (node (lf 211285) (lf 8316588406111252) (lf 211285) (lf 211285)))) (node (node (node (lf 3936775) (lf 28505319452) (lf 16239836557348) (lf 3936775)) (node (lf 14914708015) (lf 14594320924700) (lf 14914708015) (lf 14914708015)) (node (lf 16522794081480) (lf 32262643776) (lf 16522794081480) (lf 16522794081480)) (node (lf 16593399697616) (lf 15961199505416) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 12852745) (lf 58820192) (lf 7331292299425840) (lf 12852745)) (node (lf 16255315481) (lf 13765134815262) (lf 16255315481) (lf 16255315481)) (node (lf 65385113) (lf 17067427819578) (lf 65385113) (lf 65385113)) (node (lf 64338621) (lf 12116944773158) (lf 64338621) (lf 64338621))) (node (node (lf 49102491) (lf 32255048816) (lf 49102491) (lf 49102491)) (node (lf 25954186911) (lf 33053740) (lf 25954186911) (lf 25954186911)) (node (lf 100003) (lf 28363003940) (lf 100003) (lf 100003)) (node (lf 208167) (lf 14315163262990) (lf 208167) (lf 208167))) (node (node (lf 14103629349) (lf 8740313239693336) (lf 14103629349) (lf 14103629349)) (node (lf 28104297097) (lf 17066889341998) (lf 28104297097) (lf 28104297097)) (node (lf 29152843) (lf 16247776925758) (lf 29152843) (lf 29152843)) (node (lf 215393) (lf 12941583743014) (lf 215393) (lf 215393)))) (node (node (node (lf 6558215) (lf 15415081746462) (lf 6626778876502054) (lf 6558215)) (node (lf 12869165) (lf 17072526508060) (lf 12869165) (lf 12869165)) (node (lf 8600134121530564) (lf 30118821966) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 25579782195284) (lf 8599298724896776) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 11415071251) (lf 13426116558906) (lf 8316592432643122) (lf 11415071251)) (node (lf 5660817894048293930) (lf 44063784) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 108187) (lf 8458843629594688) (lf 108187) (lf 108187)) (node (lf 33342017) (lf 12255725904944) (lf 33342017) (lf 33342017))) (node (node (lf 21650814607) (lf 8737289582694424) (lf 21650814607) (lf 21650814607)) (node (lf 25954181793) (lf 14592978742316) (lf 25954181793) (lf 25954181793)) (node (lf 62245573) (lf 31712139347) (lf 62245573) (lf 62245573)) (node (lf 212283) (lf 7331287736023054) (lf 212283) (lf 212283))) (node (node (lf 14107824649) (lf 22560657436) (lf 14107824649) (lf 14107824649)) (node (lf 14649955909) (lf 26863505454) (lf 14649955909) (lf 14649955909)) (node (lf 63298277) (lf 11014210853896) (lf 63298277) (lf 63298277)) (node (lf 209263) (lf 15966582919216) (lf 209263) (lf 209263))))) (node (node (node (node (lf 99973) (lf 33337176099) (lf 16245755795536) (lf 99973)) (node (lf 14376787499) (lf 25786604572) (lf 14376787499) (lf 14376787499)) (node (lf 8389164252630158) (lf 30097850414) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32275027150) (lf 11288262494216) (lf 32275027150) (lf 32275027150))) (node (node (lf 44898955) (lf 51182636) (lf 8315629286219818) (lf 44898955)) (node (lf 10774259140674578) (lf 21239453726) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 126675) (lf 7261748993757238) (lf 126675) (lf 126675)) (node (lf 64868023) (lf 16237697488916) (lf 64868023) (lf 64868023))) (node (node (lf 48053911) (lf 14183106911304) (lf 8600955240108094) (lf 48053911)) (node (lf 8740173357) (lf 12804404311080) (lf 8740173357) (lf 8740173357)) (node (lf 114383) (lf 17069306867784) (lf 114383) (lf 114383)) (node (lf 213265) (lf 13081970244668) (lf 213265) (lf 213265))) (node (node (lf 20003) (lf 17062862806040) (lf 20003) (lf 20003)) (node (lf 30791799493) (lf 14596199980076) (lf 30791799493) (lf 30791799493)) (node (lf 16270021193) (lf 29976772656) (lf 16270021193) (lf 16270021193)) (node (lf 221513) (lf 6203739358644244) (lf 221513) (lf 221513)))) (node (node (node (lf 18098693) (lf 26212367384) (lf 12116654317604) (lf 18098693)) (node (lf 14645748269) (lf 58769436) (lf 14645748269) (lf 14645748269)) (node (lf 15192072777) (lf 48797754) (lf 15192072777) (lf 15192072777)) (node (lf 29676081) (lf 12112896221192) (lf 29676081) (lf 29676081))) (node (node (lf 12336655) (lf 47793718) (lf 7331428933073962) (lf 12336655)) (node (lf 25683650199) (lf 32253730846) (lf 25683650199) (lf 25683650199)) (node (lf 31765065) (lf 14181197191226) (lf 31765065) (lf 31765065)) (node (lf 33355371) (lf 11429481565220) (lf 33355371) (lf 33355371))) (node (node (lf 14864921996436) (lf 42794060) (lf 14864921996436) (lf 14864921996436)) (node (lf 17062723103) (lf 14591110719528) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 16522772275296) (lf 118501) (lf 118501)) (node (lf 220445) (lf 16248971778152) (lf 220445) (lf 220445))) (node (node (lf 5299825683971458054) (lf 12802256827416) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132549) (lf 52465710) (lf 14114132549) (lf 14114132549)) (node (lf 33481411241) (lf 28366106672) (lf 33481411241) (lf 33481411241)) (node (lf 221525) (lf 12116681580580) (lf 221525) (lf 221525)))) (node (node (node (lf 10231303) (lf 51182620) (lf 7331290688813092) (lf 10231303)) (node (lf 14910510631) (lf 25802866716) (lf 14910510631) (lf 14910510631)) (node (lf 42515) (lf 28506630216) (lf 42515) (lf 42515)) (node (lf 16593398636720) (lf 7331286930716680) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 36519812104) (lf 65111672) (lf 6909217270168624) (lf 36519812104)) (node (lf 16255308313) (lf 8739901728136222) (lf 16255308313) (lf 16255308313)) (node (lf 48667) (lf 7895069038252096) (lf 48667) (lf 48667)) (node (lf 33618507964) (lf 14315968045094) (lf 33618507964) (lf 33618507964))) (node (node (lf 8194897429) (lf 20413167640) (lf 8194897429) (lf 8194897429)) (node (lf 25819966622) (lf 52465708) (lf 25819966622) (lf 25819966622)) (node (lf 30724709) (lf 28366149680) (lf 30724709) (lf 30724709)) (node (lf 216365) (lf 7329638468569102) (lf 216365) (lf 216365))) (node (node (lf 7661178377) (lf 15413596962840) (lf 7661178377) (lf 7661178377)) (node (lf 8177645701663940) (lf 14593515615278) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65919723) (lf 21511606280) (lf 65919723) (lf 65919723)) (node (lf 197987) (lf 12117486886954) (lf 197987) (lf 197987)))) (node (node (node (lf 19157513) (lf 21918972958) (lf 6626916315456550) (lf 19157513)) (node (lf 17064495) (lf 33319088156) (lf 17064495) (lf 17064495)) (node (lf 8600133718083732) (lf 30120394836) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65399509) (lf 11701406684174) (lf 65399509) (lf 65399509))) (node (node (lf 14588969297028) (lf 14594750326842) (lf 16243057784888) (lf 14588969297028)) (node (lf 25416263339) (lf 22568524840) (lf 25416263339) (lf 25416263339)) (node (lf 8811378329097370) (lf 15418965672000) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 29672001) (lf 13492676495408) (lf 29672001) (lf 29672001))) (node (node (lf 25677344399) (lf 12802238994456) (lf 25677344399) (lf 25677344399)) (node (lf 13288409751712) (lf 13768878748716) (lf 13288409751712) (lf 13288409751712)) (node (lf 60132005) (lf 15346492262414) (lf 60132005) (lf 60132005)) (node (lf 198973) (lf 8386956345506830) (lf 198973) (lf 198973))) (node (node (lf 23800925833) (lf 15415736553500) (lf 23800925833) (lf 23800925833)) (node (lf 11688645606021706) (lf 17069305270318) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 17075330607) (lf 7328125834763272) (lf 17075330607) (lf 17075330607)) (node (lf 205173) (lf 23932727346) (lf 205173) (lf 205173))))) (node (node (node (node (lf 99975) (lf 21917358104) (lf 6203878945082404) (lf 99975)) (node (lf 31455794850) (lf 28476202012) (lf 31455794850) (lf 31455794850)) (node (lf 13040393805) (lf 25012237366) (lf 13040393805) (lf 13040393805)) (node (lf 29679213) (lf 5992768952880136) (lf 29679213) (lf 29679213))) (node (node (lf 53288587) (lf 25007256622) (lf 6697285597029418) (lf 53288587)) (node (lf 12806297306258) (lf 14589757512734) (lf 12806297306258) (lf 12806297306258)) (node (lf 114327) (lf 8740317266225206) (lf 114327) (lf 114327)) (node (lf 31779385) (lf 22859028522) (lf 31779385) (lf 31779385))) (node (node (lf 7656974857) (lf 17069305270307) (lf 7656974857) (lf 7656974857)) (node (lf 21723960603692) (lf 8457466018824232) (lf 21723960603692) (lf 21723960603692)) (node (lf 30257033937) (lf 16522768597068) (lf 30257033937) (lf 30257033937)) (node (lf 210195) (lf 16243066198076) (lf 210195) (lf 210195))) (node (node (lf 85667) (lf 25809682456) (lf 85667) (lf 85667)) (node (lf 15694935983236) (lf 15421642156076) (lf 15694935983236) (lf 15694935983236)) (node (lf 6489412817325690920) (lf 28362960932) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 216397) (lf 11702189970452) (lf 216397) (lf 216397)))) (node (node (node (lf 51712645) (lf 99868) (lf 8174890991509540) (lf 51712645)) (node (lf 6589011495) (lf 12806265531420) (lf 6589011495) (lf 6589011495)) (node (lf 30253883081) (lf 32261070906) (lf 30253883081) (lf 30253883081)) (node (lf 32409246385) (lf 8174887233413128) (lf 32409246385) (lf 32409246385))) (node (node (lf 27824823947) (lf 51216448) (lf 12255703884848) (lf 27824823947)) (node (lf 16930540709030) (lf 7471615056047134) (lf 16930540709030) (lf 16930540709030)) (node (lf 56994505) (lf 7473268081597498) (lf 56994505) (lf 56994505)) (node (lf 128699) (lf 22048436260) (lf 128699) (lf 128699))) (node (node (lf 79387) (lf 16521179750484) (lf 79387) (lf 79387)) (node (lf 8471207455) (lf 8742239532539944) (lf 8471207455) (lf 8471207455)) (node (lf 117411) (lf 15343537888264) (lf 117411) (lf 117411)) (node (lf 217375) (lf 11015017736206) (lf 217375) (lf 217375))) (node (node (lf 15829951401634) (lf 8739488605966360) (lf 15829951401634) (lf 15829951401634)) (node (lf 5912387943877872708) (lf 58769454) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481396905) (lf 16383601597488) (lf 33481396905) (lf 33481396905)) (node (lf 221527) (lf 14315704852516) (lf 221527) (lf 221527)))) (node (node (node (lf 43848327) (lf 42810398) (lf 8175853064191012) (lf 43848327)) (node (lf 8468057615) (lf 33317492764) (lf 8468057615) (lf 8468057615)) (node (lf 108179) (lf 52493384) (lf 108179) (lf 108179)) (node (lf 64349875) (lf 7331424369671176) (lf 64349875) (lf 64349875))) (node (node (lf 36528218120) (lf 13770115551286) (lf 8387373225773104) (lf 36528218120)) (node (lf 8471737899) (lf 14589768542238) (lf 8471737899) (lf 8471737899)) (node (lf 63003) (lf 15418957797440) (lf 63003) (lf 63003)) (node (lf 33355375) (lf 22853742634) (lf 33355375) (lf 33355375))) (node (node (lf 19528695167514) (lf 10878089968664) (lf 19528695167514) (lf 19528695167514)) (node (lf 17071665) (lf 58769452) (lf 17071665) (lf 17071665)) (node (lf 28625477) (lf 58529848) (lf 28625477) (lf 28625477)) (node (lf 201009) (lf 6696732083115022) (lf 201009) (lf 201009))) (node (node (lf 6587435529) (lf 11566088993820) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701663880) (lf 24997557294) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772939) (lf 18826162184) (lf 62772939) (lf 62772939)) (node (lf 201065) (lf 13491876431914) (lf 201065) (lf 201065)))) (node (node (node (lf 22722974341) (lf 13426111840296) (lf 16240104992806) (lf 22722974341)) (node (lf 17064493) (lf 6555859302240286) (lf 17064493) (lf 17064493)) (node (lf 42567) (lf 32271032416) (lf 42567) (lf 42567)) (node (lf 126583) (lf 14312746819598) (lf 126583) (lf 126583))) (node (node (lf 77335) (lf 26221280314) (lf 16386939738168) (lf 77335)) (node (lf 25684698795) (lf 22581632040) (lf 25684698795) (lf 25684698795)) (node (lf 25475613) (lf 14183076239432) (lf 25475613) (lf 25475613)) (node (lf 197891) (lf 16378894539824) (lf 197891) (lf 197891))) (node (node (lf 7824008820894862) (lf 14588952205336) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 35395) (lf 17067426214956) (lf 35395) (lf 35395)) (node (lf 29150791) (lf 15349981936654) (lf 29150791) (lf 29150791)) (node (lf 222127) (lf 11291507836948) (lf 222127) (lf 222127))) (node (node (lf 31319216805) (lf 24441804828) (lf 31319216805) (lf 31319216805)) (node (lf 6020685853485732934) (lf 32241653806) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17074802223) (lf 11291504691208) (lf 17074802223) (lf 17074802223)) (node (lf 199555) (lf 25543343160) (lf 199555) (lf 199555))))) (node (node (node (node (lf 83603) (lf 13425302336536) (lf 7329778860313636) (lf 83603)) (node (lf 6588487205) (lf 33053724) (lf 6588487205) (lf 6588487205)) (node (lf 21274185) (lf 27696602166) (lf 21274185) (lf 21274185)) (node (lf 29679185) (lf 7329775102217224) (lf 29679185) (lf 29679185))) (node (node (lf 37033092) (lf 26894700590) (lf 16240641863722) (lf 37033092)) (node (lf 8527424342803602) (lf 24469072926) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8670640303869078) (lf 15417623494710) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33484559065) (lf 25274947644) (lf 33484559065) (lf 33484559065))) (node (node (lf 5047131659050690568) (lf 27700010060) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8740697647) (lf 7472853348814888) (lf 8740697647) (lf 8740697647)) (node (lf 15491736379552) (lf 8740320487450702) (lf 15491736379552) (lf 15491736379552)) (node (lf 214297) (lf 16243334633534) (lf 214297) (lf 214297))) (node (node (lf 10280713976038404) (lf 28494047256) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 5876288089845695494) (lf 17072526508076) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 32407670473) (lf 14523475451942) (lf 32407670473) (lf 32407670473)) (node (lf 213327) (lf 6697145205284884) (lf 213327) (lf 213327)))) (node (node (node (lf 43330181) (lf 26222821404) (lf 6697284791723044) (lf 43330181)) (node (lf 8468586023) (lf 17067426214940) (lf 8468586023) (lf 8468586023)) (node (lf 16522794081480) (lf 50370624) (lf 16522794081480) (lf 16522794081480)) (node (lf 32408720081) (lf 6697281033626632) (lf 32408720081) (lf 32408720081))) (node (node (lf 27686409350) (lf 55674452) (lf 16241447170096) (lf 27686409350)) (node (lf 8739122729) (lf 13215365890078) (lf 8739122729) (lf 8739122729)) (node (lf 65389273) (lf 14593526638650) (lf 65389273) (lf 65389273)) (node (lf 65923773) (lf 15964967063588) (lf 65923773) (lf 65923773))) (node (node (lf 15481371) (lf 17072546181216) (lf 15481371) (lf 15481371)) (node (lf 17062194735) (lf 24441805868) (lf 17062194735) (lf 17062194735)) (node (lf 124651) (lf 29967849486) (lf 124651) (lf 124651)) (node (lf 204069) (lf 11703823127566) (lf 204069) (lf 204069))) (node (node (lf 86569) (lf 20434163736) (lf 86569) (lf 86569)) (node (lf 31327621831) (lf 12806265531438) (lf 31327621831) (lf 31327621831)) (node (lf 8741766846058664) (lf 25523158072) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 221531) (lf 16789606033444) (lf 221531) (lf 221531)))) (node (node (node (lf 52240007) (lf 13426109218846) (lf 6204154091426854) (lf 52240007)) (node (lf 5442533085787212814) (lf 16521157978140) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 6128983214411523140) (lf 62971980) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8813030826419378) (lf 8176261622958088) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40708755) (lf 16517144830006) (lf 16241715605554) (lf 40708755)) (node (lf 16524801587) (lf 8742238190362654) (lf 16524801587) (lf 16524801587)) (node (lf 113355) (lf 7473268886903872) (lf 113355) (lf 113355)) (node (lf 33354337) (lf 15965772369962) (lf 33354337) (lf 33354337))) (node (node (lf 10069198377858070) (lf 10878111464472) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17068593) (lf 12806265531436) (lf 17068593) (lf 17068593)) (node (lf 64344805) (lf 29980432446) (lf 64344805) (lf 64344805)) (node (lf 201017) (lf 12938336301070) (lf 201017) (lf 201017))) (node (node (lf 14103628297) (lf 14589757504540) (lf 14103628297) (lf 14103628297)) (node (lf 20747787) (lf 15418957791278) (lf 20747787) (lf 20747787)) (node (lf 121453) (lf 14312477335560) (lf 121453) (lf 121453)) (node (lf 209257) (lf 16790411339818) (lf 209257) (lf 209257)))) (node (node (node (lf 13764332424324) (lf 83500) (lf 8316453383075878) (lf 13764332424324)) (node (lf 29655601) (lf 41441310) (lf 29655601) (lf 29655601)) (node (lf 60951) (lf 62979184) (lf 60951) (lf 60951)) (node (lf 33353331) (lf 11702211990548) (lf 33353331) (lf 33353331))) (node (node (lf 14433815) (lf 14594341644352) (lf 8386962519522364) (lf 14433815)) (node (lf 25145726619) (lf 44079144) (lf 25145726619) (lf 25145726619)) (node (lf 59095765) (lf 26876614728) (lf 59095765) (lf 59095765)) (node (lf 208131) (lf 13080628067378) (lf 208131) (lf 208131))) (node (node (lf 30249665183) (lf 20434147352) (lf 30249665183) (lf 30249665183)) (node (lf 104131) (lf 14595394670636) (lf 104131) (lf 104131)) (node (lf 64869095) (lf 28361959444) (lf 64869095) (lf 64869095)) (node (lf 206149) (lf 21513662484) (lf 206149) (lf 206149))) (node (node (lf 15966585310372) (lf 28476200988) (lf 15966585310372) (lf 15966585310372)) (node (lf 6020685853350202382) (lf 16520352668718) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6597218146260130862) (lf 21510516744) (lf 6597218146260130862) (lf 6597218146260130862)) (node (lf 211867) (lf 13494292351036) (lf 211867) (lf 211867)))))) (node (node (node (node (node (lf 71301) (lf 203137) (lf 16243339876414) (lf 71301)) (node (lf 87595) (lf 23580) (lf 87595) (lf 87595)) (node (lf 8389164252632262) (lf 28487231534) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16524813913294) (lf 16789062871048) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 11279883) (lf 28496930860) (lf 6626779413372970) (lf 11279883)) (node (lf 63013041) (lf 14589757511710) (lf 63013041) (lf 63013041)) (node (lf 126681) (lf 12806283359286) (lf 126681) (lf 126681)) (node (lf 65400551) (lf 13488918398996) (lf 65400551) (lf 65400551))) (node (node (lf 41758355) (lf 17068653080640) (lf 8319479992864828) (lf 41758355)) (node (lf 8809175004828826) (lf 33330098216) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 65119) (lf 14595405686856) (lf 65119) (lf 65119)) (node (lf 206089) (lf 31712139320) (lf 206089) (lf 206089))) (node (node (lf 30115185310) (lf 14176633773080) (lf 30115185310) (lf 30115185310)) (node (lf 11428727301) (lf 32241653804) (lf 11428727301) (lf 11428727301)) (node (lf 60657319) (lf 22053692964) (lf 60657319) (lf 60657319)) (node (lf 213321) (lf 16239310198804) (lf 213321) (lf 213321)))) (node (node (node (lf 9703941) (lf 15419375140888) (lf 6696735035905060) (lf 9703941)) (node (lf 14645746219) (lf 38940) (lf 14645746219) (lf 14645746219)) (node (lf 21273161) (lf 47774774) (lf 21273161) (lf 21273161)) (node (lf 29678161) (lf 6696731277808648) (lf 29678161) (lf 29678161))) (node (node (lf 73231) (lf 32263430190) (lf 8175716430542890) (lf 73231)) (node (lf 5588619149531696150) (lf 27690310686) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 25473609) (lf 7472855764734010) (lf 25473609) (lf 25473609)) (node (lf 33484820696) (lf 31717398636) (lf 33484820696) (lf 33484820696))) (node (node (lf 29167530633) (lf 33317492771) (lf 29167530633) (lf 29167530633)) (node (lf 17062723127) (lf 22581647400) (lf 17062723127) (lf 17062723127)) (node (lf 58983) (lf 16521161662548) (lf 58983) (lf 58983)) (node (lf 215325) (lf 15970872643664) (lf 215325) (lf 215325))) (node (node (lf 7394316839) (lf 6556820569615384) (lf 7394316839) (lf 7394316839)) (node (lf 8106588688450694) (lf 47737902) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32407669449) (lf 15352405205034) (lf 32407669449) (lf 32407669449)) (node (lf 212309) (lf 7331838297147412) (lf 212309) (lf 212309)))) (node (node (node (lf 6033927) (lf 30115938332) (lf 16377276035108) (lf 6033927)) (node (lf 14911036943) (lf 15418957791260) (lf 14911036943) (lf 14911036943)) (node (lf 32271082184) (lf 33336389696) (lf 32271082184) (lf 32271082184)) (node (lf 16593399697584) (lf 16236078460936) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 21241353) (lf 62971939) (lf 8175717235849264) (lf 21241353)) (node (lf 8739115545) (lf 17063668127774) (lf 8739115545) (lf 8739115545)) (node (lf 47691) (lf 13769685110848) (lf 47691) (lf 47691)) (node (lf 62241469) (lf 22316871718) (lf 62241469) (lf 62241469))) (node (node (lf 49100435) (lf 32263437424) (lf 49100435) (lf 49100435)) (node (lf 25954184863) (lf 47737900) (lf 25954184863) (lf 25954184863)) (node (lf 8530729332999330) (lf 29973616676) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197931) (lf 16376747580430) (lf 197931) (lf 197931))) (node (node (lf 7663276583) (lf 14588963235864) (lf 7663276583) (lf 7663276583)) (node (lf 31325522569) (lf 13768878748718) (lf 31325522569) (lf 31325522569)) (node (lf 29152811) (lf 16385215880254) (lf 29152811) (lf 29152811)) (node (lf 217441) (lf 13079022697510) (lf 217441) (lf 217441)))) (node (node (node (lf 6558213) (lf 15419376713758) (lf 6697147621204006) (lf 6558213)) (node (lf 15179472429) (lf 30097850396) (lf 15179472429) (lf 15179472429)) (node (lf 7755433910044820) (lf 32266313806) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65399539) (lf 21512132622) (lf 65399539) (lf 65399539))) (node (node (lf 11416121877) (lf 13770116599866) (lf 13081949796408) (lf 11416121877)) (node (lf 5660817894048293914) (lf 12529507523624) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128715) (lf 8740318608402496) (lf 128715) (lf 128715)) (node (lf 31777377) (lf 23659049008) (lf 31777377) (lf 31777377))) (node (node (lf 25677872783) (lf 20413175832) (lf 25677872783) (lf 25677872783)) (node (lf 25953657505) (lf 15417615608876) (lf 25953657505) (lf 25953657505)) (node (lf 62245541) (lf 31733913708) (lf 62245541) (lf 62245541)) (node (lf 215355) (lf 8175712672446478) (lf 215355) (lf 215355))) (node (node (lf 23800925861) (lf 44060700) (lf 23800925861) (lf 23800925861)) (node (lf 14651005509) (lf 14183076237358) (lf 14651005509) (lf 14651005509)) (node (lf 32274502884) (lf 5780013451320328) (lf 32274502884) (lf 32274502884)) (node (lf 218023) (lf 16241460828208) (lf 218023) (lf 218023))))) (node (node (node (node (lf 71303) (lf 26212317208) (lf 16383194750032) (lf 71303)) (node (lf 5372024291182269986) (lf 26862443548) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8389164117101710) (lf 17074673999918) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32275025102) (lf 6625950216243208) (lf 32275025102) (lf 32275025102))) (node (node (lf 53287563) (lf 83502) (lf 8385998030921770) (lf 53287563)) (node (lf 10774259677545490) (lf 41442334) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108183) (lf 13768356040758) (lf 108183) (lf 108183)) (node (lf 17075645566134) (lf 16375136443412) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 48049799) (lf 14595423774792) (lf 8390123883911230) (lf 48049799)) (node (lf 8740173341) (lf 7050091124785192) (lf 8740173341) (lf 8740173341)) (node (lf 114335) (lf 15420836846668) (lf 114335) (lf 114335)) (node (lf 215313) (lf 13494287108156) (lf 215313) (lf 215313))) (node (node (lf 22051) (lf 20434148376) (lf 22051) (lf 22051)) (node (lf 28641168005) (lf 16520352668716) (lf 28641168005) (lf 28641168005)) (node (lf 16267907625) (lf 41985592) (lf 16267907625) (lf 16267907625)) (node (lf 211277) (lf 11289873106964) (lf 211277) (lf 211277)))) (node (node (node (lf 37032581) (lf 26213891100) (lf 6626778608066596) (lf 37032581)) (node (lf 14645746213) (lf 62971932) (lf 14645746213) (lf 14645746213)) (node (lf 25469513) (lf 27697650746) (lf 25469513) (lf 25469513)) (node (lf 29663793) (lf 6626774849970184) (lf 29663793) (lf 29663793))) (node (node (lf 20725263) (lf 48842298) (lf 8316591358901290) (lf 20725263)) (node (lf 33201942195) (lf 33327476766) (lf 33201942195) (lf 33201942195)) (node (lf 23368217) (lf 15418152491066) (lf 23368217) (lf 23368217)) (node (lf 33355323) (lf 11704359474212) (lf 33355323) (lf 33355323))) (node (node (lf 14863981684872) (lf 51182668) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471211567) (lf 8459665042096168) (lf 8471211567) (lf 8471211567)) (node (lf 120549) (lf 17072528093280) (lf 120549) (lf 120549)) (node (lf 210207) (lf 16798727596136) (lf 210207) (lf 210207))) (node (node (lf 31052354215) (lf 8457463871340568) (lf 31052354215) (lf 31052354215)) (node (lf 10890807817) (lf 38958) (lf 10890807817) (lf 10890807817)) (node (lf 33483510473) (lf 29976719408) (lf 33483510473) (lf 33483510473)) (node (lf 210263) (lf 22053679140) (lf 210263) (lf 210263)))) (node (node (node (lf 18632199) (lf 21918930974) (lf 8175715625236516) (lf 18632199)) (node (lf 8468059663) (lf 14183076237340) (lf 8468059663) (lf 8468059663)) (node (lf 109267) (lf 30117249096) (lf 109267) (lf 109267)) (node (lf 16593130201264) (lf 8175711867140104) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 36528200712) (lf 83582) (lf 8175854674803760) (lf 36528200712)) (node (lf 10985779033828392) (lf 14177451678750) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 42571) (lf 8458018995867712) (lf 42571) (lf 42571)) (node (lf 33616410812) (lf 16377552362534) (lf 33616410812) (lf 33616410812))) (node (node (lf 19524392072212) (lf 39860248) (lf 19524392072212) (lf 19524392072212)) (node (lf 25684438174) (lf 38956) (lf 25684438174) (lf 25684438174)) (node (lf 27576901) (lf 29976762416) (lf 27576901) (lf 27576901)) (node (lf 219437) (lf 6626088460504078) (lf 219437) (lf 219437))) (node (node (lf 14107824679) (lf 8742237385056280) (lf 14107824679) (lf 14107824679)) (node (lf 7614145052117128) (lf 15418152481838) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248651) (lf 11288820336648) (lf 62248651) (lf 62248651)) (node (lf 207203) (lf 22858985514) (lf 207203) (lf 207203)))) (node (node (node (lf 9808654857) (lf 26213940254) (lf 12941557526566) (lf 9808654857)) (node (lf 29647407) (lf 11566090571806) (lf 29647407) (lf 29647407)) (node (lf 45651) (lf 32267886676) (lf 45651) (lf 45651)) (node (lf 33484557013) (lf 12113723547662) (lf 33484557013) (lf 33484557013))) (node (node (lf 28494080658) (lf 15419384053818) (lf 16380497262648) (lf 28494080658)) (node (lf 25416263323) (lf 14591099690024) (lf 25416263323) (lf 25416263323)) (node (lf 113245) (lf 8742242753765440) (lf 113245) (lf 113245)) (node (lf 26405222015040) (lf 14317310222384) (lf 26405222015040) (lf 26405222015040))) (node (node (lf 7821947101064334) (lf 13764315338776) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25953919136) (lf 14593515615276) (lf 25953919136) (lf 25953919136)) (node (lf 118375) (lf 15347297571854) (lf 118375) (lf 118375)) (node (lf 209815) (lf 8598062579612686) (lf 209815) (lf 209815))) (node (node (lf 31319216807) (lf 17065010286620) (lf 31319216807) (lf 31319216807)) (node (lf 11688645606021700) (lf 26876612654) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 15195741743) (lf 6202638236395528) (lf 15195741743) (lf 15195741743)) (node (lf 209269) (lf 12943194355762) (lf 209269) (lf 209269))))) (node (node (node (node (lf 75403) (lf 26212325400) (lf 11429459545124) (lf 75403)) (node (lf 31451858058) (lf 30089960476) (lf 31451858058) (lf 31451858058)) (node (lf 21274189) (lf 25817546806) (lf 21274189) (lf 21274189)) (node (lf 15195757105) (lf 6203875186985992) (lf 15195757105) (lf 15195757105))) (node (node (lf 44906123) (lf 26221245486) (lf 12942094397482) (lf 44906123)) (node (lf 16655125669538) (lf 16513910201374) (lf 16655125669538) (lf 16655125669538)) (node (lf 126663) (lf 14592989767734) (lf 126663) (lf 126663)) (node (lf 16271069753) (lf 23664334896) (lf 16271069753) (lf 16271069753))) (node (node (lf 9855475836790792) (lf 17069305270339) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 50690747) (lf 8738940997632040) (lf 50690747) (lf 50690747)) (node (lf 30257029793) (lf 32245342284) (lf 30257029793) (lf 30257029793)) (node (lf 212243) (lf 16380505152572) (lf 212243) (lf 212243))) (node (node (lf 87715) (lf 26883428376) (lf 87715) (lf 87715)) (node (lf 15696546595972) (lf 16521157978156) (lf 15696546595972) (lf 15696546595972)) (node (lf 6489413298765205544) (lf 29973573668) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 218445) (lf 6696732888421396) (lf 218445) (lf 218445)))) (node (node (node (lf 39131781) (lf 24470383644) (lf 8315628480913444) (lf 39131781)) (node (lf 8468586027) (lf 14592978742300) (lf 8468586027) (lf 8468586027)) (node (lf 32401366729) (lf 33334816826) (lf 32401366729) (lf 32401366729)) (node (lf 32409244369) (lf 8315624722817032) (lf 32409244369) (lf 32409244369))) (node (node (lf 27824823943) (lf 83532) (lf 6697286402335792) (lf 27824823943)) (node (lf 16930540709014) (lf 12528184224798) (lf 16930540709014) (lf 16930540709014)) (node (lf 65385173) (lf 7895892866672698) (lf 65385173) (lf 65385173)) (node (lf 65922747) (lf 12941310064676) (lf 65922747) (lf 65922747))) (node (node (lf 8141339) (lf 28505341012) (lf 8141339) (lf 8141339)) (node (lf 17062196783) (lf 16515256082472) (lf 17062196783) (lf 17062196783)) (node (lf 120551) (lf 14527762571272) (lf 120551) (lf 120551)) (node (lf 218399) (lf 6695220254615566) (lf 218399) (lf 218399))) (node (node (lf 15828072088710) (lf 13764329508888) (lf 15828072088710) (lf 15828072088710)) (node (lf 5911824443228325896) (lf 62971950) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8742248285587656) (lf 16385212210224) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 210267) (lf 15964972306468) (lf 210267) (lf 210267)))) (node (node (node (lf 52236935) (lf 51199006) (lf 8316590553594916) (lf 52236935)) (node (lf 14914706983) (lf 33069084) (lf 14914706983) (lf 14914706983)) (node (lf 109141) (lf 54041676) (lf 109141) (lf 109141)) (node (lf 65924851) (lf 8386955540200456) (lf 65924851) (lf 65924851))) (node (node (lf 13380115) (lf 26220206134) (lf 8177091625394224) (lf 13380115)) (node (lf 16525326907) (lf 8459663699918878) (lf 16525326907) (lf 16525326907)) (node (lf 6237280849675981850) (lf 16518473619520) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33349183) (lf 12942115371050) (lf 33349183) (lf 33349183))) (node (node (lf 19528695167508) (lf 21246262296) (lf 19528695167508) (lf 19528695167508)) (node (lf 8740172337) (lf 62971948) (lf 8740172337) (lf 8740172337)) (node (lf 30722629) (lf 28369295420) (lf 30722629) (lf 30722629)) (node (lf 197939) (lf 6626775655276558) (lf 197939) (lf 197939))) (node (node (lf 14105727525) (lf 21218475036) (lf 14105727525) (lf 14105727525)) (node (lf 8177645701662856) (lf 13769684058158) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772907) (lf 12938087790600) (lf 62772907) (lf 62772907)) (node (lf 202089) (lf 15965777612842) (lf 202089) (lf 202089)))) (node (node (node (lf 27017941637) (lf 13770111881256) (lf 6697972254930982) (lf 27017941637)) (node (lf 29647405) (lf 7470652983365662) (lf 29647405) (lf 29647405)) (node (lf 42519) (lf 33344778336) (lf 42519) (lf 42519)) (node (lf 31780467) (lf 16236892182542) (lf 31780467) (lf 31780467))) (node (node (lf 6565395) (lf 13770118172736) (lf 6909218880781372) (lf 6565395)) (node (lf 25684698779) (lf 25008567336) (lf 25684698779) (lf 25684698779)) (node (lf 24422989) (lf 15420031539272) (lf 24422989) (lf 24422989)) (node (lf 199555) (lf 16791211403312) (lf 199555) (lf 199555))) (node (node (lf 7824008685366414) (lf 15413589071896) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 36419) (lf 24997557292) (lf 36419) (lf 36419)) (node (lf 29150759) (lf 15352397864974) (lf 29150759) (lf 29150759)) (node (lf 198981) (lf 11703824700436) (lf 198981) (lf 198981))) (node (node (lf 31317117577) (lf 26862442524) (lf 31317117577) (lf 31317117577)) (node (lf 6020121941324106766) (lf 33317492782) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17074789935) (lf 11428943645704) (lf 17074789935) (lf 17074789935)) (node (lf 201607) (lf 31180509240) (lf 201607) (lf 201607))))) (node (node (node (node (lf 99987) (lf 13426107645976) (lf 8174203796737060) (lf 99987)) (node (lf 8200149547) (lf 47737884) (lf 8200149547) (lf 8200149547)) (node (lf 25469519) (lf 28501911606) (lf 25469519) (lf 25469519)) (node (lf 29679153) (lf 8174200038640648) (lf 29679153) (lf 29679153))) (node (node (lf 37033092) (lf 51157038) (lf 16378081341482) (lf 37033092)) (node (lf 93751) (lf 25005945886) (lf 93751) (lf 93751)) (node (lf 111193) (lf 17066890948662) (lf 111193) (lf 111193)) (node (lf 17144231350488) (lf 25543383102) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857679021583368) (lf 28496930892) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8740697631) (lf 7895065817026600) (lf 8740697631) (lf 8740697631)) (node (lf 15491735330976) (lf 14596210993230) (lf 15491735330976) (lf 15491735330976)) (node (lf 217369) (lf 16380773588030) (lf 217369) (lf 217369))) (node (node (lf 22591915140) (lf 30104666136) (lf 22591915140) (lf 22591915140)) (node (lf 54366919) (lf 30097850412) (lf 54366919) (lf 54366919)) (node (lf 32407670441) (lf 15348109172774) (lf 32407670441) (lf 32407670441)) (node (lf 215375) (lf 8385995078131732) (lf 215375) (lf 215375)))) (node (node (node (lf 51718789) (lf 26894700572) (lf 12941289091108) (lf 51718789)) (node (lf 6589009423) (lf 24997557276) (lf 6589009423) (lf 6589009423)) (node (lf 30119664840) (lf 27699223616) (lf 30119664840) (lf 30119664840)) (node (lf 32408720049) (lf 7330599735944200) (lf 32408720049) (lf 32408720049))) (node (node (lf 27690344074) (lf 58769443) (lf 16378886647856) (lf 27690344074)) (node (lf 8739122713) (lf 8738939655454750) (lf 8739122713) (lf 8739122713)) (node (lf 59093657) (lf 15418160365626) (lf 59093657) (lf 59093657)) (node (lf 65919677) (lf 16239844972580) (lf 65919677) (lf 65919677))) (node (node (lf 15482395) (lf 30107565152) (lf 15482395) (lf 15482395)) (node (lf 17062194719) (lf 27669322796) (lf 17062194719) (lf 17062194719)) (node (lf 120515) (lf 28358809620) (lf 120515) (lf 120515)) (node (lf 208165) (lf 12116139991054) (lf 208165) (lf 208165))) (node (node (lf 6587436581) (lf 7473263518194712) (lf 6587436581) (lf 6587436581)) (node (lf 28104298121) (lf 13768341875758) (lf 28104298121) (lf 28104298121)) (node (lf 120427) (lf 28369779768) (lf 120427) (lf 120427)) (node (lf 207763) (lf 11704633152550) (lf 207763) (lf 207763)))) (node (node (node (lf 43855495) (lf 13770109259806) (lf 11704605889574) (lf 43855495)) (node (lf 5444222897855681550) (lf 17070915889180) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 6128138514200037396) (lf 65073228) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125557) (lf 8177086256685064) (lf 125557) (lf 125557))) (node (node (lf 47000211) (lf 16518894641206) (lf 6697973865543730) (lf 47000211)) (node (lf 8471209515) (lf 16513913905182) (lf 8471209515) (lf 8471209515)) (node (lf 128733) (lf 8739906291539008) (lf 128733) (lf 128733)) (node (lf 33354305) (lf 16240650278954) (lf 33354305) (lf 33354305))) (node (node (lf 10069198377858062) (lf 22588444696) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 11263474171670576) (lf 13768341875756) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 61196997) (lf 26343417412) (lf 61196997) (lf 61196997)) (node (lf 202041) (lf 13075775778830) (lf 202041) (lf 202041))) (node (node (lf 7663276553) (lf 15414394371100) (lf 7663276553) (lf 7663276553)) (node (lf 61710027) (lf 16518473613358) (lf 61710027) (lf 61710027)) (node (lf 15195216429) (lf 15961744789512) (lf 15195216429) (lf 15195216429)) (node (lf 200045) (lf 23664291888) (lf 200045) (lf 200045)))) (node (node (node (lf 13766479907972) (lf 99884) (lf 8386822127777830) (lf 13766479907972)) (node (lf 5480322201191733288) (lf 12528165345310) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 6165082517612825622) (lf 65076344) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31254071) (lf 12114528854036) (lf 31254071) (lf 31254071))) (node (node (lf 40185491) (lf 14594751899712) (lf 8387374836385852) (lf 40185491)) (node (lf 33737762475) (lf 27692932136) (lf 33737762475) (lf 33737762475)) (node (lf 115421) (lf 7473269960645704) (lf 115421) (lf 115421)) (node (lf 209815) (lf 25269663800) (lf 209815) (lf 209815))) (node (node (lf 30249665177) (lf 39869464) (lf 30249665177) (lf 30249665177)) (node (lf 100933) (lf 16519547359276) (lf 100933) (lf 100933)) (node (lf 61197991) (lf 21513682452) (lf 61197991) (lf 61197991)) (node (lf 209221) (lf 12940775290900) (lf 209221) (lf 209221))) (node (node (lf 8174891678910600) (lf 30089959452) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28105873039) (lf 17070110579758) (lf 28105873039) (lf 28105873039)) (node (lf 6597710796860988462) (lf 12940772145160) (lf 6597710796860988462) (lf 6597710796860988462)) (node (lf 213375) (lf 14318926078012) (lf 213375) (lf 213375)))))) (node (node (node (node (node (lf 75397) (lf 205185) (lf 16380778830910) (lf 75397)) (node (lf 7931189803) (lf 24441805852) (lf 7931189803) (lf 7931189803)) (node (lf 7825252091006094) (lf 16522768597038) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32275027174) (lf 5851894024521736) (lf 32275027174) (lf 32275027174))) (node (node (lf 37558923) (lf 28505319468) (lf 6697148158074922) (lf 37558923)) (node (lf 32262677160) (lf 16513910200350) (lf 32262677160) (lf 32262677160)) (node (lf 111255) (lf 13218587115574) (lf 111255) (lf 111255)) (node (lf 65400503) (lf 14313552125972) (lf 65400503) (lf 65400503))) (node (node (lf 48049811) (lf 26222853184) (lf 8389848737566780) (lf 48049811)) (node (lf 8809037429298330) (lf 44104744) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 48671) (lf 8459669337063496) (lf 48671) (lf 48671)) (node (lf 208137) (lf 31980575800) (lf 208137) (lf 208137))) (node (node (lf 30115185304) (lf 14588952206360) (lf 30115185304) (lf 30115185304)) (node (lf 5840188786643076100) (lf 33317492780) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8671741968485542) (lf 22053699108) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 214345) (lf 16376749153300) (lf 214345) (lf 214345)))) (node (node (node (lf 18092549) (lf 16518886776856) (lf 8174478674646052) (lf 18092549)) (node (lf 8200149541) (lf 54041628) (lf 8200149541) (lf 8200149541)) (node (lf 25469517) (lf 25818595386) (lf 25469517) (lf 25469517)) (node (lf 29678129) (lf 7330049980126216) (lf 29678129) (lf 29678129))) (node (node (lf 20717067) (lf 42794030) (lf 8316453919946794) (lf 20717067)) (node (lf 5588619561984085014) (lf 28495620126) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31769177) (lf 8739493169369146) (lf 31769177) (lf 31769177)) (node (lf 33484296408) (lf 31985834094) (lf 33484296408) (lf 33484296408))) (node (node (lf 11015690987656) (lf 33317492803) (lf 11015690987656) (lf 11015690987656)) (node (lf 8740691487) (lf 7473265665678376) (lf 8740691487) (lf 8740691487)) (node (lf 58915) (lf 17070917480532) (lf 58915) (lf 58915)) (node (lf 217373) (lf 16245750552656) (lf 217373) (lf 217373))) (node (node (lf 13838868007) (lf 7049676660438040) (lf 13838868007) (lf 13838868007)) (node (lf 102985) (lf 48788526) (lf 102985) (lf 102985)) (node (lf 32407669417) (lf 16385210637354) (lf 32407669417) (lf 32407669417)) (node (lf 214357) (lf 11429486808100) (lf 214357) (lf 214357)))) (node (node (node (lf 10228231) (lf 32263430172) (lf 6697971986495524) (lf 10228231)) (node (lf 8468059687) (lf 16518473613340) (lf 8468059687) (lf 8468059687)) (node (lf 43603) (lf 50396224) (lf 43603) (lf 43603)) (node (lf 8495820645179568) (lf 6697968228399112) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 21258767) (lf 62971971) (lf 8316454725253168) (lf 21258767)) (node (lf 16257413673) (lf 21239470110) (lf 16257413673) (lf 16257413673)) (node (lf 63069) (lf 7261750335934528) (lf 63069) (lf 63069)) (node (lf 33618516188) (lf 12941578500134) (lf 33618516188) (lf 33618516188))) (node (node (lf 49100427) (lf 33337179256) (lf 49100427) (lf 49100427)) (node (lf 25684700831) (lf 48788524) (lf 25684700831) (lf 25684700831)) (node (lf 117349) (lf 28364576810) (lf 117349) (lf 117349)) (node (lf 199979) (lf 6625951021549582) (lf 199979) (lf 199979))) (node (node (lf 6587436553) (lf 8459662894612504) (lf 6587436553) (lf 6587436553)) (node (lf 31327621769) (lf 24984450094) (lf 31327621769) (lf 31327621769)) (node (lf 28087851) (lf 16385220598864) (lf 28087851) (lf 28087851)) (node (lf 220075) (lf 16377557605414) (lf 220075) (lf 220075)))) (node (node (node (lf 10760713) (lf 16518888349726) (lf 7330466323521574) (lf 10760713)) (node (lf 8737021481) (lf 17074673999900) (lf 8737021481) (lf 8737021481)) (node (lf 8600134121530516) (lf 33340059726) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349909) (lf 11289089820686) (lf 64349909) (lf 64349909))) (node (node (lf 28628560517) (lf 26221254714) (lf 14318905096248) (lf 28628560517)) (node (lf 5660817894048289818) (lf 12804386479144) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 104091) (lf 8459668263321664) (lf 104091) (lf 104091)) (node (lf 31777345) (lf 12942920677424) (lf 31777345) (lf 31777345))) (node (node (lf 25677346455) (lf 39868440) (lf 25677346455) (lf 25677346455)) (node (lf 25953925296) (lf 17066889341996) (lf 25953925296) (lf 25953925296)) (node (lf 64342725) (lf 32002349166) (lf 64342725) (lf 64342725)) (node (lf 217403) (lf 8386818906552334) (lf 217403) (lf 217403))) (node (node (lf 22726658697) (lf 13216704909340) (lf 22726658697) (lf 22726658697)) (node (lf 11687544482993220) (lf 14595394670638) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 122479) (lf 6202225919532040) (lf 122479) (lf 122479)) (node (lf 199029) (lf 16378899782704) (lf 199029) (lf 199029))))) (node (node (node (node (lf 75399) (lf 13421544225816) (lf 16798732839016) (lf 75399)) (node (lf 5372023466279846922) (lf 19946524) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 107089) (lf 32245342254) (lf 107089) (lf 107089)) (node (lf 32139496654) (lf 8174062599686152) (lf 32139496654) (lf 32139496654))) (node (node (lf 40705675) (lf 99886) (lf 8597104265027626) (lf 40705675)) (node (lf 25146779283) (lf 12528165346334) (lf 25146779283) (lf 25146779283)) (node (lf 114375) (lf 24460695606) (lf 114375) (lf 114375)) (node (lf 127609) (lf 22053722148) (lf 127609) (lf 127609))) (node (node (lf 78361) (lf 15420057501768) (lf 8601230118017086) (lf 78361)) (node (lf 8202770973) (lf 7472303592996904) (lf 8202770973) (lf 8202770973)) (node (lf 115297) (lf 16520352668748) (lf 115297) (lf 115297)) (node (lf 216337) (lf 14318920835132) (lf 216337) (lf 216337))) (node (node (lf 26147) (lf 24467500056) (lf 26147) (lf 26147)) (node (lf 15696547384002) (lf 17070110579756) (lf 15696547384002) (lf 15696547384002)) (node (lf 6489413298765219880) (lf 25543353918) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 212301) (lf 6203876797598740) (lf 212301) (lf 212301)))) (node (node (node (lf 39129733) (lf 26216517660) (lf 6697147352768548) (lf 39129733)) (node (lf 10559441249522724) (lf 65073180) (lf 10559441249522724) (lf 10559441249522724)) (node (lf 29663817) (lf 28502960186) (lf 29663817) (lf 29663817)) (node (lf 32409246441) (lf 6697143594672136) (lf 32409246441) (lf 32409246441))) (node (node (lf 20733455) (lf 51213370) (lf 8598066337709098) (lf 20733455)) (node (lf 24608853655) (lf 41483294) (lf 24608853655) (lf 24608853655)) (node (lf 31765017) (lf 17067426224186) (lf 31765017) (lf 31765017)) (node (lf 128755) (lf 12116676337700) (lf 128755) (lf 128755))) (node (node (lf 14864921996424) (lf 15420862808142) (lf 14864921996424) (lf 14864921996424)) (node (lf 8471211551) (lf 8741140020903976) (lf 8471211551) (lf 8471211551)) (node (lf 124645) (lf 17074675576944) (lf 124645) (lf 124645)) (node (lf 213279) (lf 16386947603564) (lf 213279) (lf 213279))) (node (node (lf 31052353159) (lf 7472851201331224) (lf 31052353159) (lf 31052353159)) (node (lf 14112033289) (lf 54041646) (lf 14112033289) (lf 14112033289)) (node (lf 33483510441) (lf 14525357128752) (lf 33483510441) (lf 33483510441)) (node (lf 214359) (lf 12941315307556) (lf 214359) (lf 214359)))) (node (node (node (lf 37556871) (lf 26213898270) (lf 8316453114640420) (lf 37556871)) (node (lf 14914706987) (lf 14595394670620) (lf 14914706987) (lf 14914706987)) (node (lf 108227) (lf 32264740936) (lf 108227) (lf 108227)) (node (lf 30729779) (lf 8316449356544008) (lf 30729779) (lf 30729779))) (node (node (lf 36528218126) (lf 99966) (lf 8316592164207664) (lf 36528218126)) (node (lf 5624718865320136728) (lf 8458839066191902) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 63051) (lf 13769698218048) (lf 63051) (lf 63051)) (node (lf 17212680288444) (lf 12117481644074) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 19528687039508) (lf 13764315330584) (lf 19528687039508) (lf 19528687039508)) (node (lf 98881) (lf 54041644) (lf 98881) (lf 98881)) (node (lf 27576869) (lf 36742712) (lf 27576869) (lf 27576869)) (node (lf 213295) (lf 6696457205206030) (lf 213295) (lf 213295))) (node (node (lf 14103629321) (lf 16513108598808) (lf 14103629321) (lf 14103629321)) (node (lf 8177095005538440) (lf 16517668303918) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248619) (lf 11701137200136) (lf 62248619) (lf 62248619)) (node (lf 209251) (lf 12942120613930) (lf 209251) (lf 209251)))) (node (node (node (lf 4758337233296296964) (lf 13424769657896) (lf 13078997004326) (lf 4758337233296296964)) (node (lf 8737020457) (lf 22590017566) (lf 8737020457) (lf 8737020457)) (node (lf 45639) (lf 33341632596) (lf 45639) (lf 45639)) (node (lf 64342741) (lf 19095646222) (lf 64342741) (lf 64342741))) (node (node (lf 28493292676) (lf 16518895689786) (lf 13494536666168) (lf 28493292676)) (node (lf 25416259227) (lf 15415736556584) (lf 25416259227) (lf 25416259227)) (node (lf 25475669) (lf 16518477307968) (lf 25475669) (lf 25475669)) (node (lf 13519473671716928) (lf 15966577676336) (lf 13519473671716928) (lf 13519473671716928))) (node (node (lf 7824008820896918) (lf 20421040152) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25953394848) (lf 15418152481836) (lf 25953394848) (lf 25953394848)) (node (lf 29151847) (lf 15348102881294) (lf 29151847) (lf 29151847)) (node (lf 211265) (lf 7331837491841038) (lf 211265) (lf 211265))) (node (node (lf 31317118601) (lf 22581628956) (lf 31317118601) (lf 31317118601)) (node (lf 106063) (lf 27669338158) (lf 106063) (lf 106063)) (node (lf 17074804303) (lf 6695219449309192) (lf 17074804303) (lf 17074804303)) (node (lf 203659) (lf 13080633310258) (lf 203659) (lf 203659))))) (node (node (node (node (lf 83595) (lf 51195928) (lf 6626091413294116) (lf 83595)) (node (lf 16105366963338) (lf 32241638428) (lf 16105366963338) (lf 16105366963338)) (node (lf 13040393801) (lf 26891292726) (lf 13040393801) (lf 13040393801)) (node (lf 29679209) (lf 6626087655197704) (lf 29679209) (lf 29679209))) (node (node (lf 53302923) (lf 25812566062) (lf 13079533875242) (lf 53302923)) (node (lf 16654588003474) (lf 17063668112414) (lf 16654588003474) (lf 16654588003474)) (node (lf 102039) (lf 8459666921144374) (lf 102039) (lf 102039)) (node (lf 31773241) (lf 23932770354) (lf 31773241) (lf 31773241))) (node (node (lf 9857674860046344) (lf 17069324955720) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50428602) (lf 13216721174568) (lf 50428602) (lf 50428602)) (node (lf 15491736383696) (lf 33319088204) (lf 15491736383696) (lf 15491736383696)) (node (lf 211225) (lf 16792822016060) (lf 211225) (lf 211225))) (node (node (lf 91811) (lf 39884824) (lf 91811) (lf 91811)) (node (lf 101959) (lf 28487231532) (lf 101959) (lf 101959)) (node (lf 6489413298764681256) (lf 14525353983012) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 221517) (lf 12114506833940) (lf 221517) (lf 221517)))) (node (node (node (lf 43326085) (lf 26220194844) (lf 8385997225615396) (lf 43326085)) (node (lf 6589011471) (lf 17066889341980) (lf 6589011471) (lf 6589011471)) (node (lf 32405562063) (lf 48823354) (lf 32405562063) (lf 32405562063)) (node (lf 32409244337) (lf 8385993467518984) (lf 32409244337) (lf 32409244337))) (node (node (lf 21243958406) (lf 99916) (lf 12942899703856) (lf 21243958406)) (node (lf 16929599868054) (lf 7471889933956126) (lf 16929599868054) (lf 16929599868054)) (node (lf 56994457) (lf 8458842824288314) (lf 56994457) (lf 56994457)) (node (lf 65918651) (lf 13078749019172) (lf 65918651) (lf 65918651))) (node (node (lf 7616019) (lf 16522781974624) (lf 7616019) (lf 7616019)) (node (lf 17062196767) (lf 17065011900456) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 15352396292104) (lf 124647) (lf 124647)) (node (lf 220447) (lf 11291506264078) (lf 220447) (lf 220447))) (node (node (lf 8104935117636742) (lf 15413589088280) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5912387943877872648) (lf 65073198) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8742248285587624) (lf 16795918460976) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 212315) (lf 16239850215460) (lf 212315) (lf 212315)))) (node (node (node (lf 39657095) (lf 12528863702046) (lf 8386959298296868) (lf 39657095)) (node (lf 14910508559) (lf 17070110579740) (lf 14910508559) (lf 14910508559)) (node (lf 11967695381) (lf 55617612) (lf 11967695381) (lf 11967695381)) (node (lf 64874163) (lf 8598061774306312) (lf 64874163) (lf 64874163))) (node (node (lf 13383187) (lf 14594749278262) (lf 8390122004863024) (lf 13383187)) (node (lf 8202774059) (lf 8741138678726686) (lf 8202774059) (lf 8202774059)) (node (lf 114397) (lf 17068231530560) (lf 114397) (lf 114397)) (node (lf 6885977045520137278) (lf 13079554325546) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 81439) (lf 7469964983286808) (lf 81439) (lf 81439)) (node (lf 17070649) (lf 65073196) (lf 17070649) (lf 17070649)) (node (lf 30722597) (lf 29979908156) (lf 30722597) (lf 30722597)) (node (lf 210231) (lf 6697144399978510) (lf 210231) (lf 210231))) (node (node (lf 7661177353) (lf 41434140) (lf 7661177353) (lf 7661177353)) (node (lf 104011) (lf 25789759534) (lf 104011) (lf 104011)) (node (lf 65918635) (lf 13075526745096) (lf 65918635) (lf 65918635)) (node (lf 204137) (lf 16240655521834) (lf 204137) (lf 204137)))) (node (node (node (lf 27022144137) (lf 15419379335208) (lf 7331290957248550) (lf 27022144137)) (node (lf 17064489) (lf 8737290388000798) (lf 17064489) (lf 17064489)) (node (lf 60999) (lf 58784864) (lf 60999) (lf 60999)) (node (lf 33354359) (lf 16374331137038) (lf 33354359) (lf 33354359))) (node (node (lf 8139287) (lf 25812572224) (lf 8175856285416508) (lf 8139287)) (node (lf 25684694683) (lf 25813876776) (lf 25684694683) (lf 25684694683)) (node (lf 24422941) (lf 16519547361352) (lf 24422941) (lf 24422941)) (node (lf 201607) (lf 23927484466) (lf 201607) (lf 201607))) (node (node (lf 25946308249) (lf 16513104893976) (lf 25946308249) (lf 25946308249)) (node (lf 101059) (lf 26863505452) (lf 101059) (lf 101059)) (node (lf 27037223) (lf 15972886433806) (lf 27037223) (lf 27037223)) (node (lf 200005) (lf 12116141563924) (lf 200005) (lf 200005))) (node (node (lf 31319216777) (lf 19945500) (lf 31319216777) (lf 31319216777)) (node (lf 6020685853485732878) (lf 33069102) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6597710796861000782) (lf 11703821554696) (lf 6597710796861000782) (lf 6597710796861000782)) (node (lf 213919) (lf 31717382200) (lf 213919) (lf 213919))))) (node (node (node (node (lf 6836920372497540) (lf 13770107686936) (lf 6204153822991396) (lf 6836920372497540)) (node (lf 14642600491) (lf 48788508) (lf 14642600491) (lf 14642600491)) (node (lf 29663823) (lf 30112530486) (lf 29663823) (lf 29663823)) (node (lf 29678185) (lf 8314937528044552) (lf 29678185) (lf 29678185))) (node (node (lf 72330) (lf 28505319470) (lf 16790399774762) (lf 72330)) (node (lf 7664854567) (lf 25811255326) (lf 7664854567) (lf 7664854567)) (node (lf 25473621) (lf 13219123986490) (lf 25473621) (lf 25473621)) (node (lf 33484826856) (lf 26348689476) (lf 33484826856) (lf 33484826856))) (node (node (lf 9857679021582344) (lf 28505319500) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 17062723131) (lf 13766476992552) (lf 17062723131) (lf 17062723131)) (node (lf 52837) (lf 8459670142369870) (lf 52837) (lf 52837)) (node (lf 220441) (lf 16793090451518) (lf 220441) (lf 220441))) (node (node (lf 30645766818) (lf 32252157976) (lf 30645766818) (lf 30645766818)) (node (lf 60658375) (lf 17074673999916) (lf 60658375) (lf 60658375)) (node (lf 33481412297) (lf 15349988228134) (lf 33481412297) (lf 33481412297)) (node (lf 216399) (lf 6697282644239380) (lf 216399) (lf 216399)))) (node (node (node (lf 51726981) (lf 51157020) (lf 13078728568868) (lf 51726981)) (node (lf 14911036967) (lf 13769684058140) (lf 14911036967) (lf 14911036967)) (node (lf 32267148488) (lf 28504533056) (lf 32267148488) (lf 32267148488)) (node (lf 32408707761) (lf 12937530994696) (lf 32408707761) (lf 32408707761))) (node (node (lf 27690344070) (lf 58803808) (lf 6697973597108272) (lf 27690344070)) (node (lf 7664849433) (lf 13215378997278) (lf 7664849433) (lf 7664849433)) (node (lf 65385161) (lf 8742241948459066) (lf 65385161) (lf 65385161)) (node (lf 64346845) (lf 16377283927076) (lf 64346845) (lf 64346845))) (node (node (lf 41760403) (lf 30115953760) (lf 41760403) (lf 41760403)) (node (lf 17062190623) (lf 28476202028) (lf 17062190623) (lf 17062190623)) (node (lf 120483) (lf 42014803) (lf 120483) (lf 120483)) (node (lf 197927) (lf 12940773718030) (lf 197927) (lf 197927))) (node (node (lf 7661178405) (lf 14176646372376) (lf 7661178405) (lf 7661178405)) (node (lf 31325523593) (lf 14592978742318) (lf 31325523593) (lf 31325523593)) (node (lf 29153899) (lf 29980392504) (lf 29153899) (lf 29153899)) (node (lf 211297) (lf 12116950016038) (lf 211297) (lf 211297)))) (node (node (node (lf 52252295) (lf 26213914654) (lf 6626366559638566) (lf 52252295)) (node (lf 5444222897720151054) (lf 28487231516) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 6128983214411523092) (lf 64588) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 25579782202468) (lf 8317823746088968) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 47003283) (lf 26220231734) (lf 8175717504284722) (lf 47003283)) (node (lf 16525325867) (lf 17063669723166) (lf 16525325867) (lf 16525325867)) (node (lf 113307) (lf 14182015081536) (lf 113307) (lf 113307)) (node (lf 33350241) (lf 16378089233450) (lf 33350241) (lf 33350241))) (node (node (lf 10069198377856014) (lf 11565293129752) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25954187953) (lf 24447577132) (lf 25954187953) (lf 25954187953)) (node (lf 61196965) (lf 28371392580) (lf 61196965) (lf 61196965)) (node (lf 205113) (lf 14312731078670) (lf 205113) (lf 205113))) (node (node (lf 14107828777) (lf 17063668104220) (lf 14107828777) (lf 14107828777)) (node (lf 54367883) (lf 17068231524398) (lf 54367883) (lf 54367883)) (node (lf 12814822679300172) (lf 16236622698504) (lf 12814822679300172) (lf 12814822679300172)) (node (lf 197999) (lf 12942925920304) (lf 197999) (lf 197999)))) (node (node (node (lf 7048439726935172) (lf 24470383660) (lf 6909215927991334) (lf 7048439726935172)) (node (lf 32397157033) (lf 13765120645150) (lf 32397157033) (lf 32397157033)) (node (lf 111315) (lf 7049680686969910) (lf 111315) (lf 111315)) (node (lf 33353319) (lf 19900952596) (lf 33353319) (lf 33353319))) (node (node (lf 41759383) (lf 15419385626688) (lf 8177093236006972) (lf 41759383)) (node (lf 6697975103968410) (lf 28498241576) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113365) (lf 8458432386473032) (lf 113365) (lf 113365)) (node (lf 222127) (lf 25538100280) (lf 222127) (lf 222127))) (node (node (lf 25812090008) (lf 12802238995480) (lf 25812090008) (lf 25812090008)) (node (lf 11428729413) (lf 17069305270316) (lf 11428729413) (lf 11428729413)) (node (lf 62770887) (lf 29972572180) (lf 62770887) (lf 62770887)) (node (lf 206151) (lf 13078214245396) (lf 206151) (lf 206151))) (node (node (lf 15965644998792) (lf 32241637404) (lf 15965644998792) (lf 15965644998792)) (node (lf 32132931215) (lf 27681922094) (lf 32132931215) (lf 32132931215)) (node (lf 6597710796859939886) (lf 13490527963144) (lf 6597710796859939886) (lf 6597710796859939886)) (node (lf 217471) (lf 15968193531964) (lf 217471) (lf 217471)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ece35238c634709a81ee8d182b5041c60208c4103040800604163af27e8d958eac1ca8d8c88e8d863a726182558e8cff63df639f39682b58e6ca1a1a2a39708582dd8d6c9868d6639328682f28d36383284a3818dbc946223a36d8e3cd0e8e2c97e2d68d493fccff63fc63871a38216891638325a89f628c637f284a3658deca0e18e827a0ad63770349b953d2cf4a8dccfee3c2635f261a35d3d3cfe23d3636f22f82328dacf4a3fb8e318d9c9768d3636322f8f4e3f88e4a0a8635f0bb81fe095635b08182558d5ccca3348a8939acf8e39a63533fb8e458d3c9fa28c634b09aa24a8d1c2a28d0ce5a3fd8e418cfc96a350633b2548a218cdc2820b762bf045a2bd8cccb0a2c189358cbcbaa303441b0c98b0a106632b29f8a6a02983698c9c06a05063232ac8b6d8c6cab22f262e70caa2e58c0cdaa30b8bf18b9c11610b62d72bea2d58a9cd2e2c762a32c08c0d88bc12a27541472b08d9504fc13e0028145730c97e24d5cbf2618259729cb022eaa2e60dc5c832e7842571ec32e8c05c632be83da8c35c4f06e85270cb852514cc32e14c5c0327d88cd69ac12210a4fdb04681413bdcf7a3bd4fd757b95ea18693c93eac1168a94dfb2bd8a89323cfc23f58cbd2a3c6e622c8711230c96624d441b02f836d105c07a23043478a89c823239c4e69a8a8e71883221068b822e29cbe7308aca2c08346001837259c841611a968e72986821ad9691353cdfa3f64d3f34f890a353441b2a39c621069ca63239c4e11aa22d106c41a7259c822a39c621ad9a6a70096911aacfde3ea45530a3828a00f441b2a39c628a89c821aa86123239c4e69a83225a4841a71e85ae5a385fe1a0a31a59c441b2a39c6272086aa3239c4e0c69a6a1549ca611a85a610645538a88c8e7139a6a2a39c620c89672154a31b11c846e7309bd62c0a2d702c8371189cabe72c441b18984198b0ca7630362a33238a8e8a8a22f69a967170dcb922f24de73798001700c6c27005a6f02c842a29a8371323da6a8b58a8e0c89a6e70d83d28b0842a2e78baa88b8c8d8b0c1166ed5a6f69a8a8e71883228b09671323cc8e5aa42d70b5816d69aca8e718832269a9c9610e84566ed9c4e72f81168bc5a6b2a39c628c69bb601b9a6a69b81428c7cd8a35e81193f4cfd23fa8fa5889c322889631b72f843e6ed9c4e3aac06e8a64e3f3f98ea937fc23a368cdfe38f4d9336489ba36863173bc8e8b3f08fd5189ce8a189472b1bb87298c4c32201b83398c3c0b20da44330d883660068a6a10c630b2b4833f0c8833d8c1c01e07762c70c8a2c58aec3228ae630306ea2d939fcfe639f4f9f2948dfa3e762ff2e58b9a27562fb0c88ad23298346003852d3a3cfea3a34a8f2a383ca8b562eb0f283228bd83422958a5a8ba62f7001800a0da8a6a10a62d70c8a2d60ce62f32e78429731c32200283453b5cad237bc32237b4e8b3a28ed572ecad272cc3220d14a8f2a39cc62b483226ed8def01b83452a3dc360c88a8e72e83e62afa2d60d04a8f7208d2a2a5839a2b88a8e37b8b1d6f8c6ee01f8ad61c94def37b8c3e72f4def3088aca2f28b9230b9cc12a3dc8234a8a962a39be23e98dee3f48cc622a88b272ca2ef1bb807e2b5872988ac3222af833d3a2cfe63a24deb2e78bc92a3dbb601d9c820c883460ce8a8e2af8ad20f29cba70da22a7139cc634a837604c8ae200a810e6f5a2b639f8dea3f381de22a8cc588ac32288a9bb604584298bac36a8b9c01a10a62e324385718b7c9fe23362db32985318b5c06e6ed62d30c8807e2b583418b3c06e04e62cb2ec812e10b62c72b48ca614c800e0d162c311e847e6f59cc2048a2bf2ea84298aec52614a800e29783458adc31a02584920d462b33849cab3fd8e5905fcac6363417b05e801a05f59ff3298ce1679dcaa67999ee20a99fd679c85220f99e572ac85e21288366875c6f0238ae20d45c537149caa717849e71b5cab11c846a72a5c537109c521219c49709e2b27099c4211d9c498ace2b270c846a70a62b3123846671762af24088fe047812627562ab048a2a72e784313c4cfca3c462a370d9c621199c4d8a7c3920de9c1d894ca16894629b04581318a5cbaa30462936ac9ab624d628f2eb84298a2e28230262871838d6f35b8d6a2a247ab0a0803d1e7c7aa241879d230c6ee2308ace1ca62832e98ba2275627f260825989ec9820974b2f3e08b2b3fb8f4928fcb2e28f8b2989dc9ee22ea2730a7a26f3d3a26b3f88e49899c9e60a78a22898ce463fb8f81897c7b21f3625b1ef8819895c3220c983fd367c972284886636789b628b62531ce8815367c73a28488662034c1b3598d9d305cc1a29a8c15180ce5a3fd8e2d098c986097424f098890e09345df177812a10b45ff18089d217f624f082827e0ba56df18686225b7624b283826a88e62470a182dd890c92a242a23f03b87a1464d1964648a8988ec64688dc1f60ad6233278884e1f3622f7309cbe30a9c61046c11204689d588aca7e296a22701d8345) (ReplayFast.packedGroup 6 0x85a3ed3faca0e8d14fe727ba3a93f8c88e89d4fdf280a2653f2cd0289a4fc7254a39d3f0cade8c04fbf280a3e53eec32672044330ca84313edc32a69b4f9b0ca9c813e5c32a7294f8f0e3a29d3dec39e71b4daf0caa2f5109c32610942bb28382b9145c31e145451b0c785190d4c3160d4441f0c6841d1c3c6e61c347131b987111faca061fa48bf22388bd22dc88e22d42c328382c10acca0e0ac42bf28382bd1fdca0a36b47f328187f51fbca061fc47e728187e50cdca061fb43130c48335394cf8e3944ebb3f78eb93bbcfea3bb4e733fa8e713d7cfea3ee4f273f28f253a5cfca3a54e1f3f28e1d38acfe238a4f033fb8f0137dcfee37d4f1f3fb8f1d3b6cff63d741b33fd81b13b0cff63b04e273b68e253ddceda3f14f733b68fb53beceda3be47373de8735382cf7a3824f6f3f0900d3afcfc23af4a533f98a51379cfe63794f6b3f98fbd294cf962944f673e68a5126acf7626a4f633dc89a93d7cf6a26a4f033db89a923ecf6223e4eff3d988f938acf5e23e47373bf8735389cf021cd41b338981b137dce2a06c400337d800193bcae20d5c3160d564eb07d82b728382b5939c952288ca0228864e307f82dd88eca0e88e644327fa441937c98690e6337286a3358b5c3268b55a6b0ca9a698c3c3268c362bf0caa2bd8aac32a8aa59ff2b499fd8b6c32e8b6628f0caa28d896ca16896471f1bb871d32dc8a232d45df0ca85dd0d0c3220d0433b0c883390dbc3260db43730c98371108c32a1084a372848a3528cca1228c4a2f2848a2d0dac3260da43670c983650d8c3260d848d722688d5232c89a23248d322688d11f0c6f61f047231bb87211c9c6ee1c9480f285880d28eca1228e474b1bc8749936c32a109442f0ca842d10ac32a10a48132858811202ca1620248172858815206ca1620645370cb853514bc32e14b452b0cb8529098c20609842e728682e50b6ca1a0b642df28682dd0b8ca1a0b864331a3a4313eac32a3ea5c630c99c618b2c32a8b2624f286a24d935cb1234f63ff3508d3e9128d068ff42eb28682e91cfc73e24d63df0ac89a21fa633b07c8952280823a8f7a339934c97e2d68d39933c05a03c64432268cde91064cb6ea9d8e0e79e21931cec639764c31a3821615a4f2b3e38f2992fccba34f63731cca25e1daa3723c764bb081825992dccba35064b33d2876592be3b608a64ab0bca385929ca0e07b82b5928c9ee072a3b9927d2ee0729729926cd623578a893c3cfe23c348bb22381ca8eea26e22e6497036858a92564932a2a3563418d393b9cbc69244e573b98e55925c9ee072822a8eca3b9922c9fa92264932f08a89391cfee39182a5923c9fa90644cf15d84cd920ce4a8f6822990ecd0e35263673cc8f05396c19e0ee8199231c88e22e458f16382ae90e8a12396a4820bfa3651c5c8c61c58bc9920e4825ac648b28482fe28c64839209691921c1ca8db648336e96ad396ce5a5ac567b03581a5396d5c25a4a43a1638e5a37096a9396c65625e89fa2848a2e21b84ee09a8a0e9208ff639682ba055815a59e6483384969e5a6815a914647f1cc876d91ecf32384647727c829d8b7c96a8b7636327ba36191cc986350645f917969137cc0023de8df191bcab22a26237283867a88d6467283867288d62f38d48e15163e43a16394f5388cee6388458f28495c25a4858e8d982f28bc858a4b34f333fd8f318bcc9fa1638a128d982f25a495c213ba2f2143a4658bcd5c290681028bc813e6e9458f5a495c291b858e5ab646f570969213ba46b140a46704f9dc98bcc0ce03592d908fc32a8bc422b08f88e208a626b19da269918c9fa907ca120bca41d917cdc65ac645b269898e0a8617b36aa1798b7c89a8b7645720e89e628087b29148e123878ff63f28f323e287ea2378a21914c82a06746432c68956035873220d876d133c4ce19086b9913c90e24c8d41912cd0a2cc8d39911c93634e8b5a1d264431c588c590fc116772643b5aca43a5a46437364a43635062df335a2dd90ecdc65a9640b251a40990dcbc62f0a3d589ac34a1534ea33f28ea138dce3689a829d90cca1a08582860ba45673338a89158c56224c856590bc9ba26f86058e1ca1a8e1642b284a41d8e5c9be26ba3953b1cfee3b1642722386fe22d642301681393abcff63ab641f25e8a313d6cff63d688f9906ca1221c897228b64173ff8f3f3f28f3d904c0d208e640f0349ba5902c1ca08c634f284a34d901c8a227564033438d418ffcb468fc8a898f4c62a8f463fb3968ff6390829d8fdc0d208b63f32f08d623636247286a2458fbca1a1a2a3ea02782e58faca1a1a2a39a8cd827e00f63e7252885a28862471a1a245700c89a7004e6f3b98e6d8f8c9d23654eb33f88eb18f7cf868f6cfe238d63d73428d062a263d33598d958f3c95a0348732698823a8f2c8fa38b8ff63d6639f280827a2888f7e3fd81ee199a39d8e8e3a239663c7128a191233c89a23363c322688c58efcb92317a3198eec27618682a18edc2a2)) (q (ReplayFast.packedGroup 6 0x89c80d232e822e8f48e2e72a9685444e48e25182f6444911653e89fa07ba27232ea3d289a8d269028e2e72aa57298796b5445e48e27e89460bd89ee946881e21b911653f950254180d2963511727ea51a25181ca27b826a07ba27232e8d3e2d78c765708d9203386128ed822d444e48e27e89460bd911244594fb53e951253f81f2161a27654051178db9745444c9fa0bd8976946951689c8cba9128d3e2d18c76444911697a625707282f627b950e09aa27232e89fa8f496e28959741078c1e24b357273948ed1441e3a299841e35c993e25aca6c60789105729c5960338229078d6a65c99ca5076c1e200381d9729dca636d96ad89ac1ca27b95125b9826a895e3fa95c5ca7343a38a07289ee89a9695441d6a65a491069a29ca689585865ab66d72138fdd9a2c1f2895cdb65b35ca79a2a409441c1ca27b910607ca26a7298cba22f8b2a3e08a2221396bd441c1ca27ba26a7298cba22fa3e62ca80c20338f825708a2213f8b5e207884e8958c9632684022c08b92441a355729cd3e2d78b5a57096ba0339ca621396ed9b1ce365aa668b8f68f869a2626b0348fbe216a2699abc97e2d6879598ce4be8d862372be837138dce365a8571f00280f538dd6929ab82f64f8a23638d8db24b394f65bfc94607289fa27b81ee89c8cba8f4a6ce5b9971e95c96fe9b18e6138dc9ee0bd92f654581ca89c826a07ba6325d18d2638da4099b4ccba9b3c976900627309a894607289ee89c88bd9b2c3da14166c78f6a3f59b0c7b29aeceda39063ef32ea3ed88de2364b3650f1bf92dd88dc2f694394f625181ca27e89ee09a81ee88da6ba5aea6bf0348e3608b623709a81ca27ba3fa88d650f0bd94f627ea50e8dbd6d207b81ca27b858695da36e38b8cba72aa3d296596e99aec1ee09a897228b88660a7a6ba5b0650f07b894607289fa27ba6325b3971e5bf80d28f9822e32e8e2e8f49caa96596e55c7c26a25c8a2e219a50e5c766bb056a50998cc1ee09a894607289fa27ba51a5c4829e3f886fe390970272a886698c82b19ade3520a84fb70488fb59abe6ae5a966b31a086cd9abcdbe5ac66ab2ac8d91215c8565c066a713681a13e7cf9e03180019a8cb66222669f2ea84299a6cc7e28b669726d8a2d9a4e67a36452f34bc92f55a1d6ea09ea4a6199968589acf8289a8f854bccdb64bc668f36d96e99a2e662213970f5c48db65c366875a08db65a166830458429500d40236d940599fceae38b667b31e8d3d99dc84e21696ed99cc0661ca666f1bd89d599ac4fe1b3666705882b1993c67e99366632778a21997dcaa3df8fbd996ccba8f4665736f9405994c672993c1560af573b36c9739992c6660ae664772aa571990d6ae98fcdb65ac4f673d98ef61c36593056a5920cd663b2d98d4998dc15a0666633056972198bc15a0ac657309ea5715c9e62e4b989525c9662f251893e4ba662b0339ca5989c8ce8f08d8e073a6232b18725987c26a88d661b09a82b5943c15a9436617056a52122dc8b63d487d9984c9ea8978f5222d660f1bf9d3d982ceda3c666073909caa3cca59b96682b130ae45230a87d5980cace1c75e870569e8597fcbc61c965fb27f8cd697465f7070825997cc20609765ef1ce880997ae49a36365e726787d5978c26a0a865df1ec8ed9976c0721c865d724c8255974c9868ff65cf05682b9972c986971cb5e35265c302c837196fe3a228865bb2ed8d8d32dc52232d65b7241892e09665b32d58a8996bc84e28865ab24c825d969c1fe097659f96788bd968c8c6967cb2a3e08a21966c8f21fa6597197827a93a659326882b1963c6fe8dc658b02983f5961c97221c8a39960c9fa8f2657f8d4829d95ecd66366657707c8586902657319ba4a595bc0721c9656b07b815a08b8f3b8f68f3994cc86a94c65672d78d3d958c732056a5623ce63e78f988bd958cf0e1db63cb25c8a316a7c1f21618cf29499a9e8f2655f1f5a55b3c98e4d8eae3aa08a655703d801e07465533cf8e65953e2f61e8654b0528199951c9f28d48f1e0a787cf26887cd950e36a08a653f23e8f121db653b0a182e994dc02a07447731dc900f3d288b53cece623ce900d201e28220187c194cc73a203652f912a52b9268d95949c1f21618239948c7321fa651f019872169bc10e050421b0869a6d946c97628b651707b826a0ac651335e89d5943c29e942e3420ac47e790587e53d4cf263d464b327a86fe92c88c5941c9628d36503082803d93fcb1235164fb2b3872589acb2a3c3a3da22f822e32e88f289a64f727e8a3593cc97628e64d726887e98fbcbb636445b716d8ed989dc9f2072a40a1bfa27537ccdf23d963eb2ae87251e7cb621e763e78da822d8f7c9f62588a2d8eacd2622f639f01f8ad672c63471ec87e58cec9e6939630325a8d3e8f088ce2d5a29d8bdc92a352629f01e872589de36a231626b935876d899c73a1e55ca715fa339720c05e01988c971bc0aa24d5a6f083803d403ca068f7471722687153fdc2168fa4fef) (ReplayFast.packedGroup 6 0xa28ca6a2f2450f31e850d6e2c78e03e5b6b522949236d94956b4c15a6b45b4f2be80a60db441f2e0841d6bbd7b65f08db65ef5ae32c083656b5d8226078dca6055a670dd9ae26b583b20eb9aee6b69a655fdc0b20d8552b2858a1a54a815a5fd5af301780f96b9c0a60da5adf02983616b6c0a6584cafa0da53d736d93d5538d4e253c867258454e319f867653855e357795e636d95e116dc5b66b684b26d345b7127849a6bc448312085b61219add16ddae66d844836bc9b8a1209b6916cc5b216d688b2529991857caae3278cbd6cfd3d637193dd6cec08ea225adf12c84aa6b7a15e6ce5ae7122847e6b9a15e6cf689f2c083690d5c08e0d5689b2858a1a05e68972858a1a0278181a24c78e2214c172858c15a23c09612ba889573d5ce579866e536688b2ba8351a21ca162869532a20c15a5ff687f2ea8b02307687b09a89e60a768773dfa66324fa661a1ccb22888cf723a161632c0a30d857ca16286812202c8181847c986352446b11aa1a2847849e86c446b11aa22211ca15d11ac46a121a161a1bc0be02c880da1acb9e69a68671e19be148ed23e48e803da18c97a0be8255a17cca614b685b0169a6da15c96a27f8cd68f068533018742202663720aa63522dc94222d684f06d811e00f60e30198aba1e28725820cb9e2b28bc9721c34a19da0dd707dc86820a03a0e59c1d721dc860df83ae70e5c877218382838684b27f8729a11c01200b8131809cac62b38d913c8c8423c85c2b70a83aa0e483c27035c2b80983b60e19c29809e026704604f813a14a8268436862604fa11843a113a04da11e066110a111a10de22777844e75d683f787844275c683b06e8535a0dc9fe33868337899daa1119d69a0bddba1109d79a0ac3860e4a0598c8cc5e8c868270b1811e05b682300c8016050681f7859e361129dada06c292275681709180f1a04e10e817844285f680fa03a81282a84568236813113845287c680f817a19e116a17d497caca0d04bbf30f8a922ef483349c921e20c925d967c93e967680b34b9df9a01ce223e468030bb82dd441c93e44167ff3198bc99fec2fa8d367f79a28b6d9fcc1ca3f767ef749844274767eb13895e99f9c5ba61a67e32eaa2e59f7c65e19695199f6e02a839a76276267d781f843684b67d381fa1b7878a76277f5def10d843e81ca1b69d89ded337c11a8c9417f27f8cde05fa3c19f3e3520a667cb288a26389882a5391ce4639767c78b28baa17789d59f0c4ca84367bf5d9840e61860270e7a0259eec65a0d29f899edc3e20ce67b32eaa4d99ebc02a07767ab046a76a04c5d63758843677167a72b2833d970c06a07742ab2c0a5c10a6c29a26482a99e8c9fe2f18cde363679f0cda79b2628a219e5c4c67e567932d891159e3c0d29de678b3ec8b219e1cc9a1ff8c899e0c0762354c1301d807e232454b29c8a7a304431f0c5831e152677f0cb832a17f9159266ce663cf8e62283815a1cc8e2a26687e995fce5e27ca57d26ec9ba26f86099dec84a06647bf1ef803d9ddc276515677311b848a7ec676f11e9f8d9dac06a01c88c91f9cbea1cc87b21f987f59d9e49a36663ef8fb854d1eac20a0b982e208487a99d8c06e8ed675f04381753c8c6fe1cc89de3c8675b1a182861816757243892e1e86753114a0499d3ca76338420b09f820a0b7674b14a8cb23298d959d1c6860b86743082a2459cfc9e68fe63ef11f87f54e6cdbe4e64fdf24f89ee2138a223f78f822688f1e2ca87d68fb88bd9cec7fe2206737045a4219ccc7b20cd672f1319dcd4e7cdb6372939d4e3d39636c938d742c6fe742672b35986059c9c28a14b672307c81ee54d671f32c852d940c212940671b04f9cf1041c1ca251826a041671733c8cee51c4f23897a6123c88f0e348876594fca061cca53d9c4cf1223e648727b81f2921670f09aa4a59c2ca762f248b727a86fe22d410707d810693a67071cca5699c0c90e28c66fb197955d5e6d79a36d97a59bde6f69bfa6fa76766ff10d844e76a66fb1109dcd9bddd5e641d906756614f10d8452113a14d9bcc442111a18d641c43a75a556301d9cb9547d51e19f866a558551f547866e5dd55239bc866219e95215e1e6f6641993a19a97859bde6f25e8865e54b66f319c865a19d95719bbc65e7f766eb07b810692966e73578d999b8d38236c938995ac0d295a66df27788bd9b6c93e25189424d866c707b81059afe68a926592f64d8db264b658f963a6ab8db98fa36f98f19a2cab69aa65eb37295b9963d8ee6398db263a63b72b29cb18dbe36e3728db663d636f6398db263b626b07c8231895c6fe23156ff19e867e5df56d733b8cf264a56b733b8cf264d5687181a28e17f551300284293a9c6fe9844e8f21b8a3513ec4fa3a38ea5445c73a21a87a5444c94e3f741e307896a138dc62a9ac41e34b3969207882f64f88e36895911253da48e27e91165bfa27207b826a25181ca27b8cba8f494fa9af96d553ec1ee95c8e62349a3da902511707b89460729702))) (q (q (ReplayFast.packedGroup 6 0x227a66daaac4e60676aa721688626666aa313984ee5706a9f2d88795aa6c5866426a973bb8fa5964c15a96488f21fb66a7055a6a5992c27a9926a9303481a19e6ce6672a8f3e3dfa79a1fa6a8f20e89e22888f7e72a8f32aa265af278a5ad901ca8a35ba405264c9922886a8b1eca59b056a5999e7ce6672a8f3e3dfa79d992c1569926a873668d962f18ce11d0c74224d64eb19c826a93a65ab242a5a9aa0c61e5a46a7f07288bda9ec1ca61f6a7700480360746a73187a6f1a9bd62236d962da9ac4467e741bb06e80760776a671bf92413ddcf763a16a6301d833996eccba96e471b26081ce1c66a5f11587d5a96c38e6ce637b72aa379a95c32e0ca85fda94e0261ca6a4f01da975a92c6229bc6a471cc88221da4ac72b18ac28f06a433d08e6e0ac47071c18df1177cb9e17760672eda065931e4c61736a3f027803da8ec6fe3f86a370128311262c98a0a96a332948fcda8be2b206869dfa7782b9a8ac85a069523709e9235a89c0b205b471b1c69c829da8c120206a23070a361981c15a1eca6060a96a1f13b93c5a86c1e60ad6a173888f559e4c0ee9e4655305687b29546a1313b9659a83dc820966a0b2b1871da81c86e8f769db25ca9d9954c2be954a9f5a7be9ee1f56a032ec87c1a7fc82a89769fb135819da7dc82a1fa661721287b29855c032589c011cec9721ce88661e669f321b9721a7bc19e3cbce223cb69eb38481a1a79c9629daa4f9a78c8522ee87d5a77e2b20674a0f28387b2056882a97982b22398f0239769db2198a2da75cab22da69d31ec8f323b688e68d169cf0dc87422c08819346ca722a08d1aa5569cb2988a722da69c70fca2d61015c6729c86f229e86f671969c3580858260f69bf043a9bb027816da6dc5721588d1214c52c303592c1a6ce0261c769af2b08de9a6ac0768ed69a7043816da68c1ba14c4a672998a7e2f264fb2589c0293e85c5a67c36a02e85691c9c7867208725a66cbba13a9de19c2ca5e9c247db2e7842d1f4c7d226287d9a65c90a243856d8fac7828fa699305584da067698f1619849a62c90a2438569a61c09e03c69834e286fe4da5c077019fed6c5cad26c55c077c28226701697f15885720838531a2fcacea2f455b07ba62d155c55a1558935240c902275697b2b08ac623569772b48341230ca161ce88c122dcbb622d678b38781951cdc7369e2658b9628405a5cc666a2b696f242a2e1962e58a03d51bb05584c606751b746d91ba00f696b02980f9a59c812206873a222674f296a74da58c1560ae695f10385cd1c5c9661c542537208251a56c006002816d979c7b205682b295487e9263c98e979611781aa5e284569571bc889e24d695377a88b273e694f2968a6a2dd65d7242a5d5a52e7a60cf8ad236369470cb832615b681724588a29c0c53215b50b3027805a03e508322389ea3c0506b420908600f500f41b906a00f4767403876542bd0ae42c803d9bfc2e20b989be9c0625727aa2559bcc9f20a964b3250a4b1994c05ea05659f277a59d978c4369bc59079bf9905548c1f6994551f548951d949c95e9494e27279a5e137dc89637d41b322581b11bac6ea38947371ba87358c8caf28c8680307fa8019edc0629ed69430488421968c93e277a5a1a4ec1fea4e45c725885c59fec97a9fe651b27ea519910c9669106863081a8611efc81620487461ef693f0bea505a4ec2ee89148c322688c1201c9d60498805a43c84e1f6a90e99869370a182d99a9c0d29a951231978666448693336d919da4bc96227da3c180ed08641f88b641e5c67303881970ec3e20d05c2b2748d992f6cbda2f491513e3dc2a7198f8e80e83a670e692b1bb86f226087a189ee75689e683fa0f9db1a49c4fe2d78401991e6463d169231109b9da47c4fe1b7691b0cca832116a82da45c5ee275691321288b584de91284d8452841691310d844685d623f26086ee1bc8b6288f65cf35989d548dc66e9735217207a6ae48d8826210921548dd23620b9211a43cf263e260d38348dd2371928d834d20a36d920d819ddca782843e7695c6770a9c66819838283466af1bb86f29ab6907277a26299868f3a3ca9062a2690b261889e1bc8d0e0818935a41cdbe467690307fa3a5441d1060ad68ff2ca8f823ef68fb1bba855a3dc97e98e68f34618a89a3bcdca46168eb47c86fe47e68e749692321bf9269899c86a89945c727d88c9170c5c626985c196ccb4296c4fe72518fe5a38c1229a768df001a8db0068139a35c072a30cac61ca56eb48391fe36d92095b8d6e236f96e96b5dad6a30981236c980da30cdb636f98196b2c422936800aa305a8b6ab9a8a1169ac9a34c11608f4f7b0cb832a18343170c58f79a33ca6a10a68cb0ca842e29e803da31c06e49768c32968341a2fc0721ca68bb04584216c8cabe6c5c06e0d05b136c49b221149b15247c91e2488926240a291a2dda9a6ab844e6a24d4f3538e79a2ccdc659768af09ea4a53c8c9563c868ab2af83eaa29c0620d05b4f0f79b4d) (ReplayFast.packedGroup 6 0x1d788b21c4aa962c96b3311f8bf59d1c2f69d1653f1cc895e94f8efe34b8da29046b2f3438569acae35a098805e0776b271a0862a0c086d1ab0c4fe8c3425709582e5aa2c2f68df6a830778259a5ecc0221e656f09d861ea5764fb02f83692bdcd9634f8d422bda49908cc1f21618231720c9f6720a4f9942cab234f4f671b98f658c5c61aaa048cfa5e88d6233896695b56372bea30d56bcaaa56b52c34b080ce58d52c34b0935d675c7ca1d6870d1c7c7821c759d325e8a3956bc8b22a3a316331441b56b99d29428dca36c99d502ec41a0db80ba24d676f63e988e37498ed808d7725dba01b36d97657a2e01a7f3a76e7a2601b806848a12b9f7d806de7a11f9e71805e01630d8c4a80860178068c26805411304c81120b669c3006800a03e683336d945512fc4be582682f006800a03c4517a0ca82e1129d590c4cc9e14540532ab80520c468ef2a783113fdc53e3fd687b1958fe989ac57a89a6413256a411a13c9e2213a4e59b7c1c29b767db027a75d9eec2fa90a6543950a2559ddcf3272a826aaa2409302480dd98fc97e25d888996ac7ba2065a53007802a05d55af56b9a523708dd66965a536948dc6697650b67499de36d99cd674cdba3738dd269555afab099d156ad5ae56a8db256c60bb06d82917f5e8ee49c5f7709aa50aa1e566b59696665978dbe59b565b59a966236c965959acdb637296697dae80606756b710183f602983713ffdf767da4ff739f8e3e0d58a4a14545c333b8cf261244bf5838db658044bb7f99f9a16e9fd5095c9860978256027805ea1342ab2af834100fc2aa00f84ba1708db612f45c300f82aa12e85c25a94e9f0bb86d9170c2eea4e84be36da36e618983e19886da13fa9429ef8ff683044bfa4e82ee612a36e1b6977212f84fe58344bf9ee986d12ec2aa00fa93a8db84ba1af84fea5084be3a785c23fd8db661297720d2960d3fdd83e5d9834a5804e9f3a78db6a704e9f612858258345c3836a0ba11284429f644bf98f96a512ec6320aa814a00f82eea4e8ff62f384be61297723ff9f7e61b8bce05286de184a9425ac840e12ea1063a7853e3b185c13ffd77213196b112fccee36d98625d98d5a1fd8ffa3ff8ec63a8a5aa9dd96b612f677711986de184a77617365ab12e96b710396a53fdc03e8db82eea4e86de3fd894e36d977261b96b2103946209d96b68aaa2d704f9d255adc9e61848c92207a7c93fdc61218c98625d996b663b8d5a51596a609d840e1738ec63fe87f62fa98c60598422131813e76742ab02c803e0aa82ee07f8a1a8db97f613f86da1b782d20dca2d63258c8a3fd8256097a332039a513229889a0774ff728688fe260887a1fe8253362a51100fc2eea4e81fe8e6868a0a0827e0b9a9b60c980b20948ff600fab26017825e96a897a15a853229b86da0da84fe8db6b270bba39a0a0827e07f868a0b9a93aa6d80b20c982523fd803e975824e15a80e614c8a6e8c34ff72a0801614c81de9758569094c1fe0bb868a0b9a39a09fa93aa6d80b20c989be25b82523fd919e8d38db6461425325b81ce0946b2332985299e8c27a07d865e0b0456727fa7a21598d8dac7c84e2169891310ca922b887623108b21ac3ca9a0c5870e3bb8e81991c09e03d800a05d5fc7ac39fc553ec94627b94fa991aa7d2ebcbae10b6b1b0198ace3358729aadcd0a3418a8a8d5aab52e5cb9e2e586091d1c80a204874605b6b170068369ac4c09611e83517dadf567d683be7da6b0fac3ab121139e25ac4dde2ac3c45a1149dcd7f1dd7a757845675a5f777dd83aa0e89fe97dddfc60ec9fb97d8df767b988b27d8454f340854dac2cbae936659b3cc9caa9666a931ec882a0578336a60e47a9145377a609375269c1b607448f3216aa911fcc84e96f95210afc2be0ae88f223d89a226987f290587f5264cf7e2644c2b1ec882a05689f209a82b2a908e5e3998f1e3878c29ac1c75e1c36aa7aa9999621799cdac0c9fe335a3d12eccbb210a66eb072a6e9a67c56229b8d12a676aff0728fe9abec6320ae69470818d0ea516af72d6a4ddabccdd666049930af82ba2388991964cf3272aa5919e7ce669e78f3e23787ed9b7c93e9b74cb73448cb5895c9428956447912a4456a7c95e6a767ab226a7a9989c9fe989499b20d89991f9c8221f94773250877189dc94689d63e7251a3e58dcc8228dc62e38b88d499e6c94a9e648ef23b87f59e6c85a056a799abbc96a335a4018bdc9068bd6aeb5b9a5725d157fb05681565fe6ae72c0a32dab8c83aa1deadea1d6a43056aa420cd679b1cca799351cb463516adf20eaab1ab6cb5a34f6ad73428d4958dc0d258d6ad32cf8d49ab3c8a6228852dab2c64e1959771a8cea3232f6ac76238dbe6216ac36788dbe6766abf15f8fc94e6d39a4e8423b033857e08e6abb00980321bc816e2036ab72d18d3daaccf3272a815a935c2be0ae88f29356aaf07b82bd9d5c0ee9d569fb16493452d2c156a7e4b372d28b359d5c9829d582592cdcb362a2666f)) (q (ReplayFast.packedGroup 6 0x1cd88f9310c08e2a986e62c98b223108bbaac18f663ba8efa33a8e7e3798e0e0d580de07c8512161819e1518eb23864aa3021843e112a2d62edabc6af29fbe01b8aa20dd83e20f983ca6fe9ffe7e183161249a6e79f43172b8875e0138aa6ac383162eea8712a8cbb68b58e02af1405701595ad28fcd2a2a9804e0f18aa21c38bba32f8fd228f4aa33238ef1021df9a2a880868b59f52311833a0cf80760188abe7ba9bee89e9faa0f182264ae4e038c4abc9311c3762a89fa62a980861d3a2d67d48bb62b58e06acfa7b60f29fb67ea9bee7de8d2a2b88b262a59d263e99eea01b8c452b5cbb69a54aa38b5a39e7d4462738080dd06ac1aa3fd40878b59f521898bb68b59f52ac480862b583760f99faa2a483ca7de8ae26fb875e7e68e067ed8aa234a80762c99d267facfa6311ceeeaf54ad7021a2d67d48ad6acf9fa92b5e2d67d4aa62ac49bee8b59f528b49fa61d78aa37ba9bee7e6824e0899329021e2d67d48bb698e806e0cea2d67d48bb698e806e7e59cba7ed8aa2ac49bee0dd80868898abe2b59faa7e9875e311abd63bd8fb27fa8a3daf5c04e1d7871222aabd3077802a8c940878b59f52ac49bee7ba8086189dbe27e9408701183768b59f522eda63a01b86263be8e0e7e68226021875e7ea8a8f2af8ded189c0468b59f522eda63a01b9cba7ed8aa22a3875e1899fa9ac4e2d67d48bb6018a8aa7ea8a92af59f9698e8c4672e9fb6af683760f39f7a7e68ae234a8b1e3e88e7eac4abd1af6c0620ce6bd78b5a7b67d462d7111a2d5021c0de021abd369b9e757d6df5a1119f99381e30a5588ad272e8dee010807e018837673ca63a7529d3e6e5ab3e0f28aa67519d2274c875e2b8808e08980de3818e0eaf3ceee3dc870e2ee8b21af2dd36749844a7526bc77d49f6e1129f5da9aebc6116aa69af1dfae110a001a57cc7a8c668b32b8ab6170ec06270e6223353aa357fce2222c95feb34a9f99754dd527fc8d2e8075d533498d227fa464704fa782a57a6961918d82754464704fa782af0a95ea2c80626e5807e74fa6962b2a22673c88b29e9837619184ea0649d426368c6231d9d4e7518ade3488a95191ccba3628645af0dd2610d9d1da57dd3610e9d25a2ce3b69a5678304f9d299a5c13e98edd2a752843e749654f056826a139819e262ce12385a59a8d48989185c616a5764d725c88669a5a5ed3e7cf36397a4d52f9e8b259b49c725fa54d18dc97e343a63905ac636620868a08282160b9816a63998ee8e18db263aab2e343a2da15c86da230dc6234f463705a82036398dc263b416b5d9816a1f782168e1820213598821a282e6082a336a6d80b205d420363b816a2faaa9262c416b05a98c5032c0ca3e7416b63ba38661882025d9866a05a868a5a9a9429ef9fa105ac20262098ee05a821645f91865158dba63a8d0e271933a18d98d6335896a2308d3a9128b46926aba5271cd0e098a35a972a38a6bc420363b821628682da0b989c6273868a94c988236e98ea3438be64ce82628d6898697282026bc4be7515821e18d98d68b7a85601e89a5191c07e9e0463708788aa07681ca620a386618863609d81ca251861a8d889ee8ee8e4a3d388c62aa8e423fc8ec245e918218c976663b8d5aae08dba17385ca2e38c9e32f8fce2948be633f87f518ddefe18d9765041c64615e8105aefc9ee072863a1868fe9aeec0d220d81990b0c1f6340867a0b04df71cc88361fb4a4f1b98aaa1c38eea3bc8e8a32f8a4e3278df63796bb73718dba63a6bb336d9889aebc4c60696bab07288c5ae9c9fe8b78cd6a158d8e01ea621ae8c9eea9f6b9f27d89629bc8e4a8f6822e0709c82a799ba998de776384a635891c2f6891890eae4429f27b81ca0a76b9b2d994f1ae5c972ae4c2f68d363eba4b9c0201e89f6258a3ea28b6b8f2fa87f5ae2c81e8f76b8727ca9fdae0ca0a27b888e09da4a2356a6b9adfc9fe27565db25e89fa28b8cd6a15a2de073a3eb8fa8d3d804c74e1bf884a750a5da8046b7b1389679addc156a58c67e0ae428b17f860a0a2a85d2d2e9628ac8b49981c26a20aa605adce776390625f1eca60a8976b6f992884e96f6963193a961a8ac0d2a8a6b6b23c84c21b7561719a8bea35687f553cc97e1e954e7539866619a94f1539d4e619f96150cbc32e0c98561ad9c4aa36a95e5ac1ca9aac16b630d4a2222c769831eca9821fa6b5f210a661ad6eace27540db16281ca036a541ad5e2ca2e7a22e10b6b5355086fe5536b4f22885310b0c99a0b05c6f13598191dec12605d42030809c6d02ac77a02a8749a8dcaaea8d6b4b27e8a2d93fcd0e97263e72129bb5339c732281895a22381ca27ba3e608b8cba38b8e3a3d68f12339a4fe91f642b223a4a23958efd730c9fa90a4b732dc8b6e3439cc1978eb4a853a5e28426b4b816a09e10fa0452bdc96a27f8af5ad1c3ae0e5a02dad0e0ee0dfa095acfc3e688a6b3b21287731bf8771acdcc0297b637b238a37a39059d30bc99d1aa5c2ca05e4a970118a96) (ReplayFast.packedGroup 6 0x3f448af215869e8dfa7fa0c681e1215d6a626594f64f8885650089865a996965ac88ae5a890f643e96ce998a4365a38f8218482768d4a6f25a654f75ac96a636f96aa5a98dc65a494023358cba21596a253d81fe0bba3a6070969696754f75b3968e53d93e25a9893e279969aadb96715b3d6a64f88dc65a48856a4e94f65a5967209aa6628e8ab755a5c81e50096a6215967699d567f07f9515389c26a389a3420ad5677261a38a2d6892a34f8796ac687a5500e6425a953e71e388894b5c922245a2822758c861ee841621e52d3081856e1a09c794b2c2066b9825d264c15a9e6aade2644b333428b323525103388a779105c93289080ee105a27d3d9c4fe972a5662d78d0a55896b52a3c1f2aaf48575a9a45e1a7885607888ae5a9431b27f889aa158cd68b78d3e8cf86ee2ae807aa9d89223428d062698a8a926831922bd6b243d90fa9908dbe5b296a9215d6a64b396b225488ae18a86122158dbe5aaa6423d9857e5a390f643e93e257096ca09d8b5e2a3a6325a84f6736f96aa43d90fa4f896ca0768a8e7bd48af22b96a6265d6b236f96a922bc6de21584fe4b3967257080ce570834a15f853a6fd9ade7e048575a296a621594f61a7868a085899607890fe08286da0b9a9b671880b2381836a13f88aeacba2da34f4e0729b8d1633dc53215a4997abba64123ec05e95548575a988fa5ac885636d89965ab869eabba38e07892e65bd90fe5b6827a95c8e5e399a3523878cf659f8156ada4cf718493f62798a8e0a8499722baaee5cb8dbe5ca48571a788aa07890fe26588ae5b88cf621586125ac89de36f866e3d94cf74bd8dbe4bb48571b4863243f96e209e81eea2b91063978b2a33d8cba900897e2158dbe5be88425c24857215974133dc9de24faa7e99593fd265c69e22a81e243f89de24f910233d92ca1b7a6864b48cba26589de24fa9723978b2aa9f8e054b4cd9231e970e754ab6e5b952cb1a788aa07889de184940207693fa09a82a27bd8fe63908d2672aaae9440e38e1a788aa07890fe27791024b292d64b6a65e992510327796725a396962168fc543fc62a1a086d123ed6d223e90fe44092d236f81ee61096ca5b196764f981ca0559f755b2c9fe25a8cd68ff55af1bf93ed4fec1ca4f847f327887f14bcc9e609aa5be91952eb15e81f23fde4a28eca4093f4c4daa774f67abf93fd3beeb4670b4ef72388a213bce0c67aa84928424eef1bfa3711c8c07a1c84eeb961a41a27d81e13a1c26a251a6e93a0ca8e4f8423b07c8239383e85633589fe809a52d381d4024fe4de70d997f60d88a7200187a934ac03200e829299b4cfb21aa5ed23ec8fa5b24cf74bc92e9311c0d63114ceb5c48db25c24ce75c08db25be4c8f213a629311c9eaace4c439e9a30a3644b830bd94f52c9d40250193fa36ca48e4ff42378da82352c8c2f68e14ad727baafd2a8d3fe5c2971a2a5c9f29814a8f07296a1294c0d23394a4b3738dc25d14a3f5cf8dba5d049979a396e523ed6ce36d96d122bc8ae5d1973636f973d22bc8ae372973922bd73236d97411f1c2fe941474709a8b491cdc4d60578732a6047132788a211c3c4d6144cbeaaa4441325da4890c6e2fe363431720ba66106ccb929ff411f0b4811e1d18179037d7ba6038dc660740438b5804226540933719345022cae20e68096124ab61010c0428e7813e74f4047089804603740438b58996010808a04f9d45022cbb62a3ab3e98e408725ba3c1010e2d626580421d78bb69a5a7b604f9b95010c08610fa2d6010808a7d5a31274a408b0108aa202181b2022a3120cea7b60cf80066e58a560da9d220e78315022e312024808a74e4093123849e1269d22753a162732408b1af8501010c0868b5808a010804e26580921f18ae20dd8aa60f89cba6fd8512702a2b634a9ff1024c3762a9843e7d59bf272e83ce1049fd27df9fba34a8ae27fca2b5022c08610fa2d60228a4a2b8831a7d59d2a7df806e0f39cba7ee80926fc431b0228ae2292a2d61f181b20f29f82748806e72e8a3e7e441b38b58995024ca3e7f4408b0dd8aa6021843e8b587360229f5674a841201b851272e9fba7f48d2a2a58b267fa9eed022c73606c808a0f29d220719e71022e2d61cd81b21f183762a980862e0843e0c69d1e79b9f4e02c9f5a9d7808a1c38ef63ec8d2e2c9408b1f79d1e79b810e6c29b0e2a986e61f28bba8c99f662c89ee61ff8fa23e98fb20899f723da8a523bb8e0a0248bee1c480de0678cf622b808a3d68e111cdc3761cd80868b5a2b62b588fa0f2899704f9d1d23ec13e74847c71f19bea0f29be51f1c3d60f89f4d1cdcaa63a0abce3a141b30dd81b20c5808610fa2d61cd44137d59d2a79e806269b41b30dd80862e0843e0c6a2d61048492125848e06c8737144a7820f89d1ea169e6d144dbe66e59bc6071c06e69b41b32a986e60238c423e88fa63ec8e7e2948de63bb8e0a0d58892675ab061c480de07c851233e8bba1f18946071819e3848e1e3cc81b20cd8996)))) (q (q (q (ReplayFast.packedGroup 6 0x77801e09f80fa0b69a524a4c86a59d510f070a902070a2de4be910b0729761426cf3a1a1912a4498e0e5e5909a07081caa4092fd426d12a4498e0e5e58fff3f7978d3cec6865d3940a1a1868a3ffa902184974a3ce92f93ffcffe40ac31a0764fff07f8986097805e07089e61af861240a8f823ef975603b8b5a571833a3ff502b09d89e69ad50272d78c89383c96a3834fef36f97693cec9523f4831a5dc974e5d88276072a36236f8cba3ce97693f4d77236d976d3cee5660c68f0b076976257181ca15f9ef53c1c03a0774eeb6028db66014ceb706838e80b4ce75a1842a29d852d30ac3f288d84052e0ccba3634b27ae8abaa2aaaa312a8c1ca5b94a4b343885528fcd0e97148af344852215a485725da5c51acc82a98d458f3c687d5088c85616382225ac8dba5a4a7fa1ac8eea4fa8222215858e5ac8dba5a4a7fa1ac8eea22ba5065bd92da0728a3304f81da73c48af215858e5ac8dba5a4a7fa08886b23ba92da27e96da5bb8db222b8aa228c93e91acc85627e822216396b236c8dba5a4a7fa5b688ae3478ce64bba3ca1ac8b262a88a3307b8865255c1ee30a42231638a3236e9406215858e3478a322928a3e0888dba5c8aa065cb895616481ca034a5425c44a3321589fa255821e16396da28c8db25ac4a33088969e215886e5aa4957088858e21589fa28c92f62558dba5b64a331638d1e215897a9ee8a2e5a48a4a36ea9f228f495716388564bd92e236c886e4bb476b034895607ba56234b8f39088c73216389560888a3220d80d21da8f063cc967205787ee1fa8bea1ec97112a8cb822154a332a8822216389562158a320708cea25e8fd250189f2ae1a3723c680c23cc825a985967d33acaa204f87b20888732163895621592f64a48dba36c89f2ae196924bba3723c680d63cc95c2985a9f613f8b820619d2928cc58e2158a3233aa5063c292f64a98dba0bd96913c2c856941858ea4f82f25a48dba5454ceb20d8aa2088873216389563c28fd233a972d3f4c58e2158dba9fe9691231c8c63d4ab853c2c8362a882221cc858e25592e633ae4b2348a61128cc22228c8cea2a8caa24b74ceb9858f363c78b2aae1a2564fd4a3320d8a3250192f609a96962a84a33215a5068f789f620d82221638dba28c9692985a7ba3cda5464a4422316388561be822294189f68f785c620781c233a96b236e96929ee8b823c296ce4a44f0b2158222941858e5ac8dba5a48b821be85c6070a3de20789569c14ceb21586fa08885c6070a3de941971228ccaa2207873216389562158dba5a482f64b7a56a540422328c822256b93f528cc58e215897a2a886fe5cb8dba27e8a312a8c8561638aa20be8e825a44aa37308855088c22294392e5088c732281858e2158aa25cb910e4428dba33b969207889fa28d813e5c1881e0349a9e69f9d3298d9b9694f96c65428fee088805e73c4aa31bf80d21638aa22078cea0788e8336e98bd33ae4f62154aa316388e707289ee25588e691f8d2e348822a8daaa7d239cf0a3c58b2a368a3a91acccea163c6b25ab885625d88e6918ab923a08aa21638ea7335a3e9163d692215a51a21b881e1c88ea6570858e16293ee4fa93f603393fa9504ea721589761c8a5662d78cba3528d0e5ae96c25af96c62568ea53a0c856946886e20789fa25d87224b792da40a90264b896ca8ff92e632e8fd12a8c85625dab925a4857a239813e918a51a2a88cd60768e8273f4aa3215872234fa56632095c2040aaa20339c55239c8565ac88e65a48dc291889fa94693fe163909a9278aa1426ccd6a158d3e1e0a3012a8c8e65a4885604fa46259c850a13581da73e48e7aa288551acd6ae5ac86b2239970a5434a335a4885628ca7ba07848e71ac885625d872253f9502427909a94689fa8ff96ca207886e32e950a3f495051acc6b25a648af21588ae5b446b31ac821e215a37e0c694f122be41a21b96f1219c9f209a8a0a1ec882a979a62ea9088e63978da63c046b35ac88561ac87224fc881e2198aa222b56cf09a9697adca4752a8cdc2195971aaac815a38496962a854f30bf869e078472325da41a21c8b5a8e289f634f892a53c46b321587224b693ea27c93f2207972a5be886e5bc815a9dda606384a4529fe86b25a453f394688551c8c84a5c0813e4fc826a5ca96aa1c896ce5a44723215869e5cc82faa4fa4f21c89d3e21b86fe5c5573321592e221ba3de078a4f15cad6b25c2cdc222b53f35ac88564fc92925c282fa5a48dc24ff970f21ba5195c2e37e21557039858f4239b970222bc8ae5a4570305696b219582be2fa96715b9c95a8fd4e8727b81ca195a87a1ab8e853cec15a20d873207b8f3a9044603180a4111c8c722947824d304cc1272e56e332ea2715b6c8568f781e228d56d321596faa7697195b3cb4a59c56a327c826a391a2395a5c6b291454f73a186ae2b554f31e594f22b3a6711d9c9421bf88221cc8765500c57a92150fb07280d2895aa160694fd31bf8942984499709a8156) (ReplayFast.packedGroup 6 0x4ff87b6ae490c11edd17203181e645987b61fb87b200593fe00e81d628485a2281803222389ea8df82f6416813609d81ca20aa4767438e4228a8eda3548d291fbc976ae4901d1edc0c6079916625dab9242f40c745c80c627e86eea15827a0ab8a121688d2a354863a1a4941e27c83151a4c27a27a831518ec7b209e8a064119516415431707b8a0d031e51a20789fa1bba85609e82ae2848d1e1689172281801600e8032009904248e81ee223894698b8d2a41f8e5e3988d5227ba2720728b2a8f68f02aeaa70608b87b601380c50b0ce6e4008e663cf8bd219b88ee1fb41e7079902e0b0831628493ee3c491721bb801600e8032009a90aa15900e46b861a27ba60646a42c345c93ee3c4831614e827a1a785a21bb801600e80320099502a15869218e815a491950648e925a48489420b0463b28485a227e802600c817200e829218e91722278a72308a28a0568bda7b5550309e85a254095ae37087b2281a23a3978a1227e8d2a354908253f55af423858a18689ee9815503284827a168a23a5408d52543c9fa34a5503541827a3978e665408f3e98543174fb8f120c59172543927e53c8d5a1ec827a28195174208e5e48d550f0c592414fee8f249c53ef0c581e645c93ee4fe9216461550b28187b227ca6f204d8e4269f8ed94fed04a41395064ff901a410903e411861a09da6f21bf8e4e3c9ab854fbc1e64fb8dc241553ef29e8a822a18a72298a8f2485c2f28df4f130c591724328f124338dc24364f131bb950642f90ba41689f218682760a98e4e3c9ab861bf8e87a1590c10c5cdc646741e745c8e863c48a1a0c581e623881f2501921646c93164fe897e498921e27baa6622e52173a191723c494062a08a862988a7a29ca8f237194fe928a3523e0a66248592890c5c316a3e9175162c6eea1592650c5ca822a18a6229e8a7245c8e863c4a8f225193ee4c5897e501861a09d8fe692881ca27b8ff632e8e4a8d488ba162a3da3e08d3e08b950a2d792720c59221542d0ee43a875a99854074228dc642553ef2a08a862988a7a29c91723a18f12a3c9406419861a09d8fe63fd8cba15e858a95990dd3c4c21e25d93164ff8f12542950e4fb9407423940661053ef2878dc242594064fb550f4998dc249a550b25d931628781f26108dc24fb4f1308793fe25d93165418e3a3c4921a4ba91a53c4d50a07c857a3c4550b46b8f3a46a4f1309d861a005803a00c80263fd923a9bca3b29044e3b005803a00c8026403906a41f907a07c857a251a41203486fe38e8f12a91550721ca6ad3a1ce8654194feaef90951c4c8261c455074368e87087869e3718e8610490c93a1c21e1a78412371908a3a194f1540ca061bb9212a1587b2420921953fc6eea15926953cc6ee53c53ef49f91be08593ed53ce856498541f1bb801600e8032009a85641a541b0348ffd501c57a3fd53ff1bb801600e81d217153ef34393ed4fccd664fc53fb25a8d0ea5553f70349bb14fcca1a0a1a66d4fbca1225da9553c1e8fa0058f054faea6aaf153173438a1a085a9554c2ca822a18a6229e8a72a3c530709aa57e986530321098bd4bfc26a27986da1b786321848e4692952f78c385714bbddd210d9dad4b9dd66769844678252e37da8a214b7c61e0a9529726f9c292ffcd664a54bfba0188f1291cbfa2918bfd4b6d5be68b8a9669052a79af8d994a5e42e366512b7af9e960eb9bd5348d12a3488d26781512b7968d2e78451272f08509443e2f20694a4f1b386de0b2a9b908dc23644282f63fb9765031c0c62934fef3fb9771442c2365da977236f97663c2e5824428f0a08d97d236c97d9442cf0a8dfab965f54f0b443910a3c297ee9fe931a3ce9435443d10a3c28236443a7fa4c497e63ce942d443cf0a442a37e9fe8db24c597ea3ce9431442e50608d98026028db28df98053c2c6865e982365e7a34e25d8db25e842371a1868a3c282f6961a5063f897765e2978e5e5910a4bf81f2034910e25d97a21618235443d78e941979627aa5865e286fe2508a3a21ba3725e4510b5e3a5065e589ea961978a1bf894207f99d225e886e0979792030a37108dd10a2508236895510b0729411426d41a50786fe5094fe33c2a7fa3f8502b7729d6610d9da53ffc7321bf87b2a91a3661fa4fe33c282f6941a5861a2a37eae489fa3a3893a28d881e3f8931a4a593024c1930e4c28a0a356827627a86fe223a25d3f8cfe250c9436503941a50794269c5942228281f203486fe22387329c4aa453f8cfe25df980a60196d65f397f207c8a0a16180d26c6a53d3f8c2763f897d65de97da5f297c695d8a0a35687b24208e313f8c1ca034aa3a5fa88e65f74f3b09d895a1bf81ca3f84f0b5d98f0a1b082ee1a18f3a3f482ee4be940a0bb831a4428276254a6d65d64f3b44a912650492fe5e697a25b297960728ffd3c2e0225d98f0a5024e0fa3e8e0d3c2cf3a4a9910e426a91e1a2831a40a92fa7be8f0a18796894a9e91e07f8986097a9021b7805e9a48cd6)) (q (ReplayFast.packedGroup 6 0x1ed894a260801600c813645c87b203280c62818a82227803a1bc802625389e21c48f7e3e0a35214d905a286855608a8266420869241a4557356909514dc5a209da6f26a09a7e16c8eda74b85aa14d855674e47b745c863a03282ee1ed905a432894e1c48f828d4a6f2187909d252c63a032917200c802621e894a0bb81722a990ba4328f221a490c12a9c01600c813620a815a739494b18e887a45c80320098aa625288aa18e887a2f8a01242e4be345c80ca18e887a005803204d802607f817620a82e6442815e739494b18e887a252917200c80262a9c2ae05c882a7a1494b45c863a21e8692005803204d92622099d411a4c63a45c86ee25b89fe23281c21e6882a1a4479b03280c628681fe346868a3c446931ed905a44490c918ec0ca9fe863908ae39a08a463b18e80ca45c8a061e68692406901e410903e09d89f20bd87b2415a506356904622386fe3d946931e6801600c813618e80ca45c869222582f641690ba3ce93fe4304897005802603d86ee00e803294181d6225907a41a86fe0349bfd225c8928dd9219224c1ca73c469341f90be48482f6034883694188e648f463b28485a245c82ae1e693fe5438d5218e88921a4908648680d21ac489341f925a53e923d1fac03204d463b18e9041054c15e42840cb1fa80ca0548896224479b1bb80161bc802625c8f0221c8799236cdba49f489736e8dd2923927d224c1521fa882f36e8dce4a247eb0318a7a2a08a722989191074c9661bb801600e89fe07488c91b8d30a4a08dd249c422b07f8d19032c152031917208a882e03285934248dba425414f1bf88b9032c8da032894a27c827618686ee9bca6063938f2636eab86436a8e61718962070814e8e49055053c592034a4ad032c01600c813609d861a1cc8a061bb86e20099016494928e1ec882227ca6f29818d5a39090d25428f323b6a9d20bc87ea22488966b19aba2f88bde03d90520538aa60329a61252cdba49648db2ed827618688da3a09251236c7b220889f2957a6f120bc152031922e36e92311fbc7ee408422b05480c645c822a190cdd2461422b49d922e252882e424861a09d89e69f2415303191721bb801629c8a62009920a05490e64038f9e47a80fa2dd8b1a035864272d8f163c38da23e1822a47f88da3ef422b1bba8ea94185c60bc81c240e859608a479b03c87993e7c0c63e7a0d292391fd403d0b609e80c6482917240391fe253aa8e47c500f05490e645c907647c86b203591ea9238f9d3f8c5c6558a92d054c1523e7d2060318707482870336c920d054c0c645c920e5ba907609d8d5a3c091ea1cc90764048a061bb86e2005803247c81361ec882a27c8f9e17181c291d8e423cca9d23b687ea2f88bde22488966ae814e05487021c14f9f47c89f21ec8a0647ea8ea2238f67982ab853c0c6ee1bc897221caa9d236c9e641d47ef03480ce43a455b05791310b0c276279a33a187a261079c15a356883e0b040c70319186079902e45c80c61fb883a1bba85645da4e63e0a3524198276072a47645b436f09e8559079c1e60db82ee3c1a90120ce856077436f0db80c6236802600c817245c90aa07d88321ed8f02422883a441941d3c0d0aa056801600c8132088861e7384cf7a3c908d264ca7a2a08a8629c8a62a3c90cd247c222145e91a14548db236803200e85a20a481e60db88321bb80161bd889e00e8032a158d8635d81de04c89d6249a3a61b0891d236c03207985a200e836e1bb801629e8a6220ca44ea15842e04c9cb2077a3a61b086ca08888874bb9d6d20cc65e19890d9079c1e6459436f26180c6079917200c80260db91a2a42931642d81720c29ad10dbc98603185a245c8a7a00c8a72009836e2368992a428d0e4c5a5ca05c842e3078f022218cf620e88313c0c0ee2d9a92933ddb8e6ba9b4a2f684a254a499329e8a822a18a7229891b2485917220e8632005803a00c802688f91a626490ae0bb8f66a4048db0db80c61689172005803a00c802623691b220e8cf688f8f1246f91a642b866e2644cf703185a248e88db2a0803a33d436f1688a8200e88da3c48cf629c8026437836e3c04f1300c80260bb81fe05d82e53c0c0c646c9172005803a00c802605c90ae448815a20e9eba7a7aade0e5838aa7a48db3c492ca43780c646c863245c801600e803200991be35691aa23690ae3f8815e134a45640348db27887b220e8a0609e815a3e7aa8e2368f014b2c9860058a720098206343a38e90080fa0da92d20964f1303185a23c4523b29e8a822a18a7229892153c4ca7a2a08a8629c8a623c49217a3c98413c4ca8200e8a720098206343836a9c04e8796fa61933dc2063438cf5283c6ee3a149df81ca16610da12126ac986343a35a4b292d290047ef1fb908a27b94f11fbc9e6277941d1edc27a09d9059031c1e645c80c61ed87ee48590b51fbca12a4291a21688a061bb82ae09e815a9e88e6ea1589fa41d8d2a47e8d5222389ee26a87b247c47b79fe80c725d81e60319166) (ReplayFast.packedGroup 6 0x19082ba152881e0588221152c9fa28dab4a25e82fd0aee48e41f907a1528266056a6163d08e6e0ae8656425464319080c91c0cdc2425453714d882e032453714d80ca156c7024814537032853636d80ca14d8dca4a24537239862a35980c6156853649f89fa9fe909636593fe4158cba89c9269156d27227ea7fa36593fe413908e32ea272499453736c80c908acdb645440c703190aa156822a1ed91da23691c60bd89fa8f2801640d803214d91cd236c0c61ed80ca36e91e51edc55a46187b642a422b42a8a1a0328d1e07f822a236897a92a8d19236d0aa08aa93a15680ca23691fd08ad0aa15680c647680c647980ca08a8dba471422b286897a0bc8d1e08a89be9ee455b15690a916cc9fe4fc455b0328d1e83480ca36d80c647980ca36da93a42590564fc862a49689fe9fc9269054e7fa4ff40cb05490aa032894a483894a16c855a46590969fe89fa8f494fe5b89055252c55a27e8949283ca7a00c842a182499320a8836484494b032894a156919625d8a2e2078a0e47e85b2284815245c815a1528412099a90a46881f626491f1283e8fa465494b15691729ee93fe252904607b9086219923d252d196156897628b881e9ee9172252901a251815a41f8a0e2f4908e541941a41e4a0f45c87b207b855a16caa420998549264c7b228182b23978e664208f3e369a731252c9ee15691969ee897628b881e16c9172056894a1eca7769818e123c6819e1f58456088494b410a65a89c45b3032855a28481520319172471907209aa7fa40d93fe47589ee27e8d2a354831647340cb465855a0328152284a90a162c69e104454b28486f622789fa97340cb465855a45c801600e803200980ca15291b637091bd152d1be46a95064698656056a6163d08e6e41b818309a82b9058c62295340cb4479172058869e0098a7200c8152060917229e8c1e1a580ca46741530549172152858a49f92421c3914516ac0427f2458b1529196031917216a894a46782f24ff86ee0058032162903641390465418136410903e20a86fe16c9e41162d3fe25d9316264858a423499325d9316005803a4ff81d61bb8032264984246b9506072813646a9d0a469499326487b6477499307c857a34093fe281801600c8026541813603d89928f39219264c1f215e8d02281888e251a40a38b8f5a1cc87b6472494b15280c637091e61edc9fa4fc45ab8df9195162d50638e454b465858a25dab9203191c625287b640e85aa005803a00c802641d93fe47e81d60728176152494b45c85aa481883e03191c6005803a00c82f240e93fe075907647e81ca04d85b274345ab1bb801600c8026541813616a91ea25282f240e93fe03d80d2a3a9bb1252c6ee941a8ea74f45ab0bda382005803204d950603186ee16a91ce472a60e47545ab00c802605d81d1162c15247f815203191da1a1a93a0058a7a2a08a8600c8a722988132162a53a4fe8932054919645ca38a487883616a458b00c802605d455b4618153465855a162802600c817228791721bb86f2252887a25f8b5a1e880c2054883a26490be28389e224f8aa628849931bba85620e89922c5e6622a9cf923888199264d41e1ac923d252c6ee20ea6ae252815a7b786eea15a8e6209913e44e86fe44d494b1bb801600c90be28390ba1bf8136790458b2878882009803205c917229e8a72302858a0568991162c83a2878a7a2a08a8629c8a627b8a8f2433858a4a2455b2a0803a00c802623982861568686359862a181817690c852d156d19645c883a28786ee00586f200c894a47c89e2a1591fa04d907624f8a223e08f923c78e22ae1a8ea47a897e2a98b5a1e880c215681992a9d20e45c8a7a29c888230292062f49e51252d1722878a7a29c894a2208c0a371801600c813620e928a2f69e51252d1961bba85645c883a1bc8dc653f925a425a6623e08f923c78e22ae1a8e625f8b5a1e880c206984d645448e7031915d1edc1fe00c80261ed489725f87a1209c1622fa867e9e782bd162cbd220e8daaa1d8589054c15a05447b705da9351e6cb5e92f454b45c9e66152815e7c391522f491491c4c9329724693072a26918ec1ee09aa66516cca2a4fc453704d8895074c2869d140cb2fa86767b540c7031919607480ca2878a7a2a08a8629c8a62a3c836f36d9289032c1d203280c645c85369fe836e413908e1bb801600e93fe27e81d6499928a53e90ce0bd8a368f2881ea7292220729f027c1875e239436f36c90964ff8db2005803a07589fa415926a072836e8f2a9ca48c8b167c1436f072895e0bd90da89c836e349a6c514ddfd6074c63aa4c9242a4c863a422827614d904a45c8a0600580321ec89f220a813616a81d249f9262356888e9ae829d16ad04a005802603d887a48780d26ed4557209907d14dc63a1558536490455714d8db6496453718e917200c8026252a23e14d82ae09e8172155894eaa3455709e801600c81361ec90ee20a815a9668e123969cdd14dc94a260863a14d879a4324537))) (q (q (ReplayFast.packedGroup 6 0x541e172878822210f9dfea2ea12d34ac5620d6832e1a78cd6acb8d0e2438926081821635281e234a8b5e8d593aa541552b85ca1e2114a07d4eac66a19b93a9541d40a516840e541a7c1180c6c254a945e1b08562518862a50f860236d8db23498d2e515945a9fe82f6923929a4eb9446165866e03493ca72b83de885460336d8db2515945a9fe82f6923929a4eb944695c81ee18055af0f4a22954ae44eacb552310d843e77b85ba9f455171bf8842968550f46b8cad14ac52a1498a7600a842d120e2ca108a942936a7b204aa74e120950b22689d5176c5da27555078b2a9422ea8422120802a04aa2da275891aacb550336d93bd53fdf123609f09539c1920619ce5538de361149d6d536d4da7db84367eba2e675254db010a2e62394e3b07b895238e541f027817a05d8282a00a82d506c28618253ff36f98414fecdb65944167059a2594fbca6e8b0523b17fa71e18240cb7f9923a0324e0708282160b982ba381a30d467d4e65734f8b538919e5724f133c4a61d095c2ee07f82569384caf14aab2232ba4713bdce123879caa3e28ef60ac53634379de143ad02a9e990e91f3ce523ca87ce9bc5317055815e552530b10a8bb2936828e27552ef96c8d3d4b4e92e8a79c014b2e26e895528f02787fe49a5283150853e85a526b0488175498ca56a2842d70109d4902bc0ae0b552432af83e62db523f161856a60f521f9f7921e54d523b14f9f8948cd2fa571857e5d2522f69b80069d7521f19786665d2521b002a5352aecaba2ada3c12fecbfa482521700380f9484c666265520b2798fbd479c15a5d751df0258ae211eab61473cd4a84789760c151cb12484a283e51bf9bd822146de5e208851b3229ab4d46bc98690051ab0b28309469c9162468569467d5e619e94d91c7caba1c751931ad93cd45dc53e61048a30ca88a22278b9e91b47a7245891a3e5856a174a7b1019c89a24488fea30aa0a01987a545cc3ce6b9515301883ce0ce514b11faa59451c9b223fa69944fd45a07298d944ec3d66b6513704f9a8d44cc06a94447871e1a51d3dcc05a22788a6043aa3d39ee8ee39e8f728a9490323f8901448c6f220580c5444caeaa23910b3dd8bf5441c43a78950ef7789d9e1129dcd43ae06685d50df4379d7a10d9db9437c43e1149d59436c84aa7750d3216886267b50cf009803205b50af0b286c6aa590ae0c2886e14250cb250a425430d92654895a142fc85221899e91d5c75662850bb09aa9dd265c85226550af0b286c642b4803285891220089d542bc54a0c250a3007802a05b509f17ca915107c3d61074dfb3448df9421e9527755083af09d2941cd70e031506f13a819d41acc729ce423325782311d9c9ea1d94c8f2788c8d416c946aea50572589c81403c8a6403410b10f81093c2c2f63c25053251aba1412c7baacd504727e8e8d3e7c6f63e7504371980c504bc12ea804bb304b8bb140fc4d6131969140be30e29a9a69408c0c6911501f281a9d1405c9e2a43501325ba625403c91aa054f9faae80c53d9c9f6a794f239058df53c4e3429bc4f030f79ae53a1cd0a2bea11d0abc4229eca4da00682ae3a0ca6a0dc4e3b2798e85369c6220a94d6b518862a61b8276184863238e98ee35a98fa36989863a098e224f8f02612a4028d68cbaa884f03279986e09d8612391a5953a0eaee8b7984a0708e5b07d8e25369d4624d1831a3694e3b9fea5064d18da72b598e135ac9e6347986e09d82a63909caa9928fd1346e36e18a986e0888d1a07f803e0b682e60a082361af8422103804279d9f967e69fae9dc8d2634b8d82317a01d346c62a61b82223479346346984a1618fd2103865a7e69fe6108a4da3e686be00281162969fee7ee9cb22394d1b18a82161a282e608286da381aac2a6d4cb709d86120bb95520a98e4272aab765d94c0b4d181ca5184be36388db66354bdb36c8dce623499335a8cb5252dfc6088441f029a89d042c46e042841d176c5da06fa2d9239c45274748db23688e6818839282c48e70e1837a86a48db840a0ce0eaa03520bc6be1da47ab0ca800a00c81221ea476ba508769209c84e21293611edd65a5994557a5085561dac2e20a08421155c6be08da9429ec9e8914dc53611f847a73b4537766848a73444777619de612b9cd90aec216a6d42af0ab82ba7e39f8a1219f7d0aec2ba11d847e80342bb7f084aa7f342af1a19e8a0aba9420ae9f8e11c9f790aec47e1199fb10abdf7e7f384967e5a9427a2422b4f2834a50e417326182ee96940cb08285267f740c703180ca45c82ba05c908a08a9096155882505cc0c609a80ca45c817225389e620e8a223dfaa8eab7925a19f913905cc01600c813600980c60ab81720ae917229e8a7249f815a30791462fa9ced0aec0c623985369238d6627e82ba03291721da907641f862a9fea3d220a8d9a4ff8cba2eda0391dac222923864247c9212264a7fa1da9041190c15a1ec89f220aa7769818e123c6aa5e91442bb14d88e603182ae45c869e) (ReplayFast.packedGroup 6 0x2db852539de1365734cc318a822236a8d2a9f88d8a3608cc26ca9b2681091a616e88ce7c6985e58281ca4c84cc335e8d823628222157837610d913284f88ce7c98aae327a8d6014a13239d88b23a28cc134acd2a8228faa10da1395a1c2221b2862a40a86022e796855a2d86e61287a69be56871b2862a088a4da40a5507088855e18a967d180d506180567f5d3977219b951a0bb82f64be97660b0885a3f486365d5567319b9771573e04210fa08543ae5ea56f4b7327982a515fc6ca1b0862a81f952a85c843635eab5684b455f15f855e18a95e915fc55e18a8612573943e15fa7fa0bb986254e89e609a82a6390a35272a8f829878db6482982661a98528e38ab736f986515fc62a1b086ca15795ce59c8b7250f968e4c8857e6d6a1726d58ab63628d8235e967e46990ea7cb88ce072985d15fd32250f857e16583ae0df982661aaaee076985e0729bda7c780a69339cf959cc55e18aa7ea5a3565336d98692dcd43e817a056582932215f8596609986aabb81da2dc985d582c2ee54e867e5d355cf157862a61b53ab32ea401157c55e518827618496b21e9955e4eaa7fa63b89e60a98e4272aa64a5dc55cb19997714eac55e4ea9345543e36e63e53ab15794625ac87a6557827618498be9bc8e4272aa9725dc47a70bb82f64d198ee0b0884e62f455f1b286c215787a6817866219a866e54393aa4f294de4ae82f6572960236d9609543c2ee54653ab15787a61b086ca817866a4be855e1e986c21b2a05e19b866a198a05618485964ea80ba51793ae0c682f603381da5159c125439f154eae05616582764ea82f65db95cb815831a0769f16072822660e98d6704950f36f81028e3913d4eac59654d8302556a6d25724b730729f151e9c7a608884c657147a71388221157c22204f855d177e1b27cea1a634988b2637455f5438d7a3608d8a1b286c218a93aa573866e177902a0e8837e0eb83b26a68b7216e9d627619ba27779a962ac9b4e2be8daa1579de68c88c5e1e94b7382d9c42844913636a8ab26d38afa846a322317a44e1e9e4022418b71177e2ca177890259c967e0df87a6ad58a1a2489b7235096511e9db3646c87a636a9b6559fdb5a6d5ab5559cc3a26a99aa2ad555cf22195ce0e89dfd573db5e6d8ab554eacd5a1b286c218493ca09d93aa537866e221840a1738ed2394a6f257d550f1b2862a573866e2ad813e59c950e4f256730e896664d88daa9eca1ad599c4467678daa9ec9de5594cd2655655cf1b286c204f94e35389dd1572c5963f9955aabb954d548cdb64d0550f53793ab0bb82f64ae96020b0884e57d4ab74ea8ab6541c45278253e3002a7ad337cd7a33746031809d65469cd7a46953ab2ad9dc944cd13218a8d8e4699aa63ea9b4544cd1326a851a71b2862aad58cde40a50273628d7aad545db46c85d934dc206acb4b6f00a814300381412ade1369f89505180e056822a08610fa7e2810448352e8db652c40bb02e94621b286c218aab22713a2ba149852a00a800e120950e8b7943a1a781e250f866204c8885120c62a02e852a8ae94621b286c250e93e250f945e19893aa9f5a17102ed462120860202e866a198940d02ecab63608d7636194621808d5a12086ca1b086122db822202ea19e6d79b6250e93aa4a0945e8328d368178446843965a77493ae04582ee337929a04c9f36089805a7174d378c2a39e56b83ce865a19a2719c5e1d7944502ec6c21b28ab63608b6e35d8d86120946218a952246994e2409845231395ce6cb9b328b9a7c629a943a4ea945a14f945e322a03234d8d322d780b9409c62a1b086ca51884822ad8d822db952235d8d8682a9b866e08436594943a4eaa15a517a7c68868c3a4099459548dcba3b5800a78d843e1089dad2dbc22254a8ed677f4ab7518860235684821b286c21848ab62db86624f895ca548965a4eb82f651584e213a8db64f2945a959945d596c27a931a595572c6021b086ca51884822ad8b6e19893e235686124ea945e57293ae09ea5963978ec6173840e50255cb0bb929a15f84ea4f2a56651653ab161929a9fea831469e07677d845210da1c63eaa1252dbc48250e4ab750e866285ca1a285a9282349a0ca5178d3e6d39c5e2ad93ca88a83ae8174ab70dd83d2817a222857460318a943d120c62a50f86c246986023608d76361856251886ca18a861235684828c282224ea952a2ad8b6e5949b628678446517a10e774ab2e8b281160838216a064b6f8c291a68179b3282a843e573a2ca27582661738ed239a945eacbaa1a5724ab73478db634b8b6e2ada0a52dbd6528668ab72ad8afa2db8b769069455594c3a24f253ab19b95ca4ea945d572eb2e08593ad541e17a34acdaa822845287944831588d2a51793aa541822236d8d2e12095ca867a10e86684460f4a05d120c4825428a1250a55cb5728ed6573a0aa10da159573c43e9d455cb43783d278c411b002811a72e90dd542e2ca93684229d3812a54253ab19a93aa0bd95c336d9429)) (q (ReplayFast.packedGroup 6 0x614a38e61940bb987986d014c62a184848614e80ba0cc80520bb81e261b985e54e89ee987826a39141e312180520bba7fa0cc853a02e861209d81e25539552a41884e55141e3121853a02e8276014a7fa184a596397a3520788b7263b41e3121a596397a35214e80ba09d80529fe83321848b7232d89ee63540530cc848614e80ba18a86121178a0a340855e07c8052198867a617953a22381ca25182f6618829a3908e4a8d48f5a8f68f821cb823208b96e608ea66261a80c261495ea207ab99014c55e1178332076869e078848614e80ba01486ca1b0862a18486027d088ce072985e356827659685ce5538ed20bd8e522dc98d5180c55e0cc81da121853a02e862a014a2ba1b08586180875208981ca637888670c853e71d4887018a8aa1e9dcba34f47537cf853e7c84603121855e1b086ca014862a14ea2ba0cc81da1d4869e07887a6089818679a8602a509f291e9c05245495ae121855e16186c214e833207680ba6f781ca6378d3e3b59bad1d4e1727cd9282089a0ca4549c5d157c45e1a78332078848614e80ba014a39e1b286c218a86124c89336356866227b87521e988ce14f855e832a19656b91528669c5e34b875e4d089c64ca455f12187521b086ca014869e0cc81e2117862a4c88662184853a02e8d5a4cd89ee1e988ce14f81da8e7855e221860234988b24d0a0fe56b8d3d1e9c2761738ed239482a5157c48614e80ba0cc845e18a93221988276356869e07880521b086123608ed61578e423b085ce10f9e35157d32209d855d1d4c48614e80ba117862a4c8866209d8d5a18485ca3b48e52157e6f24cb445f0cc869e078848614e80ba18a86124d1986e638968a1e98ad65574333121853a02e80528e786c218aa8563f8891624e896e259833263e98ee4d198a661b96b233c858628081f21e9968a5579b76877a59638e8e621d48e290ccc052121853a02e862a1b286c21848916259896e243890a8e78fe2a15855e14ea2ba0888d5a09d86620cc933a62698ea07c923e23385ce3b2a3da90443330cc8db6117491727f85df8e785dd233e17210fa1b5221e1a278f843e9d8a21d1e3e4da1088a5a73146037cd9d0610fa7627d145df304a3c1121c62a01486121b0822212180ba61286ca60985de611a39ea15857e60e89ee35682760a98e423b0a56e5d245df61285c2177866e3a245df1779dd285c8ed6349a1a1177c4ea36d984260fa48e9fe82f660b931e54d895a9c894fa95c983a266aa0660d448701483321b286c218a8612121845e177986e5d38db661882f654e84c619f815677481c67ab45df184862a01483321b0848611785de5029772806a39e9fe82f64be951a53e8fe25d845df184862a01483321b08486117840e18084c6177460319a89dd177c6ca1b0862a85ca10e6d88d26ac2a1a23619509117d76e63e945e61a866a1038d5a09d85ce3b38e96131845d121c5de56b85628b18485177cd0e34f8d4a8b1890eacb455f5949861121cd0e913857111acdb662f4053088813e01486ca1b0862a2219ab25389ab640940530148cc506fd3fe60f4053014855e18a84c6330405301481be331405318a86c21b2848639d8d8244c8916362855e0dd9b62817888633788cea35805106fce76360855e18a81be34f86023308d2263e866a61a41bf15781be18a86c21b2848639d8d8244c83de8ef853a0dd869e3309c5211a8d261668eb639caa3680f849e81b420f5db866a63e41bf18a86c21b2848639d8d8244c8916362855e0fd83f22ac878e331832e15885de00e820e06f8572248a2fe37e45df1b0855e1b283f21e38cc61588e76360862aa6d85329138a6e177478f18a86c21b2848639d8d8244c89166d888868c7a421177ce761b2855e0fda3be2ac83f244c8d8236284861b08aae2f0a0e22da80ee1e4878e04f8a2e8f0888607685de5434aaf15786ca0fc83f639d8d7a3628aae31d8d4e027a8263508032a25a66d353c55e1b283f639d8aae31da3be4488d41177cdaa1774d4339d86ca15783f62ac913236286c204f8886331832e37e857224382060858a2e0c04cc718a80ba15f96892abce761b2855e8c683f5245c8fe24591b26db9b526d09b5e3508d269f940538689f368658aae349805222c8d4e331513339d862a3e64e771b2813e39d9de13a2d53636d82f660f4e7704f86ca34a8e8a44c86c2774862a39d9de636a986e1e995ca55751331b086ca774862a59994613a2c6ca04f9d5d39dc62a9ec4d2b4d89d5e1119d9d15fc57e5d386625d24603157862a1808cc359f9409180c55e1b0862a180986e277c66655787a6518460319a867e54e82f60858b6e6188db636f986a619ab2e8b6a56515fc66a19d9825121c6ca18a8222121a05615f86ca1219b5a6d5822218a8d8a35eab56330457f84da43e108448715f82221b2862a277848634a8602a2e8e7534acf9a330c13e40a457f08886ca1b09b7e54a9b7a362857d277d40a08886ca18a95065a28daa5a18d2a9f88e7633089de) (ReplayFast.packedGroup 5 0x5a933a548934505ac62a01480ba00f80ca046820a05a82e20b9828208584220ae820d05ac62a02e803e032a942014811a082804208382ba06fa39a085a9b6269806a718816a0b5420f7e8840e3f4a7bd06fc62aa50805208282ba0858e06a6d9c620f59c0605acd82754820d046c20a27eab92258a6fe24381daa50811a010816a14181be0aea9b6a6283d614ca70a70142bb14984ba15fa98e63e41bf0769fa27bf840e0b3416b27e8a363a38c7e48b82d5046d3464be9342103866a36c9dae4cf8e8e48b40cb18a805200f831a046882e1af820a8df80ba05a82ba149833215f80ca7e884ba1039231032c20a0ae84fe03281bd05ac11a1af8a1a014862a05aa39a8e5821638189ce274ab2e0f685da34f416b0c9862a014803e0c6811a20b86be08280ba1498de60cc83da15f8d3e0108d82802411b014862a046816a15586da1a281e21e384320848c2905ac11a00f831a07680521b6823602e840e01480426fb9f9a7e59fae7ba83ba1328d8208981690ccc1da518934663881ca7bc9eea16e9efd046c05218a811a15580a61b6868a3a0a4d90b3d762095d40a07292f9046c0ba0148a1a18a86da22182361039136095a44e0b38d8635d8d8299b9f96286811a437805a9408a7e536425701488860958113016a85a0444257014908105ad33e95992b900fc05218a81fe00fa35e05c8986221816a1af81e201781fe0cc82560b6433328689be274827e077a7aa42042674378d29095e85a420416b8d7817201781fe08282e63a781de027a8563358d3e0fb878a6bc403f07fa7fa02e805218a82ae05a82360b9803e5db416b09582321a2816a38186da36f8db613f98f1095c66a07f81e21038d5a184853a09584c21af820a0b782e684b8526099814a84985ce14f8ece3a884b50abc05263b8d1a63e4257103a79508cd83e6128db661141e3108a94204a82d902ec62a01480ba54e81e2618986e457915a08c932236d986a095a35e05c82361a286be221805e0ab908236f98665b2abd108cc62a615862a50f805202e953a07898622798612a13884e3e0a3523c7a6f20a6826626881c2072a2321f5985e1be804227f88d6232a2ca35d8901078d43e9feab9225881da4c8985e072a71902ec62a184805250f826a078985e941986227982a63909caa02e9826abb822f594986d078c26a27b82a63908e4a72aa3da02e982661b81e261889fa9fea3ca4c8985207b8aa1078c9ee0a9a3523e08db6a41920a61a8862))))) (q (q (ReplayFast.packedGroup 4 0x8e7921a82e87da2eb9b1227541430508052059811a087831a07688925d841430148042059811a087831a07681420b39f09050c21e059831a07680528df803e02e8d829d8a8d634f820a1af8c7a05082af63582936388dbe636414309d805218a888e27b81ca0a79af66be9efe7ba9afe390a31e16f8eda1eb81420a48251082c20a0729f627bb84367ba420b55392fe635416b0109fad059c11a5db811a00f951a01480ba5dc94fa36d97669419761046c0ba103803e014862a032811a1af9fa2a2e9d39046c05218a811a3e6878ea2e9d2a2399d49046c0ba10380529e540cb199866a557403f014862a04686be00fab9224381e2191403f02e820a09d8612032811a08d863200f98fa356a56e3b48e529bc98b900fc0ba082805200f80ca046816a08d840e1af868a18c862a17082ae35682ba95b8db608c8ec61618ffa841961607884229ec98c624b81650aec5c2356a56e08c8eca3b181f21618eb23fea3ed082c05202e803e032811a05a823610386be1a2862a518945e50e8586a0cab9224381e2131a10506fc0521b6411b014811a1b6416b4a693464be9342356866a95b8cee3b18ffa36d8db2585933a4cf90464cc411b032803e02e805218a811a) (ReplayFast.packedGroup 2 0x81a35a71eab2d032d55e5dc80ca055820ea509e81059c96e245414321186fe1f4411b046821e014862a059814208286be9ec831a5d881da0729efe7c38daa5dc420b0508166046821e00f805218a820a07697620729eee0ae878e7b942bb1149cf23ea9f09082e2ca22689fea15a2de)) (q (ReplayFast.packedGroup 1 0xf80ba014862a184955e35a946204693469fe98ee55780ca082984a32b81f6197a6ee3899fe6070853e093a5d67e29b4e847420b261a402) (ReplayFast.packedGroup 0 0x83c0628ed40cb))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7316170302288301060),(15,25953648173),(16,22859012653),(17,4758338403678032390),(20,50690721),(21,8262059592213),(25,16317709918405),(33,16797136160921),(34,1108825958294313782799),(36,20426555928),(42,15833585258121),(43,25675243146),(46,25953596461),(49,105667),(50,25953631277),(54,1533938095213525529),(55,16522789576750),(64,26887663753),(65,2995145783654937),(66,20493046666767),(68,11016496290441),(70,13288237971993),(71,8388201370433167),(75,54105771),(79,141),(80,11688991352199753),(81,17211738929340),(83,435270907101345798175257),(84,30254925505),(88,2820187341733405),(89,55921305),(90,16240655489578),(92,17137095488136),(94,54082703),(95,33614573781),(96,19662099986958),(106,7009610039469812233),(108,32140282033),(110,28501166741),(111,25953925808),(113,43327117),(116,15487835389582),(118,55652501),(120,12804815928982),(121,10106657350383135),(128,32271024193),(130,8773990363250841),(131,62212745),(134,6838365632402564),(136,44),(138,12529505685020),(139,33334805050),(140,33344810038),(141,25954172462),(142,19253279085081),(143,62215818),(147,21515020424),(148,8353980147661466),(149,20423400469),(152,17135753573000),(153,8315629300946989),(162,4512232880514886826),(164,32267878996),(166,38133578260),(167,19527747515417),(170,31316855428),(171,32271083604),(172,19657937923086),(173,19662099985430),(175,5156593958729039374),(176,3418389581412889),(179,28494027797),(181,16240655538221),(182,11016497343630),(183,13078217176214),(185,13078217174158),(186,13078081645710),(196,21043877537298),(197,2200999019570541593),(198,65383064),(199,10915271776421398),(203,49901219),(205,11759150178276366),(206,44124804),(207,59855013),(208,30645766788),(209,14315832778760),(212,10351220965264902),(213,10351222039006729),(216,24471752326),(217,30917873831),(218,30914203270),(219,16518878650465),(220,30917873286),(260,17141399108760),(261,8707407369032345),(262,33349025984),(263,32124522121),(264,48846474),(265,31455794855),(266,61429386),(267,31455794826),(282,31769164),(285,4293630721273126959),(288,8741145928312860),(303,33344802856),(307,11263473901919785),(318,5390250208644323368),(323,16317839139496),(324,8737996955695),(325,8316453934667821),(326,21043475932690),(330,25012299435),(331,32528492178),(332,32529540754),(333,8385307085922863),(338,30253613214),(339,5588936221332884502),(340,6838640511356036),(342,16518897267264),(344,25549431974),(345,2310192798877575644322),(354,17141390192705),(355,14503395373128266),(356,33337147932),(362,8315629299851309),(364,28639590047),(365,8389227854724655),(369,30254925972),(375,29584632485),(383,13081982624938),(389,2898338867443280927258),(393,6992122648472062980),(397,33472999081),(398,10068165572442649),(400,5439185239581),(401,23666966573),(420,5047133657292880409),(426,203625),(428,5439181568520),(440,17074701305409),(442,14327059314675206),(448,26202112540),(449,17068653077056),(451,8737996964399),(452,17143540560535),(453,4403973803595639497),(454,15146926027397),(455,31328412357),(456,33483506377),(457,4115038294071675529),(458,30657317508),(461,2820188959703599),(462,15489718126728),(463,4439684908055106198),(464,4439684908055109270),(465,5506294627869),(466,15833181032070),(469,8739484307071557),(473,4088545417140809),(474,13081709985951),(476,1071787896534285455880),(478,27702140550),(481,28509047433),(483,48846501),(486,33483477621),(487,8493754353799816),(489,33481116292),(490,13079693835915),(493,8742247061315624),(495,2198916836179791387780),(496,31461054090),(497,15490521054360),(499,7731419430710704157),(500,22829382801988),(502,31858448010),(505,1173570162493812407343),(506,51190404),(507,7050297304174601),(508,3418941755776543),(509,13449173917031486),(512,8811239142405263),(513,4512023977606591631),(514,16383207118022),(515,14321487285390),(516,16383207117966),(517,16383207115918),(518,16383071587470),(521,7895063665613336),(524,17137495516292),(533,17144230560425),(537,4473854436850198),(545,65358473),(549,8776878598490248),(552,16317849118379),(555,16724383329942),(557,8346679073872457),(558,850138489812765391385),(559,11970670340647444),(560,17143945318031),(561,850138490570292607508),(564,16796599290004),(565,16797136160916),(566,4186670920545378345),(571,13449173914914366),(572,9576824807895566),(574,26883467913),(576,17209454072986),(581,56732325),(583,16243074091148),(594,16243075664012),(597,3981273227606553),(610,4920750979755555354),(611,22831403409485),(612,32812922551),(613,3981133779582493),(617,20843670148),(618,2300769752567859200153),(622,15212555105962),(625,17142341011592),(643,8809518870918810),(648,24202299093072),(651,30256771280),(652,28496179220),(653,30256767136),(654,30255718560),(655,17143552896681),(657,12886153900104750),(658,17143555255977),(659,6803526734648457),(660,1177863036638564007031318),(665,63036067),(675,10915890115400217),(677,5439189171741),(681,47399836680),(685,16517672256058),(686,16042431721685),(689,16317309628629),(701,4494185912330713250),(709,6677218728968),(712,15487835401887),(713,215649430980113407581558491593241),(714,213845),(715,181077),(716,33483509464),(717,4367979984651125922),(722,5506294627866),(731,75405),(736,33616410741),(741,8354870812833434),(747,33737496202),(748,104107),(751,25028547105356),(758,50393713),(760,30120407636),(761,8741140020888104),(766,3417907064484366),(767,16243347257010),(770,20434168341),(773,63037151),(774,16799285475515),(778,6415673073930374),(784,49369253),(785,4088545416614441),(803,6676138447385),(825,1755833985929707070602),(826,1736990112672209195556),(829,1145030521620654243791900),(830,16593392080073),(840,32810014841),(845,17136699139225),(847,65399016),(849,8777846453816024),(859,8847113526539938),(868,64084156),(871,30253355662),(872,221977),(873,9998692601051674),(875,22995357317),(890,32274499755),(891,59853453),(892,276136600307031751799606276),(893,22967089926670),(895,15240887951174664),(896,4258024415093407789),(897,6697837125517471),(898,207625),(899,17143552112802),(903,217873),(904,221969),(909,25953136304),(910,3418389980396057),(911,199475),(917,221981),(918,1749582217047980564),(922,219935),(923,221983),(926,1034912775656792148484),(927,199463),(929,33480855193),(931,16591650660000),(937,65389269),(938,44911245),(939,211767),(940,215863),(942,203577),(943,204601),(944,211771),(945,213819),(949,64309901),(950,7444245549811274778),(953,8531211309384866),(954,17070909859886),(955,1660426739395105288),(956,1737170469836129591343),(957,4921350010118616078),(958,1736990112672211292710),(959,7786378383466204182),(960,31333109385),(961,65373845),(962,15487836438062),(963,215881),(964,2290541937913772570),(967,213837),(968,26334344286734),(969,217933),(970,219981),(971,170769),(972,211791),(974,2995972840634905),(975,217935),(978,174921),(979,215893),(980,174925),(982,7444104811786046486),(983,201581),(984,7570346339377648666),(985,15490523146381),(986,199535),(987,204673),(988,14521590422153),(989,188199),(990,17205151221402),(994,12529534795304),(995,8174891275718697),(997,32125834919),(998,62223531),(999,54625950),(1002,31858448013),(1005,24472538767),(1006,31858448039),(1007,47270115401),(1008,12885122301066798),(1009,1750639123141246489),(1010,5588935808879710742),(1012,65061422),(1013,13219148102184),(1014,8811378329066116),(1015,6621339170650644),(1016,30254925989),(1017,4087236378506265),(1018,1659510221278818836),(1019,62964270),(1020,211839),(1021,1533514919464677910),(1023,813190783305485917192),(1027,28368793254),(1028,17212674248857),(1029,7434744928836),(1031,3811454284453059009050),(1032,603209015174944097327197318),(1034,6204153847115821),(1035,22995357327),(1039,50356783),(1040,63014542),(1041,32405560992),(1042,16592989691593),(1044,23380213643801),(1045,15490523146377),(1046,11969020128410137),(1050,16454074589839),(1051,18706885270030),(1052,33483506371),(1056,6204153852401709),(1057,4402421487771888176),(1062,14595390725148),(1063,4006951489216804523),(1064,41494159),(1067,25682068111),(1068,13766481484425),(1070,2819016825256462),(1071,15420035998280),(1072,2642359444985882912815),(1074,11970670339856969),(1075,51199119),(1076,16519543431756),(1078,1389681411450745870),(1079,8315216172442157),(1082,8742238191927838),(1083,4258024827672092717),(1086,1534043924283275801),(1087,25953136288),(1088,29765887335432),(1089,4258022345425574443),(1090,5318195852086909998),(1091,38273048584),(1092,1035021001272032513551),(1093,8495405637407368),(1097,31871303857),(1098,3752774903435121166),(1102,31319215753),(1103,16521157947925),(1105,16593262585521),(1106,20218437193225),(1116,30913940105),(1117,8456771293439527),(1124,6766951976423452),(1127,12804412702248),(1130,15418982744719),(1131,33484271257),(1133,8316454741559356),(1134,18702447434271),(1135,12942928595084),(1138,4294052922707957263),(1139,8777844830323358),(1143,1108825958293239254543),(1145,27660926479),(1154,47270105629),(1156,3981133376929309),(1157,13766482530950),(1158,39922315),(1159,24469077563),(1165,19670836737567),(1166,3429363253768696978),(1168,8742248285561509),(1175,31853726340),(1176,63036135),(1178,27693751942),(1187,16452051345033),(1188,17143550546585),(1189,61962395),(1193,4259611841992947874),(1200,7472853366646793),(1202,19596479599124),(1204,16798213057224),(1205,158762689732155055017412601918617),(1206,4474829685622077469),(1207,9998691795745306),(1208,3419218116632590),(1209,8315216172445741),(1210,2995146326817305),(1211,4494186877221950114),(1212,1750498385116020253),(1213,4439647520219540623),(1216,16936903241),(1217,2713461426760724),(1218,8812203233879211),(1221,27690294799),(1245,7472851212339736),(1251,8459662896971800),(1254,8742237385048600),(1255,16513107280408),(1258,33476931189),(1269,7892861297381404),(1272,55650955),(1273,16524005974665),(1274,8316453934678061),(1275,63824111),(1276,29579114143),(1277,6905775928936473),(1278,4475041479177578536),(1279,16517135385142),(1280,4087237056412185),(1281,30115922460),(1286,8809175004828831),(1287,7261269054791305),(1337,14312746803721),(1340,17141265645652),(1341,2995146723179033),(1343,6660861335754772),(1344,8736599026449436),(1348,61429381),(1349,6677217972756),(1351,12806291783231),(1368,64309909),(1386,8742247058685982),(1392,15410240183324),(1400,17072539065384),(1412,31316856454),(1413,13449173369910831),(1421,31316856463),(1434,17074701291560),(1436,8471206943),(1437,17143550808729),(1438,18702454251561),(1448,2713671484325405),(1453,8178604278108836),(1458,17143552115874),(1459,2820188948675092),(1463,7894094072543773),(1464,16847688448537),(1465,19251257945108),(1471,7471610895302175),(1475,33483506383),(1479,13764332950150),(1481,161565),(1505,8738530569809983),(1533,24471752335),(1534,17070110555663),(1601,6626366312178221),(1611,8459666923503670),(1657,32266358865),(1663,17075369240229),(1684,54077071),(1689,7857613177377294),(1690,61429391),(1691,37558916),(1698,8318861532272685),(1714,25009410213),(1717,33349025838),(1719,24471752329),(1720,32125833383),(1721,30914203273),(1723,17072545366062),(1733,32927468173),(1736,31316855437),(1742,10351839440555529),(1743,15415728427036),(1754,17072545366044),(1762,8212343651896452),(1784,52529829),(1792,32808217236),(1793,8314526829172761),(1799,8174203805159465),(1801,3428939870916075016),(1805,32275028708),(1806,30648126089),(1812,4294123993434185224),(1816,31319215759),(1819,8742233087967793),(1825,3428585057472503337),(1833,19257704591892),(1834,211743),(1836,59853444),(1838,64309892),(1839,17131724417160),(1841,59853451),(1876,32810025081),(2033,8316454739974189),(2053,16386965454961),(2057,60132028),(2067,4185967233640484909),(2080,32274470565),(2100,33337213025),(2104,61180553),(2117,2180108711771348426797),(2119,33484820633),(2131,8316453904472613),(2136,32122162831),(2186,61165733),(2187,4511425704497862283),(2188,22827905619012),(2193,30249678495),(2194,19662508932637),(2195,25543124622),(2196,16383207117454),(2197,23376050819604),(2198,16383070510219),(2201,8495405637407428),(2202,9857680237408788),(2204,7982875949593),(2205,1533938094002418198),(2209,1088250721305268557792410),(2211,65885834),(2212,4439155489700911166),(2213,16524812852395),(2214,44898948),(2216,32275027111),(2218,31858448015),(2219,17209454042763),(2220,147217),(2223,62740109),(2225,32932193957),(2226,53310635),(2227,43326090),(2230,32932193938),(2231,65383060),(2232,8777844829810342),(2234,23801450149),(2235,55675557),(2237,65392839),(2238,32931145381),(2239,8354875116201114),(2241,28493287044),(2242,64311461),(2243,30914203279),(2244,44124813),(2245,25785824797),(2249,39131786),(2250,31585291913),(2251,32275025067),(2252,8142874722520726),(2253,13078217174155),(2256,147229),(2257,11759150178277958),(2258,1659615777616837140),(2259,59093152),(2260,213789),(2261,8777776389260450),(2263,17137095488148),(2264,2092772301059929108),(2266,174873),(2270,19597013317151),(2271,65389216),(2273,25146769567),(2274,33484825289),(2275,33483494071),(2277,15212553781407),(2278,13287462878874),(2279,101029),(2281,17132664728724),(2283,33618510524),(2284,146201),(2285,62212740),(2286,9998692604721684),(2287,62773993),(2289,2198555448270330287631),(2290,30256763552),(2292,32806896315),(2293,8777913827689634),(2294,215833),(2295,59091664),(2296,32806893723),(2297,7327988395053576),(2300,32812422876),(2302,19734845469716),(2303,4494186806629205154),(2305,566865534806481813436712090),(2306,9857472864203286),(2307,9638999519257),(2310,32405567689),(2311,30256742041),(2312,37033097),(2314,285751209068872729145651734),(2315,15212555105970),(2316,25146769038),(2317,4494186806086564002),(2318,33481142455),(2320,60140233),(2322,17143962128088),(2325,3418323278641678),(2326,19532855917076),(2328,59063961),(2330,25813872688),(2332,33484826777),(2333,19526673773588),(2334,171793),(2336,19592573626376),(2339,63292105),(2340,2300843185038520583330),(2341,1533796807164049945),(2342,17279518606498),(2344,9998211568384537),(2345,19662099985433),(2347,849633063622406318088),(2349,33484812405),(2350,14868009003144),(2352,16930138055839),(2354,4185966542411823145),(2356,17144231355081),(2357,32002907849),(2358,61437099),(2359,33481125529),(2362,19661164658205),(2363,10351428197436934),(2365,59089056),(2366,30922330279),(2367,17143544238745),(2369,59091616),(2370,33484298981),(2373,19657938711054),(2374,65389264),(2376,11757088458445326),(2377,19257708261896),(2378,4403621339513583778),(2380,16589230019214),(2382,13081841052814),(2384,1533938094001367048),(2386,36544749576),(2388,2784866206236182),(2390,170781),(2393,33484300969),(2395,5660817893910927901),(2396,19670831480345),(2398,31733151931),(2401,32405557920),(2402,4186389445971357828),(2403,65134816),(2404,28395928854047),(2405,38401764895),(2407,7984500744212),(2410,16386830994574),(2411,47270113357),(2412,4494115958587740834),(2413,26749511816),(2414,33612163693),(2416,28493292685),(2418,17144230531737),(2420,4494186806623421593),(2421,33193800340),(2422,33479305881),(2423,3811453721503374023194),(2424,4258024827678390317),(2425,1443936746956665878),(2428,14868010840712),(2429,14863981678613),(2430,8777498683327641),(2431,16593256024708),(2432,32939020485),(2436,2092772303757417028),(2437,22962928652831),(2438,19662099986966),(2439,19670830431773),(2440,31862131332),(2442,3419217036333593),(2443,19664381686806),(2447,33483240145),(2449,14183095672457),(2450,38401760799),(2451,19670828334614),(2452,11566520275590),(2455,38545963081),(2456,47270111824),(2458,16587347818665),(2462,17143962131121),(2463,159513),(2464,61429389),(2466,61196988),(2468,17143962106033),(2471,62740106),(2472,8777432656093865),(2473,4903897735993507353),(2474,33349025889),(2475,17143550808771),(2476,13288141057712),(2480,2630862100785962719770),(2482,32273425063),(2483,33484292791),(2485,3418941748950036),(2486,15420046226005),(2487,23384650990165),(2488,8458838263244824),(2489,32676886716),(2492,19526681901594),(2493,6626779440683053),(2495,15487425658510),(2498,63824109),(2499,19662099986969),(2502,42018836),(2505,16655259887259),(2506,13081982624922),(2507,6626775386840621),(2509,44898953),(2510,16524811281039),(2511,19735516558356),(2512,13287999749779),(2514,15143566666931),(2515,33350342356),(2517,8176613290488468),(2518,8809381163263135),(2519,27686410886),(2520,62212749),(2521,4259506151437727906),(2522,15147331820165),(2523,33344815230),(2525,14536653854227997),(2527,25550734906),(2528,46219312),(2529,8495682662785167),(2530,57055124488),(2531,18702051586574),(2532,8494304916230809),(2533,6204153285859882),(2537,62214309),(2540,62747819),(2541,46484105),(2547,55984536084),(2550,27686410889),(2555,5992634760854061),(2557,8742248285567144),(2558,59081369),(2561,181009),(2562,12938083881532),(2563,4258096021861596205),(2564,1755833598076016681005),(2567,4258096021049998381),(2568,99981),(2569,21649759878),(2570,3392910653373043239),(2571,22588495497),(2573,17075377129693),(2574,16655125669525),(2575,3753621256284446765),(2576,4185967232828887085),(2577,83597),(2578,30659676804),(2579,47270107673),(2580,16592452820682),(2581,65383108),(2582,37558921),(2583,32931145362),(2584,15487834337940),(2585,28103232137),(2586,62215823),(2587,14321487269511),(2591,32132126375),(2592,14173135715855),(2593,29963607055),(2594,3826102565609973824),(2596,8460291059063945),(2598,114319),(2601,30645766793),(2602,61164169),(2604,1108825958292836601350),(2605,7859057902819373),(2606,48846477),(2607,32939018893),(2608,31865277060),(2609,31853726349),(2610,6556063871077508),(2611,60642954),(2612,62215821),(2613,31865277069),(2614,37031556),(2615,72327),(2616,62740111),(2620,4367733418503521393),(2621,33484804777),(2623,45793720393),(2625,3418736001301018),(2626,17140997254809),(2628,7985977137737),(2631,16587347284640),(2632,3067382912752306696),(2633,8777495992421512),(2638,25953123993),(2639,30254924441),(2640,48846479),(2641,33468270233),(2642,33612189861),(2643,17074032578728),(2646,41492101),(2647,31871062705),(2648,10071464107324430),(2649,8460634655921294),(2650,13766487773828),(2651,29175148198),(2653,32927468164),(2654,8495889228341960),(2655,8672011197443750),(2657,11565310743172),(2660,18706885271071),(2661,29173310630),(2662,8315625261013549),(2663,16724382278824),(2664,32529540757),(2665,21243959942),(2666,62212757),(2667,32946379435),(2668,28506688188),(2670,21243958409),(2671,21243959945),(2672,26887657097),(2673,6415673073933960),(2675,7297070828166278),(2677,8742248823246024),(2678,30256766665),(2679,2819016825254926),(2680,11688989202617389),(2683,1948797509168553998),(2686,10462303650361),(2687,22827235056196),(2689,32405564111),(2691,3970782154280478853),(2692,4331348501553250865),(2695,11553609112604),(2697,22455852682),(2698,18704735952921),(2699,19733239831560),(2705,5911824375046506504),(2706,9997661808900634),(2707,32927468181),(2708,28505897092),(2709,25550747299),(2715,7894516067762216),(2716,9997661003594266),(2717,42807445),(2718,7472289619915285),(2720,3898579699181883524),(2721,4512342014166149308),(2722,33479295647),(2725,27699004047),(2726,3357090353393463833),(2729,8459669358027328),(2730,18702452152846),(2731,19662099984910),(2732,28391902051359),(2733,8777914768786594),(2737,32262636096),(2738,17071647),(2739,55405747),(2740,17144227934409),(2741,33481150168),(2742,33484301001),(2743,28394183752735),(2744,6677218491423),(2745,32274994855),(2747,65383095),(2748,8457048060887610),(2749,17143548964505),(2750,19679414072334),(2752,33476149947),(2754,65893547),(2757,30914203275),(2759,52478545),(2761,7894587353676952),(2762,8775501783052946),(2763,17136699139222),(2764,3377775690885187002919),(2766,2093335735417737736),(2767,61170341),(2768,1921853942472090087977),(2769,3392558803611570697),(2770,59093200),(2772,7472852004801054),(2774,4511425703418881690),(2775,24202297252425),(2777,11559786795047),(2779,1750639675316133407),(2781,19670828334618),(2782,18702454250025),(2783,8811377389573274),(2784,2290824376312674841),(2785,22825489696797),(2786,59091537),(2787,6885977045511994415),(2788,30255710879),(2791,142874858212989384259082943474696),(2793,33619815112),(2795,18702447434248),(2796,17068233376320),(2797,33344781889),(2798,18702320022030),(2799,2995146320525849),(2802,8316453933619245),(2806,44124809)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29639,get4 s29639 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29639 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc2f61208e12379abb9136da3a1ec980a0abc15eaeea47a94841e708e819a0bda37e079996e35e9975079c23a06682f68df89fa8f2a4f6207ab9224398ae07982ae0c5c22204f81e21039d250abd80236c9805079c1e636280d227c9a4a60284da069895638541e70c59a01066c23a27e98ae0ab81e6923819a4d492ae4d7884a38e937a21b8ad63a3419b62b81e608ea48e0ab876e55b994a21280d265d9796055819aadd476f1db98ae079823a92389fa23b9592560886e3a3884a2b5c052088813e38948ef08e81e692398ae27c88ee682a57239789578d488f3331822123bd8ae21280d25d887e79928156066ce6638781991dbc1e608ea48e0ab98ae1db956e38e99491dbd8ae23c954d079c23a27e81e61db935255b996e659a9da6528ad65e5476f62b876e4ab9382484930d1dbc1e608e89fa1f998c2a76954e636a51a2078d42356866e95c8e623998e6e3c38e1e400989625680d20698c5630e88ee1db47e727e8956a7687e635d495735a9a351f9d8ae1f99a4a680a57221280d23998e1e066815660047e762b92126028db233c43176828db268141e762b81e64d4956e255996d079c3164ab938207993890c5c2ae62b89f21f98d5a0c5954d38ec15a1ac8a9698592c21848f4299a8e6eabe48f32a5861e08847e75698956692448328282f61ec84823b68daa2fa8f0a6c7448320a901d0b0c66a1f942af09a827655b423b62b82c20ab94b24a8895218a94be1208dbe52da84e3e18f928f68e2238e868623ca66a51a823a4f44e3b62b82ae52c92a252fa84e3df9caa4ed81ee993942523cc68690c8216343814a15c86ce1309c6223c8d4a25f949d333c686359862a0a1860a90c82163438ccd0abd3360b098ae0ab862a635884ea138f923888e3a1a18e5299a983a32395fd394c68690ca66a052819a03392c2595a38e4fe4e3b62b98d6a138f7e72a884e0c08e5238a954e5bf8e39394d0fe0b04e47a59888138ad5a664aa4ea602463b559977e18e99210b0d45261782c24cd4e271879e1d0b0d8d662b884e0b08221381c9b62728d95120c48252f4a8f08ea67e2a34dfb09daa71379c14a0578f0a9bf4d775678d765684d8b9b8938535ecdb265c41e7079923535dcdb25694d6b68c8db268e4d4f5858bea0578f21350da0a2b5980934ac68a1b34d1b443829933cda062b59805337c56e2f9801e0da4ccf40b8571082e4de2d789862cc8209331c2764b74cc30c086dd32dc65a95b4527287852526ac0c2098420b26a820932be65eadd4c13972a4321a392f52f9c9862cca5ca2f8c36a6b98006aa04bcf37198e12dcc81a03148c38f5a38909fc2161a28d0e15cab2e8e6827e0b986da8b688c12dacf92388ab792b5c85e055a6a62abe2b29454aa37959d761169e21244e386381480304b89d51dec9e2213a9ed02dc0b624489d62008779280c32a9bd90f5024c0924ce49df018925d274d4424c99876620987261f81ca545499b0e1a0d9259ea7a4c949238d58d91242e3568ff48932248be523dc8f63748dc660848f76058dba60448eb9dbabb6aec9881239ea6e58a48933748dba598455f157837a0e08891210d60257c884257d48cf2f1a8568f5807a934a621232e3b672e8d91224dc5a1109c41122e1521229ea1211dcfa6e88226772460f359860d20bc6f21bd880a0314813978881220b843a115a05120be06a112a03d204e5e2853845a845478b12182211d9c1163ea8bae3664753359ab0919ec67a20246c395993a519ee8e22ec880d197e3d635246035448341176de16774844e75b45c318aa57916fc9ea43245bb3e6ab0a366457f3248af2326456727f8d5e3338d95157c55e82f8436831455f113844282d4557615985a1d99851149cbe263744eb77a9e2e10e9dc112ec9caa14a49912dda9a6a4843a6ab448743b84864419dba121c45610f9da910cc03e088440b11ea0bd0b8c1daa9d80c90adc03e1b7411b226ab7d00dc01200d81dd032e49a15940bb2618b328d5aab691c403f10c80ba0b8811a032803e014861212184b609d82b642990aa55489e60a98e4a8d48f4e3e0920a36d95425568b5a8478d3e5b2a5d632ea6de55342b709d8d5a19b82b610289e636d82a63909caa992976d102c4ba3978ec610242b709d82b645f91865b298d627b82a63909caa12ee64a5d942b719b82763568a0a27982a6390a35272a8ff2ab78f8299282b606088e223a88f60528a223b687f620787ae2f388125d744b709d92aa4ce89e60a98e4272aa64a4be448727ea7fa3a392aa4cc8a964cb44330b8811a032805210ca7fa8df933e36c934110cc03e0b880ba09d861210c98e655589e60a98e4272aa64a5da44330328dbe00f80ba0328052554866e13a84321af845f04f9d3910cc0529e0440b95b97650ccc422936801a00a8a6a29d836a14c85610b8c61202e80ca356803e4eb866e09e82e210285ce3b48e6a4eba64a50242e303280ba00f93ae19b8052502840e9e580521af9fa10aec01e00181dd) (ReplayFast.packedGroup 6 0x3f9827661b470b03091151bacd0e072a566934860e36986a7592a49667d460f6589516654427325189ee35d827209d92ea22e8fe664786fe32eaada64642730728d8a642400309c80025b78d0e072829a3928f4e4148cba934a566183a256626460f65699ea9259641000d6de60f92ea000995909cd97a09d861a4ba8fe664d8cba343860d026ccf2026826f3719339026ccf2371869e39c809906bdcfa1a99d05026ccf2460917a60f81ae5d9400325181ca28289ee223940207c869215e8d021928cb62888e2e38c8da23bf86e62aa870a3ab8ff28d48546153831e0a8a45a327809a2bb827209b87f60008df22f786e933cd3461a78cf239cc30e8e14da754598a533cccf218896b133ccc0a3629849183e4d29598cf10d3c202183834e946881e1d1d76a1d195550d3c202183834e25da462369976a4cf986639d827618698424ea8fe5369c60e080a46237f88aa076834e27e89762848d6639c98423698e774cf918a46381ad369cd7a4c4460f1838dc25dc955e193899662f460f0808dc20d3e46225d834e3698d76302934661b984a2518276343860d369cd76369434f9188c0a22a81da27e89762848d660d3984a39cc28634382161a3a43202d89366c186a26c0434f35e9345080ce3a63d8dc608041af1948d021a4857a50081f24ba8e2e38ca3da2888eae3fc8b2a2aa854e151834e06b4e533708e5139ac01a0dc4e53375981538ecdc237598ed38ae5aa21f4e272bb81ad37fc1ca4cf4df764786fe6464de761296a262f4da73029346362c6929f38e3135ec1ca1a4a3b23504d77186986d355cd564e54d6b4ad958e32d9585355d5b2aef99792e1eb52551451b24da33293e41af327894628289ee2238b2632f8d563f387f638f8b8614681ae3d84d430c5829933cd97a4e59a1292596611a4c9461a44cb707c857a89d46bb09aa24a8d08da5137c4de1ae4be309d8ad7213a9052abc4f671b4a9b13584e65a041a337da47a0684a3b072894607c857a89a8ff638c995e6538b2a8954a2327ba40a8da9059263c1ca4d049577aaa3c6842493b53795f657e82af20a82ad244ca9a477490b60c8a9660d48f37f886b67ef48ef1869539238c8aa076869e072862e7be483722a81da1a783064aa81ca7bd857a54d47e7312a1851dbe4da46d46bb15d86b91b6d76a1fc98b518ec576580460f92da361163c26a27b82a28dea361149c1c292e44db27b934a63f86fe41642df63782de36e98e1068c0d220d81a1132c15e37d448309d861a0a9431718882210b7c19a61f423b0dea09506dcdfe3c5419b514823a06681b6a4e954d08ec23a0b7819a06da93a62b89f209a884e0c584ca0a49caa3df8fbe28888e2237a5e6120429309a8e2a9878291132c5260b7431762b82de08e884e06d862a09a89f206682061a0a66a08882da3ba8986343ab2e2cc85721478be10b6d1ba0558ef50a4eb765df405f13f805e8c180f906dc19a08e82920bb81b647491d69fe996a11899766408db665c89868d781722cc80ba0178a76a0e93e207781360079d3274b837214f9d2106dc19a0a482ee07f98ae09d82de21383168d7817207080c2017a4760778e4e06d8e1e95282d90c5c2de06682920bb81fe0c58ee9118c2ee1a286da13f89110a4d85e553819a62b89f20a482223318e4272aa64a11844836259292630429308182925d8884e27c8666adb87e624e88e2030a5f64c14463965977d0b7c19a0a4e7fa635423b636819a08ea7fa36f98d508ec19a9fe829269141e700f86d1074c61e2ee840e13284623a48e9a3b08f2a2638cb5066d45208e819a89181d208e81e606698ae0b784fe04f8d6618a89fa9238d9a4d792c20408c7e8f942df07492ae62b823a079826a92382224d7813e2128e3a4de886e77684c64c341d308e81e606684820a186860bd81d20b7a586243821228e886e1b6a75e99184fe4b09b95120c23a079819a62b8d6618a89fa9238d9a04f848213f8c7e3198c7a4b081029469bc26eea4f61b19ba66eb8daa34b9a4d120cd6627e862a3668bc2088a48e1dba66a38d863216384822158b5e25da51a34296b621b83220318909120cd6627e8d9a2f08d96088a48e284848221bab4a23f89064c2a6f667f860e273880ea56a3b5120c482136abae3848e1a72aa3da18ea526430458f034858e56081c207b93051dbd2c20409ba213184e2576458f03080d221184c65f344db54986b25fc448320a884a67e41e7066823a89198ae07992ae4e0938a4c382c319f89950abc9f21eca77616341e708e89fa62b81e65679a4a60081ee055a64e2198e6668c8e1ea76a78e68041e755388525d881562aba991066c23a62b89fa06682f693da3ca20781e63a382c24d4994a65987b20ab97950b0d8ae08e819a07989fa0bd8e8e8f2a37e120935e4e293864de8d5a33b82c24c3448309d98ae08e819a07989fa0bd8e8e8f289f213699fa6828d5a1208e4223c44db08e89fa0bd8e8e93d881eae4890e62b84da356876e0c597f1)) (q (ReplayFast.packedGroup 6 0x26851e09a97faa77451f0008312036869e053854a0c1886e137d52e562870e56544db2659a2d07ae56e5c98df9053c0da0c484da053a46200080da923934200081ca28e81ea03484de18686ae950995d07ac002653922a48981e9137c1ca000854e657924a49381e9053c0da9188002136831203693a2251a48e05344db036a4620c480da000a48e0c58a9a04f84da4d99372263854d136c0da0c58d6692389fa00089ee22a81ca0a68e4a3d390524168cba1bea3f236381da4218c7ea579d0e1d59d110c4c4da0c1414f00089ee66193a262f814e68541ebae0863e3568276186a4a23908ec21738b8e3f985ca3278e4a3d38ff227b894622e8aaa2828cbe2c98fce33f8e3e1fd83122b981ea90a44db370800263c44cf25088223ff441721290f90d3ca0697740db0368dc60c1c00263e40db00098e902ac9be8f8409b194865654b4093260a791000c34e000809202680da284898622aa48e946886e0c18d0e081a4de46b82a22cc8b1232e8556186858e070825a02a89362298be6403430727b82220c586ba24242a3946a4de31d89faa51886e03180ba3588d9a3208a4a10585d6088813e041e94a09940db22a90aa4299546923a51a27e95422e1881e21b8942552a61232ea5d1026c0da02480020d382a237196de041826a27b809a34391ae8e28cba626841262c409b5b7869e60fa24a8d29caa0708ede026830658042a3036834e000809237188aa1a782a2343a5ca105851e0c2ab290a8c10609a983e89281f63978e628d48eb20a886225a942a360f89ee1a782a2070809a580863a3f29765105c9862cc82063438cdd0c1c4ce5d940db02480020d38306036872229291ae9378cba2c498a65838c4662f43070c18d76379955d104c9ee4328f5639582a50c1cd6627b80da94689fa04f82220c5955e09a82a63909caa892984a34382069378a4a31d8c8288a8d9a099827317485d615a40db27b80da34391ae8e28cba18598ed036d8ee55789862cc869e1a582720d9984a583aaca036977109cc93e972a566105984a5dc98a64c092f109bcc763208949026c7120c2a3a5024c34e000809209c809a1a7841209b42734d1809b026869e104abbe09c8dc66184273026abbe072869e1048d5609c8d0e8e2860d026c69e104809a136869e104830623b88e1026c69e10492b602686ea355409b55c92b64ba9569024c34e000869e0268412137865653d8091137c69e1048105136cdc64ac41073719551026c4da0268d0e8e2934615198bd026c1060268a1e20d44db22a869e2d7a5660768c0a32e84da34391ce7bd86a21ab9efe7be85d253f804208844db13681074d1810661244db4ad940255a409b56c956a1c88d69000c34e000a462137809a34391ae937a38a9728cba2c48dc627b960262698b2035ab39026c34e000809a1378dc6918864a27b84d9105cb5e10544db91897666188d5a1368221137c09a9188d7663b986e2f898bd026c4de15d868e371a462026879a18ec63a60f468f371a462137a566192a5ca341892a2d7828635989862cc88aa1a39766461917e3b980ba4b58d8610598b2980989a1c386fe6318c021ab8c8a96a9ff642ba1e91a3e462959a5ca2d788aa04f841698098b262686fe780464b194864a3719781137c9862cc81fe1374577918868e61286a615d960d1a9c6a61e6c69e91a46a713b84d6579468f63b89ee9598cba9728b5e105861762f98a6a3f90c9137cd0e30444db09d8cc65c9861506bc4ee1b940db15d834a837409b13b84d657740030d3800202681ae946886e923932e0368a0a27b888e4c8933209d8d5a9b0848106be51a21b881e25d89fa9238a1a27b822206b8d0e085a4320c7814a32e932e139819e3858b2a432932906bc2220c5932e036932a27b89421bf87ce3b8931e4cc864a137a6121e692b9036c9ee22a936a4dd937e3028942231409b0d38002946886e25d89fa9238a1a1a781ca02681ae3438216292831e32e90523d58e5692898560a68fd603698510c7c0c69128d3a2d18c7636389c2926802240841af0d381ae946886e923868e0c784da3d58e569289825136c1ca136a256ae087b2645431f4ba831d1a3e51a21b881e25da48e60c81f24ba9946294995506be48e06b8a4a15186a506bc1ca92381ae1a38e4a35d82991a3c1ca2bb41af65892ea647409b072a51a20789fa9238a1a22a8d660a1813e076809a06b868e90c9a7a741880636a9d1906bc22204f831635981ca27e89ee06b829a69e8e4a39389d63d38f261eb905296e87d506bc1ca35e84e634680d2644409b22a81da04f8316072a48e1a7809a1a38a4a14081ad1b9c84a59e46a71a999611a4cb5a899454f4b28299151d8a6036960d0c7ca0a251888e50081f21a4857a340864a2888e2e38ca3da3d686e62aa8eae3fc8b2a153831e38985452bbe3da3d386928959919026c1ca27b829a392a3da3d3869237d9059000c34e0268aee37180024ce4aef4d180030008dc600082721bacd761ba8cba) (ReplayFast.packedGroup 6 0x11fde2a11f9d8d231c122a89464b242a8aa19240a302880f209086dd02bc12202b464b238864a04f86ce1b786b658d88ce2314a0baa5898f1f787f9238c64a04f86b658d9baa7639dfa0e39191231c7fa1f7aa961ad47fb2389ba9192c90a0f4813e233864a26386b623186ceaa587de50b88e2728847e70b464b24283d22af813e0c88c922d88b3a6f8864a1b386de4a587fa21b89fa031a7651fec8ce21e8a161f786b61fe82ca433a49a04688e27289c2e724847e42648e378a9e262389d8d1adca066ea464b04f890a2d89be277e86b62ce8abe0c8948251f90769268d9a27f864a1bf9e19281c1867384a038d5a3d635289062c3438b0e29c7d0eec3ba83649cf0649ff9122c1866fe43c30f09c9a0eea1d10f0c3c20ef9c7d11cc48a11c846e7b349c30e2a0790e9c3a670683c282643a70ea83a6726499733a83a60de9c2d264c2caa89498f1b788f2523496b25288b701688b5251c84e603490b04f894923ec1920619ec523bcaea4429b39238cb7e1a548cf3138c3a88448c750b84d652348bb83181867a648b78a691b522acd920468ce1229cb9220dcf9a3599309208e356264480f2bc8f01201cb022ea87fe30747f731d93e51f8cc824f947cf0169b891efc84e43446974528f761a5479f2b29c391e6c7fe8a544f766999c21bf999513cc4f667384f2588475703b88791d1c1560569421010c0428004743016a5891cdebda0ce8076093472325b81991c4d8761bf98711c3d99a1bf99a91badfc69bd8ac637a463b014a37d175e2de61f45cb055a88115dc5765da8bd25d745772f58bea632454b344852293044db0bd86d50bae0061259f9d032dc5a861875a86040030008dba18e80c90a0c2820ba43530d48f762fc4317a029e21032d8ee0008dba03242e327b8575058c86e15240cb0b880ca25eab4a05898f621b98be0c585c9058c4da058418332e88b5058c0ca25eab4a207a4620008dce56ea48e21b8181032c00237380ca63da48e0009346302a9fa6298d42034a481032c16203282dd163c8721e7418356698be1759585058c002373800236e816225889f628b881e0608745058c96227d8a2e060a41aa81822262f881e163826a0588b4a5ff458f20795861759599060c58e0008dce06084da63d4183000818236ea9f9060c69e06089f690680021ab8dba35d862e77e46bb23e90551abc96227da76a04d921a3d9418325889f628baa061f1889a284828635989d604f8222245812e06046a720a96cd1a8c9e2adb46972baab311a3c82e1ef46530c88a0109fe38609f464f20aa775192c19a521463f21a904918ecdd200040cb34780c9188ccd62bd461b0488a4d06ac39606a46179c28d91047c9ce047460f8359eb212ba1c1175c73654c45cb2a598d1137c7e212b9111136cdba00042e33738001068e39e3f8418340a8c7e4b9409b0349c95000c0ca00082de03298fa02681820328dc263c41830b880ca923aa06633976e13580ca1c38bea057937206899f1026c09a13780ca608818219395bd060c0ca137809a60881822ab85ca03284da56f409b13781820328aae032809a37085cb03282e2ae2981a56d815642e44df91882e1060c2e227ea48ea81a41e0c580ca4b6809a137826a5fe81823978e668d48f3e9bc97ea67c84ca68844df03284dd132cbea132458b13588f513bca163458741120c7b217542e3032869e23a42a31bc86f62dc4203876a12a1289eb506bccd68b789fe8fc8d662338d8d032c00203282020b881ae0a4ccd617241af25d829228f87220a8831609a98ae9bc8a963938e1e946886e59381ae67e42a316282921c8897628f98ae27c94ea56084ee1b98e168d484820a8956d0a4d8ae183826a0a48e5e8d4aa4a088460f18398ae549870e5c39591183d8ae0c595a65a89929174ccd646b42e308082e2976831a0b8c00217442030328202185896a27f8cd68b7a8568fca44a1bb807a1868d0e46b860e934a5fe0b8461b18689e61888dc68b781c2612919a8d286123834623186862237190d5188e8561bb96c9186c61a8b781c245f983e38386128d289f262c461ba1586ee43196c9185c0022f398d5183c96a3368d45175c82294844e717fa72618240cb00080ca3a9a51a174886e62b822213998e25d8851263045d36388dc263645cf694a24d172c9f690689764b48aba34f458f0bca505032c0020328dc653c98d637098e645f96c915dc9f262b45477ad84ae87644f713daa11032c00215198e20c698ee279a2de0708dd615da3ba8d48f823ef98f6335896a91289fe8fca8561bba2de46698a6233a4420324577a1586ee478a5faabc454700082866388d6615186123de98ee3838dd663d4547151a2de286889a359828627f89d61eba8561be81c215da232956829915dc5b24958311151c5b249e8311147c15e91543138b78cd627f889a2868286359814e363a2fe23387150c1c80e031414f359aba5036d8265d3834a57a40030c480da1a7814e000854a21b881e2a68306))) (q (q (ReplayFast.packedGroup 6 0x26584d68164e6ba3c90f1398cad23644e570188e3fa5d8d9138cdc3aa2a8ad234f4b472d1850538bcdaa6074e277d79f860df9fe1385c33e0ce8a5a5444d7b12a84a678aa8e27384cff07f81e12d1ccfe04f8c4224782227638c223859e1635e9e2a31ba8e22a89ce22a780961298b4535eeb6636a84aa35e97ed385c13e2f7850133fcc4233f4de714f9fd933fc50204f9d8e3798c723209e2a2f79e1633fab65379c13e247850238587ca8098de69a7a7b2002a84a1704de704f85027639e2a379ab662f84e17140813e763891e385a8e27388bde78584a65fa97e236d97ed385c50204f9d8e78a8bde78584aa36a97ed37ed7c236f97b537dc00261d4df368a99aa3719a25379cc861f2a0e27639baa0e09d69375d9b26698db666b4dd3018a975373c0025d44da767380025304b272c98002589962236f962d368c00257b4d8b3a18d87352897e0404d7b2398c521f8a0e21f24d77a6e83fd35acd6a8828c268834d6b30b8c3e884494725197e5355eb428734d4749b92023719285217c85e42f4c533148efa8364c533148382ad1a079314dc1a0df9c7d312cc4a8808c3e87f4c4b3128c528824d4302c92692d1cd1ea2c88e72d188e6874837e8264d1358c80d24af408b34b8089126c49a33cc6c6af2449b1268cf133fdd6a0e19e212a7ca922a7a09d126c49a7a6848e7a8449b129849a82f4cf37b0a0ea124a14133ae38a02e8101239c8e62d14cbf32fa09a70683c681e4cbf32f83ae0ec9c99337d5d25798dc65774cdb4539142371912d32fe1d20ed9c7d32de20e85284a27b248e70e6838681e489322488e5327ca4a7634c478c3a95a295834130ade2a763849676a4c1719782eb2bd90ae0ba47cb1f29e25304e20e12aa1ed2fce20e12b9ec92f9e38e8bd881a21e4be37858bdf1b19d352f5c3620d9801aa334bcf42b9d352e8cb320dc4b777119ca21289bd10bac2ea7e14af72dd8af683e848e8544b77850a1f6125a0e92d2d0b221aa7d92d1e0f280b83b28364af712a849e82f4ae720688972258879292de2a12b9ce11f2de1e1f29e19197c65e83ea0be1289e99197c65e47284967b3465f85484ae7a8464b6c59dcd162caf22d78bcd135c382716447b30fa18910bdb1636443fb0fe864a3648a4a46da2be25243fb2dc864a364858a2ab842e27e8d9a2e883fa334897611e908e197447b10b83fa94689fa366864a2e8a48e21b84790fec58a2ab945a10b858a326a48e0fe864a27e8d9a21b84d69fe81023598ba21db8c1e2c086ce1b783c2aa593c62bd86b50fec42e1628c9a21ba48e27e8d9a3578d9219283fa2b48ae69fe8aee1e286ae3384aef27e875236643fb46d894aa1f811690883f92b9c42e1628c9a27e8d9a21b8d661928ba21db8c1e2c0ab0a1e28af62b9941510bc58a2ab945a2bb842e2e34b276cf93cd10bc42e2bb864a2dd858a3268a9b2e18c062a64aef2dc8d9210b864a335858a326881e32e8b4aa47819a99a8b262f5878a01b87ea2d1942a08da59e0c081c202ea2ee3008aed2f5c64a1628b4a364842e335819a2dc8c9a2ea8bd68af892230786ee41f886a78686fe41e4b4b10b864a1628ac62d28b473268b462f5cc063268a9b2a688792d1cb722488b8630091b61e2887a01b86362d14b4b50a943637194152bad096371907510bcb4a10b84d223e442f2e9858a364864a10b8ad22c9a66910bc42e11bc13e1e2442f2e98d921928aea10b8a6ea0d846d1ffc6860c0446f36685c2ac24243092824224d442f192a2be2ea858a3268b72307886a1ff9be21ad9e1a45c842e27f909a11b9ce110bcd9a170a49a00c842d2e9db6a2e98dd237194d52e9d4c636e94c92dcc3220ca91b50aacaf26c882aa1e280162e14ac75019075162c64a1628c169a28af236492964fb8c0e8cb8ba62e891b61e2811a366806e27ea9760f48ac6338458b9a2864a2bc858a2dc8b762f3cb862e3cc4246d4b870ca8baa2484b7741784d24474b732dda48e23e84d22d2d432570943523ed3da4f593dd162c58a1928b4a1928c6a23e4b4b31a8aea0faa2be2944aeb252876e0458136001805a99a868230a458b1928c6a1358b5e16248fb46d878a0fa806e69b88f9162e68a364858a27ea3de3668d5e338458b1629b691dbd1b62ea876d2b1cac62bd942d135caea135aa1d2d1c13639a8af52c9d1b62ea876e1a08a4d2bdc06e8af81360438409294ca526ea4aef31aa75621e4aeb50584d24f34ae750c8dba50d43aba3c8a390e4c3aa0de839282643ab80b83aa83c48f723d9aed2b1cc4e3168aae9a8a2012aecc4e316a2012abcc4e315a2092aacbaa6b8ab169ac842d2a6c97e2cc447b307887a25d8b31119c01a10a440b1029ea21199e9911bc47a763440b11b8409294c19278748fb23e9c960639bd1293c3f62c096b5122c48a79f47431d08405292ced67734a3b481928a3719271192c64a28bc13e7734a23834927e47f8dba49d43532ba8351264c2360b28471192c8ce1928c8a51648e30488991) (ReplayFast.packedGroup 6 0x252878a011818630883a204d838e2bc83ea1e68409061c08a04f878a06183fe18683bd10bc9fe17043bf10b83bd0ffc42e022813e01183760ff442f022813e252818601183ea1b786ce10b840aaa587de7738a529ce87f910bc08a04f842e061894a01186de1b3aa961f783ea7738a5231a87f910bc046022813e25283ea102c6b677343bb022842e011418702283fa011818604f894a0ee83ea04d83510eec18604f83ba022878a2dc804611e83a204d8baa2bc8b56102447b061813e0ee808a01184020fe800266a894a1e28b722d08b666f887ca6ea88761f783fa00092063648cd62e189226718b7a1c3a1821a5a1f90eec08a0fe80020ee98820008dca62243bb02283b910bc3ea22d440ba3c8a8224843bb0fe83530009885061c08a04f804606183520dd83b90ffc3fe77343bb322878a326928e30883b90ffde227899ce2a028a9247743bb252a8667739e1a7889ce2a0289110d4c08a0ee8187022813e0118b6225283ea0f88c6a308837621e87de1fea18e716a1920238b7e23b835212b81850f8ca5277343bf02283bb10080450d5c48a7ef409772f8932847408b225840a011808a0ff80961269e21025c04610283be02288ce0ff80960ee9e260f8a942a38837610b84a62b88a921378356023847a34b8b1e3e88e7e93b853a150853e281a1b9137c3e2a38a9420dd86c6179868261084de3798a99137ca0a71f44a78748c12179868245da1bd10bde222a484dd0eee942a38812278a83ba35e9e161a18d750eed81e36a83b9025c046102808a0ff9e26011840a0ef808a23383fe0dd842e0f89e222a480969ec84de7389dfa1299e16192868245d44df137808e6ea40972a48ae2025808e137854634b8b1e3e88e7e183a4ed137e80aa2c442f24282210ffc1168a6a2ce01683fd0d5dbfa72890ae10b408b102808a263804604f891e0f8840a0dd84de0889e267888ae26eaa80a77e8a922c78fa239f835615089c333ca81d137c3be022813e1379d3642b9e161239da9022c13e1029e22022849b30f9e25022c13e789813e10280462338222788891e0f88376022a80a2a4808e126a8b1263cc4a41a8d69022dc9a30f8089233c50a0efc13e7898046233813e308840a0dd898ea38a9420ef83e26ea808e29289c12a6c08e11e90ae7f84a4b2a48ae278a9dfaa0283522c7864a3e8853e39fa4ed270c08e883835287b90ae7ff43bfa3882220dd8aa278a83be2a78ae2a389e2a69a8b7a04883760279dfa05d8d2e1f78b1e3e88f6a2fd8d7a0ee498f233813e011840a26383e22708c7228bc7b66ea4a0b14f9c71270c046102813e233898e0f884fe308837602589c22fc8ae22a4854634b8b1e3e88e7e0d5860f14e853e1838a078be8d91270dd36364830e0c2956207f9cbe23d40977269bd271f9ca22a4809634b84aea2c498f0888c22242c3762a89dfa73880962a78ae234ba8b22c78d7a2928fa2785a7b239f85e693b853e77c48cf04f9e26233813e01182221029e222b8891e0f88c220dd8a92a028b1e3e88e7e6ea835677e8542a0790aeaf248cf04f9e26011813e24783e21029e2230883762a4808a023a80aa2c865e31c87b5022dc9a7119bd20229c7d102c40a225c13e763440b04f840a78947e7087830d1edde1e0629ce1137d42e00097b9102c04610283e604f891e1378c261ed9e29137c3e6247840a13787b72bca32d192ddf21799e15137c3ee6ea808e0dd9e2a0d49e162f38a4a2f780dd11ee1da0d4a1c910bc4aa723440b0fb83763088c8231b813e7879e2a2df84de73883bf6ea808e0d483bb2f39e150e3caba1f9a18d0aac40a3bc40472d180463648dd225a408b2a48089011cb460e382aa011960604dcaae11ea18d011c3be0aa8b4604d8045061dfbe7aa91aa85f41373268b8e04d8e3e0058a9904dcd923358c9a252811604da8be0058b863018afe22540470aa838e2d183fa368804670ba0c60619f867a6a786aa586cd011c3ba2d1838e0aa80460fe8da21b786ce10b86b6162e786aa540470fe8d923688c228639c5a8628a92242aa4e7cc8ae202386de85b8d2e089965e2c7a8b259b92c62798fb20bb8e0a53b87b601143bf0aa838e2d18c8a16242ab0e38b460ef82aa1628af22dc8d923328cd22e38baa39a8b85162c3a258142ab2d1838e0ef864a0aa91b62ea858a31a8b721b786ce1db86860c08f9e02e458b0fe80024398589192c3ba0ef8b461928b463248b5a3088d926c5898e21e47b709a8cad192c64a36443bf0e38b460ef87b60e88af29fd43a323383a286343bf0ef89c231a8a2e29449c327083be308838e2d18a2e22486ce1b78a0a2814a2f6c883b9270c3ba6c89ba90efcb4628b43532df8daa12a83510eecb46242437b0dea0590e8cc26864439783183ba70b438f0e8838e0e59c2e2d1a0c683683bea2aa0f10e5cb460e383ba831438f0e88b46395838b0e5838e0e24397716839685b43a32d189c2831a02e0e8a0d9270cb460de89c2816437b0df837a85b44d7)) (q (ReplayFast.packedGroup 6 0xff838a0fa8b6614f438b012a8aa137838914fc1c613ec88a0f8438b135838a2c944df0aa84d6011804a2d78c76a3184a5135c2aa01284260f98d3e0118aca0c888ca0059126280438fa3c86e248142ab012838e0aa449b8648c2e86243fb30e8c5688342eb30e9e290aac49a0ba804a0aa81c60f883fa78a8c3a22087de13743fb0ba849a0fe9ad50e5dd0278688b278b438b0e28395126c04a0e384d612682ea10044f331d83e1126c4d6011804a1268aca0d08c2a018a4ca57844df78a9d8e76a9baa2e28695135c04631d804a0ba849a129e8aa0f8449b011a762012448b08884e277344674e393910bac2ea11941470518a2d0bac2ea109c04a0f0e7a601142eb13f8c1623d42ab0aa9ad5043c10e30d8c5a864410f8618c3a881404b01280fd02fd2ee96c8a01012c04601280be04f822278a810e109809e05284c22998bca29e862212282ea0f0448b30b8c36a0f888a2d99e210f0c9465f9980e0f09801043de2a011865e6b5809e088810ea0f8c3625144270ba9ad5051ce4604389b6272814508eccca185410f2f28b9a39140bf04382ea011804a13f813e31f810e08e882e02f423b0ba88f5043c04a0118c7e04f882e13f865e23d865e012804602fccda2f08bc68f58489012c04a03f409f2b0a509012c506088804631f804a30595de04fa83e21395d5012c09e10991be0e8839201280461b786ce02f810e2648c3aa6f82aa1fd894608e442710988e511cc9ba3654427027804a11c8c52347869e38986c62bd842602f8daa1f88d5630d9a5636a8dda4018f6a29187de20ea892355447301284673059ad5109e1ca83a837e823437b4e79399012c04601280ff04f91bd027c0fe2c9850246f80fe0e8837a02783ff0aa80dd0dec3920e887ce08e810e13c8c5a2138df1043c37a83140ff14080fe337903e0fe40ff01185020e48c760e88bc204382220aaa6f6016882e33688f62d6a8de02e80fd0fee0c6842849686443c3278893e4b8423b861823a83b43930e4a0c6a0aa1890e8c4d6265a0c5043c2229bd810e90884d6157a02d04de35694a40df0378e5237e40bf83ea0a20dfa1d9012cc7a2394047012813e252878a02f83fa011aae60e8835204d83ce1b786ce238840904dc04a02f804604f878aab983a2581894a38f8006018961204d43a711c89550d5cafa2c18e86a3d8741061c0b20b2a9a504dc3c2862a16e0f19c59042c3a68169c5a0eda18902fc0460d5804a04d810a1b3813e0f380be1b7858a10240bf04d80460618b020d5804a0f48aaa012878a02f813701181860d5804a252876e2c086ce1a081350d5c04a0d58c9a01181860ff880604284260f38eaa10244270428356012896a10143ff011804a0d58c9a061878a04291b601b8b020c987eaa37837223a892218da9790eee3d6847410b0118186858804a2c0810a6b98409042c04604281850d5c18631a83ba2d78b4e01280460f491b61db8baa0f78b020c9a87e28892a62a289b6a1b8372152804a011830a23183550eec186012804685883ba20384090eec18631a80462c083260eea87e584a86e00989b64a943bb0129b2246d41870128c8a04f8046012894a0f48e3e001961102fc06e01183d2a369611012c0460ee804a02faae5012c0460ff83da35a83d60dd83ba8ba822204f9e2a2a88a9e2b78186827a1d6727804a39e418701183ba8ba83fe06182220f6813e78a8aa22b78a9e35a837677e8b7e34b8b1e3e88f6a1098fb6a508d421a087de7858daa2fb442702f813e1099ce1061c50a02fc3fe01183ba13f80be8af8f96a38a7b290c818502fc3fe30880460f583da0dd83ba8ba80be827a20a8759c9e884804a2a78ade39e40bf01183ba0ff80be14e83da08884fe30883768ba813e78a8aa277e8a922b78d2e2c78fae3af84669378479119cba6000859e1f99d35061c30a74d40bf0ff83ba0118fb62ec822230883d60f683768ba849a0dc800600680bea37842a8a3881a78a8aa277e8a5a2de8a922b78d2e2c78fa63eb8f5e3db846632181862b9449b0ee80460ff8bb208884fe30883da0dda2ea29a8ada2c28b069a0881a78a8aa277e8b7e2a48d2e2c78fa63eb8f5e3db8466122e5ca11ec30e74d44670ff822201183da0eea2ea2a89dfa34b84fe30884c223d8ba60008bbe66e851e37843ff0ff8505109cbe212c8e2d0ffc0460ee83fe2c0ab169a743ff0ff842510bca5629684660da442701183ba1408c862f58bb240b8d92109836a006842210a842e2f9a74d109cd923218bb22958a6a29b842610b8be633843ff0ee804640b8c8258483fea3787b50ffc04644ea8de6ea43bf70e8a5645c43bb04f804624783ca0ee836a00183390eec91e295833d0e3c0622324137a378371042cb02a378369022e4de3a18371011c136763813683d808a8318c4e0fe800201183760ee838e0fd8eaaa1681090eec3ba0e3410b831a0be10f9e9a0aa84fa042438f011813670b808a0fc806e69b813602288b9061e84a3664137022813e) (ReplayFast.packedGroup 6 0x2c83f1026c04a02280460f2a7a5022c04a019808a02680ca02c961285880b6325902e2d291bd02dc04a0228066011809a02da30e29ca32a02c96120ef8419032e30e295a8a502dc9de02d409b012808a01980b258480ca8588326011809aa31a8d204288922c98e0e3258222a3583069d7886a0e8409b0198046026808a0f040cb0228066012902e5fd813e46f8d2a311408b0198046022a86a03f409ba1a91bd022c08a0718065022c08a0198222026a72e23d409b1b786ce0b2a95a232408b011804a019809a022a56602c80ca0f38d7235fa86a8aba42246f40cb28f8ba1022c09a2d78406012806602c808a032820e01140cb0268b5e012806602c86de02280bf1b382ca0c0409b012806602683de34f832601180bea26805a3dc80e102fc04a02683de01183fe02f80660f380b628e8d3e335809e02c808a0c991be2e7a3d60ea40b71b3861a1b7818646f409b019824aa718636343804a0d68406011820202780b20c9809a8ef80de05191be714a75e222810e20b8622926a8d602d88f227380ca66640b7027a82602d8d7e91c830d02dca1602d81362e68809026c066092a9c618d804a0d68406011820202783268ef814646f8186222826223c810eaa9999a0269359092c04a01980b20f4808a0118202083e76211e420302c86ce1b788e206182ca46f83d20228301051cb9e8aa820e1378821038cd7235f8fd9029dae62c180a6584808a36140670128146029804603883d61079ae68ca9ade58482a22c28b060aa8c7e14083be04f82023ee8dae43fa96a03c824a1e580666ab8241080de2278a850277e8d2e74d86c67858daa608820259b42ab012814603880ef0f58505038c04a05180460aa80e26b98b0208880ee6b98a56a29a32a04f91be0fe86cd038c2aa01182220d580e203bc8f60e9a8d29cb40e301281460f780ee0d58c960118bc21b386de04f83ce02991be3e680e22ec8686a7387560c0435701180ee318813e02840ef0aa841a05186de1b3848a0aa80466b583a6a3480a2391888a8b280ee1ff42ab012814602980460aa9ae68ca961229c83bd0aac04a05180a60c980460f783ce02283fe0a883562f0aab60f883f60aa84250d5c04a05180a60f7808a0f3849a0d5874218d8371126c14601280460ff82a202783ce0c991be0288b9e222a3d6a3d43ff02983de0228d3e0f383262e48b02293a35618d801603d414704f81460ff8045051c13e0118146122c04a011847f2e4a2a1109c23e46f43ff1028c7e28b43e302788c10efc32602783e28f58d890c1c3be813875e0c143f7972a38a1d043bf0fd9c59080ccb608083c60ec8b760ef9e2a7a384a281143ab352897e0ea43fb0388bd50fddc4610d9c190c1e0920c1a1810fcd2620dc43e38d58d3d0eed9da00094cd0eacda6274800237194d104dcd4628e8135083c3aa96c404b0838046012838b2e49262303420f01183ba08383890eec0460128c66088813e9bd8046318a8e231980a10e2c04a0118c6631883890e8d61a58f8dc658e430710da14503ac6f21bd8305028c0a273840af2e78835028ddce0639e1d012c04a011a86a0a880a22e7832a03a80460128b9e9a0a86a02b8c9e6b540eb02780e902bc04601280ae0e4caca731823d0aac01a5c740af02880ae0fd80a202b80462f1804a2e7832a0e482aa10a80320eea82d0aac2aa011439302b80a204f8392773847e57840af0118bc6028804a2e7832a31f882e02b80eb2808d3d02be86a2e780ae13fa68232788f502be86a2e7a6822398c9e57840a3011804a028849a8208eaaa2a84f1028c04601283fe0118c7620b8c7a0e880ae0128b9e0ca80a22ce8b62186842a006800a00a868e1d280462e78c7a10a800a0068222a34a8b60ca8ab22a288a21b780f60908ca232a86de091a0e2404839606640e31a0a4d9028c04631d882e0e880ae01283e20118c7a0888b9e9cd9aaaa2da0e20ca83f21df87922cd80ea03885660288936328819a0e5a65274d43f3a7084290f8cb9ea0b84290e8c3a20118ab237a80490e8c3a202b804a0118b9e0ca8ab231d882e8f58b5e0118b9e0ca8ce90e8c0ae011804a1068c7683883a22ce8b62106832a0118a223b985669cd8ba60009e1e7868dd621384f50e8c0461068c7a02b8892012a73612240af12683f213583fa12683a21098046012a8d202b83e10ffcab237a40af011a8d22ac8b9e0ca840a222888298f8b3e1dd8a1622883fe24d80ae1b344df2a083a9135c49a0fe83a20fc8b250fec49a0fe8045109c42612683a20fc9669126c0460128b9ea5744270118c7a0fecc760e2c13e0f842ab2e7a8d210a812210240bf0fe8499012c04a011820e0e282aa011804a2b2832210984d69d88d3e8bd9cb23328006002801601f80be2718b9a222880a05d8a2d135c4260aa8b6601283e60e2813e13e43ff3418e6a8f5438b011804a0e282aaa49a7a50facb5e2d680f90e2c2aa012838a0fa80621e943eb135804a0e284020f0438b0aa84d601284de)))) (q (q (q (ReplayFast.packedGroup 6 0x9b5987509fd84236f8dca64e41f30c686860a1827e07c8a1a18a8d66182831e2ec81190c7c13e06681da072831e3f79d0662f86765d6431f3f798310c6ca1e0c781f209f8a1e0d48356959831a32e819a072a59e213828261543570888a1e06d982657a8c8e615435307c89520c6819a07282c209da6d662f8dbe62d42c32ad986d084d3fe61242030808dbe084427f1a281f228782c206f827e90c8cce05284be033834ea13884e2a9434f11a98b909fc2c2287827e0c7c22e0a0c22206dc03e06d427f07c8a1e09fa38e01482220118d2a18784c20a042c3085868a07c8312343aaee09f857206680520728fde0b08e3690c84c20529c622fe8d4a25f98910b0c2c20c4ca1e9aa42c307c8a1e09f80520118d2a1308222141861e18d82830a0985106fe66a13f81bd0a4e5662d784fe5ad8ad272c88860018372a4941f30a4868618a82c24d192fa4cf8db64d0a66a33392ba07c931e0d2867604f9d910a4ca1e4c882924b3803e011430700082ff36f988d0b8c00207081ca17542c336f93450afcd0219dab8d0aacce648e429b4c8829318792cd0a0d20aa01aa2909cc9ea1dc42631c98785092c04aae7421f16c8311084cdca661420f9bd87da7f142036608db665f41f35fd8362084a539071c6861b341b71878045061c10a96b920a662417f422800247f415b07f81128c9824d04de9420a08421049c112037410b24fa88902dc9e24b8404b02d863a01241078f78199037c4c674a40b70378002623810a012a37e0bfa5da01280de042812637da37e0bf800218480b646b810632e987e000984e61c827610440b7000982a02d953d041c0025a4813e359a37e0bf8d0e93791ae0818d8209c8106142a99a621410794689fa2158c82041412704280de0128612946881e92389faa7680025a48126000987a2a5953d049c00255d99aa04999a1042c04a037a462042831a91880021848df661f80660008185042e462012831a04280de012a46207682e2000987e27ea9da031a48e918a51a207800225d8612019829a3928e4e3d38f2604d835261e829a3938f263928f4e3908f3222380021ecab861f586fa2ed8bd2313a346346872e23780c21e888be2d48b3e32e8d8e354a49a0d38276470413791889fa0008a12359828604f969269e89d61eba9e21f5935a2ed8b82414410b37d80dd03bdcaaadd40e3000987d026c94202640df51894420378dc251640df5189442037804a946886e207944a038929a9188292513822203b93b6195815aaac8e12aaa40ef27a86fe250809aa7fa6120358f1a32e810a1b040e3946886e923881e4a7949a91893b2195815aaac8e12aaa8221037d442012a37e08782fe51281360c6a51a21b80de51480e203486fe513943a07c80ed037e51a21b89fa25d8a1234382160c78cba51480d225686fe16f80de51341379239445043cf2e1f440ef25681b6a9140e315e9439019c0020729325012c4321848066038804a66b99e2524a46255e8a9666e81620ee82c25ef404b038800253580ee038806600094d604394ba91893be19594a6923aa0652894ae985815a3d08e6e01282bd043c00291893be195897aad2881e52980ee4ef897a923816252894ae1cc815aaaca5521338f4607d80c2895852651b40e3019897a184810e03899b2525a462ad2957e2078a9609a99be9bc816239399de387a9925f040e3019a462043861236c944261d953e2a59886058987902dc26a3c4406704d988a04d93260388136019861251081c60b7817e1ae86ae61380b609daa060808d5a62342039bc8e4227c98720349a620d39879071c1c605fe48e02d40e304d8066184948262f993e09d8db266aa48e66280d205faa0666880e25eb417f0b782e20728fe6349a4ad019c13662281364c9813601980b76218db2623406704d86125a4987604f8d6627e8a12923944207182de226896205f8916a8187c61ae92d20a18d8202d806643780d266397aa144999d071c1ca061c54e61c4147000945d04dc002517810f000810d049c15a09a898a41b410f36e9461042e59236aaab103bcdc20ee40e333b8d4d037cf4aa9140cb25ea5f102dc5e2200409b27a8eed022c18e6e440676e69bbe1119b9d012d4325358bea52b4047012808a02683d6140804a022809a0f580666b98b0a6b780461079c62130814a2ed80a602d8c7e02c868aa169e165079e2278a8daaa1487ae77e8d2e696877a68b40b7012808a03b809902cc17aa898126202409b01180b20228c660268066a1a80b623d813e78a9d3676a90ae1279e1502dc0b2022804a0118c6631f882e2f0832602680ba04f847902cc08a142809b0268066011808aa1a804a71880b231f84fe5fd822204f9baa788a83e1d880b67888cbe77e8d2e597884e59140b78e3a4de32f963a2138d1102cc08a141809a0198046022804a718822202c847e02d813e77e9e2278a8d2e30b9a5e36a8be102dc47ea1a9c6218d809e8bd888a04f8bcaa0f8b9a20299e502cc04a0198046) (ReplayFast.packedGroup 6 0xac2a4da13f811a276a74e0cc80b60f5868a50f929a5028fc64eb41270ae8f9a0f3813e46f83c204f82ba3e683ce0888c7ea0f83d6088813e049a83d0f5eaee02d884e51243c3287a58eabb83c10f3ca1e0ae8c42232800e0f384fe0f983ca963823a90e8532a6543cf2878d2a33043c302d82950c4dd5a76983b276d42bb0c48a1e0ae82950c4cd6618a86820888a1e02d8092226aaee27f831236585c299aa30a0c0813e0d386d66a0884e31f80aea0f416b16a843a05a42bb1a0862a99a90fe0c08cce0f041ff081868218aa66a343ab022618b3207f85720ae83690f0cd6618a8682286828690c854a1829a6aa1a8bb229688a90efdd2a74d844e74741cf25b81cd0eedfc6a2e88110eac1222eca28e27542779fb9d35073c1cea83425f09d825e51943a709aa3fa9c340df037929a50ea62a4f243a303593290dee8f202d92710d9ca6229c8a8629e8cf50a5c296518436321b8f9e12e435b27ea4f68f2887d0d5c27e64c435324f86a2529434b2538db650d947a1a894a90cdd3c254093b90c9d09602d927d029cd0e261820646b8d3615c8ccaa6880a50c7d46202498ed0b8c7be0b8430fa8baaad0b8c85e683884a68942db54d858255642c32d0aad50afcd0a25faad10a6deba7a7837e7a4403700d95a90a5d45636f94590a0c04a1a284d909dc25e503866a51c425f097865a19d9479097d4121989435095c37a119421f53795c619f960d072c1ca7294213297852d080c95e2a341fb4339041078c522a6740b700780b63f4826a27982220b68127213834d02dc01e02480b636d955d03bc01e0c4403707890e9007c12600d862a03b89862cc809206689e60078fde62f954645a975a45b867e09aaae232ba4368d598aa18f9891007c03618a8a1e04980ee07081fe01182962618b32066893e279813e08882920d98c420808212007911a45587f245a401f18a81fe2618b320a48c42359821e130a6921b18cca07e84e609682562ff9296a178a0e007800e8d580fa59d863e20782da47992e1095c23e00c8ee5087e6f67f18b9e08f803202e42131b7a5d6747a11e1168c7a7524203024951a54d955e55194de0af884e0d2815a5529d9621a954107fc9861a08d0e0818a3e15c80a7029825903bc03628780920c090fe076819a9c6893e02481ca09592aa4cb87f24c740370248126066893e27981fe261843208081c200d8f063f7a43632e88be615954662f975a3d1827603b4203287812607f819a24f820208482825d398261fc9855080c9868e38d0e46b820628f825a029856e8b6801e48541ff066820228780920c084320769efa0848a1e024830206686d20a6863207f421328780920a09539080c93e02481ca09593224aa86a24cb414f91c8d3e9a2a3d5049c14e0498202066893e08782121b6886236f92f25dc41fb35984e6246892607e852e90b80ae2ff422f1b191bd087c68238d8d0e081a4de9b28571053c20228780920c090fe049819a084814e4d1977219c81ff09a81fe92942030b08221049c09204941ff397a3520a741f33e0a35209a829d078cdb636f95b5053c092049826a36fa61e37fa73d049d55636f955d042eb5e2cb85bd02dd55a024c092037800262340930378a1e23a81f202489fe02d871a00080de0808dbe25b889a07f8a1a335810a0a18d6608789d60c9802e0c88a7e48091ee1f08b5a959884e21a90e214088d9042c00247081e265040b700081f2037820236f809228788ea05391c20b89941024c0de28788ea04280b6097812604f884e03781f200097b240f851e66d886a0248502776412703780025a481f202d825e037aaf6000810a60a8b5a21389820c7a6623e48e2200082beaeb870a61e410b36d80de00099ae62b80b603781f20008336abd990e5eb82be4a499a102dcdb60378002042830e96b8f823c78b2a02d835267240b7037830e000810a96b8f822ca8f1e0d497b203780020c3810a96b8f823c78b2a07c822e0d491fa66491f63e48e223df8f3221384ca04999b658780ba2d78c021eea2f6206903e05280b50d4c00261c871216f901688c8cba2ed89a236486122b5433736f80de2878df10c7c0de373431b29c8a7a303882d0afc83a0578bea9988f7e3cc8ff20cd899e0af430f0378df50b8c9fe335a8568fc86ee02e420328780de080425f037822f000aac5080c5a218ba31601141e391089fe2268b5a8b78cd60b881128fca491049c4d21b9411300e86ee20c40df04980de07ca93a044822d05cc4fe19141133478111056c9e62168b6a3ef41272878281044e93a0bb81fe078915e61a915a5a380ba05c888600f8bc24fa40df07ca93a0bb81fe287830e03786be0788222011861e080817238c81129fb40df0c3823607c82ee07f80de0498221037c30e08d81f20bb81fe097824e25b93e205680de088430f07c82ee079c1e608842c328781b60b042e3342873d07cc00207c91624c98a1e0c388ea0b8831a0878a310c6c1f2000932628788ea0b889526138276)) (q (ReplayFast.packedGroup 6 0x10382220ca9062a11861e76a401f03a80ee4cf80da555801e639804a08882f6941a246619945a076913e1879ef903bc0da555801e91898e5036c0ea63d801e639945a036933e07b80ee27d810e627a9da632886662d410f03b801e63981120709c021718ace1be945a8f7881e25889f6177822209a80da4cf81ee012874e25680d262d813e098824a1ba9b9a130845a04381a5044d45a09a80da4cf811291d98b5044c1ee00798e63908e4a72aa3da0aca62e5b9814a6328d9e62740ef51680da4cf98f6636913e27b83a619f9769036c01e9fe98e5007c0ea00798660888a1e06d9459007c0da62198f636d98f2ac0801e51640eb62180db0009459031cdce50240bf9e9833a01b8789021c0da06d803b08a940900cc2b608840276208002515401703a91960058026005816a04e8559009c15203b401729e8a822a18a72298a8f2005836e49c401704480ee27f801600c8a62088a822009825a0218c623e793f200e9cb2083408703b82a202185b243340870a8882e096a82208880ee00e820605980be1b7403b03b89fe0318a161bb80161bd889e360825202189a62354027a08822203b89fe005803a00c8a6200985c2a3282c905ac0eea8180c503cc9faa7640ef05a80ea044832603b909236d908903bc0ee05a8112a088a7a00c80b605f862a35981ce10a80f1073ca7a00c842a061c686506417f08881b6476416b03b80ea031886e27e9046923ab4a25e813a05a82de0bd93f207f907647c91ea3ce91c505ac0c621b8f9d04ec0ea0008591044c0ea28840f303186f61bc80f103bc0ee491811236c9259044c0ea49440ef2988a7203a8a862a08a7a03ba8f204481e20008705044c0c627ea9da012801629e803a00c8a6200982229fe8bca04e8bba03d81d6366929617082422eb834205a81860bda39a447831a7019032207901a074903503bc0ee03186ee0058032009927249989faa7692221bf908e00092069fe813a03d93f641340ef03a8a7a2a08a8629c8a62287a8f207380ee42340eb03a811205f907207e411304480ea48380024254113371811203a90b60249075044c11225480ea1bb8dc6a1591fa47ca5ae07c9075044c0ea04481ff40e800240641fb03a81fe42381e31c0907503ac6eea1580ea07eaa8a078413335984e503ac01600c813203186f629e86f210a80ea03ccf9e43382d220640eb29e803210a801604c822229880ea03c82cb05a84fe0d082421b282d503cc0f2096cc7e319882d03cca7a00c842a044801629c8a6272c80f22d7829218da58903cd11e04480c60058a7200980f20da9c260b2886a31d82590b2c02629c836a005811203c882e9aba3be096cf8e1fb40eb29e803210a801604c82220448a7229880261a2837209682d203aa6ae0b280f6a4983420b98c6642042e705a86be09042d33188c7205a425b1a1801600c813208881120318a161bd889e298802620b82a233e82d203da9260d082061af8252099420700c820e31f824105ac2220058a6272c8265010c16a010418713f81f9044c2068df81861bba85608180160098112975824e84783ea078c1e229e8a822a18a722988379061c2068df86eea1589860318a16a428a7a2a08a8629c8a6205f825a0b9800242d91a2483a61ea3c9caa4818f7e1a481850b9c2068df8ac5096c2068df817e0248ae9081c2060be86eea15918602d9065090ca7a00c842a247420741981ff0009165078ca820d941cf29e8a822a18a72298838d049c6ee809862103ec2161a282e5029d162000906100fc3c200f8206118812601480fa2f1813e09680a61a08d6638d88aea9581be07f8c7e3198f9e3b98d1615a85722c2835e02c88160738bb208f8dae17d81e2090811a6b38daa69d84b2a2142430148a1e02daa860cd88fa1d189ae26c82420d3884e44a41e328781e202d819a33893e21ca83361d19eda7b488b279a41e325ba291073ea56359860a26e8552073aa85029c25a03e813e049805200f84620818f9a46f84fe1b18c7e319832e0298f9e078889a159896e3b98d1613b857205e8b0a1469ace8a4919e16d8daaa219a65096c126014803e1188166096a66a1a0a4fe078c0b628781e1096c1260148c41078c3360d2819a02d94760d4943103ec126014803e0888d9203e813e310956299a84fe1a084868b1a7b2322a8aa0f4a99692e40fb04f8126014803e0889fc613f86c603e81fe02940fb04982220149fc61b184fe00f85162ec9a8a3649296287804611882060f78d66078811a02da74e338833610a9a6a9a2a02610b801a00293e2a5b825a03ea2660f543df04982220149fc61b184fe1458a1e011803e118820616e8422a50a7b293689fe0068a6a02d836a0cd857224aa25a0f5c7460f3dcce1169ce9049c03e0888a1e43f843201186de13f81263e6a8ba6b282bb747845a75241271b784fe04f9d261108736747403f088803e04983c20ae813e0f38c421e384fe1e243cf0f0813e0498d924a582ba088891e7f19a8a8b285ba) (ReplayFast.packedGroup 6 0x2c904605e9cc902cc0d2019822204f809a09aa48e27e80c605584c6284802605884fe1b18252040810602c818e0cc817a1709a7202b40b32478c7e3198c7aad2831232f8906a5b844202c9ccd058dcda38da95aa5088ca46f4107031815608795f643695f1035c2221389ba203383a1034c0c6019822200f8026515804618798621a0a66a58084e2094813e026826a63b815619fa96277f9d6e39983ae9e240c303482c9026c066088802605894de0309552551809a8e38d0e25da6ce5508d4a32ea30a21280d62c482720668106a4f86ba3208c760a9409b0309552923955a030955201981625379542026a93e4aa810204f8596903409b05894de035955a2c680c255495462128026008954e09c809a32e954a0298d922f18361058c026019955e088954699a80c618c868254e81ea4eb40c300f806705180c2620824a05180c262080664c9895203181ee623a64e72a8f7e96b9875019c14661d814601980260088162383987d058c146030988224f884e01980c6510809254f830a05587f22c589aa60a40c3019814625d80c261e886ead240c392380c6057814661d944261c84823cd8f423c78e22ae186fa1c4987e94185c6070abba1a993260bc953d019c1465108146058953e031806661e815e0a7988261d882a19386a61ac8e123c681c2030819eae184d21be95ee171987e1638711058c0c6051806661e815e0a7988261da48e91898724c9848203491023d04067051829e6208162051886e009a48ea818065058c1460a781626204067918a9b2019429f28788e9092c2d254f42371708766252422f29a8a760b741f7254894e4d041438958f5205040c7088813e502802603182e65d981f65d3861e08b92fa0be9d3508bc0c60b9976607d974e187975a27c80263319d3639082f672a951a0c6a70d07dc0c60b9976608b80260c381f6546868226e824a06882365d8424b5d6830e54686425d7802608b80c607d868226e826a0b9976664182760bea9da4be975607b841625680d25d886ba092a9226e642379fea3d25b892f908bd40a03182e65d98326007822e0a782360bda9429bf4327009975a04f829e2ee974e3e6861e789429f0c3822e03182e65d989fa35980a6a6b85c108bc0c60b99766546940a063975a190975d07dc30e546974a07d80c60b99766009822e0a2cd660a280a508bc0c60b99766502830e546826a00986329868e5e8d4a7fa4be829e5d8a506068813e08b430f009828650280c602482365d98b220bda7420aa87aa48e42e700980223fb8fd238380b6502414700094623719456370814600742b710e82b5053c32e0534127049a855051c146083c02225d804a27e820e3328cd22cc82dd051cdba051420f25d804a0298d929128d5e08342df08382d707f8d990b2c84a0c342630989bcd0aec78aa6aa6f5019c1da510987e61d98721c480662129f49063c86e2ec867a241ab49022c1ae0d1808a0639bcd098c44e6f241af09881ad074dc1e05a82ba074839e0f1a0290aec1d27079c160e69c0d0a9c2ba0b282a670442cb114845670642bb71a9c221139c9d0a9c45a716408b02294e60d1408b539808909ed562a2a8845063c18e6e84263062826106bdce60649cd9009c04a06b843200941af012843223a82de0ae82d609a89e60b2843209e802218482a6390a35272a8f82482987225f988e36fa61e007982a06baaf62d68d0e61f93265b88d3909ec43209e42d3024944109ec2ca09e988a36d988d09ec2ca10c827a61f82e60b4988e19b861251089e68b781c23fa8e5a4c985d260a427b0b982d20b28432510827a0b286122b598750c6c66659c42e70ae82df02482d70b2843251042d30b2843261342cb0008dc651842bb012955210c953e371955d098d4e677641830608262867843a85642631158261060e1f2850843e85f407b27d804a8b78cd6a1580a6364807a358871698840ab4a5818202a41eb35681e90adc43e10da1f2785a762823425b08888d209642b3a0385da3eaa81109fc35609f992d0a8ddc610e9da1089c226099dba210e9b9d089c84610e9da60899cf5098c44a843425b0908199094c43231042430e590861159e4679888b274541873598185081ce1602f414f343820615c4017005814d08ac0160f841af00581ad086c0168f5420f0058ee5082c0169014207005821907fc01692641fb005a35507cc01635b41e3005a285075c0162a241d311681d2722837e70f41d30eb838283941cf2b28e61069c39a755417f0ec8386762416b05a83b2266416b80b839a81e4153787813b793845a75c41130ee822103bc45a75940bb00580ee00886be088820a04480ba2f0869a33f8265044c20a00580225b28b6e1a6a5c28d740ef088813e03b410f209936d03bc0ea3e6827503ac2ba74d40db03a80da20a883a68940eb20f88522189a19036da3e2139a1d029c04a8eb402f31f891d008c0a610c802e00880da456a77e4468686a1190a605b865205586c673240db4468222))) (q (q (ReplayFast.packedGroup 6 0x4a8b3a082405b324857e2ea8c1d00ec03a016408703b9e0901bcd2e76d405b13f822204f804a0948042016805e019cd2e018dd761109db5017dda61109d65016c13e0c5404327e804a28485ba170914602b403b13f813e0128c7a27e825236685c2ac2891d00ccbb2ac2a22e108402b0519441006c0260198222006802a00ca7a60ce833e8c4800a296842aaf24033009a91d00ac13e0098066088801a00c80ea00a801a31fa4f5006c03a00a806608880260be82f61b1813e010894a46f8bb6063801a017887209b8406016806e4f2401b08f800a006a48e03d405f019803a1b1802600a822204f804246f82f6063aa9602881ae0989316031404300a806600e82f600980428eda95a019803a009802a01082228ed800a08f80622ed82fa06881da04f86c60bd808a102886e08993324aa932e0ab9299010c2fa08881a2076819a8e7813e1b180221e282420638ad272eaa960028062022842a28a822d00ec06600986ce00e806600a805e088802613f813e01082f602c80ba38585fe02140b300a822204f80c6009891e063817a4c5809b0f39ce1021c06aa074043079806500ec06600986d200e804101bc0d624e4043019802a0bd813e0108b9e009a4da08f812a9ca4043017806600985fe03780c601a822213f8c669e9809a785844276b403b00a805e009803a27e828a9d2403bab38a122e7852a17e89fa4c2402b01b802600a80fe02c804201b808600a803a0198222009a39e02fa3b69d8a9aa0188266031a95a131808a7758c7677783021d781669d5989a02d944502cc06e00a802611b404301b808600a8222009804202c844e10e9f529d89d2502cdf961109d2a9d89f5501bc06e00a802602c85fe0308cb23298471030c06e00a805e02c802604c40bb0ce833e003821102cc06613f802a08880261b180b29e98e0102cc0661b1802a08880260304087009804501bc03a017869a01b8066009808699aa7a5021c02602c808601140b300e805e01a408700a8066088802602ca81213f808502cc2b6113a049021c06e00a805e019822200980c613182b231f8c66026844285580b2021a0c102cdade5fd9c4a0629ea5026e04a82b84a21259e925fda03101bc02a00e805e0198222009806e026806a06084fe8c4804602c844a110a0a902ce04a116a159027c026232409b00e805e1a6406f00a803a017806608880261e289c201ac0c6487953a19c9825016c0cea10402b00e805e019802601b84fe0318bd6385806a0168f9a2e7823ea1a802a0a3809e12f809a54d955e0b69c85026c05e055829a19c8231016c06e019806a01684fe385805e2ec80c600e8026011809a04890a2a5092960aa409b00e82220f3815605795524eb94de552815a94c954101ac06601b86c602c405b019806e02e809a1b1a29a016806a093409b0198116a2ea8d201780268a6800e0aa89be170406f019822203ea39e02e805e00980c638584c60e4806e72e9cb22958a5a2d3842a00681160dc8402039824602640e708882421c8825901bc0fa38580ba00e805e001800aa5680e601d806e10aa69e022a5b629aa5aa0dc84022d8887903ec06608880260318bb213180de03e85ee17c813e252a8b608f811a002802a06681dea309a964218d7e02b40fb3e68111037c066034c0261b340cf1389d5e0ed9ba102ec03a0c080b1027cc7a319802299e809e8bda85e08686062c381f102cc13e019822203184c60178026026823e00281228ed83be13f8c662f59d2273284ae753409b08880ea38584fe74a403b026805e019802600880b2024943a031831e36d945e383a91e19d819a00e93ca094893e0328a8e2f5929a7e2a93a02e40cb08880c304f827502cc0c60198222515805e60f809a009831e011867618798621a1845d026c066088802602684fe0c780b2515804618781c661840b3019805e00980220248db65178e0e0a4a56606682be32e94460429449026c06609480c6026831e01982ee01780b260f933a580820263a40b301982ee017809207d929a4f28a8e50e409b0098022049806602c86c60c780c6088813e0bb8a1a017802606680ce2f58bb203082c6048a942a1a9a6a0aa809a00385ce276a98618fa6da03281520378c820749601032c05eac78842032810d033c05e0888026008891e31f8bc2a0f822aac78842043a6da032ca8e60f40c3009a692017a24ea178cba019822204f87529d68136936a7b23e6890e24b8932011a5aa8e28d4a21e8b1204e8556ac781b651540b3019813e009820602c894a0718f9902cc0be46f409b359ab5a9ca405f0198222009805e286868a00f809a5158046187986211881be061828690c933a5808cce05284e203398ea0658e1a8f681ca066889a27f83a9026c2161a282f62c8813e0a0a66a03ea3961daa3363a38a3605d8c7e001833a247405f0198026034809a0bea93ea1880ca961805e1b7409b03180d2026a48e02c815608884c64a6944a518944619f80c102cc09a0318156034813e) (ReplayFast.packedGroup 6 0x17c002259401304f80520158012017806222189c5018cb6688a405f27e804a0148c220188b522d98b3e008805e07f81fa3668b9e14391bd018c0520af89fa012802234f8cd207e822207f8d9a2e78b92018401327e804a8bbaa5200280720048d9a8a3891d004cc22012a026a9480120178cca01ca51a1e0a2ee0af82220759c362e780630338c2e018405f01280a6364926207f40570148c2201e40532f698fa3709889013e74e3388bca9b940478a38d9900fde36785845a75b403b02c9aa900bc01a00b8322036803a04f84322f29c360948b9a00f81268e7819a011879e0f989c68bd9cb2a6a80060028096013888a0b89d0e2029e5215d8c09013c2f6946816e38a4047088926200f802e09480da70d83220078432049819a07fa39e0dd8bca01b803a04f86ce01180660f48b667799dd60138c361bf9dda22282fa029805e4cb403f00b80da08892620949c362f2843201b803a04f803e1b1a39e01483760f4a9d61d3801e013c08a0199dd601384ea34980560ae9cf9013c0666a5a8aa12d808a35f9562017804e8bf85ea8b1406730e806676f404f7759cfa7719ba2761804e06a808e189406730e843a78a405fa2a956209e82260ba40530078047017804500fc02e0c880da49881fe0949c3610c806e00e813e007803e0bd82fa029a39e32e86ce3f883ca0f9819a67f80d617f8562014806630b9e31019c49e547825e4c6a27254c40537839e2a78e85a602e403f088801e036802e0949c3610c806e04f803e01780520f280d60199e3a766848e6b540670199e321279ad5019cc2e007405f017843a7888c3278a405f76f8c3276d405304f803e00780da70d80477778c2e779403f498802e49080d100bc0da01b803a04f82222ed80521b286c606c80ce0398daa00f84fe498801e30b80620f68046a75802e6b5849e12a9d8100bc2f600ba4d60324047014803e088803a1b2806e04f80da06c80ce1b184fe0078c2e01883da0fb8c36a0f8a6649881fe2f2a70a03981262d9871e22282f60be80a60768d3202080460a28b960a3814d011e97e01a403f014803e308850500fc22204f806e00e80521b280da06c80ce1b180e636a805e1a7801e31e80620198ade376900a1aa803e011853a0378a422e283122c74047088806201180866b780c1011cf8a0bd966100fc222287803e01180be4f780923e240bf0219ade02f40e77859dae1109d6d037cdaa377900a4018eba3da8fc21278312166405304f803a01b805246f40db2ac8aca01b803a04f82220148bc6018801e30b838a03340a35358092696406f02889fa01b8b9e2b0801a2f240cb69094d668b82ae56f40a300e805202840b36a5844e6a140a30068b9e0078bca2ac926204fa86a028a32e39180b27948c2e792403b00e801a036801a10c80a200e813ea1a838a03240dba1a84320288a1293da34e289835a23f89062298819032c0b23919d4100ec0ca088817210c813e00e8221033c0ce78a40d776f8c2e76d40cb10c86de00780ca2b29c36094813e0f99d4e30b9d45032c43203240cf76f844275f40c30188cbe02fc0be0ec844276940bf01783c66e6405f0179df902ed51e5e1aa9a4d540b320780da89482e1021c16a017817e069403b094827500bc13e00e8222012802e016c08677e402f016802e3478222012926202ca9d6a57897203c8b9eae480b9018c06278840b300e802e0079e0630b838a783406f8f48f99016c02e012813e016403b04f803a00b804a016c65225291be498a70a2e781d62ac805900cca1222689f600c403b00b8d1e088804a00e926201b82f602ca9d68efa95e9358b9e02ec17a007813e36c80ba172959a057953102edcd6733844273840b300e813e00b804a019a9ae02c40670198d2e7884067019822102cc13e34840a32e680a101bc03a04f802e27e9262347804a8f2a34e0d6838aa75890601b881a96a80a33818ac22f2406f088804aa1a8d2e7889d76110806d00ec03a010c04a2bb403b012813e247402f00e804a1b7822204f802e0109d5231e80e9010c02e00e804a1b7804231e9d51010c03a01286de00b822204fa58613f8d1e754a94e2af8602af2402f00e804a1b784fe094803a012a4f604f804200b91bd010e34e41189fa012804204b823608f8d7204a8901022dda6772843a77e405b2b08d2100ec03a016804a1b3808a028818e04b823e3e6812a17c89fa240ab49028c08a00e813e01280b246f822212980a102cc22204f804a00e91be028a8aa0168c5e022a3de2b286ce0bd82fa09980b210e819276c40b301291bea2a82668bb86523479d9e7759dca776875a34984ea67f827a0a885ae0629cdaaa5811ea56873a0d0934e2ce81e1022c04a00e86ce088813e0168a2a21b8c7602280a30c5813e0289dca10e9da5028c06e34b843a777408b04f8a1204b8f9a4279aa234b9ac1016c04a04f878a0168c8a3268baa28a85c2936405b04f804a2528abe1e2818e04b8652284805a28a822e2af842a9368602)) (q (ReplayFast.packedGroup 4 0xec032023a58e01e8096ac9852d009c02600e4093009809900fc02600f405b0098059023c026061408b00982a9021c0260544083009a75901ec02608e40730098aa101bc0261e2406b0098bfd019c0262524063009a8b5015c02646f404f0098d95012c0263664047009891d010c02617f400700b80264a5803238d802600c8d66088a39e00186068be8c1a27f819a06e8241001c0261e280321a188ca001800a10aa69e29a8372031a95a015403300b80260888d92008801a963829633581b602d986100acd0e8b840030838022007800200a402300b802204f81a227d804a1708032247402301080220189cb2002802e01289fa011402301880420cf8dee01a89fa0188022012802e364806601389760b0406b01284fe00b8789010c13e010406701289fa0b54043012802e010891d018c04a073802e012a68a2958222012813e2a8801a012891e007a32e017cc2e30f9e5d015c53611d40170078e3a0bf8015014e01600740170009489004c026364400300483060009881004c056014801201780e2088800227ea51a207804a284987600098720088bba1bf80aaa6c813ea449e466afa2fe32e8015017c002015805e00498724c9987e61d84163138141) (ReplayFast.packedGroup 3 0x6b5827e095867616180a1007c006088802e008813e0038036007809100dc02e008800e00c85c227f801200ae74e69a401f00680360559ad5003c00e001822200b813e019804613f801e00a82c28cb805e01c8b660b8888a021402b25fa63e0b88085003c01a141800604f802e019400704f8022003800600c8252ac084fe963400f001a7b6acf8032359825202784fe0f280760038082a56802a010a58e1b180967499cf27329d2212482cd00ac25202780323598082a56800a13f83922eca69e01a8e461b18051003c09e01d800e002803200e839217d85e6004808a00a99fd))))) (q (ReplayFast.packedGroup 2 0x3f8806e2b2801a0058bca358804e000a74d001c01a001401727e800d004c056018802602b40070018509003c01a0058007001802e003813e011400f008800e00c802e001822200485c227f813e007803600a809100dc022001822200b813e016800e00c814a90c82221a1803ea4e801a) (ReplayFast.packedGroup 1 0x88813e001800200580120194003000801a005a082012a28e002809d000c00604f800e027807e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3538:=zb 22 1 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3818:=zb 54 0 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3842:=zb 57 0 (by decide)
  have Z3843:=zb 57 1 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3849:=zb 57 5 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3884:=zb 62 3 (by decide)
  intro h6 h8 h16 h26 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29639 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 62 5 (by decide)),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2035,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z2035,Z2035⟩,⟨Z2816,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z192 u72 72),(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),(zp false [18,39,51] [] 0 0 (by decide)),(R Z192 u72 72)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨bk107.1.2.2.2.2.2,(zp true [26,28,41] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u6 6),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,55] [16] 1 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1514,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1514,Z1514⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [35,41,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3351,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u6 6) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1743,(R (R (zp true [21,35,62] [] 0 0 (by decide)) u86 86) u127 127),Z1743,Z1743⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3651,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z35⟩,⟨Z1100,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1100,Z1100⟩,⟨Z2060,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),Z2060,Z2060⟩,⟨Z2852,(zp false [3,20,23] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(zp false [20,29,30] [] 0 0 (by decide)),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1365,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1365,Z1365⟩,⟨bk43.2.1.2.1.2.1,(zp true [28,31,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u6 6) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z596,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z596,Z596⟩,⟨Z1577,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1577,Z1577⟩,⟨bk49.1.1.1.2.1,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3451,(R (zp false [5,33,39] [] 0 0 (by decide)) u6 6),Z3451,Z3451⟩⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u86 86) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2663,(zp false [20,23] [40] 1 0 (by decide)),Z2663,Z2663⟩,⟨Z3688,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z87,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z87⟩,⟨Z1156,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),Z1156,Z1156⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2885,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [25,47] [32] 0 0 (by decide)) u26 26) u90 90),(zp false [23,29,33] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1422,(zp true [14,35,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u126 Z3202 126),(R (zp false [5,18,20] [] 0 0 (by decide)) u6 6),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [55,59] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1599,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u87 87),Z1599,Z1599⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,15] [46] 0 1 (by decide)) u6 6) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3500,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z3500,Z3500⟩⟩,⟨⟨Z992,(zp true [11,41,55] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1875,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨bk49.2.1.2.2.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3759,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(zp true [14,41] [32] 0 1 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),Z141⟩,⟨Z1201,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z2201,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),Z2201,Z2201⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z459,(zp true [28,31] [16] 1 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z459⟩,⟨Z1487,(R (R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u86 86) u90 90),Z1487,Z1487⟩,⟨bk109.1.2.2.1.1,(zp true [31,41,47] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3273 64),(R (zp false [5,20,57] [] 0 0 (by decide)) u6 6),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z750,(zp true [11,19,41] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1654,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1654,Z1654⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,51] [40] 1 0 (by decide)) u6 6),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3589,(zp false [6,29,30] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z1008,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Z1008,Z1008⟩,⟨(R Z1939 u102 102),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2762 126),(R (zp false [3,5,54] [] 0 0 (by decide)) u6 6),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3823,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [31] [16,32] 0 1 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨Z1045,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1045,Z1045⟩,⟨Z2046,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z2046,Z2046⟩,⟨(R Z2836 u87 87),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [21,62] [16] 1 0 (by decide)) u86 86) u127 127),(zp false [20,23,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1270,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1270,Z1270⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,9,51] [] 0 0 (by decide)) u6 6),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(zp false [29,53,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1519,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1519,Z1519⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3392,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u6 6) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1755,(R (R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102) u127 127),Z1755,Z1755⟩,⟨Z2628,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2628,Z2628⟩,⟨Z3656,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,59] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1108,(R (R (R (zp true [13,25,41] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1108,Z1108⟩,⟨(R u8 Z2065 8),(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u64 Z2857 64),(zp false [3,20,54] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u8 Z307 8),(R (R (zp true [22,62] [32] 0 1 (by decide)) u87 87) u127 127),(zp false [20,29,54] [] 0 0 (by decide)),(R u8 Z307 8)⟩,⟨Z1397,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1397,Z1397⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3105,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u6 6) u16 16),Z3105,Z3105⟩⟩,⟨⟨Z613,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z613,Z613⟩,⟨Z1581,(zp true [19,41,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(zp true [47,55,59] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R (zp false [5,39,54] [] 0 0 (by decide)) u6 6),Z3456,Z3456⟩⟩,⟨⟨Z959,(zp true [11,28,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1838,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1838,Z1838⟩,⟨Z2668,(zp false [23,24] [40] 1 0 (by decide)),Z2668,Z2668⟩,⟨Z3712,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(zp false [17,29,33] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z1160,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2890 u128 128),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z372 8),(R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [23,29,54] [] 0 0 (by decide)),(R u8 Z372 8)⟩,⟨Z1432,(zp true [14,38,41] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.2.1.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [5,18,30] [] 0 0 (by decide)) u6 6),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1621 u127 127),(R (R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u86 86) u90 90),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,20] [46] 0 1 (by decide)) u6 6),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3527,(zp false [6,17,30] [] 0 0 (by decide)),Z3527,Z3527⟩⟩,⟨⟨Z996,(zp true [11,47,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1883,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1883,Z1883⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u6 6),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3764,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zp true [14,59] [32] 0 1 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨(R u8 Z1207 8),(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2205,(R (R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),Z2205,Z2205⟩,⟨(R u126 Z2983 126),(R (zp false [5,6,18] [] 0 0 (by decide)) u6 6),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [28,41] [16] 1 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R (R Z506 u78 78) u90 90)⟩,⟨Z1494,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1494,Z1494⟩,⟨bk109.2.1.2.1.1,(zp true [31,47,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3283 64),(R (zp false [5,23,30] [] 0 0 (by decide)) u6 6),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z764,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z764,Z764⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (zp true [21,26,62] [] 0 0 (by decide)) u86 86) u127 127),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3595,(zp false [6,30,33] [] 0 0 (by decide)),Z3595,Z3595⟩⟩,⟨⟨Z1019,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨(R Z1966 u6 6),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2795,(zp false [3,6,29] [] 0 0 (by decide)),Z2795,Z2795⟩,⟨Z3843,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,19] [32] 0 1 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2050,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u127 127),Z2050,Z2050⟩,⟨Z2840,(zp false [3,17,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.2.2⟩,⟨Z1293,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1293,Z1293⟩,⟨bk107.2.1.1.2.1.1,(zp true [26,38,41] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3063 64),(R (R (zp false [5,15,18] [] 0 0 (by decide)) u6 6) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z568,(zp true [35,55] [32] 0 1 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),Z568⟩,⟨Z1533,(zp true [19,31,47] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R Z2457 u16 16),(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3399,(R (zp false [5,29,51] [] 0 0 (by decide)) u6 6),Z3399,Z3399⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1779 u102 102),(R (R (zp true [21,38,62] [] 0 0 (by decide)) u86 86) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2651,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z2651,Z2651⟩,⟨Z3674,(zp false [9,18,30] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [13,25] [16] 1 0 (by decide)) u26 26) u78 78) u90 90),(zp false [17,23,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z1119 u6 6),(R (R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u8 Z2069 8),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2869,(zp false [3,23,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z320,(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [20,54,57] [] 0 0 (by decide)),Z320⟩,⟨(R Z1407 u92 92),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [5,17,24] [] 0 0 (by decide)) u6 6),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [41,47] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1585,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,5] [40] 0 0 (by decide)) u6 6),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3463,(R (zp false [5,53,57] [] 0 0 (by decide)) u6 6),Z3463,Z3463⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,35,47] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1856,(R (R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1856,Z1856⟩,⟨Z2673,(zp false [23,30] [46] 0 1 (by decide)),Z2673,Z2673⟩,⟨Z3721,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z3721,Z3721⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(zp false [17,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1164,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [26,31] [32] 0 1 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),(R (R u8 Z378 8) u16 16)⟩,⟨Z1466,(zp true [14,41,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.1.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [5,20,24] [] 0 0 (by decide)) u6 6),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u64 Z1632 64),(R (R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u86 86) u90 90),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [5,27] [40] 1 0 (by decide)) u6 6) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3540,(zp false [6,20,29] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z1000,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1000,Z1000⟩,⟨Z1887,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1887,Z1887⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u6 6),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3793,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z176,(zp true [19,31] [16] 1 0 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z176⟩,⟨(R u8 Z1213 8),(zp true [14,19,26] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨bk43.1.2.2.2.1.1,(R (R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2996 u90 90),(R (zp false [5,6,29] [] 0 0 (by decide)) u6 6),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R (R Z511 u78 78) u90 90)⟩,⟨Z1501,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1501,Z1501⟩,⟨bk45.2.2.1.1.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 (R Z3290 u62 62) 64),(R (zp false [5,23,53] [] 0 0 (by decide)) u6 6),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z774,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z774,Z774⟩,⟨Z1678,(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),Z1678,Z1678⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3618,(zp false [6,39,54] [] 0 0 (by decide)),Z3618,Z3618⟩⟩,⟨⟨Z1027,(R (R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u26 26) u78 78) u86 86) u90 90),Z1027,Z1027⟩,⟨Z2006,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u102 102),Z2006,Z2006⟩,⟨Z2804,(zp false [3,9,39] [] 0 0 (by decide)),Z2804,Z2804⟩,⟨Z3861,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z1094 u87 87),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2055,(R (R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2055,Z2055⟩,⟨Z2847,(zp false [3,18,30] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1305 u90 90),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.2.1.1.2.1.2,(zp true [26,47,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3080,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u6 6) u16 16) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1572,Z1572⟩,⟨(R Z2484 u128 128),(zp true [38,41,55] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3433,(R (zp false [5,30,51] [] 0 0 (by decide)) u6 6),Z3433,Z3433⟩⟩,⟨⟨Z883,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z883,Z883⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2659,(zp false [17,30] [46] 0 1 (by decide)),Z2659,Z2659⟩,⟨Z3680,(zp false [9,23,29] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨Z1152,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z1152,Z1152⟩,⟨Z2092,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),Z2092,Z2092⟩,⟨Z2876,(zp false [3,24,29] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R Z348 u72 72)⟩,⟨(R Z1411 u92 92),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.2.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u126 Z3189 126),(R (zp false [5,17,39] [] 0 0 (by decide)) u6 6),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [47,55] [32] 0 1 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1589,(R (R (R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u86 86) u87 87) u90 90),Z1589,Z1589⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,6] [40] 1 0 (by decide)) u6 6),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3489,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,(R (R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u87 87) u90 90) u127 127),Z1863,Z1863⟩,⟨Z2677,(zp false [23,57] [46] 0 1 (by decide)),Z2677,Z2677⟩,⟨Z3737,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1168,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z2175,(R (R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2175,Z2175⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z429,(zp true [26,47] [32] 0 1 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),Z429⟩,⟨Z1472,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1472,Z1472⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3269 64),(R (zp false [5,20,39] [] 0 0 (by decide)) u6 6),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,14,47] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1640 64),(R (R (R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u86 86) u90 90) u127 127),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,30] [40] 1 0 (by decide)) u6 6),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3575,(zp false [6,24,29] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z1004,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u6 6),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3799,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(zp true [19,55] [32] 0 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨(R u8 Z1220 8),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u6 6) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(zp false [29,30,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1507,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1507,Z1507⟩,⟨bk45.2.1.2.1.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3325,(R (zp false [5,24,29] [] 0 0 (by decide)) u6 6),Z3325,Z3325⟩⟩,⟨⟨Z810,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z810,Z810⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,54] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3637,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3637,Z3637⟩⟩,⟨⟨(R Z1036 u92 92),(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z2021,Z2021⟩,⟨Z2809,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2809,Z2809⟩,⟨Z3880,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 63 0 (by decide)),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.1⟩,⟨(R Z1041 u92 92),(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86) u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2038,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z2038,Z2038⟩,⟨Z2819,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z193 u72 72),(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R Z193 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,28,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,9,30] [] 0 0 (by decide)) u6 6),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,55] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1515,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1515,Z1515⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [35,41,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3352,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u6 6) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z826 u78 78),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u87 87) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1744,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1744,Z1744⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3652,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1102,(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1102,Z1102⟩,⟨Z2061,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90),Z2061,Z2061⟩,⟨Z2853,(zp false [3,20,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(zp false [20,29,33] [] 0 0 (by decide)),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1383,(R (R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1383,Z1383⟩,⟨bk43.2.1.2.1.1,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3102 u92 92),(R (R (zp false [5,15,51] [] 0 0 (by decide)) u6 6) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z602,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z602,Z602⟩,⟨Z1578,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3452,(R (zp false [5,33,53] [] 0 0 (by decide)) u6 6),Z3452,Z3452⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u127 127),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2665,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2665,Z2665⟩,⟨Z3707,(zp false [9,30,53] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.2⟩,⟨Z1157,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨(R Z2100 u72 72),(R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2887 u128 128),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u8 Z359 8),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [23,29,39] [] 0 0 (by decide)),(R u8 Z359 8)⟩,⟨Z1423,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1423,Z1423⟩,⟨bk107.2.2.1.1.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u126 Z3203 126),(R (zp false [5,18,23] [] 0 0 (by decide)) u6 6),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [55,62] [16] 1 0 (by decide)) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1601,(R (R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u87 87) u127 127),Z1601,Z1601⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,17] [40] 1 0 (by decide)) u6 6),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3506,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z3506,Z3506⟩⟩,⟨⟨Z993,(zp true [11,41,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1876,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk49.2.2.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,⟨Z3760,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(zp true [14,47] [16] 1 0 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),(R u8 Z146 8)⟩,⟨(R u8 Z1204 8),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2202,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),Z2202,Z2202⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [3,39,57] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z463,(zp true [28,31] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z463⟩,⟨Z1488,(R (R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1488,Z1488⟩,⟨bk109.1.2.1.2.2.1,(zp true [31,41,55] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3274 64),(R (zp false [5,23,24] [] 0 0 (by decide)) u6 6),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z752,(zp true [11,19,59] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1659,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1659,Z1659⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,53] [40] 0 0 (by decide)) u6 6),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3591,(zp false [6,29,39] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z1009,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1009,Z1009⟩,⟨Z1949,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u87 87) u102 102),Z1949,Z1949⟩,⟨(R u126 Z2771 126),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3825,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [59] [16,32] 0 1 (by decide)),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨Z1057,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1057,Z1057⟩,⟨Z2047,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u127 127),Z2047,Z2047⟩,⟨(R (R Z2837 u87 87) u127 127),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [21,62] [32] 0 1 (by decide)) u86 86) u127 127),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R Z1278 u26 26),(R (R (zp true [14,21,62] [] 0 0 (by decide)) u86 86) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,35,38] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u6 6),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,38] [32] 0 1 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1521,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1521,Z1521⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3393,(R (zp false [5,29,30] [] 0 0 (by decide)) u6 6),Z3393,Z3393⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1771,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1771,Z1771⟩,⟨Z2645,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2645,Z2645⟩,⟨Z3660,(zp false [9,17,23] [] 0 0 (by decide)),Z3660,Z3660⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1110,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1110,Z1110⟩,⟨Z2066,(R (R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2066,Z2066⟩,⟨(R u64 Z2858 64),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u8 Z308 8),(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [20,30,39] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1398,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1398,Z1398⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u6 6),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [37,62] [16] 1 0 (by decide)) u102 102) u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1582,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3458,(R (zp false [5,51,53] [] 0 0 (by decide)) u6 6),Z3458,Z3458⟩⟩,⟨⟨Z960,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z960,Z960⟩,⟨Z1849,(R (R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1849,Z1849⟩,⟨Z2669,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2669,Z2669⟩,⟨Z3715,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),(zp false [17,29,39] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1161,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),Z1161,Z1161⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R Z2891 u128 128),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [23,30,33] [] 0 0 (by decide)),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1433,(zp true [14,38,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.2.1.1.1.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [5,18,39] [] 0 0 (by decide)) u6 6),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z677,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z677,Z677⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u86 86) u90 90),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,23] [40] 1 0 (by decide)) u6 6),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3531,(zp false [6,17,39] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨Z997,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z997,Z997⟩,⟨Z1884,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u6 6) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3765,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [14,62] [16] 1 0 (by decide)) u127 127),(zp false [18,24,29] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨(R u8 Z1209 8),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2206,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),Z2206,Z2206⟩,⟨(R u126 Z2984 126),(R (zp false [5,6,20] [] 0 0 (by decide)) u6 6),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [28,41] [32] 0 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R Z507 u78 78)⟩,⟨Z1497,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z1497,Z1497⟩,⟨(R u109 Z2328 109),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3284 64),(R (zp false [5,23,33] [] 0 0 (by decide)) u6 6),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z767,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z767,Z767⟩,⟨(R Z1675 u128 128),(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.1.2.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3598,(zp false [6,30,54] [] 0 0 (by decide)),Z3598,Z3598⟩⟩,⟨⟨Z1021,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨(R Z1967 u6 6),(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2796,(zp false [3,6,39] [] 0 0 (by decide)),Z2796,Z2796⟩,⟨Z3847,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2051,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),Z2051,Z2051⟩,⟨(R u64 Z2842 64),(zp false [3,18,20] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(zp false [20,24,30] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R Z1301 u90 90),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk107.2.1.1.1.2.1,(zp true [26,41,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3065 64),(R (R (zp false [5,15,20] [] 0 0 (by decide)) u6 6) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z579,(zp true [35,59] [16] 0 0 (by decide)),Z579,Z579⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [19,31,55] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨Z2472,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z2472,Z2472⟩,⟨Z3401,(R (zp false [5,29,53] [] 0 0 (by decide)) u6 6),Z3401,Z3401⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1780 u102 102),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2652,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2652,Z2652⟩,⟨Z3675,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (R (zp true [13,25] [32] 0 1 (by decide)) u26 26) u78 78) u90 90),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1149,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z2080,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),Z2080,Z2080⟩,⟨Z2870,(zp false [3,23,51] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z341,(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z341⟩,⟨(R Z1408 u92 92),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp true [28,38,41] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [5,17,27] [] 0 0 (by decide)) u6 6) u92 92),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z618,(zp true [41,55] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1586,(zp true [19,55,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,6] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3464,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,35,59] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1858,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1858,Z1858⟩,⟨Z2674,(zp false [23,54] [40] 1 0 (by decide)),Z2674,Z2674⟩,⟨Z3724,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [17,30,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1165,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1165,Z1165⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(zp true [26,35] [32] 0 1 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1468,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 Z3213 64),(R (R (zp false [5,20,27] [] 0 0 (by decide)) u6 6) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u86 86) u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [5,27] [46] 0 1 (by decide)) u6 6) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3546,(zp false [6,20,30] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z1001,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1888,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u127 127),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u6 6) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3794,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z181,(zp true [19,31] [32] 0 1 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z181⟩,⟨(R u8 Z1215 8),(zp true [14,19,28] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2999,(R (zp false [5,6,39] [] 0 0 (by decide)) u6 6),Z2999,Z2999⟩⟩,⟨⟨Z512,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z512⟩,⟨Z1503,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1503,Z1503⟩,⟨bk45.2.1.2.2.2.2,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3317,(R (zp false [5,23,54] [] 0 0 (by decide)) u6 6),Z3317,Z3317⟩⟩,⟨⟨Z775,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z775,Z775⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.1.2.2,(zp false [6,30] [46] 0 1 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3620,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3620,Z3620⟩⟩,⟨⟨Z1028,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1028,Z1028⟩,⟨Z2017,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),Z2017,Z2017⟩,⟨Z2805,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2805,Z2805⟩,⟨Z3866,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1096,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87) u127 127),Z1096,Z1096⟩,⟨(R u8 Z2056 8),(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u64 Z2848 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1306,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1306,Z1306⟩,⟨(R u107 Z2241 107),(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3092,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u6 6) u16 16),Z3092,Z3092⟩⟩,⟨⟨Z589,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z589,Z589⟩,⟨Z1574,(zp true [19,35,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R Z2485 u128 128),(zp true [38,41,59] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3434,(R (zp false [5,30,53] [] 0 0 (by decide)) u6 6),Z3434,Z3434⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1807,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z1807,Z1807⟩,⟨Z2660,(zp false [18,23] [40] 1 0 (by decide)),Z2660,Z2660⟩,⟨Z3682,(zp false [9,23,30] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [17,24,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1153,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨(R Z2096 u102 102),(R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2878,(zp false [3,24,30] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1418,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1418,Z1418⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u126 Z3191 126),(R (zp false [5,17,51] [] 0 0 (by decide)) u6 6),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1590,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u86 86) u87 87),Z1590,Z1590⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,6] [46] 0 1 (by decide)) u6 6),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3493,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z3493,Z3493⟩⟩,⟨⟨Z989,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z989,Z989⟩,⟨Z1869,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1869,Z1869⟩,⟨Z2678,(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),Z2678,Z2678⟩,⟨Z3741,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,31] [32] 0 1 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1169,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1169,Z1169⟩,⟨Z2176,(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2176,Z2176⟩,⟨Z2942,(zp false [3,33,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,55] [16] 1 0 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.2.2⟩,⟨Z1473,(zp true [14,55,59] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk109.1.2.2.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 Z3270 64),(R (zp false [5,20,51] [] 0 0 (by decide)) u6 6),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 Z1643 64),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,30] [46] 0 1 (by decide)) u6 6),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3582,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z3582,Z3582⟩⟩,⟨⟨Z1005,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨bk45.1.2.1.1.1,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2734,(R (zp false [3,5,39] [] 0 0 (by decide)) u6 6),Z2734,Z2734⟩,⟨Z3800,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u86 86) u90 90),(zp false [18,29,53] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨(R u8 Z1221 8),(R (R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u86 86) u90 90),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨bk43.2.1.1.2.1.2,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.1,(R (zp false [5,9,20] [] 0 0 (by decide)) u6 6),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [31,41] [16] 1 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1509,(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1509,Z1509⟩,⟨bk109.2.2.1.1.1,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u102 102) u127 127),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3327,(R (zp false [5,24,30] [] 0 0 (by decide)) u6 6),Z3327,Z3327⟩⟩,⟨⟨Z813,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u86 86) u127 127),Z813,Z813⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3639,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3639,Z3639⟩⟩,⟨⟨(R Z1037 u92 92),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2022,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z2022,Z2022⟩,⟨Z2810,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2810,Z2810⟩,⟨Z3881,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 63 2 (by decide)),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨Z1042,(R (R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u26 26) u78 78) u87 87) u90 90),Z1042,Z1042⟩,⟨Z2043,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u87 87) u127 127),Z2043,Z2043⟩,⟨(R Z2834 u127 127),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(zp false [20,23,29] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨bk107.2.1.1.1.1,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,9,33] [] 0 0 (by decide)) u6 6),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,59] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1516,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1516,Z1516⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3357,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u6 6) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1749,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),Z1749,Z1749⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3653,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1104,(R (R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u102 102),Z1104,Z1104⟩,⟨(R u8 Z2062 8),(R (R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u64 Z2854 64),(zp false [3,20,30] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z300,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(zp false [20,29,51] [] 0 0 (by decide)),Z300⟩,⟨Z1384,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1384,Z1384⟩,⟨bk43.2.1.2.2.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u6 6) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z609,(R (zp true [37,59] [16] 0 0 (by decide)) u102 102),Z609,Z609⟩,⟨Z1579,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3454,(R (zp false [5,39,51] [] 0 0 (by decide)) u6 6),Z3454,Z3454⟩⟩,⟨⟨Z941,(zp true [11,26,28] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1833,(R (R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1833,Z1833⟩,⟨Z2666,(zp false [20,39] [46] 0 1 (by decide)),Z2666,Z2666⟩,⟨Z3708,(zp false [9,33,39] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.2.2⟩,⟨Z1158,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2888 u128 128),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z360 8),(R (R (zp true [25,55] [16] 0 0 (by decide)) u26 26) u90 90),(zp false [23,29,51] [] 0 0 (by decide)),(R u8 Z360 8)⟩,⟨Z1430,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1430,Z1430⟩,⟨bk45.1.2.2.2.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u126 Z3204 126),(R (R (zp false [5,18,27] [] 0 0 (by decide)) u6 6) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1604,(R (R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u86 86) u90 90),Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R (zp false [5,17] [46] 0 1 (by decide)) u6 6),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z3517,Z3517⟩⟩,⟨⟨Z994,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z994,Z994⟩,⟨Z1879,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨bk49.2.2.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3761,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(zp true [14,47] [32] 0 1 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),(R u8 Z152 8)⟩,⟨Z1205,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u127 127),Z1205,Z1205⟩,⟨Z2203,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90),Z2203,Z2203⟩,⟨(R u126 Z2973 126),(R (R (zp false [5,6,15] [] 0 0 (by decide)) u6 6) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z472,(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z472⟩,⟨Z1489,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1489,Z1489⟩,⟨bk109.1.2.1.2.1,(zp true [31,41,59] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3281 64),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u6 6) u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z758,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z758,Z758⟩,⟨Z1665,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1665,Z1665⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u6 6),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3593,(zp false [6,29,51] [] 0 0 (by decide)),Z3593,Z3593⟩⟩,⟨⟨Z1016,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1016,Z1016⟩,⟨Z1955,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1955,Z1955⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [3,6,17] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3830,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨Z1064,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1064,Z1064⟩,⟨Z2048,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z2048,Z2048⟩,⟨(R (R Z2838 u87 87) u127 127),(zp false [3,17,29] [] 0 0 (by decide)),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u87 87) u90 90),(zp false [20,23,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨(R Z1279 u26 26),(R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.1.1,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3047 u127 127),(R (zp false [5,9,54] [] 0 0 (by decide)) u6 6),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,41] [32] 0 1 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1522,(zp true [19,31,35] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3394,(R (zp false [5,29,33] [] 0 0 (by decide)) u6 6),Z3394,Z3394⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1772,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z1772,Z1772⟩,⟨Z2648,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),Z2648,Z2648⟩,⟨Z3671,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [17,23,29] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1113,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1113,Z1113⟩,⟨(R u8 Z2067 8),(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u64 Z2860 64),(zp false [3,23,29] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u8 Z309 8),(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [20,30,53] [] 0 0 (by decide)),(R u8 Z309 8)⟩,⟨Z1399,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1399,Z1399⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u6 6),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1583,(zp true [19,47,55] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3460,(R (zp false [5,51,57] [] 0 0 (by decide)) u6 6),Z3460,Z3460⟩⟩,⟨⟨Z971,(zp true [11,31,55] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1850,(R (R (R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u87 87) u90 90) u102 102),Z1850,Z1850⟩,⟨Z2671,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z2671,Z2671⟩,⟨Z3716,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(zp false [17,29,51] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1162,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2892 u128 128),(zp false [3,29,51] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90) u127 127),(zp false [23,30,51] [] 0 0 (by decide)),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R Z1435 u26 26),(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.1.2.2.1.1,(zp true [31,35,55] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R (R u126 Z3208 126) u128 128),(R (zp false [5,18,54] [] 0 0 (by decide)) u6 6),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u86 86) u90 90) u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,23] [46] 0 1 (by decide)) u6 6),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3533,(zp false [6,18,29] [] 0 0 (by decide)),Z3533,Z3533⟩⟩,⟨⟨Z998,(zp true [11,55,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1885,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u6 6),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3773,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z161⟩,⟨(R u8 Z1211 8),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2986,(R (zp false [5,6,23] [] 0 0 (by decide)) u6 6),Z2986,Z2986⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [28,47] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R (R Z508 u78 78) u90 90)⟩,⟨Z1498,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),Z1498,Z1498⟩,⟨Z2329,(zp true [31,55,59] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R u64 (R Z3286 u62 62) 64),(R (zp false [5,23,39] [] 0 0 (by decide)) u6 6),(R u64 (R Z3286 u62 62) 64),(R u64 (R Z3286 u62 62) 64)⟩⟩,⟨⟨Z772,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z772,Z772⟩,⟨(R (R Z1676 u92 92) u128 128),(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2575,(zp false [6,20] [46] 0 1 (by decide)),Z2575,Z2575⟩,⟨Z3613,(zp false [6,30,57] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨Z1022,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨(R Z1969 u6 6),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2797,(zp false [3,9,23] [] 0 0 (by decide)),Z2797,Z2797⟩,⟨Z3849,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u8 Z2053 8),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2844,(zp false [3,18,23] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk65.2.1.2.2.2.2⟩,⟨(R Z1302 u90 90),(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3067,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u6 6) u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z586 u16 16),(zp true [35,59] [32] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u126 Z1549 126),(zp true [19,31,59] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨Z2476,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u102 102) u127 127),Z2476,Z2476⟩,⟨Z3403,(R (zp false [5,29,54] [] 0 0 (by decide)) u6 6),Z3403,Z3403⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1782 u102 102),(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2653,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2653,Z2653⟩,⟨Z3677,(zp false [9,20,30] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1150,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z2081,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90),Z2081,Z2081⟩,⟨Z2872,(zp false [3,23,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z344,(R (R (R (zp true [25,37] [16] 1 0 (by decide)) u26 26) u90 90) u102 102),(zp false [23,24,30] [] 0 0 (by decide)),Z344⟩,⟨(R Z1409 u92 92),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u6 6),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1587,(R (zp true [19,55,62] [] 0 0 (by decide)) u127 127),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3465,(zp false [6,9,30] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1859,(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1859,Z1859⟩,⟨Z2675,(zp false [23,54] [46] 0 1 (by decide)),Z2675,Z2675⟩,⟨Z3733,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [17,30,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1166,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102) u127 127),Z1166,Z1166⟩,⟨Z2155,(R (R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2155,Z2155⟩,⟨bk113.2.2.2.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(zp false [23,39,51] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1470,(zp true [14,47,55] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨(R u45 Z2312 45),(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3220 64),(R (zp false [5,20,29] [] 0 0 (by decide)) u6 6),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1636,(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u86 86) u90 90),Z1636,Z1636⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,29] [40] 1 0 (by decide)) u6 6),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3553,(zp false [6,23,29] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z1002,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1002,Z1002⟩,⟨Z1889,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u6 6),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3795,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z182,(zp true [19,35] [32] 0 1 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z182⟩,⟨(R u8 Z1217 8),(zp true [14,19,41] [] 0 0 (by decide)),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨bk43.1.2.2.1.1,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u6 6),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [31,35] [32] 0 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk43.1.1.1.2.1.1⟩,⟨Z1504,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1504,Z1504⟩,⟨bk45.2.1.2.2.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3318,(R (zp false [5,23,57] [] 0 0 (by decide)) u6 6),Z3318,Z3318⟩⟩,⟨⟨Z776,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z776,Z776⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u127 127),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3632,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩,⟨⟨Z1031,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z1031,Z1031⟩,⟨Z2018,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z2018,Z2018⟩,⟨Z2807,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩,⟨Z3868,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,31] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1097,(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1097,Z1097⟩,⟨(R u8 Z2058 8),(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u64 Z2849 64),(zp false [3,18,51] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1360,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1360,Z1360⟩,⟨Z2242,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z2242,Z2242⟩,⟨(R Z3099 u128 128),(R (R (zp false [5,15,30] [] 0 0 (by decide)) u6 6) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,(zp true [19,35,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2486 u128 128),(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3436,(R (zp false [5,30,54] [] 0 0 (by decide)) u6 6),Z3436,Z3436⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u86 86) u127 127),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2661,(zp false [18,23] [46] 0 1 (by decide)),Z2661,Z2661⟩,⟨Z3683,(zp false [9,23,54] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨Z1154,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),Z1154,Z1154⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2879,(zp false [3,24,39] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R (R Z350 u72 72) u87 87)⟩,⟨Z1419,(zp true [14,31,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u126 Z3193 126),(R (zp false [5,17,53] [] 0 0 (by decide)) u6 6),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1591,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u86 86) u87 87),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,9] [40] 1 0 (by decide)) u6 6),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3496,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z3496,Z3496⟩⟩,⟨⟨Z990,(zp true [11,38,41] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1870,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),Z1870,Z1870⟩,⟨Z2681,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2681,Z2681⟩,⟨Z3756,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z1172,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z2177,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2177,Z2177⟩,⟨Z2946,(zp false [3,39,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,55] [32] 0 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1477,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),Z1477,Z1477⟩,⟨bk109.2.1.1.1.1,(zp true [31,38,59] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u64 Z3271 64),(R (zp false [5,20,53] [] 0 0 (by decide)) u6 6),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1646 u16 16),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,33] [40] 0 0 (by decide)) u6 6),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3583,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3583,Z3583⟩⟩,⟨⟨Z1006,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2750,(R (zp false [3,5,51] [] 0 0 (by decide)) u6 6),Z2750,Z2750⟩,⟨Z3811,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u86 86) u90 90),(zp false [18,29,54] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨Z1223,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1223,Z1223⟩,⟨(R u43 Z2225 43),(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u6 6),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1510,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1510,Z1510⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp true [35,38,41] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3328,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u6 6) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z822,(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z822,Z822⟩,⟨Z1731,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z1731,Z1731⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,15] [46] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3641,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3641,Z3641⟩⟩,⟨⟨Z1038,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z1038,Z1038⟩,⟨Z2026,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z2026,Z2026⟩,⟨Z2811,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2811,Z2811⟩,⟨Z3882,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 63 3 (by decide)),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨Z1044,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1044,Z1044⟩,⟨Z2044,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z2044,Z2044⟩,⟨(R (R Z2835 u87 87) u127 127),(zp false [3,17,18] [] 0 0 (by decide)),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R (R Z1253 u72 72) u86 86),(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,9,39] [] 0 0 (by decide)) u6 6),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(zp false [29,51,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1517,(R (R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),Z1517,Z1517⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [35,47,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3359,(R (R (zp false [5,27,54] [] 0 0 (by decide)) u6 6) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1754,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),Z1754,Z1754⟩,⟨Z2626,(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,⟨Z3654,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [11,55] [32] 0 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1106,(R (R (R (zp true [13,25,38] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1106,Z1106⟩,⟨(R u8 Z2064 8),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u64 Z2855 64),(zp false [3,20,39] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z304 8),(R (R (zp true [22,62] [16] 1 0 (by decide)) u87 87) u127 127),(zp false [20,29,53] [] 0 0 (by decide)),(R u8 Z304 8)⟩,⟨Z1385,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1385,Z1385⟩,⟨bk43.2.1.2.2.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [5,15,54] [] 0 0 (by decide)) u6 6) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [37,59] [32] 0 0 (by decide)) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1580,(zp true [19,38,41] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.2.1.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,⟨Z3455,(R (zp false [5,39,53] [] 0 0 (by decide)) u6 6),Z3455,Z3455⟩⟩,⟨⟨Z954,(zp true [11,28,35] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1837,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1837,Z1837⟩,⟨Z2667,(zp false [20,54] [46] 0 1 (by decide)),Z2667,Z2667⟩,⟨Z3710,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(zp false [17,29,30] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1159,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2889,(zp false [3,29,30] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z363 8),(R (R (zp true [25,55] [32] 0 0 (by decide)) u26 26) u90 90),(zp false [23,29,53] [] 0 0 (by decide)),(R u8 Z363 8)⟩,⟨Z1431,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1431,Z1431⟩,⟨bk45.2.1.1.1.1,(zp true [31,35,38] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [5,18,29] [] 0 0 (by decide)) u6 6),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1610,(R (R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u86 86) u90 90),Z1610,Z1610⟩,⟨Z2522,(R (zp false [5,20] [40] 1 0 (by decide)) u6 6),Z2522,Z2522⟩,⟨Z3519,(zp false [6,17,29] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z995,(zp true [11,47,55] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1882,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),Z1882,Z1882⟩,⟨bk49.2.1.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3763,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zp true [14,55] [32] 0 1 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),(R u8 Z158 8)⟩,⟨Z1206,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z2204,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90),Z2204,Z2204⟩,⟨(R u126 Z2978 126),(R (zp false [5,6,17] [] 0 0 (by decide)) u6 6),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z500,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z500⟩,⟨Z1490,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1490,Z1490⟩,⟨bk109.1.2.1.1.2,(zp true [31,47,55] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3282 64),(R (zp false [5,23,29] [] 0 0 (by decide)) u6 6),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z762,(R (R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u86 86) u90 90),Z762,Z762⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,54] [46] 0 1 (by decide)) u6 6),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3594,(zp false [6,29,54] [] 0 0 (by decide)),Z3594,Z3594⟩⟩,⟨⟨Z1018,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨(R Z1965 u6 6),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2787,(zp false [3,6,23] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3842,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨Z1065,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),Z1065,Z1065⟩,⟨Z2049,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u87 87) u127 127),Z2049,Z2049⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u87 87) u90 90),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1292,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1292,Z1292⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3052,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u6 6) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z565,(zp true [35,47] [32] 0 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z565⟩,⟨Z1527,(zp true [19,31,41] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨Z2435,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z2435,Z2435⟩,⟨Z3395,(R (zp false [5,29,39] [] 0 0 (by decide)) u6 6),Z3395,Z3395⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1778 u102 102),(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2650,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z2650,Z2650⟩,⟨Z3672,(zp false [9,18,23] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(zp false [17,23,30] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R Z1116 u6 6),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u8 Z2068 8),(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2867,(zp false [3,23,30] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z310 8),(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [20,30,57] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨Z1400,(R (R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),Z1400,Z1400⟩,⟨bk43.2.2.1.1.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [5,17,23] [] 0 0 (by decide)) u6 6),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [38,47] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1584,(zp true [19,47,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3462,(R (zp false [5,53,54] [] 0 0 (by decide)) u6 6),Z3462,Z3462⟩⟩,⟨⟨Z982,(zp true [11,35,41] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1853,(R (R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1853,Z1853⟩,⟨Z2672,(zp false [23,30] [40] 1 0 (by decide)),Z2672,Z2672⟩,⟨Z3719,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(zp false [17,29,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1163,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk49.2.2.2.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90) u127 127),(zp false [23,30,53] [] 0 0 (by decide)),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1438,(zp true [14,41,55] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u126 Z3209 126),(R (zp false [5,20,23] [] 0 0 (by decide)) u6 6),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1625,(R (R (R (zp true [21,25,38] [] 0 0 (by decide)) u26 26) u86 86) u90 90),Z1625,Z1625⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,27] [40] 0 0 (by decide)) u6 6) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3538,(zp false [6,18,30] [] 0 0 (by decide)),Z3538,Z3538⟩⟩,⟨⟨Z999,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z999,Z999⟩,⟨Z1886,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u6 6),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3774,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z165,(zp true [19,26] [32] 0 1 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z165⟩,⟨Z1212,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1212,Z1212⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z2989 126),(R (R (zp false [5,6,27] [] 0 0 (by decide)) u6 6) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [28,55] [32] 0 1 (by decide)),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨Z1500,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1500,Z1500⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 Z3289 64),(R (zp false [5,23,51] [] 0 0 (by decide)) u6 6),(R u64 Z3289 64),(R u64 Z3289 64)⟩⟩,⟨⟨Z773,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z773,Z773⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3614,(zp false [6,33,39] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨Z1025,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z1025,Z1025⟩,⟨Z1996,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u87 87) u102 102),Z1996,Z1996⟩,⟨Z2801,(zp false [3,9,30] [] 0 0 (by decide)),Z2801,Z2801⟩,⟨Z3854,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [17,18,29] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z1093 u86 86),(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2054,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),Z2054,Z2054⟩,⟨(R u64 Z2845 64),(zp false [3,18,29] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨(R Z1304 u90 90),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,47,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3070 64),(R (R (zp false [5,15,24] [] 0 0 (by decide)) u6 6) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [35,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R Z2482 u128 128),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,(R (zp false [5,29,57] [] 0 0 (by decide)) u6 6),Z3432,Z3432⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1784,(R (R (zp true [21,41,62] [] 0 0 (by decide)) u86 86) u127 127),Z1784,Z1784⟩,⟨Z2654,(zp false [17,30] [40] 1 0 (by decide)),Z2654,Z2654⟩,⟨Z3679,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [17,23,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1151,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z2083,(R (R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),Z2083,Z2083⟩,⟨Z2873,(zp false [3,23,54] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90) u102 102),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1410 u92 92),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.1,(zp true [28,41,55] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u6 6),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [47,55] [16] 1 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1588,(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3467,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩,⟨⟨Z986,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z986,Z986⟩,⟨Z1862,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1862,Z1862⟩,⟨Z2676,(zp false [23,57] [40] 1 0 (by decide)),Z2676,Z2676⟩,⟨Z3735,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1167,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2170,(R (R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2170,Z2170⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [26,41] [32] 0 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.1⟩,⟨Z1471,(zp true [14,47,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3237,(R (zp false [5,20,30] [] 0 0 (by decide)) u6 6),Z3237,Z3237⟩⟩,⟨⟨Z724,(zp true [11,14,41] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u64 Z1638 64),(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u86 86) u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,29] [46] 0 1 (by decide)) u6 6),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3572,(zp false [6,23,30] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1003,(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1003,Z1003⟩,⟨Z1890,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,5,30] [] 0 0 (by decide)) u6 6),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3797,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z187,(zp true [19,47] [32] 0 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),Z187⟩,⟨(R u8 Z1218 8),(zp true [14,19,59] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨bk43.1.2.1.2.2.2,(R (R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90) u127 127),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,6,54] [] 0 0 (by decide)) u6 6),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(zp false [29,30,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1506,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1506,Z1506⟩,⟨bk45.2.1.2.1.2.2,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3320,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u6 6) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z809,(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),Z809,Z809⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.1.1,(zp false [6,51] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3633,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩,⟨⟨Z1034,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86) u102 102),Z1034,Z1034⟩,⟨Z2020,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u87 87) u102 102) u127 127),Z2020,Z2020⟩,⟨Z2808,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2808,Z2808⟩,⟨Z3875,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zp true [11,35] [32] 0 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1099,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1099,Z1099⟩,⟨(R u8 Z2059 8),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u64 Z2851 64),(zp false [3,18,53] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1362,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1362,Z1362⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [5,15,33] [] 0 0 (by decide)) u6 6) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1576,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Z1576,Z1576⟩,⟨bk49.1.1.1.1.2.2,(zp true [38,47,55] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3439,(R (zp false [5,30,57] [] 0 0 (by decide)) u6 6),Z3439,Z3439⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2662,(zp false [18,30] [46] 0 1 (by decide)),Z2662,Z2662⟩,⟨Z3684,(zp false [9,24,30] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z1155,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2882,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [23,29,30] [] 0 0 (by decide)),(R (R Z351 u72 72) u87 87)⟩,⟨Z1421,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1421,Z1421⟩,⟨bk107.2.1.1.2.2.2,(zp true [28,55,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u126 Z3201 126),(R (zp false [5,17,54] [] 0 0 (by decide)) u6 6),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1592,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u86 86) u87 87),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,15] [40] 0 0 (by decide)) u6 6) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3498,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩,⟨⟨Z991,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z991,Z991⟩,⟨Z1873,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1873,Z1873⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3758,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(zp false [18,20,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1174,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1174,Z1174⟩,⟨Z2178,(R (R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90) u102 102) u127 127),Z2178,Z2178⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [3,39,53] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(zp false [24,29,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1481,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1481,Z1481⟩,⟨bk109.1.2.2.1.2,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u64 Z3272 64),(R (zp false [5,20,54] [] 0 0 (by decide)) u6 6),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1653,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1653,Z1653⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,33] [40] 1 0 (by decide)) u6 6),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3585,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z3585,Z3585⟩⟩,⟨⟨Z1007,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2755 u62 62),(R (zp false [3,5,53] [] 0 0 (by decide)) u6 6),(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3818,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z191,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),(zp false [18,30,33] [] 0 0 (by decide)),Z191⟩,⟨Z1245,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1245,Z1245⟩,⟨bk107.1.2.2.2.2.1,(zp true [26,28,35] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.2.2,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u6 6) u92 92),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,47] [32] 0 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1513,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1513,Z1513⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp true [35,38,55] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3339,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u6 6) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1742,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1742,Z1742⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3649,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3649,Z3649⟩⟩,⟨⟨(R Z1039 u92 92),(R (R (zp true [13,21,55] [] 0 0 (by decide)) u78 78) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2032,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u87 87) u127 127),Z2032,Z2032⟩,⟨Z2812,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2812,Z2812⟩,⟨Z3884,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
