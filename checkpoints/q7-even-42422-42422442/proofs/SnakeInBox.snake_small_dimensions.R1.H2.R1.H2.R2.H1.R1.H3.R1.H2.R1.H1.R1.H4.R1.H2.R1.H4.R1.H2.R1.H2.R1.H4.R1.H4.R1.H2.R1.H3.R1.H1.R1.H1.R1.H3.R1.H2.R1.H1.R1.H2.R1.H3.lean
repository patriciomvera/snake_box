import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 104465953177656) (lf 57349)) (node (lf 101716168335525) (lf 86871082516496) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 1144050653250650140) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 846758103201513484) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812294115631236) (lf 3457353) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174653585) (lf 9298059812248247402512) (lf 16174653585) (lf 16174653585)) (node (lf 53331750395977) (lf 9150395800859894513704) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 1062952875682791438) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059469) (lf 3375485) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107859607) (lf 109962706092076) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038938879508502) (lf 9298239976024551850036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 1044925284241702948) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 16912769148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 104466222612640) (lf 756691601501437980) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101305045) (lf 950360687451242532) (lf 15101305045) (lf 15101305045)) (node (lf 136904835801273) (lf 855787294299766820) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 15973449838) (lf 7158066364012550996100)) (node (lf 368683) (lf 774698303697944592) (lf 368683) (lf 368683)) (node (lf 59928551661581) (lf 9371720695450234617886) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642343) (lf 6567806579146423091212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944059559947) (lf 3391829) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 9371954874934276915216) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 6715425585324827770924) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 738678309751390228) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1204243) (lf 79169333723152) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750364200) (lf 136351522422836) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1777753) (lf 9371873840927309676616) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 1044928582776586282) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15100813457) (lf 136352529055772) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 1080956277062172700) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1827004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1144052860663513322) (lf 12617826342) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 129757942218856) (lf 10000375941)) (node (lf 103915460059301) (lf 9297870661063897497616) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 8855256897381701435422) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899561) (lf 1098981672567603212) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996995749) (lf 15033171996) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855446076609906966672) (lf 9371846803936382615596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735759) (lf 846770198366470164) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283269) (lf 13087522846) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414197357364723738) (lf 131954818023496) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 761883) (lf 9372081009808703979598) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 107764757299268) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413531813) (lf 819754099167117364) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 1116991671687872540) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 6124958618387998687240) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703804) (lf 882808892466692138) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 7449436199) (lf 9371720687753653223440) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125297862) (lf 8855392005370522796062) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 129751768203276) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 3162479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857885867424759972) (lf 138549069316126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 9297978767246163886132) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 12617678868) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282159239) (lf 13690830915) (lf 12282159239) (lf 12282159239)) (node (lf 8523341855) (lf 139651802185806) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 116011094343692) (lf 1728667) (lf 1728667)) (node (lf 16712130743) (lf 15973220462) (lf 16712130743) (lf 16712130743))) (node (node (lf 1035927981128999074) (lf 1008916280780783688) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035269) (lf 1080976068271767580) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 101164197019656) (lf 7047258181) (lf 7047258181)) (node (lf 1148553160883421374) (lf 1062952878098710578) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 1044939579771912254) (lf 1204357)) (node (lf 11342766217) (lf 100065222246416) (lf 11342766217) (lf 11342766217)) (node (lf 13758980235) (lf 7379454321087469649950) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 765699906978791436) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3375437) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 8855355968876922372112) (lf 1974417) (lf 1974417)) (node (lf 53331750395921) (lf 7527172394363048755240) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091627) (lf 7674701296663068655630) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805715087) (lf 3473789) (lf 10805715087) (lf 10805715087)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 7527172402059630149686) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 765703206855852070) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572064459407374) (lf 17046683715) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 900806791724777500) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 116011094655026) (lf 16980353237) (lf 16980353237)) (node (lf 9187586568371679461560) (lf 12617809956) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 127556100358206) (lf 2483101701)) (node (lf 1053936882281627786) (lf 918813493921284112) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947084) (lf 7600869293167915466782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 8560054939110678544396) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 9298275985030361579536) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 8855247897879028072492) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298226494919463764140) (lf 103364831641620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 819744752043212816) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 112162400469046) (lf 12416639145) (lf 12416639145)) (node (lf 6510288969) (lf 9372081006510169096264) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 11409817642) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 352291) (lf 918823944785068062) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 819749693805658140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709890896033) (lf 936856480203276356) (lf 123709890896033) (lf 123709890896033)) (node (lf 1711436586065756252) (lf 846774597889441834) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 134156391448686) (lf 13221666949)) (node (lf 130303739125901) (lf 7527028265980833103888) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 8855337962174994251806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835670185) (lf 8560145011103226118156) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 17046683676) (lf 134702322573477) (lf 134702322573477)) (node (lf 680003) (lf 9371864818334892130348) (lf 680003) (lf 680003)) (node (lf 1144046262788374758) (lf 846774596413046804) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954862087049461892) (lf 11544059948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 113263388508236) (lf 16980091053) (lf 16980091053)) (node (lf 614427) (lf 9372081013107238862932) (lf 614427) (lf 614427)) (node (lf 9298276040562678857908) (lf 134153036365940) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 954863182198259740) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 8781289765007005958152) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 12617859114) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926016521) (lf 3522875) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228177935) (lf 7600869285471334072336) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092016033906830) (lf 9371954882630858309662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 1071944681774759950) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394254614662) (lf 3482023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9002857885867424645268) (lf 100066832859176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 8855337974269622157364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 107762072190996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 14228414548) (lf 237595) (lf 237595)) (node (lf 140200551833759) (lf 138552693194836) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 1098994316951322636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783927) (lf 6567806592340562624548) (lf 17114783927) (lf 17114783927))) (node (node (lf 1384489) (lf 1135019269370642508) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1080977167783411740) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 9002866866674037407752) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 8560145031993947045938) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 12752224318) (lf 1204359)) (node (lf 15637749925) (lf 116557896908816) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 9371702681051725103134) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1062937482385784844) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 8265069165716397735952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 9298077839840896450600) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091621) (lf 8781532962685419290638) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 139649520484396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 9150539923744552026166) (lf 1728663) (lf 1728663)) (node (lf 68727597867109) (lf 1062940782262845478) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8191075032088930599054) (lf 100066497314844) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 1080950779503951900) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 116011094704184) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 846770199574429734) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 8707800059272789360708) (lf 4630618117)) (node (lf 59926403964965) (lf 1116971880478375952) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 9150395795362336374814) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751456828358694338600) (lf 97865930522636) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017453136196747268) (lf 3359067) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 11274616860) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 7379517379178834346028) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 10738630676) (lf 8523751535) (lf 8523751535))) (node (node (lf 46731190509587) (lf 1008913528579162128) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622837) (lf 131953610063926) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 9150539935839179931724) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 1062947379332612146) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1400995) (lf 954870334661230632) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1080958476085461020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764448) (lf 1099008065611399276) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245805) (lf 8781451913285289263146) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 2617319431) (lf 2617319431)) (node (lf 12684992653) (lf 9297915697060171284496) (lf 12684992653) (lf 12684992653)) (node (lf 61028331806735) (lf 7600977379558972555294) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150634525732254580904) (lf 107761535320076) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301854223) (lf 3211625) (lf 5301854223) (lf 5301854223)) (node (lf 134702859493557) (lf 100066161770526) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 9150593961442522431532) (lf 1728659) (lf 1728659)) (node (lf 1144045712696983758) (lf 97866467393556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691175955) (lf 13087703092) (lf 3691175955) (lf 3691175955)) (node (lf 4228309023) (lf 136353133035596) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 1826899) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 1062957274937262148) (lf 8523800691) (lf 8523800691))) (node (node (lf 8412490009117514285188) (lf 1116999922052169780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 1144014369366392860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 1044923083607834632) (lf 1925283) (lf 1925283)) (node (lf 14093884494345342271550) (lf 134151828045866) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 1360147564766511142) (lf 8264961079325340647440) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 62127843434573) (lf 9298275992726942973982) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 7674593210272011567118) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 3375481) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638441930791) (lf 116559507521576) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 9298077846437966217268) (lf 729159) (lf 729159)) (node (lf 16175194345) (lf 130851816718356) (lf 16175194345) (lf 16175194345))) (node (node (lf 86871821664394) (lf 16107044899) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819341473) (lf 138553498501216) (lf 12819341473) (lf 12819341473)) (node (lf 8389402717) (lf 116011094409236) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 846774597486788644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174537) (lf 1080987068958376032) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906121) (lf 1080980466318344220) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 846754804666581004) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 130853829984306) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 13960183888) (lf 1335435)) (node (lf 15637881001) (lf 138548129792016) (lf 15637881001) (lf 15637881001)) (node (lf 59928551710733) (lf 7527046288075924013086) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 846766899294666764) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3490127) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177462849698) (lf 9371873810140984098832) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 123709085573325) (lf 9371954888128416448552) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057627309) (lf 8781695092272004923406) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114909770817673) (lf 3506559) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524279136309) (lf 113261777895476) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023623) (lf 8855355999663247949896) (lf 2023623) (lf 2023623)) (node (lf 68727329300565) (lf 103365502828586) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8191210140077751713934) (lf 112161125400604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 819747494782369820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 127557510332520) (lf 2089183) (lf 2089183)) (node (lf 16980599027) (lf 8560090982201348735014) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 130855037943876) (lf 9463472261)) (node (lf 11611234469) (lf 6715326490739862650896) (lf 11611234469) (lf 11611234469)) (node (lf 114912724033677) (lf 7527091324072197799966) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 882808890453426188) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363716797751741530132) (lf 13422362652) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085524113) (lf 9371765739143089799212) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735787) (lf 9002749779680795328532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801122309) (lf 1144021517400522768) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228276267) (lf 112163608428616) (lf 4228276267) (lf 4228276267)) (node (lf 16711885001) (lf 9298239989218691383372) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 1062950677867495480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044227608610) (lf 918841537910636588) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528711) (lf 900818886352863260) (lf 4899528711) (lf 4899528711)) (node (lf 942183) (lf 720652915320127496) (lf 942183) (lf 942183)) (node (lf 139104664527037) (lf 8781478934883053535274) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 7527046280379342618640) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 9371864810638310735902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 9002947933666353479692) (lf 7315742795) (lf 7315742795))) (node (node (lf 113809185431687) (lf 3178861) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460773) (lf 116558836432926) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 7527091336166825705524) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 101165002326036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546515) (lf 13087719478) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 123159127523406) (lf 8523341855) (lf 8523341855)) (node (lf 1827019) (lf 116011094310920) (lf 1827019) (lf 1827019)) (node (lf 7986798647) (lf 1062977066146562152) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691323431) (lf 918841538581725238) (lf 3691323431) (lf 3691323431)) (node (lf 128106595147973) (lf 1080973869248479260) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 6567788562548890320904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 9002839868166017318962) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611218065) (lf 7600959357463881646096) (lf 11611218065) (lf 11611218065)) (node (lf 44535523123217) (lf 7527082322370501181480) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727060930661) (lf 6789203537927871021070) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1225023080250834952) (lf 3473785) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407855638) (lf 138549740404776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 9298086853637220974644) (lf 778263) (lf 778263)) (node (lf 16175145169) (lf 828752502127525924) (lf 16175145169) (lf 16175145169))) (node (node (lf 1279072873654468620) (lf 16643981347) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1548473) (lf 139654083887216) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 14161182740) (lf 6241820701) (lf 6241820701)) (node (lf 113643491687329514818043960) (lf 97867541135396) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57728185999397) (lf 1135039060579942512) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 1117024657037197340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 1044938479991849016) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 9003074058645175894072) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 1144052852273938460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9003074085041038983332) (lf 9002677717688710758412) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 3490121) (lf 1138699) (lf 1138699)) (node (lf 1384593) (lf 9371846788543219826704) (lf 1384593) (lf 1384593)) (node (lf 62127843418185) (lf 9150404808059149271080) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630988) (lf 1071960074937548814) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 88520417992841) (lf 3391869) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 9298276004821570879540) (lf 1777875) (lf 1777875)) (node (lf 16846348531) (lf 1062939682751217700) (lf 16846348531) (lf 16846348531))) (node (node (lf 10551960982613777399830) (lf 16913031292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 774706000279355420) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 1004407181514620964) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933528) (lf 1044938478649671716) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1089541) (lf 3522845) (lf 16376103028) (lf 1089541)) (node (lf 94569476931722) (lf 810727101253779472) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939109294114947140) (lf 6715425577628246376478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 846770197829599244) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579237) (lf 9150666003643397701648) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858284177) (lf 7527082324569524437036) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 765699907515662356) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422724115) (lf 107212047613968) (lf 3422724115) (lf 3422724115)) (node (lf 12416639157) (lf 138550545711156) (lf 12416639157) (lf 12416639157)) (node (lf 6510288981) (lf 8855446071655795523656) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 1062942981286101034) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 123156108132496) (lf 139651063988252) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377247941) (lf 1116985074618007580) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 1062972120357503038) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 104464745218086) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 130857453863016) (lf 11074117765)) (node (lf 95119232770189) (lf 9371657637358869921808) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9150404802561591132190) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 12617613324) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891648401546) (lf 3490145) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915996995733) (lf 16107044892) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609906933904) (lf 8265060173910305767468) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773485263) (lf 9002776801278559600660) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 98966046916740) (lf 11275624488) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414197356559417370) (lf 136352864600136) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 680011) (lf 9150666041026793046100) (lf 680011) (lf 680011)) (node (lf 9298276040563618382004) (lf 114361827065936) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125905692598437) (lf 878301994975412276) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 1135006070465789980) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 6272532570977943535624) (lf 1876163) (lf 1876163)) (node (lf 1139548161054572732) (lf 1044938479052324906) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 4228210703) (lf 6715425569931664982032) (lf 4228210703) (lf 4228210703)) (node (lf 8191291231262545068174) (lf 9150539910550412492830) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 130851279847436) (lf 15906726091) (lf 15906726091))) (node (node (lf 927820697673220230) (lf 3285391) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424759956) (lf 139648580960286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 7527172400960118521908) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171728) (lf 9002866873271107174420) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 819742003734659206) (lf 13691805772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 123159530176596) (lf 12819292319) (lf 12819292319)) (node (lf 2056395) (lf 950363984375562252) (lf 2056395) (lf 2056395)) (node (lf 17114783987) (lf 16375873652) (lf 17114783987) (lf 17114783987))) (node (node (lf 1035920284480454790) (lf 927853686511222860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 1117004865827602460) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 1044938476770623496) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 1098981675117740082) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 1062953978281427006) (lf 1335429)) (node (lf 15637749927) (lf 109960827043856) (lf 15637749927) (lf 15637749927)) (node (lf 15772278987) (lf 8855193846986918133790) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 103364831576076) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3391821) (lf 2885804043) (lf 2885804043)) (node (lf 131952939434128) (lf 9150503874056812068880) (lf 131952939434128) (lf 131952939434128)) (node (lf 62127843418129) (lf 8265060171711282511912) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 8781505941087655018510) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 9150485880549023481910) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 103365234393126) (lf 2007157) (lf 2007157))) (node (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 918821190502694940) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 950367285460631602) (lf 16980353229) (lf 16980353229)) (node (lf 1121531562716496056) (lf 104464611000356) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 130854635290686) (lf 4630585349)) (node (lf 128654337392778) (lf 927820693310242832) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939107644646129676) (lf 7822230222052832739358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487820872) (lf 93467883945996) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987412517) (lf 9372062961325334003728) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 9150395803058917769260) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 882793497827508244) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 113261912113206) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 8265069198701746569292) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 828760198708920370) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 417827) (lf 810740302842593320) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 900814488306286620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709622460577) (lf 1062965523690389572) (lf 123709622460577) (lf 123709622460577)) (node (lf 1711436586065690716) (lf 7010564482205951082538) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 7600815242275805528080) (lf 12684992677) (lf 12684992677)) (node (lf 8707854107422429315212) (lf 9150485867354883948574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 104463000387596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080514063) (lf 3228003) (lf 2080514063) (lf 2080514063)) (node (lf 134702322573461) (lf 92369580261406) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 9150512896649229615148) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 7010564470111323176980) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087049461892) (lf 11543273516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138551150149804) (lf 116561923440716) (lf 138551150149804) (lf 138551150149804)) (node (lf 1007643) (lf 9298276037806919712880) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 1540256) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1008906378532012060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 78074452492296) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 104465013653546) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600039) (lf 8855247882485865283600) (lf 7449600039) (lf 7449600039)) (node (lf 1712209) (lf 9150666011339979096094) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 10738581518) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 109962437656616) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 9150485879449511854132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 127553281785876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253979) (lf 14228676692) (lf 253979) (lf 253979)) (node (lf 139650796011678) (lf 139652204838996) (lf 139650796011678) (lf 139650796011678)) (node (lf 1810525) (lf 116011094360078) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 846770199440212004) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338833174565) (lf 1008922877850550356) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 1117005965339246620) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 720654015100207116) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 104465550524466) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1062957276816310340) (lf 1335431)) (node (lf 101716168319113) (lf 123154966773776) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921925) (lf 6641602572536254922782) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 1098966279404814348) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3408207) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 8855364976076177129488) (lf 100617462112403) (lf 100617462112403)) (node (lf 62128917192721) (lf 8855364989270316662824) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823949) (lf 8560226076996030562318) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114909770817677) (lf 3408255) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 9371900852629469298742) (lf 1827015) (lf 1827015)) (node (lf 68727597867093) (lf 11141382182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104918) (lf 107214597963804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734143692805) (lf 1116979577059786780) (lf 46734143692805) (lf 46734143692805)) (node (lf 778271) (lf 950367285863284792) (lf 778271) (lf 778271)) (node (lf 1024123) (lf 8781415882289246978086) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 9002947964452679057476) (lf 2483200005)) (node (lf 59926403964941) (lf 1134986279256293392) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 9297969747952281223198) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487591464) (lf 846777894411108364) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017453136398098436) (lf 3391835) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864341) (lf 11543085084) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 7527091331768779194412) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 6567779561946705330196) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801122323) (lf 1080953530431176720) (lf 46732801122323) (lf 46732801122323)) (node (lf 136901614280873) (lf 136351656640566) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711885013) (lf 8855446073854818779212) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205941) (lf 11946688562) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1466531) (lf 1135014319756378152) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1116987273641295900) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 15839420524) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245757) (lf 9002812842170206535722) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 2617368583) (lf 2617368583)) (node (lf 15906218125) (lf 9371702673355143708688) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929465414) (lf 8855355976573503766558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579047833768) (lf 8560226075896518934540) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87420906365067) (lf 3228009) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 109961766567966) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 9150666019036560490540) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 846777894947979284) (lf 1974385) (lf 1974385))) (node (node (lf 2080563207) (lf 12214255651) (lf 2080563207) (lf 2080563207)) (node (lf 8523341879) (lf 138552156323916) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 950340894362599432) (lf 1810635) (lf 1810635)) (node (lf 7986896951) (lf 13154648132) (lf 7986896951) (lf 7986896951))) (node (node (lf 8412526037914533249156) (lf 1135014320561684532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 918844280247222300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 1062937482117349384) (lf 1990851) (lf 1990851)) (node (lf 115457101795695841518534718) (lf 846777896961245234) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (node (lf 1360147564766511118) (lf 9297978747454954586128) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 44535523155985) (lf 9150359772062875484200) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941613) (lf 846770197963816974) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3408249) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680295) (lf 123156577386536) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 7822347327737772490804) (lf 974937) (lf 974937)) (node (lf 16175194321) (lf 134150351650836) (lf 16175194321) (lf 16175194321))) (node (node (lf 1279038238836817932) (lf 16107462768) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564857) (lf 139653010145376) (lf 1564857) (lf 1564857)) (node (lf 6510321693) (lf 950367283447365652) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466164312) (lf 7010564478907416199204) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728185999399) (lf 1117015865977405536) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 1117009263874179100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 7010402336126691033100) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 134152364916786) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 1062977068025610344) (lf 1597579)) (node (lf 15637749897) (lf 139647641436176) (lf 15637749897) (lf 15637749897)) (node (lf 59928820162629) (lf 8264916051025648255006) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 6789149493632830849036) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3539279) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 9298113855443775946768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178595533) (lf 9372026945722454507560) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590605) (lf 129751902421006) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026940553) (lf 3539327) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136297) (lf 116560312827956) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 9371864833728054919240) (lf 1630359) (lf 1630359)) (node (lf 68727329169461) (lf 855777398426681386) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805829777) (lf 112163272884252) (lf 10805829777) (lf 10805829777)) (node (lf 117111747322053) (lf 900812289282998300) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 134154580099188) (lf 1826975) (lf 1826975)) (node (lf 16980599019) (lf 101166210285606) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 8707908152260916215888) (lf 10000343173)) (node (lf 12684992683) (lf 7379409277394614468624) (lf 12684992683) (lf 12684992683)) (node (lf 121510062301325) (lf 7600878300367170224158) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915945) (lf 1044938477039058956) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447603) (lf 13690830876) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353681) (lf 7527172396562072010796) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 90169885884436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981046450943836164) (lf 1335324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371210584090) (lf 113263120072776) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1117015867454554312) (lf 9372026965513663807564) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664330421) (lf 1098979474886524984) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274378863047984037892) (lf 954870334929666092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 918833285130780700) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 6124949611188743929864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664395965) (lf 9002839863767970807850) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 8264916043329066860560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 9150512888952648220702) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 8707908114877520871436) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124972175) (lf 3244397) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460757) (lf 123155906297886) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 7822239241346715402292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 855787293226024980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 13423108168) (lf 12282159251) (lf 12282159251)) (node (lf 4228309023) (lf 131955220676686) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 950340894631034892) (lf 2056415) (lf 2056415)) (node (lf 16712130803) (lf 15570567272) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811120682653817520134) (lf 918844280247222307) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 1135017065582231580) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 101167015591986) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174653609) (lf 8265042144118633463824) (lf 16174653609) (lf 16174653609)) (node (lf 62128917192783) (lf 7822230227550390878248) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 855787292823371790) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 139649252048936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 8855392017465150701620) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 103365100175396) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164980977407000588) (lf 16644333688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685090977) (lf 138555109113976) (lf 12685090977) (lf 12685090977)) (node (lf 8389369933) (lf 116012436684880) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543862660726840) (lf 846777896021721124) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57727112224777) (lf 1135043458626453624) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1135039055815114780) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 720657313635139596) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 1062952878501363768) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 1106053) (lf 3293453) (lf 134152767569976) (lf 1106053)) (node (lf 128104447402149) (lf 94567664025616) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 6641584558137745408030) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3162443) (lf 1006739467) (lf 1006739467)) (node (lf 1974441) (lf 7600977371862391160848) (lf 1974441) (lf 1974441)) (node (lf 44535388905489) (lf 9297978760649094119464) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623630630956) (lf 1098981672701820942) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956873) (lf 3416479) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 113261241024556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 9372062981116543303732) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 1098968479770247204) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 810734797835190300) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 116011094556710) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933496) (lf 1062952877159186468) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 872488965) (lf 3359007) (lf 9002893917958615629886) (lf 872488965)) (node (lf 128654404575394) (lf 819734300642738192) (lf 128654404575394) (lf 128654404575394)) (node (lf 100344237589254090412032012) (lf 7379508364282998194206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 7231889365801174908940) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3473749) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 9298239956233342550032) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353743) (lf 7822230229749414133804) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 801728704534691860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 878288798419763216) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974313) (lf 139650057355316) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973385289) (lf 9298239987019668127816) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320629) (lf 1071950180540858410) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 878296495940796446) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 1144006672784883740) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 14161526846) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 114360350015526) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 134155988795496) (lf 13221601413)) (node (lf 130303739125925) (lf 6641584550441164013584) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9371765731446508404766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 7231979437793722482700) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460787) (lf 16643981340) (lf 134702859460787) (lf 134702859460787)) (node (lf 8855446076609772716176) (lf 8855355984270085161004) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773452495) (lf 93468420816916) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116558232961156) (lf 13087604776) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685058221) (lf 138551887888456) (lf 12685058221) (lf 12685058221)) (node (lf 1007699) (lf 9298239993616737894484) (lf 1007699) (lf 1007699)) (node (lf 9150688575524852891828) (lf 127555966599272) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517145063557) (lf 918833290969448500) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 1144013269854748700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 846754804398145544) (lf 1876131) (lf 1876131)) (node (lf 1139548160517701820) (lf 1062952877561839658) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 40133315338247) (lf 3440955) (lf 40133315338247) (lf 40133315338247)) (node (lf 7449600043) (lf 7379508356586416799760) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125297806) (lf 9298113863140357341214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764490) (lf 3375473) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002839869819446395028) (lf 94569274638376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 7600959377255090946100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138960) (lf 104463537258516) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 131955623329876) (lf 17114325175) (lf 17114325175)) (node (lf 1663131) (lf 1004407179904008204) (lf 1663131) (lf 1663131)) (node (lf 16577880247) (lf 6567788577942053109796) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322021408760414342) (lf 1008918479804039244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 1135019264605519900) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 1098981672299167752) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 12617924658) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 1071961177536184382) (lf 1597573)) (node (lf 12416524453) (lf 112159850332176) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 9150341752166807830558) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 882793497290637324) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3457357) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 9298077826646756917264) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 8855355982071061905448) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 104463134605326) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 88520417976457) (lf 3539325) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925142) (lf 136350985551916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 9298059833138968330294) (lf 1728711) (lf 1728711)) (node (lf 68727597867123) (lf 936839992696242214) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 105014166282383) (lf 107212987154460) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 927828389891653660) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 1044951123972915250) (lf 794719) (lf 794719)) (node (lf 1121530463204868280) (lf 114360215797796) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 134153170223166) (lf 1409392645)) (node (lf 1417261) (lf 1008885487810871312) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 8264952079822667284510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820840) (lf 846774595876175884) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 9372080975723843518480) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579145) (lf 9297969755648862617644) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 1062937482922655764) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 918823943845543952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 116560447045686) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901705) (lf 8855365009061525962828) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 103366039699506) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351843) (lf 819747502097350696) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 918828887084204060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 13154017348) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050675347548) (lf 8560090984400371990570) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 8855193839290336739344) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 9298059819944828796958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063144) (lf 7674728317161321299980) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43432789811215) (lf 3309923) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447589) (lf 94568603549726) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728707) (lf 9150539918246993887276) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374734) (lf 8707664924895688933396) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 116560313360516) (lf 13087637548) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 9372081028500401651824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 1062953976402378814) (lf 8523817079) (lf 8523817079))) (node (node (lf 6641602578041397330052) (lf 1080962877555081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 1116992771199516700) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 765699906710355976) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902398014) (lf 107763548586026) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9740205152082650513412) (lf 3547567) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449403407) (lf 9150395787665754980368) (lf 7449403407) (lf 7449403407)) (node (lf 44535523156041) (lf 9298239963929923944478) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250155) (lf 846766899428884494) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930803) (lf 112161460944936) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002017000365523092) (lf 9298059832039456702516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 9003074038853966594068) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671579283) (lf 15033720928) (lf 10671579283) (lf 10671579283)) (node (lf 12819341497) (lf 131956428636256) (lf 12819341497) (lf 12819341497)) (node (lf 6510321749) (lf 950349691261059092) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363702) (lf 93469494558756) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 22542605918217) (lf 1117009268907638868) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 1135020364117164060) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 6124958620587021942796) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 9003074055346641010738) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 13154877508) (lf 1597575)) (node (lf 128104447385737) (lf 131951059927056) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921869) (lf 6715389548831227346974) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 10738565132) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3440975) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 9150512881256066826256) (lf 133602945179827) (lf 133602945179827)) (node (lf 101553901283135817486237712) (lf 9150539916047970631720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104396091597) (lf 8781587005880947834894) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 7600977402648716738632) (lf 2023647) (lf 2023647)) (node (lf 68727597867061) (lf 801734202898137130) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140627843104910) (lf 109964249595932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 1134993975837704220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 1044951124375568440) (lf 1843423) (lf 1843423)) (node (lf 1040507) (lf 6789203551122010554406) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 127556503011396) (lf 4630683653)) (node (lf 59926403915789) (lf 1143993478645252112) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 9371756724247253647390) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205353373736) (lf 101164465455116) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112709673787531) (lf 3473755) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 12080021532) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579089) (lf 7822239236948668891180) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735119) (lf 6789140490831622602772) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190509573) (lf 1116999919636250640) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622825) (lf 138550679928886) (lf 16711622825) (lf 16711622825)) (node (lf 15101272265) (lf 9298167931624653324364) (lf 15101272265) (lf 15101272265)) (node (lf 136905641074869) (lf 103366442352696) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1351717) (lf 810742501865848876) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 1144008871808172060) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976446263456) (lf 16376291444) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067180221) (lf 97867943788586) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 6641602564839673528336) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 9150503881753393463326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052578913616040) (lf 8707800028486463782924) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113809185431691) (lf 3309929) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702591025317) (lf 112160789856286) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 9372026947921477763116) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 8707691946493453205524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 12215148598) (lf 3691241495) (lf 3691241495)) (node (lf 516127) (lf 139651667968076) (lf 516127) (lf 516127)) (node (lf 2056413) (lf 950357387037261832) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 1044949473497514064) (lf 8523800679) (lf 8523800679))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 927851479636181020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 10738532360) (lf 1990819) (lf 1990819)) (node (lf 140204578889967) (lf 7010591508201761865778) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 110512261177481) (lf 3260741) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142328850567259275278) (lf 9371765723749927010320) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 53331750412361) (lf 6715425583125804515368) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930667) (lf 7674611224670521081870) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023080250851340) (lf 3424633) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93694038668630720082395158) (lf 131952670539816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 8855364995867386429492) (lf 729111) (lf 729111)) (node (lf 16175177961) (lf 765702107344224292) (lf 16175177961) (lf 16175177961))) (node (node (lf 10478164980977407000588) (lf 16107044931) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819308705) (lf 136355548954736) (lf 12819308705) (lf 12819308705)) (node (lf 6241820749) (lf 1044951121959649300) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164280) (lf 8707664933691781955620) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 1135023662652096540) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 7674485122781442850828) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 855787295641944120) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335443) (lf 3440925) (lf 15570796648) (lf 1335443)) (node (lf 8560118005452542083208) (lf 711647907975233552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388872717) (lf 8855211861385427648542) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 7010510422517748121612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3244369) (lf 13624500363) (lf 13624500363)) (node (lf 1089970077883973778) (lf 8855446040869469945872) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858316945) (lf 9298275998224501112872) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127590573) (lf 130851414065166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027071633) (lf 10939924496) (lf 14027071633) (lf 14027071633)) (node (lf 66524279119913) (lf 123157382692916) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023575) (lf 8855365006862502707272) (lf 2023575) (lf 2023575)) (node (lf 64328208916533) (lf 882798996190953514) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 123705863954577) (lf 123158389325852) (lf 123705863954577) (lf 123705863954577)) (node (lf 112713432342661) (lf 918826688060915740) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1540179) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 855787294433984550) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 127557308317776) (lf 11074084997)) (node (lf 11611234445) (lf 7526983229984559317008) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323533) (lf 7822239229252087496734) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 1062952875548573708) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774698310208405636) (lf 3408225) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740197) (lf 13825064988) (lf 101716973740197) (lf 101716973740197)) (node (lf 8265082710607389065360) (lf 8855337969871575646252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203907735783) (lf 6567806583544469602324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645083369476) (lf 1597468) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414197357364789290) (lf 116561655005256) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 761931) (lf 8855446074954330406990) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 12349341752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414891845003001860) (lf 1080971124496269356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 927840484519739420) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 6272523563778688778248) (lf 1892581) (lf 1892581)) (node (lf 139104127525053) (lf 101166478721066) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3178809) (lf 11208351879) (lf 11208351879)) (node (lf 4228210727) (lf 8855211853688846254096) (lf 4228210727) (lf 4228210727)) (node (lf 131405666967755) (lf 9298086841542593069086) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960523) (lf 127552744914956) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124955787) (lf 3309933) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 131951999451166) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 8264961099116549947444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1062952876085444628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 8523341879) (lf 136353267253326) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 950357387305697292) (lf 1728715) (lf 1728715)) (node (lf 17114800375) (lf 1099008062188847212) (lf 17114800375) (lf 17114800375))) (node (node (lf 127005875314855) (lf 918844288233209928) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 1144024264971190300) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 8560090965708674318344) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443547838) (lf 855787295239290930) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 900812293645844612) (lf 3408201) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417361) (lf 8855337954478412857360) (lf 1417361) (lf 1417361)) (node (lf 53331750412305) (lf 8264952085320225423400) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930605) (lf 936852086116188174) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520417992845) (lf 3187075) (lf 88520417992845) (lf 88520417992845)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 9371954894725486215220) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 855774099891798052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1279072873654419468) (lf 16643981379) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1548449) (lf 139654620758136) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 1310803) (lf 6241755165) (lf 6241755165)) (node (lf 13872496542763149099064) (lf 9002839860469435924516) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57728185999369) (lf 1144052856904466556) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 1144046255204073500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 6567707499954620760076) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1098981675520393272) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 1138821) (lf 3326221) (lf 882809993186279486) (lf 1138821)) (node (lf 12416524455) (lf 98965710602256) (lf 12416524455) (lf 12416524455)) (node (lf 15772262603) (lf 6715371534432717832222) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 747685508469276684) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3244363) (lf 2885787659) (lf 2885787659)) (node (lf 16174620817) (lf 8265060158517142978576) (lf 16174620817) (lf 16174620817)) (node (lf 62128917192781) (lf 9371765736944066543656) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 12617629710) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697059465) (lf 3441021) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642742935) (lf 116559775957036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 9372080995515052818484) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 11007164452) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777367054) (lf 17046986878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 819741997224149020) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 14161362986) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521802424) (lf 1098981674178215972) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 114361960628286) (lf 1409359877)) (node (lf 1053936882281627786) (lf 900799095143366672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827885064449117683724) (lf 7527082316872943042590) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129453998121) (lf 7674611223571009454092) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217707533) (lf 3490133) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864371) (lf 9372026932528314974224) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573265) (lf 8264952087519248678956) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368015970476) (lf 828750302298963988) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403094675) (lf 810737552788455440) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 109963377180726) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901717) (lf 9298276015816687157320) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 1098971778305130538) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 810737553727979550) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 810742494416699420) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457315920) (lf 14966833214) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065756268) (lf 6789203553321033809962) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 134156257230956) (lf 11074183301)) (node (lf 103915460059277) (lf 7379454313390888255504) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 7600959365160463040542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789159081) (lf 7674701295563557027852) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828891648401540) (lf 3539297) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 16912449564) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 9150503889449974857772) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 6789203541226405904404) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116560313360530) (lf 11543085091) (lf 116560313360530) (lf 116560313360530)) (node (lf 16980091061) (lf 139651399532616) (lf 16980091061) (lf 16980091061)) (node (lf 1007691) (lf 9298276022413756923988) (lf 1007691) (lf 1007691)) (node (lf 9298262528114529304756) (lf 129754989854828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229469349) (lf 954870335466537012) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 918834384642424860) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 7674485120582419595272) (lf 1925351) (lf 1925351)) (node (lf 1139544861982818492) (lf 1098981674580869162) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40134925950983) (lf 3506491) (lf 40134925950983) (lf 40134925950983)) (node (lf 7449436175) (lf 7527082309176361648144) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125265038) (lf 9371900839435329765406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 9002677718788222386190) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764486) (lf 3457393) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9002857884217955877012) (lf 98967321215016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 7822320306140008218676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792527921232) (lf 7674728321559367811092) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 2080612379) (lf 13826023502) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 136353669906516) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 950367282910494732) (lf 2056347) (lf 2056347)) (node (lf 17114783975) (lf 91270471270436) (lf 17114783975) (lf 17114783975))) (node (node (lf 1035927981061849222) (lf 1080976073842098252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 1144026463994478620) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 12617580552) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 7674701316454277955634) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1098982775300456510) (lf 1138823)) (node (lf 11342749833) (lf 113259361976336) (lf 11342749833) (lf 11342749833)) (node (lf 15772246155) (lf 9297915704756752678942) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 1044923083876270092) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3490125) (lf 5033517067) (lf 5033517067)) (node (lf 3691421747) (lf 9371864802941729341456) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 9150503887250951602216) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639725) (lf 7674728318260832927758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 138550008840236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 9371846809433940754486) (lf 2023635) (lf 2023635)) (node (lf 64329148440629) (lf 1044926383753330726) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 105014032031887) (lf 98966985670684) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 954849988058529820) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 1062965522482430002) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 134151425392676) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 8560226106682844512324) (lf 2483134469)) (node (lf 24741897609229) (lf 1080943082922541072) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8855247890182446678046) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 8707664920497642422284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017446539126980612) (lf 3539287) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 10603446300) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 9371756731943835041836) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574799) (lf 1098966279941685268) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 918841536031588368) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 123157516910646) (lf 12416622761) (lf 12416622761)) (node (lf 15101272277) (lf 9371873843126332932172) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028021) (lf 855781796473192498) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1368227) (lf 878301994170105896) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 927836086473162780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8302034753247350751392) (lf 14161576004) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436585663037532) (lf 8707664936990316838954) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1006706695) (lf 1006706695)) (node (lf 15906218149) (lf 9150341744470226436112) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 9371846796239801221150) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 8707745985290935238668) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301739535) (lf 3178857) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447573) (lf 98966650126366) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990867) (lf 8855446056262632734764) (lf 1990867) (lf 1990867)) (node (lf 1144046262788341966) (lf 9002812830075578630164) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 131955086458956) (lf 516151) (lf 516151)) (node (lf 1827037) (lf 9372081032898448162936) (lf 1827037) (lf 1827037)) (node (lf 8121147447) (lf 12751994942) (lf 8121147447) (lf 8121147447))) (node (node (lf 8412526040113757855906) (lf 1116991674574110772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 1135007169977434140) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 103364831543304) (lf 1925315) (lf 1925315)) (node (lf 14093884496544365527102) (lf 114360618450986) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600015) (lf 9371756716550672252944) (lf 7449600015) (lf 7449600015)) (node (lf 53331750412365) (lf 9372026940224896368670) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 846767998940528654) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 3252619) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796967) (lf 113260972589096) (lf 31339772796967) (lf 31339772796967)) (node (lf 729171) (lf 8855355988668131672116) (lf 729171) (lf 729171)) (node (lf 132507192074449) (lf 129752305074196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579275) (lf 15033983072) (lf 10671579275) (lf 10671579275)) (node (lf 1564861) (lf 136354475212896) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 950350790772703252) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 6789203550022498926628) (lf 2039929) (lf 2039929))) (node (node (lf 57727112241189) (lf 1135023667417153620) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 1144027563506122780) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 6272532573176966791180) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 129754318340146) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 1062963873886077008) (lf 1204363)) (node (lf 12416524425) (lf 136349106503696) (lf 12416524425) (lf 12416524425)) (node (lf 42336231399437) (lf 7379472335485979164702) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 6567779557548658819084) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 819754100241744018) (lf 9298086833846011674640) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 114912858317001) (lf 8855446054063609479208) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091565) (lf 114358739402766) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805715081) (lf 3473791) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826967) (lf 8265060189303468556360) (lf 1826967) (lf 1826967)) (node (lf 66528305913909) (lf 828755800662409258) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8191210140627843072142) (lf 112155286593564) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115941660810297348) (lf 810740295393411100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 116011631607876) (lf 1827023) (lf 1827023)) (node (lf 17114833147) (lf 846774597621006374) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 129755526299716) (lf 4630814725)) (node (lf 1351139264859291660) (lf 6346391609265000529936) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306155323589) (lf 7379517371482252951582) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803303) (lf 855787292689154060) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835723) (lf 3490139) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530148) (lf 12214255644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132506252353737) (lf 8264961094718503436332) (lf 132506252353737) (lf 132506252353737)) (node (lf 110621361578709332567834702) (lf 846766899831537684) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116994424628740264) (lf 139650191573046) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16711950553) (lf 9150666036628746534988) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461525) (lf 855785095008075832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29140078370853) (lf 819749701120606252) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912811079) (lf 819754091852234780) (lf 6912811079) (lf 6912811079)) (node (lf 843877) (lf 5239505895649074839560) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 846777896424374314) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 6715389541134645952528) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 9298077834343338311710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 8781587004781436207116) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 3342697) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996881045) (lf 113260301500446) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 9372062976718496792620) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946257) (lf 9002839851673342902292) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691175943) (lf 12214362166) (lf 3691175943) (lf 3691175943)) (node (lf 1040447) (lf 116562057658446) (lf 1040447) (lf 1040447)) (node (lf 1810587) (lf 950360685572194312) (lf 1810587) (lf 1810587)) (node (lf 8523800631) (lf 13959954512) (lf 8523800631) (lf 8523800631))) (node (node (lf 1368103) (lf 918834390481076278) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 954873077803057180) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 90169080578056) (lf 1597603) (lf 1597603)) (node (lf 140204578824383) (lf 8707691962986127622194) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 756683911430455428) (lf 3293509) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417385) (lf 7527172381168909221904) (lf 1417385) (lf 1417385)) (node (lf 62127843434569) (lf 7379508369780556333096) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792478765) (lf 93468018163726) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080250851336) (lf 3449251) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855654) (lf 136350717116456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680007) (lf 9150512901047276126260) (lf 680007) (lf 680007)) (node (lf 16175177937) (lf 801730904363253796) (lf 16175177937) (lf 16175177937))) (node (node (lf 1279072873654468628) (lf 16107724912) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1564833) (lf 138554572243056) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 1062965520469164052) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466033208) (lf 9002812838871671652388) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31338833158153) (lf 1144037463741677664) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 1144030862041055260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 8781289767206029213708) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 882808893406216248) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 15839232108) (lf 1597587)) (node (lf 1400875) (lf 756683904920027152) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9150359766565317345310) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 9150593946049359642640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 9372080988917983051816) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 134149948997646) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674566190327676371080) (lf 13087408144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11511308765289750364200) (lf 131953475846196) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798002143725928598) (lf 9298086864632337252424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676557187076642734132) (lf 936842191719497770) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15100813471) (lf 131954482479132) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 954855485616750620) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 1728700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 1071960076548161574) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 130855843250256) (lf 13221568645)) (node (lf 15906218155) (lf 9150296708473952649232) (lf 15906218155) (lf 15906218155)) (node (lf 130305886822541) (lf 8264961087021922041886) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 1071960074803331084) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3440993) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 14227767324) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855378520966094717072) (lf 9150485875051465343020) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192058063) (lf 6789167512429386874900) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136283283) (lf 10940039198) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414197357364789274) (lf 123158724870216) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1007709) (lf 9298239990318203011150) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 104466222415934) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274414894044026257412) (lf 1135014320024813612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 1080962874132037660) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 76974940848136) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 855787294702420010) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 11208417415) (lf 11208417415)) (node (lf 2886000655) (lf 9150359758868735950864) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967695) (lf 8265096195010743402526) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 9003074034455920082956) (lf 16040960235) (lf 16040960235))) (node (node (lf 711647915559436422) (lf 3342701) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 136350046027806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 9150404814656219037748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171752) (lf 1098981673104474132) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12282224791) (lf 13690830883) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672799) (lf 138552290541646) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 950360685840629772) (lf 2056403) (lf 2056403)) (node (lf 16712130791) (lf 15839002732) (lf 16712130791) (lf 16712130791))) (node (node (lf 819747502366670982) (lf 927851487487967304) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 927853678659469340) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 846777894142672904) (lf 7852597349) (lf 7852597349)) (node (lf 1148555359906676926) (lf 936852088532107314) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 900812294115631238) (lf 3424585) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1974445) (lf 9150485859658302554128) (lf 1974445) (lf 1974445)) (node (lf 62127843434513) (lf 8855247895680004816936) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722466349) (lf 1044938477173276686) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956877) (lf 3219847) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 9150666023434607001652) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 936838893184614436) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 16644595832) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 139654889193596) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 950357388916310052) (lf 8389369885) (lf 8389369885)) (node (lf 136905775456441) (lf 101166076067876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11342766245) (lf 9663905808) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1135043453861691420) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 6789068428839538032652) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 12617973816) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20928dbc45f0d9546d63cf879d0bb146ce02081432363005c06251af899e1e7438451ad81b6118a8d5c4cb0b0e13a28d4c4cb09d1469e1cd84e4a34b12742028444a347132c27248c3918a230a8d0c58b233f197c374910ea33b04a414b519b8be61762040c16902ed01fe03f8005010146662c287c2a29318f48a450d78c1a17bc86b51978b26032c0c351958186464e0528e42a3231c9439985d8a3131d742cc87210e561e5c8c4514f898e453a8c7c78b0be21d1a8b0c57122c1463645e89051206462e3c987a8a3131f6c8c3c6b90d7a17628bfc59122fd461648888baa2a716448a951838b360d8c8c0c15f032545fe2d188bb1222454e412890f22a545ce2ca9172a2fb14e4321878aa2f722ec8bcc911121d45de2c586950f8945d62c8875706be1f328b9c5330b0216c28b8c6b10f9d45be0b587930b2605541478351067e218c4828827030545b61a78feaa2d71d5c8ac51518b2a45428b4c3bb07f5459e83d87a8a2cb24144815163920e228c26f48a1914221f6482887ca2c31e4c8afc7a922bb41ec82948a391ee228a8adc4c70a46137c31a9052a2b316443c891330f9a455e4819155920a244a8a9c18309fe1f328a8c5372279453e26f88a311ee20740bb514d8c1a1f6a8a5c7a90b4641ee83d8902a2931d742cc86370bb21e7c35c87daa28f132c39890870bb14516390872b0bb120b6462882ca2871d843c35141a0fa05da89fc905103544f62c285b0a27714743c351398eee44de46188c511f544d62cc875d0fb944ce3c887a8a26305dc897c825225b244440c440f881e15a2355c5950d5544ae3ae91298e6a449e2998786a24b05bc0c941bb806e06ea891c5870736139a890c0952145447e30d86190a3d447633586c8a2371da43ee478d835e186c3c651198b9a1744095829ca22f17442e3805903c5445602080c4a22717f42718748a22317bc326510f8bde1a92124c0ff017908a63328095049208a2886c7b90bee1aa2885c6170d91442604d8568a20f17dc3e140c78512030e0618007018d441629c851ea15f185c33590af03cd440e3328224a2031bd42f786130416193287bc1b321ed43fe2fe8740a1fb197c12d50fb8c26082c85e4c098a0e142460450f98c1a1b2287bc1290596232a87ac58109d143ce3b090f18a7219243c450ef8132089a876c38308420e6243bc8b910ed43ae41e8830888310cc2208568a1d301040a150e7847a025411150e5847a08a2342c6d50d09438e1df8020a1c3021c05850df870613641cb50dd8366171c2e681e700220a7a342c6570d09436e298851ea1b317c432750d78dd2193a3c6c06103c91e163c285090f19234e47788d2a1ab197c351480191fe2002869c58b0f8543461b286c8a19f173436447e58fca000a866c8ef11b50ec61c4843f0761432e1c185e909b20e62864c1ad008e0b5c0ea484991fa21223e0c7c10aaa1f1a863c38907614316030851ea187183432750c18c1a1932476c87511c623b23f5c12310ea1fac40a813ca17f06b40218255039942f602e81e291bf077c0f0800f0b8e08aa3f8c7f111bd20f647e883ca17706b4025860103a542e633086630ad142de0d685ff0e020754004829aa16307fc0d690b703a216f42df90b0a16f001400381e30b8e089a85ac665044d217642488fd10b942860d682c1214142ce1c4804b0c020eb240bc389009618041d747ef827a1fbc40b50b183c642be0078226889b142c1884447889a154c22350ad816242ae46e880591722012854c803214f23bc43950a5835a012c30081d0906b236c337c8ef10690276337809d0451232e380829c8fd31fa446585baa14719ac11350a1852e0a6400485c103a91aae2c0852f0b5d1a9e35385bf0d55427e404909d9222209284dc60d0c9542662f9864a81cf17e43df40e581ca003c0734d1d8e020b243a24d159a2a426c84c848308da2a4a68acd15213229f42388a789a2b345468c84731a393456245847f1a29426e248848508f234b284bd097208940ee2418623207542665428a8908ee29da639cc730c4e32fa84bd0470daa412284ac5d90d7e1a92606c0990cca08aa604c5950b561f6c2b184608cab19546048c4b0c4a3122440c8e91101302e5698add0c462b7a32ac655181a188c60546558c4e18a463546538caa16f432950938b2a14dc2d850918b2a12642028462a0eb165c83a508f812a08f405e508d87ca0f6428f4d658cd61b2a6b1cd631aca147a3ecc7d90d991db633682268e07147c2b487030bb21e7c3b6508ba0c606641fec16f00410fde1fe850707ed42260659084a10f19a43338568a10b033c56b4635917a18ce48288a08b6f18d42db8632a10715e426e81752103228c47b881ca0ff15cc0ba85a120fb206c83dc9051179226620084248fe71fcc44c50798a6a165424f90730aa616b227cc4ff09f21f3283bc5970776101424b8462a0eb0eec23350738776165424f8462a0e3165425585830b5941be2028442a0db1c1c14e46cf8cd608aa366c6cf0b8e1b32835c59302d61e540c290698f9a419e41688c5123141960b4833ea0c705640b68198a0c31b0c071505f8be2192a82ec68d20b71a6c2ec50598d1e1a742ec5057851e0be282ac28f0571270e39d8737138627042ec50538b1a148c2b685a2a0a305540c1504f8126025c2b4504d82520a6a825c1a50375) (ReplayFast.packedGroup 6 0x6c46064d1d8bfe3472465c1b3119542de16490b68edb06c43b6506d836641b2367c1b10d9d07560d681d483a706b40e943a987120ea21d7c389075d1c262678708825b134409641cf835a073a0e8c1ad03a107360d681cc83cb06bc0f241e7835e079a111c1b1044516ce2ca85b28b6316542d845af8b2a16ba2d6c5950b59078e0d781e283c306bc0f041df835e077a276c4cb09d9139e26584e689d7132c27543ab87120eaa1d6c3890759118e2cb84628b6b16542da43c587160f12115c1b1045508960d88224844f06c411344658b2e1192230c59708c1119e2cb846688d3165c23447e38b321f8a3edc5990fb51f7e2cc87de853b06cc14e429f83660a7a14dc1b305350a5e0d98296853306cc14c504d836641320cbc59b032d06462cd81908327166c0c941958b3606523eec5990fb91f862cc87e0a57314d495c52d58f2e44d2909c365242546be3b191ae845306c411450fb835e43ea04ec1b1013942c611c90b0a0e314d483850638b36418a969c79f0f3a1af48a491910f0906662cd8198a5a30ef428f52cf8302152422a52cd880a1122965c6430f054b268ff8776a58f00e403b523989961cdc91c514d8ece4532962c7370e4e461a961c68923f91f1e34887390f8d4b061ae91e6a57f0acc15a8f7aa57b480441352bb87fe027c22451638e36458a412c8251222486a95cc5950b0612ac2d750cd917a240e4828903103715fc8c545a38afe163440d85a290e71a1c8668872903722f4482881b256f15fc04052a78e364a9a95ac16723794ace485888f918a223a8b1c4c70afe458a958c8a71215474e2ca91d290fb21f444552af8bea193a8b1c7a9026e458a956c7870f161c948a440d78cf6407a069c0d301ae0082955c3f707ea17c4308864ca553244441291eea54f15fc92e52a58b1a168a951c16723dd4a86389929f8f26452a94ec35723cd4a6e20292998b064a5e24c8442a52b241448187a8a52723cc3b95291891a1b928a9c1ad22a54a3e3978786a51b04bc8d4528b8f361e642ec5289893a110a43fc8f710fd33266648784a50f231c040882390da208a942c58523c94a0e2c291f8a5031dec478890f9222164448787cca27b165489e527fa26e1dea93ec911121e49ca93dc8bb24f3244448792778f2a45c293ac7610e5e0c9c3c3517186ae16448b852738f2a47428aac75724da218e911915510c549c62b9879524df05a41ac917fa2fe13d42799068a4db1e541a991e2a3cb16540ce91e487ab01a41ea526b8a561e541ac917ea35b166c1dd84a3235949a618d874f0ef5499e45e8905103605e288dc59b06d2446a43dc89110f5488e3ca85912445137626384dca4cb02940bc52278a5615cc3a687950b22489a272c4e5234e0e7c3524859905223dc42c9234a4c7197c8fe43d587aa03dc406c87f11ee203265ec6250c5232f2910c57d2441498609791cb8a66472a8d0d1a10f81453e2bc914ea4bf06b4170525d826e453a92dc75d0f0d49661c883d0a4af04dc0bb525185c249441715255855a05da274c4cb09d1494e42587ed800622e43f650a38362428a664c6e90f8132ce0528cc894af295c0528cb289d3162490784e8a0a3164c1af9050a4a3011c0e851ef8b2647ba8ddc3bb2375229e46288a6901f21b4407489192222242927c72f0f85493601d8076a49701a45805249807202f2922c5910e9a4912921d2430dc942d60d890b4a48f0d7491a52458d621b943e89243a2f223928e5c4cb23950bee27a84f305f549062638527026e1c5c2bc84dea34f132c8d3523f814a11cc07a51238996448a1eac6290a5a01a41da847907a9239e47488e6a277142c89d523d8b161a543df523b8b161efa91cc39f09c9472e39691caa46f162c3e2523583b20bea919c4a120e948c648b884791d2211a917c77706170c2c481522d8f2a48ae1ac90698b2241a2914d2090eed489e2d188bb1222243c911413f828204fc01052258e2a452a911c3570f9948860528174a43f10142b4521d85d20bf417351398a56414c38b9138a3cf16342b8879123cd486e40c8178a43304dc2bc8717229d0c2e48288f286130c2428e830aa42f2084462890aa42b1e4c38a87a8a0d341a40c152138ed247d62cc91f4a4230c8c1c0520f825e05da906c4c70e26137a8c0c45f01c9153e2ab854f2301482e2ca91e4a41318cc47952078e9a45628a5c58d0a5615c48a5520585f2480e19f8857240324144314855922221528ffd17911e122ae48888ab0a0147f63b187670bb145d62a59174a3f71c2c3bb51f98b2a12dc29a85aca3ef245c44bc8e9112d47d63cb87dca3e71cec2c487c2a3e3029470a51bd8b260d7c8de51ef86b641428f6c0a51c21415e3a7831920ad47ae29585730b4547162c891c4a3d316343a7879506a6479e3e6917b0b45479625d85b2a3c70a3c83251e18a5a477e311877aa3bb16441b091708b3f14a4246859ea3b7036c83b51d98c26193a8ebc4a908cd47563c89174a3a7160c25885aca3a316443ab91c4a39f1a243cd87bea2a717d40e7512d82ce1e441ac8177225a454a8dec791237a41428e6c529091e16828e5c58909d1472635886e4a1eb132c87a482f90da20ba8e3c583096616ba8e2c35d0f99470e2b387c2a38323dc42c51bf8ebe1d6c2ec51bda0ce45d28ddc6c108c146e62cc83670326159c3ee5185a30a)) (q (ReplayFast.packedGroup 6 0xc643bc4911872204dc48853f98fb61f74356834d1137226c22c505182ce41429fbc16703054fd61e2851ea7e719ec9f8c391206d4fbe09b8ee0a5fb055497e53ed92021e929f5c0cd26454c4e26d931308594fa62ba88992626136a9f3c88f123148269048772a7cb22b444453e38f2622b244dc89b105e06129f0c71b026e3b7a9efc819213a22449ccd39903014f760c0882b0d66225c22c53db8b921d029ecc5fd07514f5e19f93d590d224329e9c90710354f46204844aa79f41f495253cd8dfe1d029e5c09101794f2618c8776a78f0eec23053c58b0e46ac273870b071e4b7a9e1c54708514f0645a887f25bd4efe0b38176a77b242c9ddc8c30b494ee636087daa5871a4496153b7880222b29dac04507554ece02285fd075d4ec60668184a75f0ed492e51418a4645042d05319a632137a9d6c3af0bf211229d5c05d03cd3ce63b88f38a12b0ed484a506f893641ba9d4c75d0f154ab63ae92aca74f1c4c40d53a5a30a16829d1c67308954e863cb939f8eba1f6a9cec12f256d4e6e3ab930a8c8319042ec5139829e06023a4c3b50e913d5630090c69e1b1d3c89c4eff9eaa3c340f78efea73313f422a53978d661b729cac351272705ac96c53918d5e116422b84fd271f15240c0538d877613029c5d17911221e4435787cb09f611629c4c65f0d4944b6297912ca70f14d425b85b4a70b160c84953838e16206a9c0c36903254dfe3228784a6fb48a426f537b808a0eb29bcd2b10f494d069a08916a6ef114c8fb87caa6eb14740c943338c8a0ccc3c253738cb21fb29b8c15f0ed20da4186536f8ac6112a9b6c76906d21f8a9b5c0c903314da6446881ea5fb05ac97e53678f224d5e3a69356a12b033484a5363818619ec9b153658022050a9b1c0a51cc14d863ee87db069a1ab40c3845726bf225c415535da51615a29adc7910f954d6627f8776a6af1abc3e55355807e00e422353538ac611249a8c443008a0eba9a7c5850b594d3602080bca697490438b9228a6931d9414a8708a68f151c3e55345a13a45e48bad17520a11aee20586bb08c14d0e4818912a683225c22b533f8f224cf63a687caa677032c1b0818720ce1f328e2d17923894ce600b8142a66f17c482f85c90e7d4cd61eb88a19142136a999c09921454cc601c80c1001e01e2997c6730dc54cb63ca932b8e9a1f32994c6b50fa14a36385928ca64f0eec23153258e9a479a991c3b508a94c862fb86a2a63f0244062531d8a6e16b298dc7910f491ed63da8568a63318cc45e92a4a62f47dc2295315872213742119313911a2292988c45923ee1f3a987c8bd0b411fce3f988ea90fb0f4443e8422a61b1d34985c7910f994c2633d86e29d570e4475553078bfa0eb2982c40508c14c0e1da8458a60316142d947498d6611623a1c7490b821d0a97fc5370b694bf63ca835120d14bee2a48454825b056409652f9a27e020297bc4ed21660ba297ac6730f814bce3cb87de8fdb1fb445852f1905a2464977c6b10fa14bb63b487dca5d714d42d652e98be60eb296fd2df0ee54b9e2c0852f0b594b7633d86dca59f22d496792dd071e1c2c27652e58fca2042971c04b0c020752970d13705214b7e27d83d0a5bb188c3be52cf90fe22d431183d109f61dea935c7970fb549762008452a48f468c8d48141075947ae28c878aa3d3101423151d78d620d743e851cd8b0616b28ddc6af08a5457e3c891dca2b717cc1d4514787760fca896c5810b61440e09791aaa1db0e8c8d150e588e219ec211845311222222857c723228d42562c792ce89cb132c272508b8cbe42521eac47907a9420e2bc925ca0ff15c48af506b8afe44b23f5c2a70fd5270e2cd908a9223131c84149058b1a41fa47fc727138523f60b5926a91ef1d5c92348f58ada456a477c52b23d123a61ac906a91c712848dd48e18b2e475a46fc58d239906ee2f681ba91af15fc89948cd8b1a47aa464c1af220523160d888de8d0b177434248b98362440a45bc1b121c921b62f290ec8b4f06c485741858b260612148c58d0b4d06ae0d58290872b0e0c1ca439787060e5a1ccc383073106e60d281b8837f06940df44558b1e115226fc4c709bd136e26384da8b4b16342d247cd8b221f320c4c593031106062c98180830f164c0c347cf8b221f3a3e5c5910f951f4e2c887d288b7163c22d44598b1e1162229c58f08a5115e2c78456837b06940de486990da21a2429c86d10a522be46288ae904323144104883918a220a001c8ef0005204e47788128ff323bc3fc487191fe21c2419c8ff10652236474888c908323a4420488591ee221245ac8f711e9213e47b884e910f2414443488b920a222a456c911115921864888860908b2444422486b90d6235a43cc86b10f11fee45c87fa90bf238c42f481591c620522ddc8fd0b75100e47e84028fcb23f43f248b391fa23822ddc8c90b7522c646685ba8a9b22d42a648af916e1532456c8b10a99221e459854c8a0322bc2804885915a1402201c88508051f9e443840280071f9c001522b8e9a1e540b5922aa5b718240edc1a703b5167e2c6859ea5b305540c1c593030516862c685a0a34f14c42c391a68fa316443e852398b1248e28a6c5992299471e2ca91c6a24b166c89252d78342482a8cec1b32339432e01a90caa1df06c487750f3865a43ca85ec1af217944860d89120981b) (q (ReplayFast.packedGroup 6 0x5362c586950885051e0a68009028d214e2bc928720a51c664548853057119668458460880721849364065a8062acc2bc84c70772515c2c8894712962c245878b0b0f22414c8b188bb117a22fc57e913f22ca21fc9608aff064605a493892b7103622b40bc8acd0f5604d4098870b28261c6438984d90112066c32c84190d0e14245868a0511b245f43c284030fca2c0430f847d00ca0f5aa34c7130eed51963a6905328c722ec8bc9222a8b314e432183f2a8af500c1dc8ab316122c3c5858b1128b225344a48579098e1d740b48793254e2bf419892ad22fa141c58092d306ce2b34a31836528ad518e2c68827213a221c45d83ff0b4211ac23a943b16094b4e3ae87dd25a61f829c5c3310f094d8e14481a287730ee4583522d9036463e8b2882691570d5480843b98772067c0d08ab31156463c9b1922d140a2b349b3c74d019623a2916cacd161a14dc93a8afd282a1c2c0b3908309ea13cc916536391564a5e9098b10a31f2acc1dc88ab0af2131c0cf81a1161e2b342c98167231e2c443c8938b161a149c3a6871326c6160c8388b010c461dcc47888f322f222b4319916526ce0ffc26d87a5160a0e3c3399296a7172c3c502853706561d843c593630c3e160c2d6846b09322c14066938b11ca47228c7ca05161e25344a4876906ca1f84356918f161a1c4c40d9363121241c44738b010922188c372518f8ed20d943ee879d0a6e463aa0ac53722870cac8a148ab833e2bfc56688ab16224c56828882d12324c5297ac70b25e94c561af875725dd23e629293149157067c4558acd15fe06844a68949212a2c343a785270af223e457e81370e2e0c649be48f98e9e1e5c0b38a050b0a0d1c3e187c50e161ce4339941516021244311877311e223e484e88e725b21b741a686ad0fbd505650286d30a6a41c42d68b0301861a9424f80a50cbe2c143598e62a12b161429b94149157067c0d08aff159a059c5028b0f0af246f4588936320e22c044558525161a4a9ca318afc915712442c98155098e149c389874f0c461dcc478909d112222ac0c09095076603248488b04a6c7281458786d30d4e4d8c58154638a6e0cc4a18925b104e1e4c385929487730ee458351718d623bc21dcc3b922e2484c5848b11272749ec829523f808602f220bc79502ea105c4565171a2e20ee4559946303362c245868aff140a414c3a78493117622f446388c122f218cc40788e724822bf491f8367272548fe91f91d7162148fe1a3894d12921e5c8fa94650fbe1d9c3b1873927fe1764582865f019e48fc3e2858b160551963cb83670fbe1ab4a32407180e20082a33c7e90fcd519699787c0a8c72c248299461917642745669457a72a2bfa9d3c72f0f09466e2f787c0a2e30ee455994030da645c48cd93a720a62c229d3c579117a44fc31993a70e161cbca2b84dea74f057c195876106c60c442bc87850f0e14e49d38169068e05dca2bc13715f94e9e30987c10bde082c327519ba2e22c249098acd24e22c428b8d1711612414c45d917923362bfc9c9d2731621466e1b392d4a2e345c4584517582ce44c49ca5171959a414c45d9179213a2bfc8ba93930eba2c421dccab307722c1c5848b0f20a622f48b293a716190ee658383b928061b4c5598579129225345848b0f159a066c8298a05117622f48bc913f22ca466c57f81690f26206c0bc87ab0e1602943398b0328ae45c4588545786c60cac3b0815f06221f84a3087850c2e515a8cdd053117a459489f88bb22f216344a689490af2131c0b4879324e6206c0bc87ab254e22b4588870b013e02943398afd07fe1d741b387e10fba2c0c19885550f3e1e743c2844b0c1a466aa30c15f06c61d8419587e12236496c2aa85630ace14e4221819908be130aa2fc79122c5516e2dd886e87730ee4a2d8b06a8bb4aa445d545b96122c3ca2cd2a116190ee61dc8b06a8af17cca0443b9956605fc0d180eb02ce164ca0184c70af2251c4a58b09161e4a9c8298afd117622f445f8331213a44fc8b2887f272a2bfc95b8793103605e43d58135026222b4385941309b2022433d87850a7202bc30f8b011006123400183b907a151569af8458a8a7154c2d65451868e1cbca2487c099931e5c8c4875d25aa1f6c1ba83711991513e04a8226a89b4d1445d544b89361192963c059258d512637a8784a88f00fc8635445871a15a2981c8912605510e2ff873ea8830d547465425a84a4a92a1fd13720a5465e1b09196a87b15b42d0543b8d821182a1cd18520a550563cb875d25aa1f6c1ba837124b61e2c3e2872b0e421834a0a518f86561da4a1a918f24b54b063ab92c0a86f1c6c8c554358ec2496c1b2878b0fba1f8439994338c1a46d28e8c79123a150c64a689490eba4e5457f8365285f0caca16c7dd0fc2496c3c5879f0f3a18342f885d8a8570d6c8cb5429a36a1f6aa13d053284b0d440b588bb213a4b629c9d175162247d41a69392a84705aca10c3550309507e0b583590f2a45faa0ec04303a9506e3a68776a8331d3491154178bee1d12a0ac65f0bb1504e385871322862c32458c8b110ee0e52a08c7690d8a50228afd17922bd4e3e066938f08ad503e324878aa81b05fc0d1540b819a0602a04c365236a1f72a03c67b175950160e8800503c5500e58385231611500643c883aa7ff1b1436185d8a7fb17e41d653fb8e9e) (ReplayFast.packedGroup 6 0x3aae5938eab165152be42a949f06520cbc19a89030e2e04dca4d94aea10704dc2bc87172105240e59689030e1639342c2913d0a125274a5bd15516d5240e596831512062da489e85090a421a24a518b6a920705a43c994b315b2240c48994ad296b49cc5b554b3851e0d44901884ea107149c84154b1826e15e429383150e2e0ca4841d35326f9415e25385b2a0ab149c2968b3c90ab527c1948315157e2adc29387170e9e21549c391ff15722aec2ba905490ab527c55f87170a4e0ca455b831510aa05545578689295a2b2242ac329156e1d3ca4f8abf0e2e149c19a832f062a415c564877711e22154841505795862afc38b8527295a2abc82b8623157214d489e85b50e8612e424f89ff157a03340728e9ea0af52b4557874f0ef223c442a9056a93b1e5ca4e54af8e863bcaa56d3750b6246e6284850b23714dd62ab855506ce4dd4a55c3670fb952961b385090fb9527e142949ea3ff160c8ff549fa93e0cd419794a50e86529c59154a98a6a12e42da54a78e263d8aa52c585227a1424837949f0a4e0cbc194831516262c7c58a86231992528e1b991f499931d3c6648b24a943188c7ad549f865e2c6aa4ec7c306da47d2a38c4b30b654dce33d87930f5548a61c88f52a0ab0e4491484da909f055482b450190d214023acc5cd0d491d4e416885a856f034409cd45503110236263947112fa25e456f8b7b051e05ac1a885930aee1c6c3c9833f10ca219c430884f238220b4457890120aa0adc17a82f903121eb409c81330ea61d6404680530bce4dca989c57507224c4aa4dc32f028d526638a929ea0af0d4482b54978ae21f1aa4ac8af1215524e3a18f62a9230d3ca47c2211f9552363378802a9171a043d54fab869e08847d554898a1616c23e3c7150f8d521e2b888eea90b17243a25483808e52062ff81d4a8ff1ac481552458c464912a3ec3511e5d51ee0038017029151e61ab8f4ea8ef15b4477546f8a5651baa3ac75716653326664877aa8e714fc952547182aa2b7aa37c52716c50f6e1f583db0a3d51b6308860f0a3d51aea358b670a5614b459f546b8a46149459f519b8be2466aa32d0231fca0aac7c446358c6a1682a2bc5fb04b20752a20c56d26f950c61c884dca8274ac48995403918616829dfc77726c344dc2d053538e9a1d3c59b5335800e089a98cc39127d14b2625285b2a50f150429f9068a3ff12c42d9508386a6415a837c5350b61393638b871516d1337e2858192999347fc939489b99be1c4c67047c7a45e4852344c74f259249ca32cc7131641100e0b4857f02f10ee624985a4876715cc9df4065960e0ee4559857900ca06840cf8b0b140a2b340b38403161e16149418b010a4a1a2458883b315fe226c58686590f8e420c57e47c7a5062c042928585140a0d1c3e388251606030c1d480a5072212149f48e4d094a2c12412d2830b0a12c434a935322ed19665808a050e161c5c57e83470f8e1f0434a8b0301860ea405283911ca10ece9418b010a4a16142c9894d129215e4263815520a21d5c41388290c6622141d983b5160a129498e8b0d24822bf41a387c70cb21c2c26d838f07222c0c34a906e8cb31f0c3e085630f321a5432c46898b0a067c56681a1140a25344a492130f2e332457f8b0d0d121c2c38b87c3068e2bf2201c167140a15e42018aff104a2c4444d8b0d12971c4c3a6890f8f220d6440d91570f99226e29b941506561d848e9870b22fa1e2c5818b010c3e19141c884850a4a2b949259334904b1da41b287dd0fc2155435686c123f22c1458080cb06aa0ed423c889a8807059c2bc8403161a1c4c34491bd16211a263a7852702aa164c2638417104e20a431988b5110a136c1d9838f0d122c0429a84b707e6187c323877906362b92344c3b3076a0e445828b03094a1b04982441782aa50aa201c15502ce164c2bc84c70a6e474c58180a508062c443c8835f20a21d5c4138829105a221c48c83ff08021f4c58286ad094a11841d983bb110a1494580440382ce2094a18429581965102032cab30af2131c1dc940300ca25244a68b09161616342018aff24262c4414a837b068e2bf40b48795026e420c0bb870b0e2e206440e913f161a22b445188bd0f0a13742d086370c7a104c945923d16050a56a018b0908062bfc2bc82950e161a2420b48fd86561d848be4689a4262c443979465161918d648788ba882f2bf409b9318852b500c58485790f8219cc34a8b0320a622f44458295033628140618489014a10b421483910a921004580894b12090a562bc94031612100c57f921316221f0434886890d2a2c0c82988bd0c6644fc45d858d098e2b340b38295082e137214acb09129a25242bc812f026e2bf419182e3052a23f42ec8b0d0c6e1e12201c5790c6a2c44201834715fa05a4936813702ee39664108866880718d458885791cb21c2c2018afd0e5e23bc58644038af204dc26f8403113d396631a8b110af21f0433986951606414c45d88bd213a44fc4459051159a066c50280c3091202942168429072215242008b0102ea252e58284d90942396231ac94d129233245868635068e2bf40b492188c6b25244a68cc9161a1e5c8bb8b0312961d8c96187c1250e1b048c38b050e7211bc57e943d0c6a4902943c3770fbd422e8c2943c92971e5c8fa87db06ce1b045668b0502aa11bc20080d126c1)))) (q (q (ReplayFast.packedGroup 6 0xc541d38b1f09d20d9c5928cc90d12477c311870b19ca2c542b791a7162d13a6197833516421094a0b83a7163e02241948b130e9e14ac5338acf062a473c59291f50a122ad40b4857319ca22f445f913f116a47ec27451cf8a56477c67285731569339693285a0874f02242129417065e0cd4590852b14ce2b3c1948b1312a2253c8e783a719ca2ad4a5ecb250ae652ee8ef92a4a39f16243a7852b062a0db41b38b2524e6245445a87770e16473c3e0869715fa0894a5cc2211f911a4622b853d0b410e9e2c486910e6e1efc3e0856706f605640c9850b234646a41d38142a96f1f7c3f08767236952c62b785a0a95f0d9c069549f8ade121c2d0544d808a50ae04880bea5c30d3c80852c5808e13b2943c0470096139a93ec5cb0b9e1b2a910c5c5001617540a18741235132b62df86ca94d7079c3b386170fc5299e212941714ce15c46564a67865e2c8c5358a6699df05543a7852b2441299e677815514ce1d3c21294170a560cbc592922186be477c94392a4a3bf49f445d4cf1a89a4a92535ca6b084a505c2b78cad99de299c295942494d702246778a67084a505c1978315129e254458b8cad163e1d3c295939514d620a458a88b523f6469a677c32f06522c4a672c79723ea1f7c35c91fc995b1e5c91e9177258a0db43ef4a6b8a56123497091de94d329a433e867b194529a6678867f1959299e197833516411de62b885a0884b0cd41978b21293e067c1978acf02d602242c0852f244204bc8d4870b09ce0e3ca4f92e703420cbc194831516261d3c2128a07156a105c4138829111622d45338b150a5a188c3bc4a6788d641c424f8b1728562c62212c329065e0224a4f81a10b0214bc910812f09ce0e3c58992e708d647bc413888b19ca288c53591d3094a299c534857d08021094054827714a93396413888b02aa1d3c2358cef19ca14b42a18b1f094a2c622a1c82b112e20a42c9854299df11ac83891f9093e33bc5df942b19e933962358ce91772474c2528ce319ca50ae052857d11314886044949f065e0ca4589819f159e05ac97381a1140e05543a7942b1056225c413913f1052164c2358ab524422c5c8388499162a2c642968543819a0ed4442854308a9527e896808888a7151c229549da2f21f2a9f3c4010d5e10a49f387caa93714bc2c09439a34650e48d4547786f616c2a38d0590f89515e14c87070e0a1f72a20c58709d950fe8d491a3025250e60248142a82f0cbc58e51238a62448a9fdc0a51c954df62ab8192a697010402284e6a62f1ad41da8401262e1f4a069c15901a60ff60ac8197032a05741fe532fa3fa1f8297ac04328ad4aa604880e2a4db18bc0abc86b1075022619783350e1e055c0448329062a2c8458e8b1b16262c8ca37874f0e2650fc3bb52658b3e121c249847b162a2c5c9328a068e1f055c044832f06522c7458d8b13156a1c3c567816728ba414a387c32f066a055c5908089163a0a1458d946f065e0cd45908b1f06522c4c3a7831524da2c943cb83670fbe1ab41418a070926414c45f88c1116a239c3bb870b265e1c3a936c32f066a2c841949477162549968ed8b18a3cf158c22151bb81321b3a82dd09d25453c36285851b07f11c66a1c92d88e1f1e5c3e087bf06f64dd206cc3c301b2118a0abc70f20b61c640ab8329062a3c3455b51758b9a1d12841cea905523bea82dc157157d3eae1bd8fe49d971d5c8f3415982da05640c94c0ba8020e52096c16d025924160b587932965216e1a88155109e05ac42d882d03111c3e0ab80891581055e48281570e1e02241948167165e2d8c92092a9113d241638785730112055ca37816706524a9445d88bd213a18cc92091ef1659055e19a832916660cd438789050ae6055c8ba4905866a02245b749038cbe416a387c70f0e311fb61a78eca8f8f148c2bc8489014a168448288bd0a92222c319842925ea137a38cc3352936055c1bf8eb08e1f0c5419480890f8e1c3c481946f0e2e490409b87190fd91c3e1b3870e909b490409b8719851e1c623e3c08928de526c19a832f06520c54432837b0f8e1c5c2bc8137109a302a755c28f1669302e432831506520cbc044837b29621f1a4bec62f00d625e63fd88d48f8f1f1c481d4b716591f1e3e391f50f2e0d2428e87630fbe0a645968ad9160e449414786cf1f551f1ea378b2d16c62da43a785730f8d21961bf8f4a90ab117c26048518802115a426d37d1de61d2c8fa87428fdb2cbc9a994408e3b15cc477470f95a21d3c56c85272695197634b87c489bb02945aa445d909e1d4c9ca408986fe02221c9c57d24c90be62c282b9a3ea1e5c3b187c3282e1f120abcac5026e2d9a044c329065e0cd422e808882a3120c20083b5237502362c1947081132d9c5628b2116660a3c0b481370af2131c4bc897d062a0234385871b0e1e1c745bd8585227a41bc2848521168652745be85910eae49b43ca835310d2219443388af123622a48e088210fa6137417b82f902f6182c32e839302a2055c04487ec811b0a3c09b8579057221344288861114e49b426f8b7d0a4252b489e808c88bb1654a4d8335065e0ca418a949f10aa240c2938717026e490444f8633213a23cc84194ad295e161489e87970b6641bc2818509293a47d43ed834d06da1f142fb865f0dd61d142e486cb093211741d4856902ca3aac9fd92d91815) (q (ReplayFast.packedGroup 6 0x47d43b18f6f0f2e1f7c8fe865f0f8a16243e0858b0b0a155c8c393ff0392146428e8509242609dc141870f098226d485b820f042227824dac381018619ac32f89cf136a0a7c00b90611399273e008829f136b385c03246c383923dbc8fa85190a121e5c3ef9213139e1ae4361865f136a1f1453590dd0b0a162c02c82830982082c4f0c3fb1a2a3f7a4e7d1f523fa1e5c8fa850901ce1f7c909817d1ede1d9c3b181e114d61c3c1418011139e0a7c17949cf9ede0e048fa851d25aa498c17c8557139b06640d149c981fe045423149c5800e005c0a249c1800a00440a249b58ece07820e4c1c90f2e1f7c5228f6f1f5e275a4d7c6e922211ede00d800d01891a5e8058fbf046638da179c1c70e720b8215cc9f30c46278210fc03d039717ec0e841c99ede1e5c0e487c5047e484c8fa87630ece3dbc3cb81c90f8a09dc0e592d50d2e4444127821f1f221f144e28fcb05e63dac0f789ad135e416210fcf6f067240420e5c1af03ca005482c41c9843e0a347b791f50ece1d8c28c85090f2e1f7c96a85890b0a162c4da82b9038207240e590c70f6e461c9ff941704fa13041f98d1520311ede10f82b903823dbc8fa876725aa484c00a81e50f6e0b5413f8239282e27144e48f9d1fea0bbc4e049c986723e447db82f3138307cc4d747b785723dbc12787c08573162410f828d1ede1e5c3ef91f51382197c3db869d14ce471415c49c19ede0a3410f89b50b1616148fa87630a121e5c3ef92d50f821ce44e4800d14ce461c9ff866b04b609dc13e80410072011426082df255634544e049c9843e3dbc3e08739051a26d43cb87df23ea09dc13f827d1392096c33586cf003647f24e4d21323ea1d9c0f092d51ede505c10f87c10e72162c2c490c70b0a1d8c28c85090f2e1f7c84780bf003602449ff84c107e634542608fcf1f4a097c74b49c186fe3d0a4dac58b0b12006400581ad036226d43db825b04fa02fa4dac1ad003a002c15cc14505cd087e7b791f50ec61d2c96a921327560ae42b585890b0a087c2e287450f8226d434b82771942273c4e089c9135623fc4e64ca1835a0a34a3249b5a98a26d261ec4891dfd30b66508ba714aa328c1a793fa94af295c5d4421f843e29167b79010843f3dbc10f89d786723f224e2d00906723f0a4c7c80f118d1096291908a843f087c7b782b90b1616142c4856b0f2e1f7c35691f50e96147496a92131f5e09f413b823d047209fc367800f000e005c00d80990296270c4c790830849263e96a91f51ede484c15c858b0b0a15ac3cb87df0d5a1d2c1bf8425051e162c2c28589131e30e451c8c3f170e1f1c61e498f86aa3ef2212c42519b2298c6118bb706aa4fea212c4251c4230bc61688ff180910969ca834f1056211c2124929814a03e247fc31b1ee9109613982710196076452242b99ede47d43cb87df0f8a197c96a82b9084a530c8fa87970fbe3dbc3e2865f0a124b5415c80e714ce1f0c9d587672426006449488ff136a273c4c789270d2e1a7c4e680bf138a029413b9111135618941a78e4892530064a618f6f23ea1e5c3ef87c50cbe142496a82b901ce299c9d59213298a1a7c05f828f1252275c8c98990a98b0a3c4db54c3a75609f43cb87df1ede1f1432f92d5057247d44a48424a98312642d654bf9c8608bc7e454758bfe073a3e3c1370f8d505e8cd864ca7571e5c3ef822d1f5e3dbca5c5361846a3daa987c043039949fe0448336a4c73dbc8fa85090f2e1f7c96a82b90f8a039c9314ec79ede47d428785090f2e4b542cc80c30b163b1c15c44258a121e5c2c480e708493dde827934c9edf0df47b740e78b121cdc07391a2884b3ddc00d8424a4cb44fc98751fb9c2a3d7c1198f28a35b0ce47944f6f9ede0d243cb87df1f5e3f661108f289f7b40041518f8a9edb3ef41518f6c8ef74d843bd4faf8cd608927cac1d91f353dde2c4879723fa1cdc8fd87be9edf0d249098347235a3dbc57f4f758a56189493f92a49edf0a3c57e4f3784420d5478d4efd9e6e0a8c77e4e2f841e0732710cc31051e310a42bc3511fd5213e0b5884f06a2215a70bce211c2e08c41178e2e9c2f3dd41198e169c433ebc7b482351c4139e673c8fd4884b142453391c523fa00542124ec7a09e4d2c05e4e7984ba098c7ca817d1cf13ace7638f6f1eee0acc7594f6f85620abc7674ec79fb23b1c15a8f6ea3f71424a1c91a30bf247128e7c527243146b6909834728ae3cca220c65f088202f40b891ad032d471600e801f23f946b606d86ca99cb17ec0e74cc98082052a533c00b001a47f242bc85724020cea445c57d015205ea0bec617275505ce0b9854102f91dde3e4935328e91a26344848909262d3a344ca15090e2832212c14300420e2427343a7884a505c1978335164214ac5338acf01120e9c59185710d122c941b387770aaa155c2c3937529562c5c55a819b0a3a4a945038199118e122405280c9101e03d23bbca67065e2b3c2129417074e2c8c19a8b2106522c4c3a78089062a1ddc1428b1e8eef15c42958ce5117a22fc44588b50eee47843858b150a62469c8d18b17071e121c33d8423085a0ffc2008b19235a281c0528ab48d130cbc19a8b21074e2c8c1948b130e9e1e4434491c511751a2619783a716461094a0b8571066a2c84274c52b25490e9e2129417065e0cd4590852b14ce2b3c1948b130112) (ReplayFast.packedGroup 6 0x1c0439f49e7a54e152c8b149bf8e5e1f024dcc9b9137e27a433f89f893a7279c4e3871313a5279e38b871513dd26f6a01890a937326e433d8681137926e64f3867d1371535e48991650f494f9e23893e6a5330e241c69298a9ab14bc2c091a2a99f0e342e7838b0b96129ca6754d38b0616c2a68c7a10ad1533e3648460a99b3acc76b82a31d71532e3648468a99300342e194c7841e0742a62c5670f89530e4bf862312b90ae615c89f0a97f05aca2cc3590f9a4ec627f8182896b12d40a641b5836a29124f1c3592761277e24d814c93bb2774237848113bd27764f1847513b905361c4838d029950f6254838d071650eaa16c38907165162a15c56d24ce3922a0bc21124a1501610890dca7f714cc2734425884a060a9e0c15f06214c2611f86a49f6f075413b81d2916f08c411a8fb71c66103604a88b681ab0354206846298ef31dc35086610fb5451e2459308894312848a353ab8b02139a9b0c0a3014a306219ec4e3075d0cee19e854b0675190631d8640a6bb183433385d88f5f14dc3ae942c8f4f1e9c29f87aea62719f4371517f82ce45fa97ec5a5230a061296cc005001e03021d8c0450bf20ec253ac35114e949be1aa926ea58f165c2cd8005000e03a2961c61303fe17d4a0252ab84220742947c35506ae3082937c5990b360d3c1ab8c44a36f088c1128007236d317606580cf18b949b608792c6a4c7016403b51c58362089c2e780208397010c0e551b78b7e07428c9c095044543762fa8da3808607426c1cd831ac7144c28a85170a0a368c6b1508b8c260782841c00f044d41862fa8215201300f40e84ff58b8e1a926d1c2351b453fa67b481be9fbf1bf409181aa9f9f185c0f04fbd80ba077a7d6c6570d0d3e9602c81e29f3301640ef4f9780b23e1630981e2982309f40d14c07980e30441ad8c869eeb0d5c6084f6f86624a3a7b5c75725f93da6a4680aa9ecb15fc3c9926e9e87082402c8f0f8c2e078a780c05103b53bfe2cb85990d993b1e303862e980f0d4c1ac8c069cf30244070417582ce15cc0ba4e498a4650f2718c61721790bde1578f8685eb0bdc27f82f49c5b00c41ca90a90159388e014904a9c43018402e84629c33179c6ee8835906a1a1a70bc6070bc649b46ee46eb8cbe185c37591b69bbb00bc8254dd987c642ca6e8c79306a215fc0b392d9104e44fc900916502f20d0411987ac997b1ad43e74c7f807203eca154c778cbe1a82639ceb11e0e0abc79e4c2d8a66162439691a28d7f1afc1e0846094cf162c9ae49e187d217cc01f83ae939f149498949b78bde17dc3c149b58a5211d42d047798a521de24d6c15f06c6066c0cb499f8a5a188c9e049958a52123431a4903807e17cc1f483ac8487090c02180c48f8f267c311899485cf2c8418b8af683930c7418c8ae880fb47d43b18f6f05ce01f400f81c924260a7c7f246c3928a25044b3895d123e0f5606683d48883239c46042e785ce09f43e3828903623dbc0d985d1035a007400580190b8a07248fa87670a1e14743cb87df0b32386436187c50d4a044422046c3801600642c580c485cf3dbc8fa87670f2e1f7c96a82e70d861bc4a0b47c7836607247f59213069e26da173c2e70d8709dc0d881ad036607247b782f31c322522179c00b003202f2173cf6f039206c40d981ad035e0bcc1738f691ee609747b242f3a42626b41a781b303923faa173c2e7035e06cc0f78f9685cf06c40d981af05cd0afe2fc85fd0f81039e63f862318ed01f67b791f50ece1d8c15f807d20b2299a03ec7971ede0afc073807d05e5039e2c5869b0f8901f636182bf136a1e5c8fa850901ce3dbc96a92130506273c1c0807d066d0b9e7d68f9904ba3fa203ec7970fbe47d43b385bf1c42142407389cf1ede1b2c141919b03921d8c96a92130e721f042fd85f91c2e0be457282e7053e0044004807d0e1f374478781ed1e010be65728cbd18e6334a173cae505ce270417c8f790e1e07ec0f78dd88e1f3e640f68ddc85f300ec03e42f38d860afc4da89031c421e5c8fa850901ce3dbc3b1921313c2388c1798f6f1c421e5c8fa850901ce07243ef92d524260be4145870f185a1f1c7188a57063239e47d347c79766331c6688a5f0f8e3332711c6c3057e38848fa876324260a643cb91f50a12039c7b7876324260bce39c87c10bf60bcc14549e18f2e2782710c7971ede07243ef92130dda09fc3e087391f5e515c7d48fdd04ba3e5a481cf6f0f2e240c8bb827f018d240e3cb91f5057e3dbc3b387630a321f7c4818a678f821ce47b781c92426515c7f249038b7e1a7448185f701861f0c07f81150aa6273623186ca936b0afc2df8f6f23ea1d9c3b185190f2e1f7c11689cd12064b0c2fb87c30aa6299c4da80c29c333dc47d4822f1c59385e28c85091c2d299e7b789cd0bf6299c68e4e1789460fca68ed4bf1f110bce38782f319430ba4535c129053d299e3cb822d13c33ebc3ef49cd845a16fc0e48f6f0f2e1f7c90987c50f82154c39c85ff139a3ebca2b8e16939b47d43b385190f2e1f7c7638289136b272436542bf83923dbc8fa87630f2e1f7c96a921323fa461c32f866b0f8a1f042c4858b0e8a26d44e68fe5057e0a7c1c080170012278408889cf148b29145338e2304623862533c23326c1291671e8f85045e3f124f0c28b017e096a4e7c27d00c9273668e8fe4936b))) (q (ReplayFast.packedGroup 6 0x5129eec477076a03449ee55dd8bf21a8aaedc3ff11595766aeb95bd26d24f0aaebc57f0d0256f490b87aaa3d312748f451ada35a3ccaaeac5c70d45573e0b587932b9d574e45a8772aba3242c46195a6ab9f0d54110867d06824f543d555cd8ba21a8aae5c4af07361112ae4c90b1186167aae3d2bd068151a62939468ab8b1c4c91855c382aa2cd2ae0c029037956fe5fa8bdb07222f9254dca9b15020e445465473a8e64caa9d6d3ad088956f62be80a902f1427e84f8184ab7705aca5f55b983b23c4aadbd0ab0d0d1fbe09187eeab6b0e8c27655b3915e219aad8c405093a1122ad7c5e3037d335633d8cd490971a040548e108fdf1fbc42549e382d6278aad6c0e51cd51fce35987f2ab57028c0bc556f872255bc9d74c0998121b0425285530aaa118428c87daab5319ec2bf80a5091605e4a81c81f104622344869502a75f11b49d755a78a56567a906c5772419438e286856880df0e6c29890e300de0fd2ad2d5a51a3218a464655a58c4a188c64455a3a25a524a2d7c4990b5d56861d194d4a79b1d0c2b18555279a0e8c2fb8442ab3f15c495253bf8a564efa3f9c6e50fe61162aced59d08fe124459d559d941611dc507559b96822d6c23c8a14a6b313d49ac50ff89ce43fc8d45599a42e05e2acbc8e712114f7e066840127be05e2acac4bb0b6948c62419230ab23053c0c14775863a1dd2ab7d56f2b21564e1c89590a46315d41c8862324615646293857509b540be81792df8bf20ea2918c52d25bd09ce9188272ab1f1294973525989064962ac6c535093e16b296fc4db114a18cc44088f325bd1dd63128774913311cc44c558b90fe0f4243ec3b510f9535e38994d6aaff463c9ca442ba56610aaab3d57f08554fae242840127d543d62de86ca9a0314bc87a4cfbaace33ec68050e38716438aaa7c52f2696553aac4c0a71cc1561e40087f6a13f427c07a4c098d8212949648c090b5956169ff87daab0713dc4435581a30e1f6a9f1c40127c555fe1c7870b29a955f62f7864aaa3f15eca8f557b85d217dc4f755798e261ea2abbc7670fc555d61b0930caae7128c83a557188e203440c4935f2a0d55be44b88a4aadb13dc92e45d58b8a17543a053db8b7a4f6aab5cf7b1fa60aa476953d7a7ae462aab4c5c30ba61d02ab3ccfb0e2e3512a68c5d30b9e0e34a6855658b86172c32554cb8b960e2c2e7838d2995216e065885aaac7083ca9e556180aa037a3b2c31106121d9414e555f95e201a45084f5580963d52aaec07f1ba9556e15f83a8aab30b4c0e9c04703a5555e2fb9308aa5f011ca974ca199420b82aaac1290539554ea4190b329a955460ef81e100be447aaa7c52f21ea4c1c9d554f588e20d84a7a554d91e2552e8bc91d6877f0efc86d47598b821d62216c67f1ebd109e213853d08594bde39d92f6a807500c48455498da6189407352e987c24ba2906c527241933563408cd4aa8f1424285830c94eb0d6453a554580aa01daa6bc79129ad550e5b58391168d55061b292ecaa7f16fc2e6873eaa7b17fc1268da2aa77093c3535539963a0c74579553786120c440ad829caa5b08f4a9653ed8ed21f829f1c79327c64fb2a6bd4d7261914162828568aa6b1c04a8a55338bee17e427653e38b264f8aa98c46f296154be2fd81d4aa5b0254060552b8d021e9aa94c5ff03a5549e2fb873eaa4b1e5c3e24181876a0602a91c4810912282aa90ce4d164518d61ab8634aa3f1e4ca45444d8a121132996c359265954761b28380a6371c4c340931aaa371a040538428aa33036c0ca538d87f24e341fb5517819211a206ac3bb01a94f263a793c8aa2b17fc3a0551388ca11a41dd84c499f71c4c38a8cfaa5ef46a429892f6a2eb16fc8ba5511835a0b7a53ec48114f9543e110834089cb14c4272550d838e0ba2a85c54b0309542624586b32a0e1fcc8a355078d662142a82c005000e037a22ac535093e45a20c0c401019a06049af8454aa071eac9e1c53f278501c629a849f07760fcc1fd803f00e13f8638a867b0f4d0c2e18587a49f8b402c7e283391fc154061c584cd0a3d53fe33f86e2a22344442f78ff48ca316fc2e38650a00f06cc0d7830e9db73b6c80384d9201d53f61fd83f50be6431aa7dc055007201ea548c48b090e11c454854f99226480419f54f7898e15d444349919326264401048a190a21fcc372477d91420f423bac77509e61df2a7ac74d0d5e1f448fb8850a7c705ac9f154f385d20b7c380829ea91306540cb8557291153c63a687950d5e4ddaa77c67b0d023072a76c4a70b5e141c28584630aca0642a18c575286153ae312862315d5386611a8e1899e315cc67848ff8e9e23fa427c28f109d4dce2bd9372a96705aca5953098cca4c228ebc75723ad0bde15982f6a9d351bc5b354e7866251423f3c3870fcd26fe1a389be867b17f419e526d841249b24d7c60d135d53062c194c0848702541214e2f807a38baa72c0990445538e29b925aa703057c9c048e38b32238a0ddc1a50375232611f88c8a1cf06c487354e1847e22e2436c03110d94eae29793aaa95b067ca56548385ba520aa6fc585263948e62989238a9bb149c4f35095a12a4542a5fc33f10ce48044168913297d536e2cf848d29b32304a01c8e70dcd48be3b38763236a461c3ef50db8996436a872c74d245e44ca4fcc4010af643924f7c2e905be) (q (ReplayFast.packedGroup 6 0x209625886950b0a1f143e088250ac658f2b5dc6930bb15ae639996b78bde1e129dbc46f29624edc45d48b1870622c2b5ac75d0fc11b5e2f486d6aabf557c59e56b38be60eba476c41b07960e5238fc22d0d491b5e26c90df11da1c7a24ac6d708a21252b58c22d04451e3637c83db0ca50c0628583010f195abe79f83391e311e363c681e500be147a42cc16710b13f8e007800700f53e1e7f18eb71f0e0ab47b84fe39fc63b241558ede9fc70ad41548fe2ad5b003c0038076902b00d440a47818dae3eb209ec12302790fae3c083eb0ca506ae37e81aa837b17ac15a803303795aae2f181bc8b730bbc2dc56a99e960dbc7a756a78ace0662975c4b925d55a961b3807c89fb129c27e51ada35a3d3ab51c6f50ca5205609e881507313b4676882af05523f6a768ced905463b42b50d699271a1312b4fcf891dc20aa47f2569d9bce0f3480a569b8036003406042cb85964132b4cc5390a6e1312205c40b08d15a5e008801701c55a560be861701ca49f436686cb223616fc8da569388423862b48c57d0afe34d23bdc52b0ef53f8638a8fe0ad1f22d49345205869e481297ec16725f944deb37898f931e03d22dcc83d10923c042dc81aa8ee714ac311859f226e1dca66ec90b1186392263eccdd03b231f2aa4d201067533a626884cb02951ed63de87b481cf5524073862919d15a361ab947ead171c0414c56898af60294932840283a70b740e95687809e0094076806aad0b177430483cf0db618bab41c21700ed5a0604c822aacff490409b88a9104605cab3ecfe31f0e0a8c7fe4fa984423ea2b27c1ad2c9e3eda148c52b052159ee448917908ad59e640c8901256e206c09795eca4230d8c90850cda19a414aa17c3650ed214cca17567788c211941e180deaceb1d1c9fd8740ace70c745864eb59d6a0ab47be5671a23e4fd2972c797233119b6336822482774b9409d5399912242749cc566f8ade12242d253b78b1e15bc9db56118b121e5c3df5543aa862d52a76cef3200a0abc7c753b1824e050a9a3c4cb099e1d1a3f1c7690fc5115e22c845709f64d1a8fbc75d21264bfc2aa86f30fb513f606d94ed033a154c2ab84630a3606420c3c187030a13f427f85490a96116c8fb87d289e311f49d884f111765842b34c2ff2cd159b601285dd084259ae1e68394acd308040ef5667a776475ab32c4bb25fd598e2929162a2b313cc8ac54978a56525ab30d395230a569a16fc2df05c5597e2b992a4ac33030c8f6523d82c20c3231fd189247918e631f8639236958460c3818509ea5842348c891213a5862278c82b0d22225c2788458acbb15c42d2538f819a42744489639069a1f84356938eacb7004c00c80deacb315c4b1450ed8e6214cc876550788e2541aa76c19d29d958ae291962aa8631494a1854fb81f653ea9e2c52d27894b3e29692cea4430074910454388f2150a98bc46d262d50d619894349223149448854098ed25022aeed5dd0889595e27d87d2a31b15c48c6959eaa1714cca8556558592594e380874689f30d8427c550b8e5a450a8f5c50723d551660b59179213a1e54a2c506982aa41a227cd09d09f2032ca8553b188fa58e28cbd09d22f21f3c3e8854b276113e68bc909d06c213e48cb5651a30a1692b27c00d0bb1593602381d4ac9718e43c5564189c65902b24c38d0712112ab23c7910f550f061e08462ac8b11ec06886b30d22061aa86c32f2a1941a63ab9068ac8714cc8d553bba7762462b20d321089558feb098b46ac7b17f4221563b802a006c1c580df08c558e6448909d019a4bee0c3818509fa4beab1bd09d284123c629588f081ab128c06a56358ae24852a22c4cd288958ce3b491ab0746142caf991b4a8971b04a25561f8d321122a21c4932c3e246216fd44305bd58c62498290ac5f112c2238405098554460d99510ac5b10142324875a0f61eaa40ac81510e958ae2b684daa1c710148718468ac531e4cb13c67d0f55589633e901eac47101424d8448ac430344507561f91860a42b0ec64707e5512e202944aa43f165c90f4a9781a22a5a9c8c0cd2721586e43888d0ac3303349c7561783ba54da9c7d38f09fa1162b0ac67d0dcd50860b59420ac27101424b93c6ac2315042d0560f8ed20d943f05399819a4e62348c82b213a225c45d8690a877101424d943aa843032ca105607880a238aa2ed45d0b41578623b95e0a79f581c48941758ae64f3c0ba5209a412137ab06c3c10a3d582e8d79186a6ef187c36e52698c4a49a28bbc74f063648d2442c79722ed1516005801d0285054624181510d5e10041da889526ee15144425609a35213b429890b2a45f48bc3ee43a5874a13b2b03d201068158162fc90c6ac0700242e0829cac0308c478c55ff808e052aafed14d28e755f482f87be867b012419e51e18e9e478247dc48d052123c6478947311f54a463119290abf7194411352818e9a4a02afcc047039957de23a84249e27375478381ed1e2557d690791a8a8e745e44619472abe706cc0d78312abe31104372520b8b0a482aaf7c73b1a0157b63858d00abd7189437252f78b124bda91ec797247957a62aa87dca52b1e4c2bb9294abcf0d840c24fe18eea23cc8b28fe0abcb0ed423683d290fb100443e53d391464f4a91ac15506b648d2af1c5f90bee468a42cc15506b621648f755e1876a03443f955df8082) (ReplayFast.packedGroup 6 0x8b48528f1d079a00ac3398ea31eb25d0470484212cda21bc41e8f5d00121faca3a81cf1e4e170426c91d919c6076e1568f1505360bac17e8f0900a218240fa81da99c7339c6718587258947667518f1705662c523f5c2d90fd53d768528f1d039a5cdc3f5cf2709b21faa7acd0a51e3a1794021953d039a3c9c26c90df1e321fae16082cd1e2a1fac78b4ead80560f341cb8e8f09a610440a58017222921b67038ef5045a00f43398e2f298e083c2ff86011e4e3c7475697411c120b0416b82cd10d93ab60878eac80af015c03b432185de0c827a8c0791e63003c05e4ead9fc602f2707c20b23b1092604882489c0f08c47944dd3845a51d4a4185ff290250740f48023009600f47038dd32dce07fc7078f231d5a3d447ae8f591e2206a404383830c12014403687f5107a1f94780812305d642dc7984e0f84663c747908f09079a59b402888790ffa01b2703c1e9045a38447068db92dce07fc2f28e0f1c0e0f34304805100da1fdc3fe887110d60e5433f862eae835d047054f5389b23d4ab00d6011e8d443e37a910e90db3a8c78a8f1709b200c43f5886c9ba7374c1198dcca98f00f4a635747807e4ff2ba2ca89015228baba1c41d01e629dab9fcf19045e3bea79cc5cd0e8d176e116948321920b5c2ed85fb1e715b96b7280a7015227fab72ca0d01462aea79cc22d2dce00940238f39039a07a40ff96af04663d647a88f5d1e221824028863111a2235443887fb072a029c03556af9e463c8478e8f092cda0f3430496e49e5b5abc7964a319462028c0538be29ebb3d641e68f509e7308b40238f5d1e725d042fd952f03a20b4c1088f351e8a1dc47a44f39808e432416b85f50bf607341068f389ebb011c11682332e7e3c9c86482d70bea0734790820d0ee23c5a79ccf5d1e723d62ba0cf472e7f08cc78c573d9ec63d6c3b88f3c94632a2c0548a30ae7717343545739845a030ab9bc2d929015cd6385943eae67429427551a98e1614cc8d457318ae605a405192670b49115e417891b1056225c06686af08ad5cbeb7f906723b94bee29a849f28a64f1a449c893104e4beab96c5390ec20cb4a0754018bda0e5ca0081baae5743ec3c25723ae4650c2962c04b25895ca61a4865ca6db4e042b3936c884f029c3408426ae4f0ed423c8458a6231ad4988551b8802546ab5ed6bd1c910bee8e082faa91715fca455463a8c613a2b92c3572a1d5c8e44f8891275d5c860d09092ae3f06848965567a5661eaa2a3c81f1046223448687ab0f4e151cab3571d8a661cd4b8dc33124b55c6639a9642ae2f003c05f57158b065c4e24c8444ae231924a36570f8a6e067c2da570d833e44f244cc57d014a2262b85c169115904fe09f91a8ae13485c46b5707a13a4fda3e6c819227e45e445e87cd09e64a92b82c40124b95c0eacc9132ae03485c0bd53198a5a1c4c98c56ff8196579ab7ec79524465bee1ab96f992264804a87566b8aae06624c7c98f0b494f7e0b380a508e64f7aae5c0a52b0b50848978402a57b088478c4725a57a5b32093c3310a721d7492d878b0e661c9431c9584816b17cc3c1406f873a15942ab84af2246572c09393b1016a01bc09f439d8aca155c257839d01721112994c357265151b629c83fa9eeb117c3664e9986aa3dd20e9c5ff03a53a4e3ae95e921253a460d981af06113a3e2f0966a8a27144c283851b0a1a51b410d83df0c9d372623c8dc90de63a3c7494dc99d323a441e68dc89d1f371c1e68e8eaaef07847e79576adef161c1cd8442abdf40847e495c184c23e82190c2a706410eb61a3873b0b1257bc97394d50f821f0c0a085f9086e1e6c1d691f90d490066009801901c5274eb7a89d29883133c14e47f3819e1fca0c4c74f02aa0d4429680cd02d6150c0c44c2f985e0a3c6204d318e3634c2619d6f51861274eae08c3293a3274c4e856f5adea31c438d8c62adeb1c5438b8c64a15342a405855d5879a38b2ae0c71318553fa638d8c9c9a8708d42f38fe893f716f4aea49edaa7e4c822f5c5eb2b8127464f689d10e3627ea67dccfb1a9633fc38d8d42ade719b47d787daa20b193c326876122095bc606d89acaddf1c4c40d92b124195bb67ff8f8903d63e82b75c009053d5ba6aa88fa0a57f408c3b8901c9da73b4c95f8ffc9fa73f4c15382b11ee13f4e7bd82ab1fa55b9e1089152a4af16641b287690a3e157c3ee4139876a11e4066813890bb15e492b469188fe1a42190c32110ba06aa2efc0270bbe0f3426c83972dcb586c31850eb80523c04875904aadc7092c71756e18076085cb6fc1052a894d062f382351bb9497635a80cf26821f2a27dc89122f2497427d87caadbb0cac3b0830c8b5f160c2d756278afe589a91ac31724695b6e93b9157a2ae4dca15bc3b5056d5b6695987acadaf14dc1988585068e26fc39796b90c1d218e1ab88632d995b5643096cca0f741eca58529d8a561d3494e56d38c1a1b242df864ca97f1e540b58359297d5b460cf9150a9f31e541a9828f29f249cab67c3652021543e0b4950e9b4b3694aa88fa2ad9b1e4ca8756cb8f264192b64c36f06f24002b63c37320214c962959324ad8b244c3e6445b910e225c27b845aad87206c097828d0e160b92b60c06103c5525e3a79496a7af1e4c9eb56bf8f260a3c9eb56bdacf622ea307c7c30f0a1e1c307928aac7b407c7c482311f91))))) (q (q (q (ReplayFast.packedGroup 6 0x6062c294f508d60554559928300ca14bc8e984a502ce2c145818181160139ae032852f23a64a0cbac94730e5a1f948ce955306f6519260ed7590da63074272d7590b0a53d4032859528e630b439687e500920dec2728f090f81307657e845d1619305e2458f5c82a323a45878c17159a05448a88b0c82a3164c905915123da16142968c7b0b66023457f81550e9e2c2c5828b030c4605447ad8c1d162132ce2a19394982f2c3c474913d0a1216142d991ed078e45446598c1716222b3457f8ab320a220bc48d91d71615305eafe926b1eb6460460b8e6b01962812659d13d0a12161496491ff0186385452b9297196649ac0728faf1ec132ce5308cb317694a5e7b58acc91d32c3c4749296abfb1e5cafe57618a6e49d2229c3b508ee1abc229933caeb30eb403254f58b664b9c0324ce38f2a56ea474cb0f2ec25d64a7a874d140a488c48c882d11d22bf4a108acd19c65d72474c74d2446244c3198a0515662c3c9208b070a5e44b4ac7970d19c642244745759a9ea161496b54f596165d942c281a118f65d640468b05159a2c0c06894f4aecb1d345598a0516161ac4bac8acd06c2059c3e89763a0ce5bfabaccb0b0d621f242c2819f06c65d642d98f7506ae40aabb0cb0f161a4544a858064aebf454408e94deaebb0d1c908575b8ec21914196878a9ec316142d98f291cd6099c3798f60aeb3067c1b19488aeaf0d547a75755800e0752ba9c19b135a38c49b6575186ca1da419586390fb95d3e0cf912cae9b5d2c82953b1a76259ba4c7c0c9131d5d2eb1b88baa5d3012497457118a325c42ba4c7351a013bf677e8f2e89f71abc27d8900ab07222421454f18d5e47c499e5495a92a4dca8f8d4f12b06244a22bc6af08ae03340c351ed960214d48f8913d25722c0c36986a7161e19eca548ab31606030c8f68a04a36301048d88144a3e347c49c38bb0a3e34e1c95c8cc52952030c8f88a5cad5f52543d55671894a16d2b0cc0c31c1952060ce9664a62f1d5c1ae9316a6ff1e149bf912ea8e745448e58064a88b14dc8fc84b70c8645f42c087850a325112a36c36927d95176389956ea1eb197c87a9388a88f4a1ca404c1d8f2e45342c2913d20de142493586ef28e5305e60e8c1f0c46305aa22c3f328da17f4a2350c5a18a59c23bec525072211b41da877ca8671e140a092e8a82f03acb0c4f5d82ce032c7ae512fa5ce3404a6a85f300924ba41f084b10c9d060e0b383b3225e060a9d8d07d07253c7e2bb8f1e85971c0416552ab8ebe18dc3c5524b85b251d23f2c589099630b439691cb0f0a449c1c485f30092151428a875f0eb64ec42ec928b0fc929ae535829f05d200249555203a82e0b82869c79921a61d628ecc5c90ed6437e14e830ca0af2184832484d8e2e0c644264fdf8ae6059ca2e4e8f80563a3a7aec0a5213d3d661b293ed0d7a5022793c015003e058ca804f2186ca0c4231cc75d0a7218e43c54f1f8a4a137a78ec75d2d6a50cc3ee4f1783b20d3c7ce4f1585fe3f3a0a4c03b02913c2621b93fc89cb132c616872d23960e843e093b1217213923a9c753082d0bd690182f49deb07847e786190fc13ab641693949d47065c0ca851d0ace52aa1fec1e11f7a077c2e5800507f9382600d801f02e25112703c167254d374e1ba807c9b9b3394a3a87c099c7067c5664c7b8342415a63cd475258a0732436c19b270121269258a04902312c497347f58afa4f7a3f5c723230d1f9685c87be8bbf17bc37486a28bb7197c37693208b73197c37686a48b6f17cc9bd406d8db61dc41e781fd0b6d009e013806c867b06a4045804f0fc90c8699c80bc83b708840ed41e5821e030a0edcf190b723c5c19e8f1d0642381c77a8673045a0b346e9820d1e4e0b342f283c7039a42fc0e780050012011c01e8e090b7a17042fa8ea31b9a108479084d90bb621bc41e884903b63c9c2ef81f51e12079417582fd1fbe3c522efcc79234e31ea2dcc33d1e3a179419083c71c0e3bd4339822d0bbe1fac7938f190b7207340e78047007a17d47518dcd1e420acc0fe8ae68fd708b46e985ff0b72074402197408bbf3c640f4833d1e3a179419083c71c0e3bd4339822d0b72374cb7396e303fe3c9c7908dcd1e121dc430496af0c62177c70488d11d46010c75645db806a437a2dcc7eb05ae00d4751433d9c0e3bd41168601067a531c6e6433d8b720cf478b45b99c0e3bd4025822d0c0207541668f18867b381c77a822d214a0cf40ff8f08867b381c77a804b045a18040ea82a1214a07a419083c700a20cf4751802700da1fd42dc8f1505823c622dcc1230b710cf67038ef5045a180419e43219c0e3bd4339822d10da373467181e9042207fc1068f211e123c5c2ed8f1d0c020c8419ed0c91e310c86025822d0c02075419e8f270ee20ebc8598ea32c862d0c1e78f1f08725d041608f1502460c8219ec2a1009618041d784d3067a0b247518f15004e048c09e85b91021176e7038ef519c6084479081ff1e12182443685dd041a07a43398f191b9a0f34015838f1e2e08b43f58dd31e4e47643b880470bb618c470488d11d5b21c475647eb85ae0b647518f270fd6437a671c86d1b9a381c77a8673045a429478e802b19c63c842fa96e721ba0744ba08e09008e0b642108ea31e4e1fac8654ce39c0e3bd41168ce3008e073416b8f1899c721b46e68e071dea) (ReplayFast.packedGroup 6 0xe343c996890806258c3d5809f0b0e4e8a361c93d0ae6259c23e8634896f05344b385d30b8612dc0d094a9011a12ec905912d0e7e0e244b1895d130625ac2368713072240ca25bc6c312ce163c25b8945127a25044b1895d123e05a42be94ad033e10044c5912d0f2a25ac263839111311b0e82281a1096e05fc361504582fe4e1c14486c3850a1b0a6e4d39512b126d63898dc0896f0e24006838b002a14d44da84b71b91410e097870b1f62260a39dc00d0a620e2439d49e982d20e24298912309d61c2c40d8937072627a27dcc389001a1cee00f85890e76139a7d8c57f256e208c486918a8e771cec8d14f93889604542214f258712530c4b590451dd6136481a4e958712003400f93ab29aa1cee39d81429d171e4c2c78401292939c64c586af2986410a49ac389126a24dc94f92a10e1651045084dc980ee0fd2256c4ad0d325bda31ac74d0f2a14ac31a4dc7a756520ca6a4dc382d64f726e0c7a922ca4a4a44cd3e5113126d61c4838b0a6a12dcb0e4945871200341c6801b0b06474c83884b10a5e4eb42218699017909d61b4911b02be5a9a0a6c96704ea3a2c23e80eb029a0e2400685cf0036172c00a8f2500f225744da894500d208ac07181e3019e371c6e18dc10986098437c8dc8936b09d407580151e4a259c745847d136a05342e7801b0b9608ac74a80cf03ce39c274ad60f050a49f2738c01b002a038c2e785cb050a130c3658e751ce2098474a4f25936a1d742cc85392a023c9400f80152c1e1f841b381629e4b26d43ae85990a72540413a80eb1e4a49f27bec539066a503a792c539071200341c5917d0c860cd402b83f89d6b1e5c2cc858b1c113a0e0519266936b26d4741833112ce09d4745847d0712260c61689bf0e5e539c4b586730f0a25dc2b697770c3e5362759c69f137d26d6745898b0ae2507c4a08e8b0ae2259c13a898b08fa3a0c1c4859b127a5cc44da8f2b129a22f44ac8345227e45940af976d256e206c4b584d920293a2e0a6896e905f03343ca882e9d07259c0a6827513163a2c741482f88fe20ba745c96f08fa254449e915519ba49c44ac896b252a2502741c14d12de260c4b3827508fa0e24616895112d615b449e8169026e450213ac275131624f448f8e691d06583c144927c9cd3003400f8e692e3a050a741c16912ce053448f896f12d63a0c4ac875d0b323c9c4a0853902aa0d44afb895c9d07173c2e583672d6a0a243654e698eba16641c4853309ce15543ee94ab06ca3c9a4d2cf7d1d660a9c1558eb48da322eca9842758f9205344b385cf0b960d5c35a86d1123e25bc4d2859b1d06032413a815f2d665db429c896b12ba11d4b5e42758d6a0d5c2e9801f053e25643ab9329122e211c73485cf003608ac13a8fb103b20bbc1478945074e3ee2741c5cf003608ac2e9801f0b9600544d6829f12b2079c7348fb11f260a3c177895106623ee2734c22104fa25324d2c5cb0b9e1b4400d8967002a250407480d11d163a0c1b885cf003608ac7928e690442034413e89a49e574eec93949fda74a4fda48dc2af1e5505364b3814d12361004bb885370b1e25ac49e894102d252b4b8696b313fa262c4ac94f706a61d5cb62491b829a258c4a0819f270905364b3814d123645442c28389185a05fc2ca81a11c121e3c3cb840102d6163c4b5891f131653dc41389e292375dc448d896b123e260c49e857727bd246ebb8817f03425c84b3294a90aaa246c4c1896b12ee25744c5942d8d5e27e248dc5370b2a1d74aa08f26829b05fc0a689632ee6160c29b8595099a007c00d817129a21d74793927d2c1d05368a894df029a246c259891e92370684497414d92ce05344b1482f905e246c41588970d5e0d64b2b8458829b41c40a680cd29be11ac2c2817f0b2a25dc4ae83b51c121e5c4c586af28aa278a4fec7950f2627f24dac9b5285a1692bbbc9b51c9250b64ae846b08f650b44bb5775851e3b22bb9c53723a51f3e3ca86af0f9d5dc61c4800d003e4eaca6a976f8e6a050abb6c5330ec2540294ac5332d650536258814c91e751a4389929511e55daea5697698f2e3822a31c74d28c55d9e0a184eca99b067c2d84f7d9d66533415282a91ef95806b008efaaecb0d9c1c05759825e44c2535c19b2eba29aab59c7610b36057ca8056558a4a4a9a6fcc0cb1bf157f62af855b0a3d53162ab94c4ab734d2c9e555838496492aaa9c5892345553608980c2a9eb02a40518a8ea8e717c488242d7808e0b5c0e645eb856217aaa33c5370f0527e61da839113f14d0e80a84211c854c362ff9654a61708e4a634cdd8ae23374a1b529789265cc21dbc3b5076e519a940c8190725497e2c7840124a322b4ac1517ba61a1c4c9a14f618ae63d763ca932b22f613a2784c8bd227e100a735d59f09e64c2a535c34706621cbc4df827d05125ae43c290d3050629ac60ed25f24a12956b59844691d32b9447482eb1292066c1fe95b891d32b940ec82eb06ce2c44144836f16161ac47d08fcf20411396aa692688303162c90f415183020544587819f2da213948f68585295a16cc2358b0d06362b945888353050a491458544e5833e47b4b6894ad2e1a14845868b1106a61e5494086290c462b941428b0a830323a457f415191d22c3c0a88acd15fe0684bac818114aa117452f8e6b09c90606bac8c1d03021394654845d19a5)) (q (ReplayFast.packedGroup 6 0x3fde29790fe9bbf15fc0b49701103522de6ef8ffd22261d04a8a85f10bee3fdc7bd8ff91ff60f340fd88b728015a460b4885d16594fee00f800d0712050c9fd5689a17617fcb3a5683aaaa0c4ab3ec7d720213e7e12f82671f3d595e71893ecac8321a4463563b8bf617dc17b55ddabba1a9a756cead10cd31062688c40a6a3126420293512599500e33d940326e556de8628310a7df051c9f74e03960e1c4c58643a98756380c1d455b38f2605a4ad983409b5756dc05942cd9aee36c426c8daa843f087c166420184023c52b1ac22d1f5d58ce30b81e3001e1b3a166cd57059a3562aa2d61b0c5d040e0819544ac0b00fcb024ccd8bc607bc304862e99571c6c38a8ccc994b32ac3898ca4ac3b1bb4afbc65f0d95579e37c878aab3b08247cb559b808233a2a98c7b92a6155a626584d12bbd14162818504892b03c420d84948c8f0f2c20e8a490c8e29daab2d0b303a6468aaa7c1670f225cbaa98c5f7268d548e2de85bf0d91346624784931a31546e00a801b01bd345e68b848b090e29ea68bca770926345aa84c3cb2e853b4e04c80de85ef3b4c17b8eb705623b7a7e9cfd32cf92996245848314c95406008801701bd43f6364911d21f9227601280f300d5125647683cb214e227424a54f782520512a78c3c918152a5e0658a96816b0ea49ec80b4a9a31c4cac94397879a0e5a42ac6f310a91b5e01a86d6860314741804d43805e350aa57c19b295d533e0d79694a0871224b444c0b806e302a120c241208539c62bd8e708efb15d43be4ea386ce3a8aa00c0372801277e3b496f28c7f277c31f48ed8bca23b2a4bc319292d532e08b968289e3033427843998bda0e622f5c1f70bd5519e3ae94668bbf197c2ef54c38ae65a42a4ac58525914f7e1c693dea8ab532c05d5405a99e02ea12cc24d2809072e12c81caa1db161c876543da87a02ea94cd2990175277e4ef80baa88342f42e390eea86f0e24b1952cf891a4b3a9c8c47f272148262939208a63715ec98d5411819e5422450c4711141503ea08960ea1c7165c87153e5ab3a566a47cc57511f14f7eb1d80baa7bb15dca1b48fb8a5223ea32ec5850cb94eee2c0954e873300dc1cc53b785de3faa9d2d22d272927f62b989fca74705aca1083550e4944de2449136a5fb059cad55295868e2c92949c155030549f601c93caa497492cb994c0b8bda302c0dd5267808e0b4c0e651638bce412a8a0d141291a4d028a0c02f083e03bc057412b858a04ac4655087a232421a822c4bf29a6130a821c2cd1e5d337e2ab8cde9ecf3d9c0f581f71bb53d9e7b381f11bad40d62c5834a9e7316fc79c4a9388de2a4a819c68914262db42458b4c9e5f073c0e68e038b7e4cd248dd4e5123534c638a8d309bff548c5098485167d37f66ff8e03054e37f2792cb29157645545aa4f118bce388a778ca1b22aa2822775c1692bad3ad623e97309ce311cca8d491b832a05bc11142a98552246a704c36d02b11d960af8764972f2e5c0ec8bb69b933d34791825d1e2136b62b992fc9b53148c8b14d7d82b20a5c7974d5190322172361c6c313e927ae2c3964093d3068425d8f5693bb142493540f5814603d24d8d049136240e244ac6f70b69114e44a891508a50b768d182dd09cd271e16382c909d926eeab4976693670e24006801f028655a427549b189b23bc24b3c6b5267d24e6acb9646926b0684b324899834252a222bc47f08ad1b460b3818489af14a49d788910da112de06895e6896b0e24006801f0a66161c8d1976f0b0e4fea0a6c1a1011902ee0a6897f127a259c25b852b02d215cc26b847b0b4222ec84e9179125e02ec49a898a817712dc2b98967096a14ac26b847b0b4222f48b2814d0b96170c05d89832c5258d440d87131376271c1a282770c9a24e4312901c8177259c25b84d70ae614ac23d85a1117a459405d898326e6258a05dc47b1306161c2b9852b0b4222f48b287932c5222643d5894d123e19cc05d9648927326cc95089b0926f1664819492f8f2a4d5a26bc4b512ed12de4b784b512ee12dc26b4925a75653543e3c12f0e163ec226bc38912d624f49d594d51d2a410a25bc4b5029a259c00685d3003e170c26384d3028a135c25b87a30e7e24f40b48e8b12c641c4ab28f24896f24f44c18169096a05344b385cf0b961f1c36384b7124a41c44b14925aaca39c225bc7c7001a134c00f814509ae100423884b713151f1e2c285952ed5135e1c485750af2266c83895650f8e3bac26b90348d871c4c4f544b78b1e1e54a7844b5896e25bc4b3893d0d86249425a81690a56258ca9888bb213a24d44c58795125d24d6b529213128247bc4ac492faa6222f420081690b1e4edca7b8d7d1aa225ac0cd8589128238249388797131524964c1857302d214ac1c492a1253e569c4b5870b117a44fc492817712c604bca204925a2ca44fc2b981690f26100c9db87ab084236b2361c93d0ae605a429584b7029a259c1c486c3124a24dc3c992a12b4e284445e913f22ca100c95b87ab025e24d44f4892f097a27742108da9276d24962b9852b124a24e43a684e9117645e49944925ad4a484c4928eb5125624bc2378fde8d8724f42b9852b12ce11f42d088bb213a1b0c822898b12d64a844c196a5242637244a0504588fa262c2cc889913061624819d6a52ed122662b9852b0b4222f48b2913f0712) (q (ReplayFast.packedGroup 6 0x5e063cb8cdd201d37a6b0786bd0d825e0cbbf83d5077e5e14290836509e205a407087970aaa1d0c29d92d72f020ca403f92a72abe2d9c1aa87151bd10efeb0786bd06ca1da427880e10f3a1e5c2aa859923f20efc0a387432f0f5e1c38d81371de55e1e5b3949916c50efe1df853121fe555418683130652078a1ead7832c1e1af41b2876901c21e743cb85550b320f548fc8475077e14c487f9555061a0c4c1d381e288eb2c7459092a116350f56bc1960f0d821af4278855508ea5e1429d92d72f020e9c5738b21162a2c641ea8a06af030d943b4879d21be1da41b2879d2a6e583c35e9780af0b0d943b4855f0b32495c86283c506260044836447586ca1da43ce87970abe15542cc9683163a2c5458c835508ea03446d6577faefe2b3abc1d60f0f3a1af41b287692dba0cac83695372f03004414281e2aeff13c4070816915be583c36083650ed21e743cb878f0abe15542cc9225239e2b6c56c91f92d0714bc7fb90c52d055df61108e7285eb0d3c0ec82f4a26305a48989420aef73dfc1528f78a0f7121c83d9372adab58a4b6a8900aef3194c81456f586a23d3a62fd6f51dbe04dc631949918bd5dde385976f8a524632b44c1d32d115dae14c8fe4ae03148c953569783ba0c42b3ec1470e8e3b7a99cc0072671568e2bf83930cf60294a8153f58a664fd2a1ec38b017650f4a8d86c108d14fd627487310f053eae2aa85b089e31e74278829901c22ad49fa8ac1156e0a3ca4b8ac51fca3eac3eb916c9f570dbcb5a4cdd84fe0d2a278cfab27ea159c9c08ac1155e3374561960f0d5a1b041aa8abd09e20a244ff4cdda7ea2b0449d893d156a0384a4c8ac52ea250bc55c8abf091a3372a3ec8750b413f9eba595a69f574fd4070879d0b322ad449e893b15825264562875d28fa2abc1b3819b2d6a27fcad18299156e0a3c7f38ac309263eac66e8315215e2afa7f3cab501c24fd45609499158a568c55b828f0f3a0a641b396b50d822af41a7847d0de63f9aad1d3f5158224ec49e8ab501c25d44a178ab9157e123c66e547d81c22ad49fa8ac129322b1449d893d22de2adcba8942f15722afc294871b23194fd607094ad155e2ad49fa8ac52b2245bc55b53f58aaa2ad407094ad155e241455b83650ed21c543b7879d0f2e1664ad181a113fe51f43a193db0e8217f42fb852f1fee58dc48092150af62aeca6093f4ab472ad407087150ede1e5cad1559186ca0cac748879d0f2e50543d796952ee21d1aa59c3652ed53f567ea8d7ca2db0a3c8b64f339f563ccaa3ec35520595006800837b2021453e1b28769229e583a90cd60f0d8248161b287690ace21b40af914f03325a5c83651138ace15540c981590a1650e2756c36702b246e4a1c40e18f2e038456347ed865650048a147d58a16500489d44e98be617c48d1433f891a3f7a070c0e12e021e5c19f8ae1295a2dc42b987d5166a1fb445e8797295a2dc41b396b509d22dea3f6c78f24020d3c8f147d581c2583a19fc7970f1e583c59a810186a23ab48f140e1ae021e5c3c7976f16e205a42b987ed16f6444c57094b3166a038429587d50fae0d549528f4f2cfa22ec1bd909d2b220c32070c79716f605a42958ae124322da42b9879d0ac61e3c2aa828d20da555487f85070a622d14070810116be118c23583550b42590419f41018a5615cc3c784750b4222ec430835520c9038600b80110f2e2b844c089830f3a158c2aa80c9240a2d4ca3e95330746112c221845f02020382a3ec01700224ffc07452058902168445d909d2845444e3cb976f16e21fb45bd852b0ae605a4b80898113061f5c356879d0ace158c2aa9113053241b4aaa886d20c62864064921916d243fc2988b4511be22ec45e8891227e5c9c0bc839316be027c5a9940f08be0e8c22251138faa1f5cb8087970ace453c59a8eab2225453e0af831303320c341948e30a2271e5c3f68b7b02d25c043eb85670f1e0c643a78fab0326053c9024fab9f563f6a3f6d7010f2e5dbc5b887d70f3a453c14c8b350fda0d3c59a8eab22262b847ee837b1af9444e1a8911328f91fb63cb898113061f542cc87ed215f159c2aa8533224e1e2c30690ae8fdb1e5cb80976f16e2453c7558b350f3a0a643eb814716d204dc3f6514f8f2e05a44c089830faa1f5c3ce879f0ace0caca1797512a6e2da45a28617026e17648a78ae110da286442e907d11bd453e29185730766453c89f870b117a1e142d0863d091a2ddabb7c7d72e021e743cb8555295a2b844c189812ede424c3d7837b06560a6459a8eab06a23f72bb7c5550f2e52b457081692e021e745bd97772ede2864a108827227e21741c9817316d22d4c04f852f25ce126430a5777825e04dc7fb8b68aedf5c7c9758b6920aa4862bb5c32b0f5d3f567ea911386f63f7230ac7d50f3a1e5c2b185550b3243fc30a95e31366444c2255769851e0d3c6be53f58a5e158c2af855520e2112c9a58143002204949fa49b38b7a157c2aa943923460044092839f27e918562aa8797244226cc3ea879d0e8246d4a1c8615024a57f2bb3c0db1d455d0eba588deae670d5460b48df8ae6237ab80c79716455b1627a93f68fdf048c01687ef03555af61368fa092875af44a1864512e55af63ce879f2292190457a56958eba14dca7194018be21e2a7fec2a51dc1396695b8e592d953fe62fc84450d4d) (ReplayFast.packedGroup 6 0x1e743cb837f034607740328925071217f43d7874083bb0a0c0d1837f0f2e09dc0a7879f26421c2c11284f101c21e7440f87692a6e5644b0781dd03fe1d0c3658a450a5e5304061481f85323f1433e8b311ba230bc7d441c38f3e09dc112879d03860cde14c854285eb09747d042ed8a5e50e20e1c19503860dfc14181a329c61e7c13b8225029e1e743cb85550ed254dcb0781dd03fe1b2c176830d0a16056c2d694c128721a9caa68a4500c90bb60a7879d0f2e158c2aa906d2aaa005c004801f1fee02f4a048065148a17e4b8986a683871e7c13b822505061e740e18769065254dc0ff8f2d20da555400b800905ee02f4705973f15f9070e3cf8277044a1e7414c8f2c832b0d9c0a7879f0f2e159c2b1855505ea0cdc0ca8769229e21b49c0946d02be41b41bf92051e42066400880170012007c362940f08be078cb40827703fe019405e8ff9148906560a38367029e03843ce8299032a0dfc176837f0f3a0a641b3879f0f2e159c2b185552d6a070c92d913b0f0a14e40cc860d2d021b2c22f89bb1f8a207c1bf8fd312862c7a4ddc60d0bde177c4d9c2770c9d250e2b185550ce619f433d806504ee193c2f98443162d070e14c81c30e8e17f40cc85bd0bee17fcb4086cb1f8a117c221969f163e19ec58b41958f3a0a641b3879f0ace065240fc5f52c9d0cde17a83670f3a1e7c2b385550b320cdc3ae96b527f650bc857829906fe06560ca96811e590cde17a83670f3a0cdc4a18769103d0cde1b3814f0f3a1e7c3cb85670ac615541bf91b902b24e040ca911321fe0a7419b96812a2a138c3a0814304ee578c02089eb1f8a29149a18b0292870d9c3f085550f2e26cc17a94ad029e1e742b385630702066c4a1914f240a057ca9b906d2aaa1b14a07819900ba005c004953303c6117c13b80bd089240cc80c494386ce1e7440fc29905db207c13b82ec903f1e7414c83670f3e08942a1d01113ae3f92176c54320223ffc7f282ed1665150e2a190111ffe3f941768b128a8707247ff42f58f2e0d2c1be823b06ce1e740ac829d2359070e28e87430faa1d1a0a7c2f5029e0d9c27880e10f3a1e5c90c82990a86207c4a1897f16661854147834f1fba39647ea834b05ce0abc0e18f729287207c3ce814f24320a64a56836701c21e3c9128b2f051e0d3c18c8fd4903f150c0a782f5295a13c40708289103e250c09792b7227e22f459095a71639250e590878f0aaa2c74503852b22964a84821870b163656d458b481f829e0d9c4a886158f3a1e7c8c3932e8a871e740a7921905320bd43cb85550b8a06b42a28741129e3e1c4d2927f06f63ab217ac14f06ce1e7490c829905ea150c4aa834f051e35f41be8fdc8a87053c1b396b5050a15543ae879d0d8202ec8c393f505ea4864a5684f101c21e3c0b485432e0230f22a1cb2d062e2bc217ac14f06ce5ad436080bb0eba52b427881690f3a15544a78b19163a461c14493f5140e2c6c23e942b0146207a0a7c5550a861d744a193f50a66053c2b1943d0f3a253c8a4918713764ea20a7c543128614cc2aa875d27ea158ca1e814f09e203840b4879d0f1e18549d48315066a0bd48b78955230e26ee1b996b485eb2b4417a8aca9287250c3ce814f053213c40708147137637a456c8ad1026e5dd26f4c16922de2cb4b4892a706aa20646eac4f52e0d30f6597831715e526ee0a784f101c22b3c1aa8169167e209c90096cd103f09fc57e4543829e13c4070881f028e150a40fc79d029e13c407087970aaa26ec96b8c091fee4b9c258827f025e4adc40c909d103e2cfe56793951625207e95b881f111a2cfc8b78a0916562bfc7388b28967f280456b8ad51ce22b324ddc14f01c226ec5678b211626598458e49bb829e03843c789bb15b62b7ca4b8ad0937745bc5999225165d26ce00f800d071226ea4a1c79719b91856369879d0f1e45244a18955062f0c5c17ac28f05e9150e2aa8615159e05a45908b1b08ea2c4c29392d723f230240aa874f140e2c5458c8543281518563ce82990f2e1d0c30a89b316662d9c14781370e363b3a4d9c169120a473c596461595be2b644268ad0829f13c4070879d0f2e15543b48365029e06cc2e281ad0a8a57cc748850b065648843a083bf929e3e1ca3b9786829f583c35e8563287a0d943b480e10f3a1e5c2aa9187077e142c0ad81610fda0a740a790ff0e860a140f195370de60de42d686151f0e11d230ac3bf0a161554b0786f30b5a09fc3b483650f3a058435e8563287a1e5c8c387ed029e43fc14281e32a6e0dfc37882890a3613c40b480e1217638bc1f986148da33b8c76183391d9d185623a946b1baa4a9caaf44d78e2a1c6c64a414f850a583c3ce8563287a461c3b483bf0a161fb40a386c102b6050c02086150aaa13a401d8599136617f478687972a2a1e7c99c822b2bc604bc0b0814f0d7a1ab41b284f101c2078ca9b892509ae0a2413f86f306fe0de45228c1b18322b9461e8a3689af0d5427884d703062c721dfd60f0d7a0d943b4879d077e555418683130652078c1eac00526c90efebc1977f06aa16642aa855f0f2e1e743b483652c1e1b04bc1977f07aa0efc6f496830d5a50dc26b86f32799135e07084f10f1e135c9128b59167e2d34068846d10a24d7c36854378aaa583c36086bd0d5a0d9407084ed286e5e0438a84d796de2d0c5ae84d716a1)))) (q (q (ReplayFast.packedGroup 6 0x48960b49218a443088ca72809b032148663a68fbb8f2a08841ab93cf24453c6e1ab8f1a9f67123cb984fa78b124b8ca2395529d8716242764ebf826e2daa75ecebd1d7e3eec1568fa69d7b3af476182a51f653af615982a71d79481611282230b7e5d528d6d447234543e63b0913b06211ba632f86e921f146a634a80c29d773b44bbd8eba90af308465c828f10ad46263859142a30f028c572514f802e002405e51418e16505288ad4591031444e04a9114825731040954ed9a9da3b6415882b31d753b6676c82b51efd43fe0b595c72729437e288850f0619433e01e81cc825704ac2b450c98f2a0d6477295bb054a5002857c0a32cfd23e620088f8a0db0b54a3a502d9f0e0d141c0410189260d5408049dd93ba44f27a2cf351b9e07f47a2401180220d147a54c058612185c60250178ed2057c188936d1c62065a7fcc0552d5a038a7fac35722f53eb60aa95709f171e440aa933a9ee705ac4d54011802232761b78f4a990717248674c75921620840b94c0f981e29342438a48981f124c2448c8c980b07840f18769247926ae3ca972e89af124c4de4101819605ac0c29185052100467b982770702092c1a4823b1f5a04047d484d700223a644d5401180224bb24d5d6c91f16070c15882af205a43dc77244d7aeae3012080c381020226ac63a8c81181e0d3c0ac83fd2d923e8c14b93b6820304046418c0f02b20a5c8d641018702040464e834f06325b22080c4d7225a5da408044d78e86135c7b14fad9ee609dc7d68f4e9fbb05a49eb4fd582022be27d6cf87190e1d847d48e9900221f727d4c15902be065c3b291d921793e3e06b9540990f0d5c1a78c869f0f1d7406b87dc9ee70de47a54c95a2ae49ca642c357201904060808aca974704dc26f4869ad9a21a445447258ae24dcc24393bc820304045794425a4025b2a080cae9020259842b8835102d605545d18183272a1c640978827213a1c9489f9165117610940bc4725acc23252212d5a70ae21e4c40d92a52cba1eac3858521083e46ac647410195d22ac4642872515ca2bcc1a8879302ce15fc0aa93950202060c413812f227e4804319916508065b2c04f828d15ce0cc41a2912b05c62bc438584250f5a58ac2358673083e0e3c2238aec990b059c8de8afa8e4b0d440b387252729303e5738c0f15d224145654c0f981e11746424565891619ec301411f8aca155c05c849d01b6111401f811e9edb10149444f67890e4b7279fd1891b513c6629b94c09e1745e44618e6a9dc70a8c1538f8e9d5b0dbc03e4e59828e53dc1704de9846a4502387c65313762b9417c870e9b5314e43ae92ca9afb0cd432087849a63129497f4cfba10250c2083c05508be041c62f4ca98daa3eb2651c5e500620e5262fc09901c530f62f181fb209530be56186b31579308e02881ed00d529962de8ff48e131c8438449eb81fe4aa24ebc4bf208a10d421785049377076c7088f23045e3c0a4bdc5330a3d250e2c392cc916f17d4108864e903f17d4108864c8e83162c22246d18bf6095c86446038a92152cab3842889e305a4ad443bf86ce066ca8c40e1a9d251bc2918b6e81af13c4070879d0f2e155406b81b3035a1514301876906ca57cc748850b065643fc3a183be8c07035c4a780d70a8a06c40d685c5036613c4070879d0f2e180c3a084d30e3604dc3a3967d0da20db44d2474182d215fc4aa896d12d20d3caf696be8c0705a42bf878f0aaa36a44aa8969069e525cb5f91a912f50ebea6e8ade86730d3c1aa8c22866f50047a740d78f3a1e5c06b834b06fa0de41b7823b04ee004414c91ac85cf0ce47b641c3ad923e2c1518fea81af035c0cac34d02230ddcb5440d78f3a070c06b8111047e06541bf8011066d07261aa834f15a100463ce87692a6e583c30b81e30022058486f41958f3a0e0479f8f2d1e320a6417e825d1e1504460888f4a829f05a42bf95991035044606b827d038606543ce879f06fe068c088840d049a0ebc0a781c904570bdcaaa8fd283931e743cf87970aaa1c2c3a193db09a614bc7fb934b2672050c05f8011024a41c4a60924d03c65e1445b8f6703920b9c641414fa03e068c1d784f101c2027c201881d1146053c3ce87970aaa08ac7fb95550a850ebe29b881e845715fc3cb85630aaa2b9c58f87430cf62c5c8388653065208ac29085ab08860e3c32c84da84574a643ce879f0aaa16b421c8603265e176430b96ec8223035c13e819503460dfc0e1814f09e203840b4879d0f3e1e5c2b18555022216ac40f89430e822b9c58f901f0cf62c5c22590712176096c115800f000e0ebc2de81e32dd9250e7fb93390456096cb4490bb29a9207e2cc875d0f5e56447934741828e0444235874327c20bdc50890bb0896408c69895a319f50ca603f8328822316b497384490a4214d403f8111254e0ca6aaf8de682232c7c58b867b14ca405a06bc1c3032a053c27880e10f3e1e5c2b1855505160894194837f023a068408895dd08921d0406b8a4528ea454c0e68785258a11d206bcca301ae32a23a0c79f044a1e743cb85550e820194572901f0a863ffc4dc8299285e59ca3a0ca4528ea454c0e68785008e4b1440f8c5e865306543a08328903f08841aa8fbe8e831e7c11292bc86532b340eec3551e7d070e0e182770f3e08943ce838106520cda0e1c1c304ee0a0c0ca84f101c2) (q (ReplayFast.packedGroup 6 0x4e141b88065068a051c9c28cdb28f93ad655f95152b76571c61590c92572160c2d88521160e2d9c59e83450c462c6c1a48b6b0e9a3ad45b4857f1c9a3702864c37100ca067c1a2814715b2336e5b590c9163530aea8a95bb2ba654548388583295a571cadd95ed0b6216cc2848499160e0d241a280d72a8230ac5b48b672bce2b62615ccdb185557b61be95baabcf241459655c7aa2a56ecae395d386fa4e12ae3cabf2b8e5454add837d2572574c91e83472602051c23584992bce2d9c59e8b572487188c3579243125d579e75f8eb0aba7571c75a81692ba6589c48091792bc749dc5b555d39a9248646a355c7957e56ec75681692a2a56ec1be808d142255c45b45597ac4e565c98955bb9e961044a7495b506aa51f2adac3772021568e0b4857f2da956663c993d52c4d56467d7866d273d55c63c995678afe589c90b95aaaacb0cc47c3555f8f2a5bec93b55538c460ed43f9554d86ca22aaa99c3231f1d54a61bb9510a48b1244922551986ee22aaa8ac41129d22d8aa88c35720210ca613b8328a9db05acb97547d96c6067c56c4cf39ffe3b847bf82b31196408a673c5710f2651f266dccdb19ce33cc0aa8dc2a9d3158455f4c1186ca0cac60854b586ae4912436c86d2701465ead3907da0fa18fa735ce6b227e48048b283570fdd39ae45e891306ae39aa1dcc5730771463e9ca8793231e589a631d179213a50846315065ae962332791c7571f75319e1a48f4a95e30884791463f82d256aa2b0c63f18ce2d2c70190650b3a0d94909876905d605a44b4896b16ca2da45b38793232e2c6c19194b502be3c841868561051a2844ad39297092622ec4608b0710c2239cb65834304ca57ac13b8af0a96b2b6446693ed86aa493e45d88bd10c244fc8b287eea32f484ca4c8b68a0cb0d947c3876906ca1f743cf96b50d5a0cac748857312d62d94a1a97510a162cf4790848d0b3e185c460919111ce1e1430f86e49d6b1e543c98d489c0715cc2ce8b6516d61e5493b919706ae244c48c815f06c648044618e0301c24a92701d6dd051a4192608cc112059319e31f8e03249e09fcb0786c116ae2c1c1448eb51421318e633941918c5493e2b98b6b28c62d9a701c32b1c06415e47e8b3d16d61e54938835715b2057c1b182892dba284414688df20ae22ea701c36527da3e1c74886c101764b4a31fcb4b0c7e380c927942f8b3a03840b48573165a2d941a78337284a5a945b496d528f22c1aa12c573284a2b62927cb2d16d61c745b34e039c062cb2615c0d71855380e927857316ca50bc7018b690f2651e4583962927ab4f544425479868a51be970946b86ee3d2aa17c34f0eba035ca178b1b2956344c1478ad9160e511e9ca82212a92209a927c573196a0cc45b58b65069e49dc3ca8913227e48048b2950f160e0d147598b692d96462c146870b273a0b8a701c58b0f2e0d1c9274d138b160d2434f9524996b50c45b54885869e543a31fc1690ae616745a58289142218fc0708337254a22ec45e9179227e34444428d132b5609fc65a4d13942216740708573254a22ec84e9395117a44fc0b48b6716d22b641a78793229656ac1b38e03068a4042688d4b51a2650646884885868e221219bcb2d0b3a03842b992a511764274a188b6b272a2c6c5b38ad9069e0c641b383368c7f2d2c1448a110c7e0cc4a23875d04fe45f45838fb31679511e5a58b2d288e2dac431c27f10c518fea18942f16d625a431f54478d2a26faa1bd3951659218e0b4875716d2218c583542fa86250bc58d4c2ba95630aaa18cb2d22aa2c6aa17cb2d16d22dac8b7875d01ae52ac56c540f81ae4e7a3a4c0d10e911a2e34596baa80308a4a5c4f9b83b20c6c7cd50c5a0b62332436c567223515863b4815f0b3652bcb78886d073a158486253cf917a597a978c3230e5e44ec9e751978d622b641b091971176597c27a84f325e24fda9fdce432d5a49229f0d5ab0a96589a82dd05b11754f6e2499666a7af0d9c7c353cf86461d8493a94e70e5e26fc3c283110a725ae470753cd8656057c1b1876106225b748c1816d032e5d74465972aa77b064c28e95e6a76f19f47af52558146390a3f7c1692d9615fc40d92b7080649543f753a982d21e4caeb51f1a75247c269bc6810cfa569469b53ab86c6034a9d4d0b305b94e9e3a68b49167214b431195d308a54c461da836101a24c4293cd27912011f3e1ac87cea50f1ac43598d40a3e34a1cab295292c114016497840123e132ae9d5843925cd32966558ca49dbb380476e82331d813ff657281fb9bce3e240fd901c9fe7390c80f8fdb84663f22664cf0519913b8e7718fdb1ef20ac47f94f7f9ffa3f92771cee31efe0aac8025365800a003c062497d80a218244be53438a0e142430e5295871a4a5299dc38b071a118405d533588c24ccc04e8462a65f0cc49d35321a66a0742976d2cd0bb14b7645c866d0f894b362c487990e4e1f0a94ac38b252a02ea862c53b21894b2e005801d028a5442634c35506ae31a24fec48113f93c1600b8009018932be1598f04974f329c6578ba724e2304a94ac4a908c5420609b92412102222a91ec34706fa48f494a8acf06b25aa2962c223044a003c00b85c70b9a078c14e8308a5530d1c55a52959d5a4a52944c095238949368df87869e47076c791523d86fa0d1c1b796a528f22c9278dc2211e35) (ReplayFast.packedGroup 6 0x1bcc80c53d7814a1594ad453c3a2aa2c72879c55702ca57d2196c7610a66132c19690f32b6d4f063b083270f114d4612f8fc8a693097c7d052ef88c602ea3e3d1230f8e469a95dc8cb287d4a064a481b1297149763b083272251485ebb78b26a3d304bc3859642a3cb42e43514c2b8b0630aa8e8d55b072240528e1c5572385469687381da99f7029467d5191846a382a8acc1370e3645628b3ca071416457e3c89662a2b35c240b94cfb99f605ca250c6430a721282254c4a901b658b289bc47f01ea1abcb3d8808a237162c8d249298b064d42406c48b0a4a01a43138391125220341eb511589324c12878c51f223e5b0263ac0a318ea589a86cceb1026e2c92831c78721b21e2a82bc5790e364564a2f4075a1e201d4b8844dfa826137a802c5ef1c1d214e09b88529fc7035c88d4fad8d8248ca7a4cd9f2dd1318689f920118c11d2623b874886270aec1894f418ed20da49e04ea99d523d0426c8f489e7f00e47f180be887710c421d85688c6f0c9c00586369c070e34a1e4637864e1e1431b863d229246d49a442e5a2ce567a005c1b3001600740d6814505c937e62e48cb49a9346d49cf4d47a7fe0392630d16518c1351638d8fb09a23485c3d34cbd84e20bbc19d4cb58b9a1b2a63bc0db23d131961e7897c896712cc8e64c638e4a2b72630d6cb2d864ada615c4b12c3d0ca620084710afa1ac42c8816924ee1e541944c11819e5c9a5e4c16706c24bba5b4c7950b2240125b3c67325752d8e461966e884b109448949e3a7d64d7c4f14b57aa0605ea59ed1150805210e8af8900907f02a433f8221046e20fc4218861111e4f0c4424b1b8a5641ea0c8c191157d2b6600297168f9f0d8460b4337893e16d2160c35b182d06460c882c1066e16140cf8ad925922d5c19b8ad9250a28440cf930108d64544a568c2b169610045b58b670f2a1f3a56cc337033e4c04235858520de4544a568b65167a2daca5a8b66858306440b4833718562d2c16082891422029456c8b6316ae2c6c2528b6b29be1e541ac8b6726562464416942096c71fd45084b2da8b24a0258dca110b0a30ac3cb8c092e5203940618df88f9f1d3492e42c1866e16146158b4b0afa2b645b282c116ae31ecb998a108583164c200847105822dac3ca86af0f9e0ca64898917110e225cab642c1a42601f4596834d1f5906465b482c116362d8c0c88337033e424c2ab91831a621e449c38c2b16962cf45ab93171659064619b8c2b169606445088791066e067c9c38c2b16962d9c5e48b2d28625a04583834506512f263a6819f270e2cf424283630a9e4b24b828b5683231e440cf857d09fa479425d85570b6a142c0c8819301920d340b48b5708b7164420086b5197a244c22d891696c70cdc16094ad16d52c6e19b82c1295a30ac5a58b6916d65b6c5b242c1866e30ac5a5816916d22b641608b1b16ca24d4ae58a10963730ac5a587932bae13c4583827d14210b065b4816918562d2cb2782c0856f11b415b42c196d22b646158b4b16ca4dcc480909d286e2d9c56c8b6918562d2c5b29373120245e499682c0936f1d744db8c76931f030c72142c1866e30ac5a582c11422263c6a2973318c9263e05284f12b0a3182160cb6b03420b047c7870f86465472160c1a118562dacb078f8f2a820d94a548323068a15543cf8283180a1a9c7d78c7b0b661b2c160811b022a185c387496b814a44da4b4d5130981218e8bc91d0866f2afc5b18c2b169615f419b886312d25a944b58147163632d419593cd06c60df40cd8cf31422418c0528489131d25ae19b8b6310c630ac5a589692d4a2dac2be8a6b17ee284459684891e5525a64b589690afa2b649388b6b24262cb49ca9425213a14a445d8b3d0b4a3cfc2438b6490c7218c5e493d71a2232d25e4c86316362da43c9816918562d2c56c95d724e245bc5838b6b18222cb2431cb6912d625a46158b4b18c62f245b58d11165a32544318b649a23415c7014bc98eba0d9ca558bc92d6a1e7caf985212321318e3c9816918562d2c56c95d724e22c1c5b58c1128f22cb25fbc36325e12fce2348bf18aa6158c3e14bc986620d9c969433798562d2c5b1962917922afc0b48b69066e0a249d88a10866f0cdc7018cb4866f484c19b4bc998562d2c5b1856f2c522fc46318bf517e60a2450884892cde22ec84e8bc90c6a2fda631cbf118562d2c5b19629293e318c1448a112cde22ec8bc8d1098c730ac5a58d470512284424497312cde22ec631947d2eb9318e6318a109a8f30ac5a5856f1a8e518c6a4549f97e258a45b4834705125a94a17c1a31e952fc65b1962901c230ac5a5942f17ea2fc4a4f88bb213a45e45e4927717ed2f26b529213171e4e545e4542f96c658a40708c2b16962d945b4949f117645e4af19213285d5a0e0b495bcacfb1c2c90e5629957e2d8c070967d2c515a063c993d52a3d59f60b48c2b1696593e3c995d704fe2c1ab14cc2b169657ce83d8b64996705543a78cb2abdb1e143ad8746a7f303341da847927f14646198875d2e361e2c3069190abcf15fc38a8dc0aba724048bc9574ab8f059caddd6ff20ce55d2acbc60d0f154bbebb192eeaa2b1abcacb4c2baa2a57b48ff8c2b16c953a60518e14a8fb09fc032522fa326390a864c91b03b53ad61a88cdb844243fa30ac615245d30ae20894e92b765454ae38c2b1d6a))) (q (ReplayFast.packedGroup 6 0x2c6226ec349225a0d64ada44ab869216145928b7d27de5c7c973935b14362de42558b5509ba1fd47218b612b1a4d2a255c4ab09322d1c3558b6089bb137450d445786be41a2229c1671355095ea2c8d5084ab0bb43f9888304aa2c3c57e825703220194a2f852523d9095e29b81672e3e281495a8aff22861c2c46b890b10420e4c5818f192ee62c1427f8b0a84ab14dc22b8191028e243c59193ef026e114c19591430fda0d643a38ee50e020dc475d938504aa095c7aa8b531c0a3bbc2108ee8921f064429b8b69121e281c6a281a1238e52a43b08b17162a02d4914490f921e06426a2c167237a2c4a5b4c16702fe03ac41792b51626450c38588d72bea240222bc1672e3e217450c835928b220641c98b531e325dcc5af845716ed220e4418b2316422da44a5c94b03212da65908b2302ce5c7cadd8a069107220c5b48191121e2dec920889f22f24cb2487d45f0e3613cc4874b69ae3e285c5b48a189107220c9b38b7a9107059c2b2885d0321159641785648fe72c9417688830a6e2dfc3f98a1b03425c7c8e394a90322051c75f95430e363bcc9ec8ee88fe72dfc3f981911d7e35123f9c0eb16fe14dc9ad8b792cc641c478c8b4716c20ed48b78b370ec20cac3c5861f0fe5220e1768b7d16fe220c50d971f03223afcb77488396fe2df438a80eb29ba0644297935b16f2598cb0687c71f62242c4838b47025e220c45a955aa6b75c7c50d852f25ce474c2528b550fea2d82995d6372cf12176a2c9678905f1c6cb84885c89ff20bc357940b272213fc44b891726b5488eaa78b3096d30d84b4044718afa11c45b45209880a5bda47bc915238223da8e7c8651ffd33d635886b519e9462658e8b0906924fbca8593c296af4b34bb542ed85da2d5c56d8b0927860d8c5b9917b869254425abc7a302a22d5c29b83492e1a2b3c9f7950b22ad2d5e3d18b5702a1457e24892429b531c5c311920896af2d5c56f8ae3159e0d243a683572446244c3199241032256d48964b57869259a2176c2ed16120bb45878b5716222b3457e819f22e647b48af819096af2c3c5868b112d0a2bf22b2d1cf16f5122e245856516ad116e29686232bcd114e59a915516450bb622982ed16e62dc458e8adb06ae415c0af83632d0206445b785332dba0a348c48da885db116c5678b251646067c8c183570aae05b48498b2122f60bb4903445b88b62b84571896715be5054385881b120245e493b827f15b9116e0cf918302be0d8c2ab816502da065c849968908b62dec3ca83572656244c319958e88b703240cf90930afe1e44b3d835708b62dd493b891322ca44cc9ee82ed8e160bb40c8445ba12647fc9648b5108b62d72b3dc57f033e1c54b3d9132ad13067c8c1855721262dfc5be960d2cf7242c453958fa48244b40c854b58d9a40824b3c57f0e2a44cc480890b22f2229c99f896724821ac456b81912b1e2b72229c45327872dcc9e18b2e9bbf1c6c6ef445388a6455e5688ae322aa2b3a229c19f2cf609fc22994b516662c4c59a8b31270a49dc8ab8f24a96b067cb3d94b5270a455458f8b23192a2c5a229c45316262cd4b42c3572d031c549034453a2aa2c7c1ab8b23192a45ec9038b1703221c2c95c8453248a2c528bdd17b164559ee5bf8b37164a15fc0b4834f2d7e1c5438d94b522e606429f7d3ef0321481e2bf9206acd3067c7a5566396fe286c5bc84f116a945ae1ae916aaca3180cade43698ed65a5a189c15f06d21da418952958176036c94a9454ac9f3184489562d8e26053ab14c16f0331587e45e913f2c2315cc31f4271844209c2aa9c0072aa558362bf9214abeb2b3c27c8a06abe70f6c32555e3a9322b3aae5d499164956de38583a58282161c1d255a9964e0e44594558b8af215f45a5447788ee490a26fc5270e26137a688c67d1a224bf2aa9c40927590c4e1898f408d5711fcaa946558ca6195480e44538d5611ac2c0852f23460e3c8d391c70b5e282c507852d0c460ed4ac58452a77701a457d534b8a5e16049a580bf26724eea875c1ed21d51fce23f87f29867274c6194ca98bba32a280bc369202d12560158494ab0303f49e547ed8ec21fb21cbc5e1072d37a60428de8a4970b5c925485582162152790c7691e410c062888300a4fb07d4b42511385864672123c247222530f60148c3c9947108465147098eb61c2207dc0fb24f91f5628e87d4aa6b0b24a9a5445aee65112476c02b11d955b602e96688d731af435c86c101761762a0bc10b23010ede1c383b69b4f1044a0b45478af6151a6d2cda71b49540e2bd950287fb06bc1fe50d3a1a61f0298cc46d2631274e3b789d2a5fb15fc97e49c38afe2b749eb8ad485b7448c16d91a681bb008406e89c2aab7188c24893c4a9bf4b8c6e354b5964245545be549f819651f60678c5aa8f30b3ca3c4321a6960c84655547985a23402608c6b5182137463858dd0a87b165c3b5960c8a9310042a453f5844233427eec75d287a1cd4391875d01ae56026d4c57f1fb91e0e616838923961cb42c485330eba4e843cb961127ea1e0c32f914d233a1c242a285d88fd71d74a0787eb1b51440e38591028fd71faca1ec5330e6218f43c154378176165cbb653238a524a922a4c46d264510ae34080a92bae522c2a4842aa86314a456953cf8766060c89f84f5279d50962439650827f14cc39a813ea7d7) (q (ReplayFast.packedGroup 6 0x4f5caeb838f16da180c2508dfe88af284c3c8948b1216223c7388b59114e24048bc80a3267e490435681912916242c41086810afa10acaeb8173071e180c097846b1bfe4f1c298855309cd095e0388b1d14260bb412a845b08ae2cbc9128b6f09fe2dc4a85825689ff115c597832b0ec2059c5b4882f0e16449c0c8445b80e2284c56d845b09fe151c5b88565a79a4f0a2a3c255014601c458e8547032204dc6ef454780e214cc2c393c306c6057cb6e8159257513fe038845b04aa284c0518b1d05da13fc5b8854722b206422a3c58700e22b6c22d853304aa284c0518b7127860d8c0af96dd2e6a053a22dc07116de0c86176874d2dfa0952095c53f103101c61768255045a01c4095858508b648f419085af162e06440548e4301864bac8e88b148643116c91e858502ce08b40a69071140e2c540518e43064206444128579163e05e4248881920324274448849927222c6222dc58502ce243c22d85af0322051c9f7813714d20df490592eb18f64c0423585470aca420433f8b5d11f22d0a2b2cb510e2e4e9a2a3cb4f21022dd227fc37d09fd116e22d8191028e4fbc09b837d1d61116e838814d0b0a08b4297912d23a653041be845b0642390c0518a17141611dc50743218a5e0c8222dc22d142a2d6c05180cd1c8656e4743412b825601c21d7c4a71caa4ed4818412b82ce04ac1d78b230f22151c29b977320e23c642598b1f27ca15921d7c12b045a116c1d7971f126a06440a386a712ce04dc77743af845a0eba22dc5372ee641c478c84b327ca116c2b28a1901ea2d7a2b2c1670f2246f433e96272ace28244848a0f0ec20cac47386af26ee1e2a22dc53709665dcc50a8b7708ae2da48a08b308257059c0958b2316421e4422d8547abae2c5a22dc7911296059c297971f23a6281cab38b1e825735442d78167025615940c8412b8a5e5c7c8e9854720e24b9ca60846b08b603d45af812b16b9116e50b8a1914161d343c8845a8a8f2ddc50a8b7502571c545b4407180e204ac29b91512e1a0df427f8ace825701c40958acf247a59a2095c0710a8e04ac2d78191028e4fbc09b837d14d24c0425386d30d9a45c22d7c22d2e3e44b4b7280c309bf0df4721412b8a8e16142ca822d029a41c42d78191028e4fbc2bc813706fa44f4980850b08d6126426f80a31c0a10f4218837906de338c0c991250ace48fc91d812b1d75137e50b84df141516be838852f25ce5c34a60846b19c5151e2c285470322051c09b898f14d216bc96b8adc8b5f4a142d74a69845a5b940618e04931f151c9f7837d23fe16be9128b748a8f08b4297971f225a5c341be8a0115ba028c8e9898e89bf1d346d440d588ee33e2038c22d0a8e064403880d509be1a9c2d78f5f12cf3b945bb8681169d16be0d0896689bf03541168935075f030cb72834b1c85035629b9071270a5dcc259819f1a222b3c5708add026e1e4463a4071832215e40a3822d0e860ebc2d78ebf0d4e137c591894f164225445678b17163e29a43c8874d0e26149c90380a92b8a37049f3834d1cbe2c5430f86251632056406180d500e22b9a26fc22d0d4e15e409b89c309be3bb4772c67d0cfe2d4a75fc743028e06449c38d4516462c8458b8b15263639f695894d08b5f06441d785790b5e4ae46a88b2316422c7c58a87910e9a1c4c29386231b8135460c88743028e351609b89c31de534468b38a1893871c6c7268b7a89bf2ddc26f8b74875f067c56783af15c116be8e991ff0a42067c567945f15c1151e2c085af22e64c742a3819f08d61264bb98ae115ba2b5c3c895148b5f16bc2a34967833e2b844e18a008a8f5c7cb72912d25ce067c2358ae115aa15fc34085472ca116beb8f852f23a6259c5908acf140e2c7c0cf92b90b5e2c548af8b1899c72b7c569924315ad259e2978581299a2b844b38ade8a7f2244608445782ce4d1422b88190a7e56aa5b4d70925f91fce23c8e7c85db09543f982ed16e5222e116834a9017028c0a748098d02398229ec681139d03d60b380cd01ea20244059399227e14f4ad542ed964a222c1768b7f121f13fc441c37d22a10bb6445853711062c940b3857f05da064475f871b02f6207441188a3121a3c7ca958b4720e22d52441c0a30152286c2598b5485db222c29b8b25045a1604441870b29aa50fc97182ec91172c94445890f0b0a08b4297971f225a286c1be80a31c860c84061488b96fa2c945bf871511061d0c75f81471de5220eb8f935b143634445bc45478d02151a3f9cb2504aa2dcc3f98883032204dc29b8ae3111626aeb868b7e8fe71fcc487c191026e15e45be924102d222a4840882316aa05ec0a680a31435222e2bf8ae3033e5c3c9c2846b16aa02a434095030c06222a441d173033e2b8a3f9d74f15c50bb6a3294771dc5056ea1f943902b65b7212ac2ed04aa220c5b98b1d23121fcc5b8425784ae0642441c25511062c2246bd6c71ffd220e12a888305d91fce1ac87f291072dcc5b78359163a5a045b883492d8e3ffc13b953884af059c12b47f3a0d651646718901055a235a255d45912010956176816702fe09543d1858502a20d24255972109fe2c9450384f901962064743839301ca3c6458b44ffa7de542c26ec7e5239630b43968335233a42eca3244ab8692161425584dd27de2c849968919105a50845038289029a31ec58f8b170652) (ReplayFast.packedGroup 6 0x54b47e4820904f63e84060825f1eed22ce37c83ef0c691e0620d8c0a8bfb22cc2dbc4891a310f962de81e286032a4c544406d9f12379c6cf8da103d207ec0f681f70df23e847ff84c1098a184c1f58301077601b428f43d98daa3b1a10bc6d30df21bcc80e9021079a3b1a027cf891bce367c6d0846b0f024054022804f03d207ec0f681f70b6e0f941ec8fa11ffe53f4309830121b601b61819550809f011423585e71bce00a4788883910761fec3f8886b11da013c2de85f30bfa407481183cf0db649f4036806b1f423ffc026821703c5013e0228de726f6431c1e3853100d6013402780511d0e3e8487d916913d523b60758489092654b44ed86868f033e242f38de70052367c6d083cb083623b4605887703d207ec0f681f711ba20e47d08fff0f0206fc309902106021bc484581e305fa0184a399464815702ac24480b098473e247218de7004a17e41c483c712f2308c079901907b60f842f1901c92f33e246f3822d045e16e47e490210cca3034984910f1d0e1b4c80e81fb0bc6181cb4389790c5d308e7218eef1f12009405588030cde1fe461e901d21fa3a1c87d8c231f4143f637a93091f923e24721968704ce07a40f681f720423e847ff90c10c1a16e40d78f151e3a43f2856c0870cb63b84343802d2159055e0f78ccd02ae4d02846cf89046a379c01283c719c61674846901907c240740fd8c3d107220147fd8e8710aa408436a8e16a11b3e2411a85e71bce00946cf8da101e6107c35b80b32042200c337904b03d207ec0f688f90be61bc4860860d1f420c043bf908ca22317ec12794c6a203328c43b88dd0bca338c2ce8e231952021481088551d0d42ae11c9332a15303bc25e43079b3e36841308fa104ca082485e8fbd20220c1c88f4f5190aa3d0c7a84e23806242a41ca4dab849e3bbc6f3838f078e40641fb8c890dea0844b7385e92a764444397902287b7338c2ce83db203a30f441c88051ff63a1c42a8c0d1e9640847e48cbb86ee46221edc6f71dde338c2ce8d9f1b4217bc9848fc9197602ac401866f1c4607a40f681f71f423ffc880861306021dfc1ed4cbb81d603b42608e8708be43ec8b84c8981e610747164a7d9f12379c0188421194608d4605887903f607b44038fa11ff643ec7434a7787920e5210ac60d042a4aba4edc65b1f9122ce99f848714f912f61e484bc8d6f02cc85587808c6b046c26244bd883a1784716444f8da6379c671859d14ee406437c86f3203a408431a844f097a03ac140828702163a1c0428683202a42cc8e846838bba1084aea46358cae407430385dd1bce338c341901521663e240fd82351e223864418883b0ade22cc43586b70c6a18b2341c6570c0e17740128421079a59b44ed886f10ee22c445988dd11aa1adc341862f0c561d342b881fd0e1a4efa53bc0f3083e36ac53b8281050e32ec644823504663e247e490b3216240547d085e503ea07c40ec8e2d203a3ffc68480832dce0c9cafd4dab883e03cc3698025079e0f2c80e90150de242cc8108f890cae08d42f38daa9ddf021c0428eef1f914d162ce84c5203203cc20f933f9512123453b531b879e0f2c80e85b720294bae08b8f4aa577107c20e901f2e8e4052942c6f5203949161339020a48704747a5523b814e2f82906d1bd083a407cb029014a3bb289c1c88a10a3a33e2411a8ffca38f09947e451bd883e108480c83e3202946467e4918984ca40428b8d5c12041459e6f38f8903f607b42f78e0f1f4145661b983772dda00428a0d01511da4062842cfc9041e082412d8fa118fe420612f8e86a0d309ac8084ffb810a03b40554fb184d23a1a7bdc2fd28c93dde0488e869ea34d247434eef981a3a1a774c03d02053b9622f8d649dbb08845594ce399c659a45604ebf9f4209b48104e5f8b0a549219bc535066d2fbe3588bee8433120c543421783d2086410b820d040e40746f38f891f42178c7118157199938ce56980691595384e8428a009c1b099c7e44e05819603445154dff97162e241c88b8e9bbf099c7434bef97fa1acc5f74dc9a48a2ae26d4c22f1c8535467a18fa09a7750445c64beb97d605ac7454d11aafe4dca671caaf2a323d2a63ac3231ffd2d662bd964694d3082c7d049b58d6228d24c7c6b11591252e4a58bb117c21a045fd494b921e054433f8be4921f19f4a0348f99ffe3e24b7681f71e86379a454c67d0d0234ea447c1db1b91218e05180a9151920be6fd8e0d09b2384a38ac5c10b9a1a8a301c74d0f2226d22d7d1e7088e110c2ae8f768a9715e490688a91146208c483817b0a9655e2255c4ab26e5122e2bf867b014a122a212d27306a610922b2d27306a6593a2a3c57f2e0513fe7a391911df5137e7198f7b046a3fea176c0391ea1095699c934c80e301c412a8b1c84af08b491e834a84ab095c03882ed04aa4f0c9128b6f09be0a0c9128b6f0ec20cac1168af3036e3e24a3a8ce522a607347978789008e010c2998edd026e064226fc795278608b41a5837d05124f345b68c6915b65be48ee44a18cfa1e44190c3210f55116e2e0973a88af56d47a5432190c6240212bc07104aa08b450980a304ae030c190817f03463852190c255045a095c06180711426028c56d845709be0c842b28b6e88af01c412b8b4d163a0bb412a8b710f22115c5b78a132916242c4478e7116b21a042be80a30856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9484581f71ffe0bfc137901081df53c480a40c584da3a1a05fc0fb1d0d02b601e8059040601da04bc3ef012d02ae01280852d0e561c056404fa0ee1b2a01fd4e51d0d00c6b4e8e8f2c360f62013c027009e4444013804f017e390c7778f89018a40640de803f01564074018822f1f92303474380ef215240542fc85b9204241d422892eb145500c601f80c5203206f41e38f89004e013c05f8e431dde338c0188bad03ca0eec244920d090e4054510839f176204142dc88e08157031480c81bd078e3e24013804f017e390c77786f50bde240c98490151f9208bc0f2403f818a40640de83c71f12009c02780bf1c8600bc7778ce31b3e3684116823f01563f24401866f03ca4054481803f07ce40742f18ddd03d207bc7d08f432042099c7438105217a015c88f41e58bda107471141bd804e013c05f8e4319c65d1c95d901517a612341e4928517c103167c48027009e02fc7218ce30b3a11ac37b811b0c6a13041ee80c50d4e06f45178a29144208bc7e48c0d261217dc91c8a111c92230447394ff0d5a2fca0dec0270dee3e2406286a7009e338c2ce863507c6405405f8e43037a08bc0538fc9261217dc91c902316963d2c26c8ee1007639644e094ca837b03140278ce30b3a009c37b863507da0f7408d84c108d619cc5d88bad037a1ab43718b6311d506f63539021037a11a420585530ac6441c35241bd981a0c1c7e440c5809e338c2ce80270dee18d41f6823f1f923d4481083071bbd02fe12981e4809f009c6f380c50bf6093c2dc9021037a390c10b9019267602fc6d590151eaa4294298821103fe0fec7d083bd04c2013c3328fc8842f009c06285fb049e1bdca9d86a50cc2090c921821684873d548f992e2842f009c37b80c50bf6093c2dc8ce30b3a085ca9d8a65042a40849c6850924d6090c13c89b5145d09e601380c5037a390c2fd824f0b7240840538be10d622f9a121c0c5004e17ec12785b920422ec43588bb4842b1e8c10888b72dce207c0e890a5078e0a843b7872f008e405481186d71dc106f62fd824f0b72090c02181cb1f9209240ff8f9f1d0d03166f3802719c63e240de9019018a390c7778215203a09e41e38c23202a17b464442159bce06f480c80c51c8603cc0138eef1f120f3c25e8215202a17e44bc42798dea17bc70793090bfa3e847e482612042467c13c90d6818b06f40138253018603fc743827b050e0fdc02285f9018a16e404a89da850f3a1c80c802719c61bd48cf902120ea11445ef848717d109ee0138253018606f480c8de719c64c6c5e9848717b21bd414381fb173506f66f38f890052009c37b80c11c86085c1e38c23202a17b41ed822d045e25e43ac8fc90bee17bc6069023203a07ec74396870fee1ff4419887110d65aac2f581bd072e0a8438b94651ffe3b84318904d05fa18247d04217804e1bdc671859d2486131210ac0291ed230f2060c11504a6030a05fd0b3202a10741e58bd2809f17ec0d692ed0d5100c65d6846f175d009e0139019009e390c80f841f1575009e0278e43203e338c2ce8027023622cc80e85dd017e3e241078dd9202a00c4210899700fe0f1c651910110ee08b411988d5298e3f242ff90b120461f047d08be50c12243c33b862b0e1a22c205fcce30b3a009c459901d009e390c80f8235017e0f1c8de83e32202405205fc59d1166407408d846b0c6a1b4c3799021017e07a403f40bf8c0e195c11a81a50bba018c9a08e171c325a4c418883b0a5240543f8886b296200fc98386850c5a22fc811887f0e1a0f4c1c285ba804f490c05f804f1c86379c012901f042a0f1c0138e8701da24845148421202a0f8480e80c103d207f485290bb1ffe08b411c82d3057a3fec7e48ee11fca1ffc091833c8183177407680252d0e287c3fb81ff10023e847fd867f12f9009e05f8de719c6167442a90210182407401381fd03ea3ffc7d0956d21624642013cce30b3a215481080c1203a181c80f85dd042a0f1c05f8de7009e390c1ec88cf11a2235441e88710ff6328c80a86010096085c11681d503a207fc1068fa11ffe0144780802705de3b841638fe4842f407c060901d19c6167442a90210daa02fc10b8bb1174208e40ff95ee842f09fc57281ff1e963e841bb9068842b013c721901f19c6167422784c48183379c0278e43203e338c37c934507c240542108aba817f013c7218de7203e338c05f844f24864d1205fc04f1c86407c1e3908d14fa405204bc6ef0429013e80f8ce3012e045407f810f20323a1c6f3804f0486093412c8fc9203a0f3c12f8fa103fe429480a83f708362f4a027cde71f12013c11682311f92025485180c52042011424a9014812f407c671859d018608f41268fc91f1201b463f8039210a02fc79f80970182406410b827b203a07bc6a88a9284f74064671890307be4054231841b17be11f45144217943e12245ce40c184f60302036c0c3049a08f47e4822d0b3a379c027901900da085c743826308ad085e061822d049a3e24788883b10d6179c11e8fc9289a215480a9021042e09842628fa1078e43ec1ec901c9527491474349db9c1a4082476c2ff202109ee459901d03de49b47d040c18072043ca968fc90462179c459901d01820f1c1f190151ea206ec810883b10d60f62060c039021e54b47e48635018253ec03d8e8700b24d22060c039021e) (ReplayFast.packedGroup 6 0x8d420893411072201414380b11f92020c36740018bba10440de8fc90352196c0008f890086093402681e92a7a07348529023202a0e0c0298de71e863e84304826e80a707d40fe8fa11ffe080415e8542809b00047c4824d037a3f240268de71e863e8412f80be809b00047c4824d008610440198fa1037a3f2412f82491d0d00ce031861703fe38c40f190a51d0e013480a969d1d1e00ac43c87fd00d603ac07893eb051500060de8fc90cb6104411880531bce3d0c7d081ef1e863e8430481bd1f9208c432d85dd04be3a1c02a89eb08be406436d868711b2236c41e866f11a6458c0dc862d000200cc96d8ee106325b847ff40538bba104461e8839107621dc3f88e8f0d0e405436d84392031000e80f80ef004e1bc430681a71f420bfc72180b3000622dc04b80ef03d217d41cc8fc90c1a1bc445b83c7103e009c208802503e20e147ff8803214e328c80a83312175000e05981e901de069c7d082ff0de23e240f68de700063f2412d825f1d0e04141454003834e3e840598f8903da379c01380ef05fe390c017901f046a23e40f4860d0de210446b280991d0e41dc02980850c9e02c42f988030006405204ccd65080a447408280551dca026406f844906fe4dd2059c02701de069c7d082ff1c861834378901f01663e242fa8211116e0e647e48307012f379c04b83e9088d0c1e013841100a20094183880307090e6611c866b26410e16043823301610c1e1e390a70ff2328c44e901507c24062059c02701de069c7d082ff1c861834378901f082208d401793411072201414380b301623f240428d651d0e117c4a19019088e03cc4f08de6800700dc00142ff837a0bf67e4827b9e96090e1bb820384ba40420dec66b0819069e077860d0de2009c6cf8da104163f3c0f1806100be44142df85f52a461b2c3b484051c4243c41f588f9156103be81081a701de3e841368e87181a57ba099c6071bce104421e843f20324054b4e86d90bc2551474740ef826640740d380ef2222379c1278027082207fc0e590a51c864054b4e8eef0bc238b464480eb20321bdc14540ef834e40840138f8901de04cc80e81bd1f42080c7438c0d1f9208bc721843d087e06fc80c901510ee1b641e488d51999080e0de8ebe837f178c208843d087e406480a803714ed06f68108133203a181c7c485e301de069c0138411037a3f241178e43087a10fc80c90150db200dc1e4839510ee2354133862f1d0e090c0fd41bd9192069a0d2d01d004e10446f381fb01da02ac1e7969d086e4062099c1a7026657bc0d381331f42408460680c48267408487d8e870243232470640ef9f12069c0138411024240742f181331f9206947d081ef01de390c143948d1bb903be208843d087e03bc80c41a5834e05246f39021037a082457281f91ffe099c743826511da3ef20a4c027082230f441c880510ee0a1c747814882673e2409081bd034e40846068e8702665af20a4d015087e390a099cf89203a178c0138411045242d4721800f000e005c041802f0162200c337904b2b5e07a40fc82a103be3ffc17e81432d3d04860908fc92bde085c8104121834e40846068e8704065674b5e4003a14e19bc0d283830bda0e6400181bf09a6048409982a102923b82101c1a71f1206f46068e872042379c10181ed11923e82101cae504da29a20dec1a72042009c208822d04a608fc7218fc9050e200c33782672bde0994743901121f640742f18ddd03f20dcc7ff41a7a042407c0d381bd04063f241198e4324da57ba101c22d0406531c85885bf1f4243bc062426f83e63ffc93382bd04f63b82101d01f1f1208d41378e42837b069c1169021203e195c01384111bce06f41018fc9035208cc721804304b240742ee860705fe4054b4e8031005622c40f481fd2a7a07347ff9023057a1bf47f242ffa14a07fcae04203a162080a0ded01f034e3e241188fc9046a08b491740319bce00c480a41a7a042407c0138411034e407465488db214e06f417f8de7060e3e84af7820f261608e42ff860115ca408c80a81f321963ffc9338ee0860f00f410790b11f92099cb6f8e8685ff06f48108027082232a446e880511b6429c747901505fe3e8413695ef1d0e08e4a7242ff804e10440ff90b1214a3f241268e43010e009405841bda042009c2088ca911ba201446d866f1f1230f46f381bd1f92099c74382871c86090cae04287805e4382121c20900aa27acb0994fa837b009c2088ca911b619bc7c48c3d1bce237440286d50cae06f47d081ef268209b47218e87047a03ea0decf89187a379c01384110412445c7cc840d1c8600bc70c95af016207e40428fff1d0e0bf4b70969e834f407c81081bd0bea08440d38de726163f247cb95c0834f40840138411048608442fa8657216208e47d081d122a62b9485281a70c16011c0f890151dc23ffc1c185e505aa0af4811827b9fca432c37e945a837b408412180272042407c0de8de72b3a3e84062821b020a015462f961300fd09be0878039211d06f67c49021037a390c13c826f1f4109e6135845684df3e2401485e7004e10446cf8da121f6082c3098e8703c6422c7fd808501da018402f88031a861adc337901926821be40fb91051ffe17c47bd41bda04206f4121cfc92bde085e87d8dde837b08f40de82039f420796136803e837b08f487d820b1d0e)) (q (ReplayFast.packedGroup 6 0x406204bc2ef14c5021629489fc80a302140769687015e0f1c20884c48097093491f402f845a02f2012c02f0006407c72181f10096009402881031f1209f457290a5012e08cc0548fc904be041c33e8c91193e111c358849d2969041e721800304fa2b940548c8d2486111a081c23504fa2b92028c02503e200bc7218fa1203e000c081802500961dbc0f88003005e390c7d0901f1b3e3e2411a934115ca20dc12d885f22b20044808837f1ffe09ac1789021063e09a433582a105620abc15193ef1d0e068c7c390231dc23f94299818b0d921b34a1e82ca804b0a2402581f1005e390c80f82871f12009413f83850405012e0f8802f009601440838e43203e09f41cc8ae4820f390c7d0901f0006040e08182391f92090c008410395ca429405180a9149a292433e80c5246e2942028c1f1005e390c80f8f89046a2b9413e8fa103e200bc721901f1f1208d4572825b268220c441e883910ee012c0288de722b20044808826b204209a474381072032107c0819355181e322a028cae51f12179c7d0805122b20044808837f1ffe09ac178902121d64b6c1348605203a3a1c3268ee50be64502025c289203e00bc72181f1050e3e2400182ff004a0c1c4328fff257e17fc13f94c6804b1b4c7218fa1203e000c6f38025009640742ee827f15ca4294051969d12f9012e72186f905fa406402580f3202a111c32342ff949e09fc8c342fd8bea09fc0e84287846a09fc57241f19f420bfc143886503e2379c101823905f90e1619890ce85ff0e547d081f11bce0a1c1c285f500ae0bfa1ccc233236e3f221cac2871f4207c46f38307070b40740f991ce860f1bc42fa82ffa61657ba0f8c1f1239d097e3ae827d2de5080ea6390610bfe1e120f7cea9032107b69c58f86818b15549b740978f821cbc6e6402f805e025c0de8fa12042031411e828a812f025c7d08fc901fe420204bc02f1f423f24145824d22b2080a017c02f037a3e848108097018b03fc0624097837a408480f8095047a030c91f80bd08223e2402280390bce40546f381ed0062407437c9019092a00fa017c02f049a010c12480971f4100beaf786f10de6407c7d08fc91f12407480c823103de00040178ae504be4054140944d1d0d0a1e43296ec84df017c88242538f1614e403f42159e86583c7cc41bf837e185c7188fcf03c60d943b480610fba158c33389cc8403199c36441bf8c1a1b3436495230cd24c9c86141bb8922345a0dcc4051c41069e1bb9600831f069c0c7410f821e01fa0d3c1a71cde097473941a784d2098c7c841a5834a3dc41528eb6834b0a8c1578ec8831f39ec7ce825f1f7d052685e95050b7a0742082c1e103be16f400281d081f73a046f882351cd903be11a8e3681bf19b43ed40bf8cda1f7a059c4cb12f502c629791f08157032c71940998e46449a045d0dd039a074419887330f0901ae116822480af17d486040538ec20c9c8be404f93be169a01ec03d24c5013688a8507298100de28385090c3a50a2019cd9b1b2e13646b8402f87921e02013c5e7106a3c42001c0ef00061bb432f802f2222093c2fd8de70d4600dc80e802703d207d40e88fa1000a3c3a013c027082203bc001802f049e44446f386ed0bf6197c3518037203a00cc7d094e105f900de3068214805f03bc00186ed004e10446cf8da11f1200bc0f488f9009a379c7a18fa103de40742f7851321ae26bc1e383f107d21dfc80a851f00a600dc2f683951f9221e4403804f1c8608bc143404f8072043c02b404d9f12197c376806303da07ec8b38fa10c1a43ec027402f9f12000c0778027082201346f380531f9201ac721802f045e0a1c401866f209606ec2f19015203a086c1f490d680d73d0c7d0908104a603ea029d4e100050136031804d1f420bf400180ef004e367c6d081b1047e303411490b5013a3a1c721801b013606942f7860d14ce177a026cf890052018c0778003004e185cb0e8405009a38840f1820b040e40747ff88c91f9205241178e43037e21dc41c96ab0bd60abc15190231dc243dc7f2404d800603bc30b961d0dda009c21e86eb092e390c74390050349000e07780270822407c001901d0bba0004721804d00a607a40458de71e863e840f98fff00d6406422386db0c0242949859559045a42b47e4406b81de022c6f38f431f42013402981e900d5025e9a88e868117014c0f4804d01de000c80e81f503fa3e847ff8e3121620804743807b9f920156131901080a7013401380ef203e000c80e80010bba10440298de71e86083c01e8fa10c12022c80c84470db61804852930b045a3f2432d825f0d0e3a1c46d810500aa234c03d83c70c5d022e7a18fa1041e01ae08d86f300d63a1c9a8808384720a2a035c11b08be3fe2029c02701de407c001901d0002390c2ee802500a63e8403590190db603cc632406b80a63e84077804d00d63a1c12f8fc904723eba035c0ef0de6009c80f8003203a00047218025009a10446cf8da1282e3dd48558fc9070a200c8538e8f04ba4054808842f086a063c3eb856880a7009c077901f000640740008e43004a01342ee841103fe00cc7188fcf216208b47438fc9011603b47fd865b0d0602ac4039015078e0f3c3f890bb102e4064343925d0c46490c527404d800640740778f89009a07ec0f78d50809b009c077901f000640740008e43005e) (q (ReplayFast.packedGroup 6 0x591a099c35916f9048616782c30619042635989f8820b1a4447240ff8d5e11fc98940f38cf62d62078c5c70b921e8205bc409016e30aa074d51f256639c2048cb4716222dac73e951e80f715ec5a540518aee55e2027ca1700d22d0a014c5770e26149c87240038006389c0788dee800703b40798e748003379c000810900060a2437686f7050a1bd413f9021203240741e7804f15ca00a460680e91f923e2411781331c8500a68108e8701e21144014404f8002000c37a901d04fe0a140848de703f607f46728c75020900a652392331495000e0848001000653847e480291c6243ec07490211f1207ec02782390515013e07f827d1c8608bc5724029800253847e48e87248a000c08480010cbe58cc101807a800704246f38001005230347e48003009e408465d8f4a809f09dc14180010cbe1bac0be8243048a4064909876901e6176c35187dd1c86035c048934d2a19000e0008029181a3f24064810903fe3e24105901d04ee0a0c0f48003009e40840c58e43045e297452d86d90d62099453090111b5a0d9c51b404f805204241038fff0416407413b82831bce000432f86eb02fa090c80c9213079e176c3518785257e17e41fb8a7e80533a1c08480010052048481040299d0e0424105901d03fe3e242f18277050607a46f380010cbe185c12186cb009e3f2401481490372098cb6781e6805300a400080c11c8608bc6ee8839100a1fec0284217849e0a2a060c43d0181062e00081338266030a084c109000230340c58fc8829340646f380010b72030c2fc8e43202a0fdca8441099f423a1c00094e126a103a60ff90bd0c36171c2fd824f03a2001c718805d01d21a8c35482890dee4c1407140e983fe093c6728105064642f430c85fb03a24b1c02380070396429487d805d042e03a414486f70d2a052407183f725ee057c35f853b0aba43c2074c28b14ca042488d975d01d1091632f86170d920d940be42438cbe442a02ccfa50c3201647c28f990656094a10dc5bd043508f61808a9c8437171c35441af8c9e14e40d74217a5864cbc6e642058cca09142fd93208407185c8688fce83f300ac1cb41efa29e05c20f2cfc11d8213647e341afa28a49320abc38b071a4bba083c0a30207380471c84d91c8101b639090d280ab17dcb5b403f9f0638ec1178fc280633e047df822f1c6d009eb9f8e0a804b051c0f74001804a00048588f890002009401880270c2e09dc142804f2239009e012820b203a07a4000901f2042195c36a802704ee0a0c0364031804a0004b19802500023e2480f80032042195c10d8055007e407436a810319361ad464980311c8608d470c8ae5014a09f45264031847a00c4a20809d022a1192081c27f05122b94036c03100bd00fe0128001203e36846cf90fb2b3a422c7438de7007e07c42df81e5081a09f40818e42807f09fc01f8ae500bf08d4721403d840a080a000c001001f003c3698fc9203e36846cf802503fe00f481086171e8638c46f3820303c63a1c80e81af00be2b9400882632b69017e0fe91ce807b07fc3698da11b3e1b54101901c80033e2400786d3203e009400081e90416082480e8de70daa1b6c810901904ee0a0c0838e4302063a1c22f94ce80033f2480f8f890462009401e8ae50022096c13e95b5238e408430b815703c640740008ad880ab3e240fc8024807b3f24012803d204238c447c80551d0d00f67e4901f001e009436a82172039003e012800f03fe003c80f8fc90cb600947c48231004f07a4001820904ee0a0c1428de714ba009c2089194801f017c7e4901f1b42367c012800f00da185c7a18e3103c607846f382031d0e001480e81af048609f41268e4301da293401e82632d8d090e57281cd064600f20d7c22d0466390c000936480db009480f8fc900be003c810806d0486219401ecda11b3e3ffc0d7827d040640740fe803d1bcd080e2fa81bf83e2422a0d7cfff258640740fe8de7298e080c2ff92bf19a501b6810901f1f9208b41198e43008609246ef400f8cb609fc14490a5258606bc0079015203a379c721966d0bca08cc210887280bf3f2480f8f89046236846cf802504be408430b8f431c62078c0f0805f04d201b447c81fb06560c0c3c681be80db3f2480f8f890462097c81080251e8609a46f3865b15ca325c013825b04fa01b2134c6f104fe3ff212fd01f046200940fc824395ca08e665d801083f3473c0fb81f9203a3e5c6f340559e2a0152036c41100d9086eb19960f118907c63098f8500c209ba0f2c5bd0b7e420c0f141af83fe531c2de8fa4801f012c6d1800f07c9055e12c820b21f6184c0d786f11dfe3f3c7c28161000a005403081bf022a2b640ab876928120d943ee92570be2157c06b83eb2a8e1e3490e925d29ed055ea9186cd20ee430a01fc20b05123e1401cc0051e6100967d0901f004a00fc80e818b1f9200e436a902123763a1c1348456807307a413b82830062390c14280391f12055c85582792041055e743826d1f5e408201cc003046a4d040ab8ccf14ba20ec1e3848f014a1fc480c8f4b1952130cada902108be3ec2018c5dd2242030c84790210822011401c8030831709ec7d041078002030a01fc025050609dc1428fa1203e07a4108821b1f12379c13d8fc9020e390c081803e820f44840f2902082074d0441c87fb100a08d40148de900a2) (ReplayFast.packedGroup 6 0x14dcb86819f270e0eea1e5c73507960f3a1e4c16702f22064411909d121a41441e443cf8e6a14dc095858128f2491c274878487974b9ca3c94d507c21e121e4c0f316610eee353894b1ebd0e7e385877c872b15ec1ca43978af65b6421142f9911239c2135c53728f21cd4955937e8123029c404407b8b3a01ec135807b0b3a02440384245815214f2048c2f9025601ec122971f01220d145bd8793072e0644ac5839108562c321cbc89916850c1e280888485f304ac0488b50848b01ec2ce826b012209145548091048a2aac3c8812b151601ec2ce8071068a3bac52f423788da0e4426997231dce1ab48ad92df0df5024603d859d00e20d1c2ce807b00e204ac1838237068a2dfcb8f8899012108de183859d00f601c4095834511325c7c0c8958b0a4e0e7c3c886032af2242442082890506569417c8d370152088411b43078b3a01ec038824502560d141838aad14c24ea45474307825601ec2ce8071068a030c1228397077628448969479033e286418380a910ba28da1ddc07b025609142ce8071072e15f41a2839f0f2255e4485882107750ef635380c3140a259cb728e6087775a0c502439f80f61d342ce8071068a5bf40a84397951a3fd4508912d033e217451e407b80f62b121cac3910a4a1c6ca0984da80f70914095807b06fa4aa489681910b0a41bc4ff920b0e2e2aec55c9231158501ee122807b2e3e27fa03dc07b048a04ac4ff8ac911320e5c563407b848a27fc09584fd1132067c8968191158e01ec1ca43998f264de4a68439783221c4c293807b226624044859179114e136caba8dfe872b1c4c55d839517ba462c9589592872b1c4c8998901121645e445394d117aa0a244978bd8863f5b9470a4307825638d4183814e848b090c1224307a5ce1c2c3b894d51a024ba472e4245863e1674038831f02560914075834501862d440528e15060e0c7c0958245068a2d449d48064870b3ac47a98f62863f09145624307848a2b140c8812b01d60c1c0a38b7b06920df40618151247a28c409b8dfa860f0d1c5bd4303868e2ffa17ed387094a313c3fa8d20848b0bf412287a3069216141be913d260205440c8906f0a4211ac91e80a70e2e59fc143cab90722273c9f4867f157a5254561424585fa09140c880eb02561674038834501860c0c5bf8713050e2c42181c12b01d609142ce8071068a030c17e80a50322562c181812b01d616740388345018638540cf83710372392a122cac903220bf42ba8307158e1e443898244860f0bf41838ac70e26524c0cf8aae860f15d4075812b068a030c56383038f221c4c3d4890b114e5344143806523d90a1e09580a7050d0bfe353894b1cc10bf60958b5505961674038812b068a1d34b7e8b02859704ac55d42878d023994730953f221909ee4a586a72b1109b60b38c1126be12da095c14d0255097eaed844884731d7429b946705a21e2a095c583025614dc1be85b083d344fc449418b998232c495a8b0e82f751e489541338b3a01c2095c12b0b0612641be85b28257160c838825f03162d745a18a17025652b456f816702660df43cb807d13ba47fc3ec93f8826752b456f816708f22dec2bf813301ae2c84aa093f92caa2ccc3b1819102aa3fdcbac940a82670d1458692fd103242749c793950ed22cca095d07116862df40998b7b068e0d241be8b21161a44b40b480a3032215e409b812b02f504ce2ce807116fa1e442bf9071168611e41a28b0d026647fca8a8b748267067c31f8adf026644fc0668892831707a412f826d295a28045079071141608e40c58a1484db286c13d8a1904da0644896819f10ba280213dc59d04d509b62bc8a1b20e2282c2968713240e180c3118a1506b247fc0cf8a0083d307a4121c37d225907a612f9071032241540f494ad0486035c0a3954104da1e8c38987431de604dc58c8acf162a32cc589426d84da09e693f87431646548410381371dad090e0f494ad04be06442bc9071068e0d140c48713047209ec7b1880b266e2c2ca508b0084730df48ff4189968a2d7c570815108f2062431f8b3510321da49c741e984be1674038825f032215e48388347068a07a411c871304862b5c5b08b691609090e838857904721c4c143827b04f22b741218ae284f3059c0668278850f47fc13dc80b00c908e65bf8b4516be054457081b902d211e40519639243507a60c8858320e2067c8ff85b127ca142c11c8713050e09ec59d8b61160a07a45ad4287869a481c5bc95a3162109ee0c88713033e064c0cb8165019209e613c827b0c463d6c99b8f6284f72de458580a30a8d09e65a38b41226e47b211ccb7f16ee08e45a2426f81465612136c34902a242bc91e426b868e01c2134c34500e1097e8388ab9158a27fc55e825f159209a43558ac284d32af44ff94ad155e03348388ab908f247fc258837101ca0d54744425fa0e22ae423c8ac522be2b0c8ff84b1033e0dc48138359155d01ee2bb807a84a71e541a04245aba61ea2121c5770f22149c02886031202188c8bc9357265a311a082d6e51c2103fe07f86af020908e68af8b5e840f2c8c18c8b3483d3188c0f4409196fa02445aa4203aabe2c320fdc1692ae1016e02d816283d319f42bb89392c2906e61ac8ae0826704cc56f418b8c4657820bec7910b2215fc0b49273122644fc8b2888708062d9cb2341499086)))) (q (q (ReplayFast.packedGroup 6 0x3cc0668091014a03ac084859d06fa44b40c8839100e20dec03d40cd81221674038809102e6059c09580cd04f60d145a98791169e559c5814173819a03ac048827b002204ac2ce8c5718a601c41a286a7018630649b0867d1cc103ce0668091021209ec008832902e6059c1c98823121a2d140798b4082e715f462493d7189903360758091021201ec06680a502e607a48968d3103220e4417c81670fea24441358b18877b01ec8968191072204241bdc12b06620d141e980c31ca10be604880cd02e607a48968191072202940758109002233ec09b8acf04d744b403d812b06620d141e9961883d302440f48167165a03320f4c1730122033413d801100f61674570826b090a134c67d8391026e2b3c1a280652d064da42134173819a0244084807b03d234c40b987f5167505ce03d81e9225a06442638d3101220334052857d0212164413d8011189a311c20082f9184a04dc0b942f9880209ec0848011189a44b40c884c7012215f42c8834523da0f7c17c41e981221674038837106f6024406680a50afa03ac084859104f6004403d812b068a0f2c061819107a6131c5698b450fea100c1ac8b3b1032391425283df0826391a066c09104f6004403d812b06520df489681910a4a03340f4839582ce2d4c9538b1683d334c462b8c2718a21c6c09b8f1f0a7e227a066c09100f60df497f846b1a6209ec0958345072a2d4c5a48b03019a0d640f492fc872b04ac0088ad484d706441358070865304240958b3884f7220c03d40918212004403d812b012209ec1be92ff225a45440c883bd07920ca41ca812b00f60044084809104f60df497f9151077a0f24896819107220cc41a283d30d4e252c81b43c988d6289c5ed8bd9094e1e4407984fb17a90e561e484a7072a2efca168bbc87930e5451143bda5fe11ac8a88bd317162f945148791094e4c445ef427b812201ec49a89fe812304241be912d03220b2c1e4827b05960ef404843c980f60df419443bd825601ec1be801115760ef45578d3113c62af21dec10915710ca68a88ac6812301ec1be912d03224544075810902560cc41a283d301860242134c39106b23912084c07b0256167444c810906520f241be915104d20ef21e4c329113227fa194c3db06520f9427883db07ca0f2419b810907d21fd45ad43e98212004456e43e586520f6c44c801102561674038834516062b54b728b3c87930f6c194857f0212004403d837b06e20f949eb80a50afe2b740b387f507920e4c5ad87612e5a206483c92fb1c624274064913906210f96194879107b60424008807b0256167456a8b4f02ce01c4ab3834507960192194c3db0212004403d812b06fa454419b83e506521f3c008837d00f6454457043e5a2a22d4a1edc2cb07b604240088aaf09562b0a1edc1090b22004403d812b15760df497f912d2126454419b846b032215ac5ca8bfb17da131c20080cd0d5e214444b879502d615321ecd2e7032105ce0b983df10310ca669f87f518d9042603d938706f65112008c07b0a6e067cb86912d0322004419483d9113213f4a408b7f168e2d840848b7887b30f6c1948011033e01ec89681912e1e11ac29b83e507b259c41f483eb14362d1c5928b79014a1c6c33d89ce87d70fa41ec819f00f614dcb3883e507b60ca4008912d2e1a04ac198834507a6030c3538cd51436550c0528e4e87b30f941ed8329002201ec0cf912d03225c3c2358537025641141f483d914362d1caa18b61164a0294292871b27d10fa603d8537002226aa1f2c3db0652004403d819f225a064426390930ad65c3c23585372e1a4e1c24f8b7916c22dfc50d867b0b1e1004052842911120f7e3c9970a87b70044564432980220c860958b548023067c03d912d032214dcb86859d0022226427e948106420ca403883df158d0ca6190812b0b3a01c455d4321802213f403d9481033e424c2ab8899230644b40c8856b2e1e11ac29b970d02560cc41a283d30d4e0c841ed83df06520e4481b89670cf62c2a194cb3b06522d021efcac3157a2ae461789f887b72b1c1ef815086435c341f3879506422f1a008c59d002201c41f2807b0a6e5c340958345077a01ec0cf85372e1a0f6c1f283e914321e448498557230659c45058a0f262e28221f4c12b141a0f96008859d00e201ec0cf834502560044849855723060f921f3cb4f2abe2c0a1f2c0c31c2a028c52b835d2d510f8e59d91ed08020884ad943df966a20fc5bb43dd90ce208431f43db8022167403883db033e4e1c1e3801100f614dcb86812b068a030c35391ed07ba212caaf8a8887bb0f1c0cf834523da01ec29b970d270e04ac1ed80112126155c8c1970f08d629cc552883f15190f6e008859d00e2067c1e3801102560d1406194e923d90f3e4b38e60802300441ed83cf00f6067c89681910a6e5c34563827b956a0e5455c401193fe09ec03d819f2e1e127c8498557230632740cf948904ee004412583fd1ff23c4a13dc07b033e4e1c1e383db0a6e5c3409580c304f647b21edc3cf033e01ec8498557230615ac89681910a6e5c340958be5178e2eec38d916a879f01ec0cf912d032214dcb86812b06620d1406183cf05960f4c1ec80918d4e252c9f88bdb144e02445d543d980f6067c19885372126155cb87836f27790f4e9ec915b0f090c865f2894b06410f3e095807b068a) (q (ReplayFast.packedGroup 6 0x24409580b501d2332c6638c1f197e11b43fa89e914bd03a6074817384860642074c07b068a02440958b03019b054438984d300ca47b49e994d080f70044756888b0022302403d8243032203a429b8239019a5c6c30f864312b60e7c4b240e9812205cc0b380e904860644263834700f602a42be8011181202d4084cb5d16f604245a14173802252b40b9893f019905ce0748091048606442638347002252b403d80a90afa30240b48c71016a316c62581098f261a04236925e81d302441218191068e01ec00880b501d2059c2c984c7295a08b4604810925ae12ec0d085550b6a550428487dd0fb60d343568173031221a4a6841898afa0f8a0b9cb4516be570c15b4109815215f411681090e2605cc5078b3b090a09120b9d3190fea282a084c189143103a60c894ad0152302456b8ae126322b4a05ac37d270d01ee09580e900f62d4449a892d019901ee0748011295a01ec9d180b480f7004460480bb025631544d4807a81d302441218191098e02d40088c090256149c074859302121e4c50692d7113215545a48b392a820ed4594874f02aa0c1a084c091016a09bc074c011295a04ac56a40cd8022302405d807b8a6e01ec11c40b582560d1c5a940918122004409580d7016a0684b8f80cd0b0a0d2414489dd22a231ec87a87bf22ea1b2c2de9484819b02d4b8f81a10122004406b812b019a14dc3ae89351f0e4e7c97f836d094e5a54a71878b0e8e453465a40cdae3e064444c8ab5019a2aec5628ac31c9a48c455c40cd81ae2264b8f81a11812565428487db0d5a03a455d40b5802202d406680ed0122035caa094ad02120dbc7c3410997822ffc5c9916f179903d61b8836d25fe1bbc3c540cd816a024400880d7295a550407680cd1466288c50e8905144903b63d1834902a10336048801101ae5504a56812b069603b407a80cd10b62aba066c12b00220244a5680d72a820d2c07a80cd177e2e146888bc281eb03345e78bb716623f8413b8b9881db024466e40cd97762f945c58905178d02d6048822d016a0d2c2c2837d21262b1205ac0b5045a024400880d7295a55041a5825706fa44b40c88717019a029c50e8a250442213a066c37d225a1614837905503224c042358286816b08b40488011025626644cd80b517c642541a540b5825602445dd801101ae52b4aa08b8b08ba2f1a048c34705960df489680ed295203d400880910472187c97f84a7212615549cf86ad019a1d7429b812b016a26dc5618ab927e62afa066cbf517f62f6c5f68525076a4ebc43d9258812303d41be80ed295244b404882cb002204ac1a28191129603340848c7b094e15542da850906de1f72084c575098e04245f58bf8821315d42638713021257149f18bd482132f645f48391080211b43c98396819b0b2c1be912d032215d409580f5068a252c35380ed295200441818bfb17b656fc29384830c46033443e8bec819b120c63d84a70aaa0334818914d213103d61be80ed295244b41658011181212ec07995950b6614242aa87db0d5a03a2076c12b01da0d141be83ba81e70044849823925fe1554377939e81db0044604837d012205fc70295ac819b188c241902f207502fe602960e814b3ebc05f4091868e0244052801125fe08e43ae90930aaa1f6c377846b0c3e0b2c0668ac68123029489682cb002203b404894a9295a2e3c5ca8b93172257145c4409181da029489682cb01222e3c5ca8b9317222874ae28b89066e34ea076c0a5225a0b2c008812b18124e1c0488b8f172a2e4c5c68b891bfe15d42938713080211b4a6893190efa55bc44f88a50c3e1ab44488881111a1524af2842301da19cc50e84bb0df503a65628ac7157e2af4a2e8ab8814b02940ce8aae814b0d1c05240cda8062b0a052c2cb002204ac5638091143a0d140618b83014e0bfc60480e917190246a56801080f74ab48a482d1057646ba008c59d019a01c400883c700f60df489681910256024413d8331068a0f4c05296650d4e03cc1c88b7f19aa40da052c091143603341be912d032200440798391078e02941354011819a1674038807b06fa44b40c884c702560334ac592ff08d6024413d8011068a47b407a8899094e346c6948c4f1a4202a434081670f26497a07ac37d068a47b403d912d0322131c09580cd2b164bfc235809104f60044a7a80f50212290c5568a8302ce1a0419b879324be2a62084c37d068a47b407a80cd0256024403d92ff04f6004417e86a71b4e22a433f8d4c81eb01ec1be92ff08d603340488011025631645478d1b066e03d469740f381220c82066cac901231674048807101e60334048810904f601ec0958331068a0f2c1e98191098e05cc0f4922902ce4bfc235857d23da02a413482f9094e0ca43c8868124be2cea194c5911a4a347c33f84010f2a494217cc6a7018620245404269926a34c45408a790f221a0492f41e980f605cc97f83cb0322131c095810906620f4c1a280f3019a024413d801103d20e4413496650d4e2b84a77903684d301ec008827b012203340798345079606440b992ff0212131c0f48a3701520ef20f4c57d147631340b49665094e31247458c4682e701ec1e581910256042419883d3068a03cc0668091002206841b880c300ca02a45008269141503ce048859d00e20244079812b068a0f9a079c12b019a01ec49a8a0c819b) (ReplayFast.packedGroup 6 0xaec38582d105f22b84a138b3485f30cbc895916103210b4603d82bb0e160cbc89581910eba0d14a5583670f1e0b441728b350cda5242172c78f20fd0b460c8856d0a460b9458742bb80f60cbc89581910ada148c3ae8f7d068a496c19982b705760b2c5638b4515c22cd419f8b7685970b2c0b582cf15862adc1a896d4859f597c45d88bd213a45949ca965916610b2e5578add2b322b4215dc1910a462c3ca30959e856f0df48dc428798c222f213dc011158109e61c384c907bd09be2638577110d09ae2b8965908f626f2084c57f021109a62b884d72cb109162bf8e832b4d05ceabf962680f70d1403d8173156508e63858713074a06420b9c07b158e08e403d8345158a2abc122819b02e509161b3886d014a524455b417380222b04557852b04862b0c3c983670ae224ec49e80b522961a043898abb03220df40b942438ae2596483d890b1576230c2d0859f092611ec55c89ff23b62af211cc07b00222b045628ac702d6569c45d886103f70d54b6640f58af63a2a03dc34500f603d4587828903f508de4748afe83f70d140088b09161a14ac4a68949161641ec58181fb159a52bc950929f2b6e06420fdc3450022067458440f581ea01ec1a281fb15c2066c1b3891b10da524459a41fb81ea00445b88b7b0a56597c45d909d272a2cd43b4836510c21f743c783552a1d03d603d828901e904ae1108169110a0d0c0958b3083d3036c63b851b032d04ae146937081eb01ec1a2801106fa03d409581e915be0d9c436891b29222cca0f4c1e915ba0d9c436891b29222cc20f4c7930a5615fc33e96591202242c48488611186239c2d0847b110a07a45689767165507a6436960f0d5a0a0c36f8625159504ae56d836710da3a8c59794e5292103d6008812b01ea0676ad392a1031359849f6417b8cfa02d207ac0f516e904ae5b680f586aa568a05ac8752b4d01ee1a2801100f602d45878b09161a28142959042816b01ec2be8011015203d45b78b7b142e410c0b487930b1a122434080b509de14a4ade925f168620640958b5c81eb01ec2be801127522dc450c852b09124994b4140b580f61044008903303f65cc45b6407b868a004403d80b5161e15fc5848b0d160628144a4894d119a4a843c9929f117622f40c8870b227e459416d858708064adc3d58b01013e04bc339848f235613b4b11850907462c149c7861506ce2b3205ac07b002202d45068a191426285c48f891d0f2605a42bf92a12b4e4a7c0c888bb117a1c2c2c38861227e459420192b70f5604bc11984ed06820e8c1a68614816b01ec00880a302f602d45b781690ae656ac89f88bd11be2d0c16d96070ac22d7423e942a816b02d42b9852b01ea18fc89f88bd0b42237c23e8b452c0e2d7a05ac01116e20df42bf81690146100c40c882310c2243405a834d2d9902d6008879312da25bc1a2817303221c4c05a417ba9862d345a8919716a505ce2c383450b321854349873d0746468c2768509059e16bc3f086ef2e7904ae1ef83ff11c502d63d680a503b501ee1a2807b016a2c3c585857f068a00445848b0d140a251c2c68493119a14ac0b4879325424a7c67388bb117a22fc0c887110e1a19cc33a913f10fe0b6c2c384031602027c05086232c5e0e3c1e884f7076e22b205ac011016a2db45ba8a152c3e233207ac0a301e902d6008812b016a2862095c01103f64a5c5b84109877222f489f916527c103d678495a6816b284c0798a1680f70d1405a819106fa01ea079d5d12cb101ee008807b0d4e030c0798cc714b2330c66295a709264a7c45e8f570e1644fc26292b70a6204bc27583e106f25cf2079d3b729d22a2203dc07b161d02d61a280b480f734d454692971a71004603d801106fa0dbc74940ed86620d94748943480f70044756807a812345bc685407b81222dec008807b01ae550404894ad01d32b7c066cb2122de2cca048c011012203a403d80d72a825c7c3a18191028e09e4b8f81910342529a03dc09101d25c7c0c8889900f604ac1a280f3019a2c340768b0d0d4e2dd40b4958b0152131c5a181090722120c1d740cd81e60d1404880e9025601ec353971f0322562c44c80cd01ea2ddc340871307322d0207ac1a1085903ce0958b5100f604ac5a7834501d25c7c0c8889900f604ac5a987130d4e2ce458186230cfa410499b904681d3004475680e881db1a0433f8d4a81d3090c00894ad00f60244095819101da035c3a181472a8203a40798d4516262c7c1608a0681e72b3c5708add140204dc24540e981d22d42076c191068a03b4095809100f6030c35380f3019a2c32079c0a9079d03b61a28091032204ac05acb5116a62c0cb72962c80f7090c07980f50022024405a8c09025606440a3807b097622645a88b2116ba2d0c09b823680f7024405a8147032203cc07a801100f603b4a568c0902e605ec50b87f516b905ee618813702f503d605a80110a6e1d747c380f5281d05ee0728743147e30cca3e8e6682e702440c8812b2b16004405a94ad15aa2c5c5068137226103ce0088091016a01ec07680f30486035caa094ad1812064414485270ede051c0b982791c0e281c3fa8b1882e703943b78743028e274c7098acf026e399a079c011012202d403d80ed295a04ac0b980e98a4e0e5456a40b580f600441a280b502f6019407940b580f60d1400894ad1812))) (q (ReplayFast.packedGroup 6 0xdf404742398f262404485886111860d0cad3828d2dba2df2105c22d2191080e4808f0b1215023e116808e83af1f3431f417386fa05ca0d5c357291d05ce1ab96a880bb05cc008800b00ba2dca0b9c05d002205cc5b641278662057c1b1812682e70d1402e80111612004402e955f1581049e3b083112dba0b140934109a4f60ee202ec05d16ee002c084805d16fe0d145878173060605ee3a683571f7615047ae4173868a557c587410980ba002c5bf805d02e60d140848b0e82e7497409f4127ae56065a084d2770d6208841ab955f1226245cb648bcf2402211c65e408fa442076a02ec127021215c4a0f8add011e0424093834500ba05cc94e8cd282e7023c0848127068a01743c8832306c63a442b88ac312ee2dd40b480b5229609144b38239142a066c9d5405d8ae2507c92e8add0322414c45e913f0ae20d8c02e8065033604c6561863f142901763b083230ae2057c2a78197224a0c44a72805d0262064482988bd22ca591c0ed8b0a827b49ec2cf4127824e04243c88571283e04f41a28aaf02a7054c0c883071599054e0b48735159a5964aeb890b15aa20849ce9642827b023c09383270ec204243c8815f06c60c4409e854f032e449402e8131027f4e4c0c8413d868a497403281bf032104c61938761200e50dc09f412782120d143c88571283e049c56f817b1599049e0938ab3158a14ac1214127a53a080a084c10900162de2084c109011e002c1a28b112cb2242c4108131024e04bc56483b315c504c61a28b110ec2057c1b18121024f596448588c30ae20c1c2d28191090e5c645aa410980161e4c2b88345162205ec5be408f811e15c40848127026204f4a0f8b90827b49c456e4131824e0d141508571026204f4a0f8b86827b49c45684131a4e6244c8b296591ed604c45c14127824e2cc4561857124e6244c8b29647240244fc1a9834502d2094c58582330805049e198834500ea2adc1a2833100ea557c09340758f2615c43ab927306a626544899165226659649b9870b156649cc48c88c307722c0c5808a05095e01d44744109801604245bc834515921e4c5718b1102e62cda084c00b16f2002c5648345001605a42cd87930ae22c4408496270cfa0c1c15b8a1b121606445aa819b1042132c39a853321e643b42c391e51ebd04c62b8927312264594b23835302d24804129865b1232230c89f8c95084a1e4c2c68ecb1e5605e40bb905309de11ec043802d027a221c40987e6811f023c0058571068a04c40a981ab11de2cc20d5c52b068a1e4c2b8907b290e06ac13596591202242c8bc88c3265a4cf42cf8c3918761ab4b098c3683572ea49388c1482a704d40a99273122624648b2882d2cb22fe48288c6a82a7310c9388bcc826b307c9388bb282630d145be852b026a04c4b308c6e82630d142958131026b2f4465c82cf188904c63c9857102f65984610408f8016023c5988b37024e49e4b2c4127868a2bfa047c00b0ae20d14093808f16f21d5c4778130811f023c9398913122a24648b288b51186596457288e9026a14ac934408f96fa14ac0a98b11011e596408489072d1e294a0a9c52b0f2623a404793d52cb1049e0938b790eae0d1458596fd158504c666996fd17f1049e1a287930ae2049c1a9875724e6265448991652cb24dcc098413597660ee452f4131868a2c34abc819116060b6c58041278506049c2958b1104d2286a093cc0119ae0424555408facb224044839179116a49cc6009269174901ee0b487930b1a4f3cb2f918d117622f4927909d10c209bc09a813127ee0d04b65808f0356054c92940198e663c72005c20b00f60cc409380191c06002c17e8365058a02fa005c07b024e00641a29591066244ac0c881d700f6380c198800b130209c2005c3450f26002c76e8ab7155e0d4487f400b9c060cc4895800b04e30dbc969400b927e002c6e8895483af01940eb8f2920a63b7457f905b15990066198836705125ad436080bb25a600641be8ea2837f15b433e887520a5049e03d8331225606441a2820b0b32049c1b282d12c1e55042ef855f13be02fc16182c521f206fc2f982ff06fa2bc2093c12706260d140eb801116e22cbc56d87931d69075e0088b08824f01ec198912b03220d141058599024e0d94168960f2a820b9430686ad0abe158c3cf80bf0d960b0c162925b21f2141c0eb81bf1c6217cc231846b0ada148c2d088bb108a218417f832115c20d541384321860e07ec56e42ff80ca0e12093c31300f60cc489581910a460d1417f898113062cd45708ac716ee0d3c7ef81552c8a12345af812716890bfe0c8856d0a460b2c1b782fe862701ec198834504160df41b396b50eba52ac3cf856723721e2c145860d077e1b2a183d15d2cb104ae40c886102550bfe0328aff2dea2b3217ed25d0c6d0b96172831285f3132c29990f085cb51b47188274856f19f405484872bb1082e00882b70ed20c9403d83651d221f743ce879f05a21904105896e85a30d943b481ed0f160b14aa3420b856e1da41b2807b0fba1e7c3ce83251d224974320819104161c2c17289828417082c87c41fb82d607ea15dc7350a664f0215bc011057601ec5b882b70e160cbc89581910aee0d140088793231624044308ac11612221459742b7865e0d1492d8333056e00445608b09165e2db48c78ada85770cbc03d912b0322) (q (ReplayFast.packedGroup 6 0x2034313806916a61b841eb80f90ce60e3c04f80c4815b01d4249805d066244ac0c88e491182239c45e916506ce5ad435686e50c3e4e0c0f640a180ea0ee445f887f117a459489f88bb00ba02b424980eb06ce01f42b99297161e13c43c9840310361eac04f80a10ce619e433a859d0b1a2c344a38b030a564a843868b070f8e161c580962f0c460e3c1e884f7076e0822056c49302c215cc198912b2eca0644032907d1c9101d602e80f300ea1674105836700fa02b419781c10506285c50c8a09069e0a1c46640ad86ce02b40ef8fbd2aee0574b5340ad86ce058413e8a091e2e280a03ac05d06ce01f4079827d143216741058a170a560c8c7a0816100ea02b4000420b86ce05843ae833f066244a413b87dd03360c8448f8639026301fc00040f380ba0d1410a836700fa05842b980f303360a0c0ac891b02623cb4105829f0e2a3d1a1a2c21506ce01f407983231e820a0cba940f3942e28640798a04842b0d9c03e81610eba0cc489497650322066c0328307143101762ce805c841315fc1ef40b58ae202d20f7c2090429024e04981ee8117010c045434189a6270a19fd56520590cce0b08ca086530584a79432782c230720ddc0eb037502c62c080b084af058412b432582c201c2190c161259502663ad80988627058481a430382c20a7217fc01110490bf6008865c85e305848f942e382c20b8a174c16105d10b860b082e085cb05841a542df8f321c2216dc1612a610b660b0959a85a30584b7142cf80224b92162c161217d0b0e1508cf2856f058490141f583ea25f210fc21f19c9002e00582de84f70584abd4271801627ba137cc41210d09a67958b32846f2dec47f8af882632c3457288ff15fd01d60b085a3231a04bcb3e405d80ba2de403a8573046e09a45988757026215cc38e8f2b16ea3acc344426997ee518c5ba423780ba2de403a81610336484453587772dfa08da0b7c46f16b504c6b7e8b0a80bb01d42b9816102de04c41378a1b04d22cdc47f8afb04ee0172134c3b91182239c463880f117a44fc249816106c6057cb088b1104ee2bec31295eb0dce1ab4359867316c253149b5826884df49ec466413182de01d4137813116fa286c99789bf09260ee430f867329b104c62b981310d621cbc99789bf0c3e1ba4339904904e23acc819903f0dba13141f088eb185a40e4461819109aa1682138c61f0d621b7ca6d828b11ca19248bc91d7164d09be5fb8a1702122df20b7c07502c2066c9088a6b02de489c59b827d00bb2c44110805d1f922d542c592dc82df2df4aaf8236826315cc50b93db166501d603a8b7700ea04c45bc8a1504e22cc40b792c127364c942918529123209bc5ba427182c254a4908426f83222d044618735234e59bc5a7413180ea04c40b0819b24222cc40b6c27d050623a203ac13100ea2c3c13e8b7f0212286203ac16d026201d40b0826f16fa286c58884f1254209dc0008b5503221f1c03f426f821208e694e8a1680eb05b4098826f0662058403a823928de2cda11cc57304724b04b3385230a52124c34481910f8e282a137c33102c20d8c0af921124ba1d84032831104ee016602c800084d325ac07b8b55277658fa11cc6b10f22282424983b9117622f446091790c66239c3e591c9228e1b8c3a587510eaa187c33c86750472189c13b8ae88473254c1988b270a721e243858735032258ac47a8035116108de0b0819b242209f4141823680eb2bfc03a8b10826305b409841b985e23e820b7c35d16f104c62b9816f16ee2de4098879306ae1f320b7d2972abe286a0b6c19b023f05847a540d982c24842010c405093a036490f816f02da047c0104161868e002a061d459155d023e0ed8f4c80bb121c41f400b811e00445b8800b00ba023c5bf405d8186023c1a28b0f00ba0d5c5708b350f2a336a02ec08f068a2c3c02e8127966a2b1c1ab87950eae22142b988672402208448993290fa62d7c35696830c7e2d4c2548a18824306e45638f6116f5030e0618121011e0d140bd8b0e8243023c5bd40c3811e030c1a28b0e81870c9c3b0805d045a23f492e816103220f4c1b7837d0512049c0618121061a0b14b72882e82c308b4193876100ba23f492e828506de0a240938311061a0b143c28f850dea1be4002803914a9049e193850b02c244ecbad92ab058a078c184408f824e0044005808f16e5049e1348127011e0d140088b0900222b040b4857f0f22004490c8a9f07ba5c92093c127011e09ea093c08f0472023c093826902fe00440d1800b18d25aa211cc011068a2c22093c08f00222b6c093826f06fa08e2137c33100220b642b28b2e84730cc4116913b0471049e1be812684d30a2402e41eb86aa01ea047c37d011e0d1400581eb162215c4a0f8acc83d7023c1a2800b1622017404781eb068a4a7458641eb8b360d141988127051209a40c884cb0e6a14cc1998785249655445728643109201fc0f58dda84d30d1482988bb22f249cc57f41eb9bae07ac6f042538e264632122c223137508e69108fd882e729d4521408f82e6002c04782a115c62b244c2898904720d540fd82eb10ce01ec41696c4811f023c0b9800b0471090ea729629044508e63c98b37159205a4aeb888516aa219c43088c310422404acf9053256e206c29091030321023e005817302be0d8c5648169044208e43c985710f56) (ReplayFast.packedGroup 6 0x4554735406f8322214c01dc02100a6281c01d819100de035c1b396a51f0e2c8c590929f0a561c2c2d19043025e2c5ca5291aa80df00ec0c8802100a6281c0378b2516260d4c3ca81690ae6163493994bb1e561f3448c84ef0a52124c244863f115e082458f8b1715fa0ffc256406f80a62c942b9806f28c62c82037c2eb00a62c9401d81912a1639ac591403b80a600ec589807306ce01ba039c523297900ee0298363007601beb528f8716464a84590403b80a62c94291802100a6281c2b992a5117a44fc31f8afd007609fc58f403b8ae6148c93d92a480430a2406d819b2ece014c06d83672d4a3e1c01082030336056414b80e1007615cc05d816d015a05bc03782150042014c06d83671f0e5a942b98169047214c41b38f8703360564b5280f513022deca5783190e9e0e84039877b277e187c3858f0d26fa50e207ac0f509de41ea037cb31166a2c6c599403b8336036c1b381e90176080c01080531f0e0564b52829701c202b48d39123073614c425785d5028600ec1fa806f0a36064a056c2030042014c06d83671f0e5a942b9820b015a08e65ba949716ed02b6010805301b60d9c7c396a50ae608e42cf88bb117e218445a80ad16f60c648f040ad80420a3c02980db06ce3e1ca4b80ad2d9508e65a19497168908565af949716b9082e5988b3516662c9cae4921481c315cc0c8814701c21d0c09b834111463b3c483918b1d55080e0298fe301b505be5a8826316a505b60b6848702dd05b65a7847b16910086029802105122c7a010c05304062c4c06d96a516460d9c7c38b210a56253c4a8819b01ae41ec58b820b0322132c2c38021163209ac0b6420b8e9e23cc18d828315cd080e02980db2d4a2c8c1b38f87164214ac4a78951295e066c2b9938126da26b4b7886ad01922c6483d847b162e16841ce88bb26062c52070c5730b3a064407083411745036e144820b00a608540298203041608e41348b25166e0a3c1a780db19060a647f5836f1fc9036e06d828f069e014c2b995730412167c45d8861067608840b64269964a2cdc147834f0d9a2d843598ff120564084889968b06da0d248508ed88473082c11c955f22aa09f457f423980a62c4caaf816c846f0d2434f87c08417066c8c181652de21b3410193cd06c6082c5bc8b5b16ea0d5c35a874d1f7640341a48b0a841726b4064929503364f348c196f106c6014cb468573164a261c5b08b7d0d6611ec29585a1117622f444886332a0e11649208b55076a06440378b468407080c029820b042b0854598420b8406014c2b9820b16fe2cdc5928169051e1e4ca4b834f2d7e5b2c18b8b7d0e16219c57d88c3066a167c3c286490411082e0298203041645541ab82368417014c2b98b13041605b2101c05306c65bc410186cd0ae608e458f8b7916ea5a145bb423984725a345bf8b6116fa11ec131c52b137a485211cd68d164908de2b98b3516622cdc589927720ae244c48c819122ca230c9b9881b0b3e2ca438591a7164d085658f915516f1082e59284a11645082658a8b4722aa2c9a101c19b06c60cac0f6c2831f5105f66ce84190411049e39a80990f0a418419940758f2e4e843e191a10f0901763cb82f080a70174142805d04fe014a031c57328c62dea029c07500c601740b0859d00a60a24913817d024d075e72e8e350ee239920e0d2bf1ffd05f611080011f925ab41114127961e5a94588405380c60174029836703da014c1b1806300ba049c58794511619049e02e828900c6049ca2881c1142d014e031805d00a605f4587807d29ce335a0bec59d051205840eb817c83db2df4a288b7e83af028c9fd800080a70174031828902fa014c0e09451024e2c3a0e0c7c90f2a02820beca1929ce285a029c7c900ba0a24031817d0f2a0284a288053168a3ecc587417d94322fdc50b412ba14a271a07cc70b0255018e0b0886500c502b61a78b3280c701741428062814315cc5be8b0d06ae075a031c05d02c21674031836704fe03cc052800120223f247cc82f480c701740b08063014202b42b980f7069e235c07c8afb06362df207cc169276215cc2ce871d258209a45a884ef01c211ac2c3817c81ef2cdca318b32815b03ac0b0859d1ffe000403f8f990c863e843c2901d0e1607cc40d8c8704062bea050c06300ba05842cd82891436280c50492c103b214847a440638b3a0174031816106c602b405082eb01ee09fc07c412b851a0b8a07cd5a7117a459489f88bb10c215cc950863f0fde0d5c58840f7aa222df2050c2391435018e0b08053051204c202ec05d06ce01f40318b7700c60584050831506462cc41a788d68143028413b816100c601741b392e101e62cc2050c0a100c601740b0857316161e4c31f88650255028603180a106460174598836702c24b82050c05d00c60282056c19b070102860b08a1503365d92031c05d06ce01f4056806301420a842b983a7064603e2050c0f704ee028207bc063015a01741b3807d0ae603dc07cc237166903de02e80f386ce3d04b2b827480c7018c03ac16110c9018e03a84932cba231c40788bd22ca44fc45d886102c216740b492b710361e4c097870b05c60a34b65834304c603dc0318000815b028403a849300ba0d9c03e875d2d6a0cc489587dd04ee1ab419081910a46392445f88c7118221fc40788e7015a2be44c18639168a))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c0d480870466196c0578803100e09943f487f10d0e4a443108c4708f6082a039c01d022e49c45bf859d00425264592816100e650ba08bc01d0042080c57080212bc601ce3c981690b3a01d42c385730b1a05840008d9d119a02d47a588bb0ce60464086825e803b008403a8073042e004c00e8b7b012300840b480750f8e045c06b9541012214a4b2f88bb213a04fa08bc59d016705847a58001022e068a00ec02100ea01cc10b8adf00271d74b8e8e0301ae4ee4aa0940f0d7a1d7487685990b0e08dc009801d0a8a058c89183c5016508dea0785331fba50fcb054091812233aa10bc0730306082410b8b7b02d201d43e3857316ea04fc5a191850b3d085e5bd82eb041201d426987c706aa15cc5ba924f0b3e2d0a104c02115bd060e03a971d1f0e0d3406b95410ae605a4104821716ee2cd4ae191ef0306427409788bb2246167c5a242178f8e4f3c09796430e164e9490b420980ea5c747c3834d01ae5504010857302de081c3c987c715a62b3c568859f2c82478a09ed18d2206168a039c073027a2df4039813d004249c456f413d842e49c40108ae10042280403a80210ae6167409e82370f8e08245688529297508de03a8533004215cc47e91430e16206c48588c326462b4a09ec16124ba0cc40008281024d01ce0398b7d00e649c401080750ae631c43e3813c80e701cc10bcb7f00ea1f1c5a385290b4647a48c64073a4e201ca0adc53302b501ce0108ae100ea134c010821700e62b3a10bc07500421cd4b8c91a7025e50c42d1411f81d6047a10ac72f265e26fc19882e90422085a105d5f1254901d60c8885300e906e67ff81b92b6901d60c880752e9a0084567807502c2167401080eb285d054e1b2833e827f47bc59940e18e5e03da03ac075032208dc10a80e10512082c909807d069a05a4429871914c5038610a823702a6064407080d72a8204fa070d27110a60384682423780ea0a242ce8021023f068c08f420b851249c44298a6e82a7054c10a8191046e035caa08f87069a05a4105423782a6051c10a8075032200842ce8289034649c486c4085968a02145a9407ba4e22dfc4c2898900f5085603a8289040507a68aa8a3882a701d401081531c060cc40b0832128d64b4a0a9d4e7051207a209fd053117642749ca885311364334670407580ea04fc0c8802102a6414c45d8853213a08549098b3e842b214c2ce84751645054e06b816903223e1caa0834d02a6082e38c88531625054e0c88153040e3ab401093ef159d081e0108ae082a7148c01089e7159d01d61058075027e0084500815300fa0dcc909816100422b7c5688fff06360a0c565415383220084570802125422b7a03ac13f0662058415081910a4600842ce807502a6414c45d909d272a08541c08207034508561a6836512a6255c03d8b34840f0e040dfc117000101d6198875d02c24e84997872f1ede18348cd80750a7226ca0a9c02114020584010859d15c200040a9827d0322148c010857305962b320a9c11702a506161588ea0827f04fc0c88207037e15cc0c294630042214c618413d98d604f46254207840e082e0b08f4b02c25462103c02115c604fc0c8802120a622ec8bc9277283231aa0a9c32302c205a40108573070209f41a68acd15ba5b54570413f82a604fa101c021140104fe0c8813f037f49c44298b24827f06440b7813f030b00844298c3482df008456e415382a60644010816902de06fc82988bb213a05843978bf1137e4cbc5719395166e4bc493a834d0a0e1ba4a8b8184837f49c4010939315b905be4df8673265e187c0c8816f20a623044738b6116f211ec9cb416f937e19cc997861f004249c456b8add08f61abc72484410db9054e0c881e902a605bc5bf41538f26054c5bc81bf04fa2c420a9c793004249c456e827d02a507a650c802114023d9450d416fa0a622ec8bc802124e249dc636416d8b96173c364933a821312043bc40f7836606b417040f58b3e123431395f081c34a8468340db86f22192056cdbf1c6a07f472e40a18ebe4b4203bc363032e056406c838123b21d9417282772179014e1b486ca80775b94721402180ee014c01083671f0e5a9401d9457014252641038eab1e6502868b68b3280ef00840298f8e80df057c1b1859b0a660cac3b0975b00c70be41884021807600842b9816900ee018c0378ef127623c940508b3716fa14ac46688bd117e44fc45a863f27922c443858236814300ec03780770ae6455407b406f80de018c2c48077007605a401085730b3a02b49d880a116aa2df446688bd117e44fc31f808102f22c44097809f0d3e448c13f962f168e2de41c7848f259e0acc4cf40a1815a0d8c03180770ae6518c3ca917b014102b603b80210ae6286ca318a1680c701dc01d806301c252645be91551665018e03b806f0076018c5bf949916f9018e03182eb09a639aa03bc06f0042014c2ce8533015a16248e58c2d0e5a0f5402494390fca0cd403b800106fa3822056c06f0a6600ec0b48053015a4ec406d8f250b0e03843e382090a52463494685a281c32dfc8aa8b3481b705a405693b100de14cc029859b06c6057c19587612dba0c4407080db2eb60be2070c169276214cc02985730772042445e8b7f16aa45942c397352315036e5bb8b4f0b0e1f1ca1f9777168102b6037803b09a6008450c8a1b00e7) (q (ReplayFast.packedGroup 6 0x16b40ce846b2bd50676472909d28422aba093c0f50102036c07981a281eb020406d80f5295a166409385370eba538c793878b06ee00667c380192e3a0c82093c3771dea2adc7cd8ac481eb02040d1836704fe2b1c06d8127226a5ad47c386ad2e3a06441908577158224f4561863901ea2ae2093cac51582049c55b415396ee114c570408182a6004c040818882a702040ce80db02a6004413f821706c60e0210bc9ff042e300c5fd8f731729085e4ff8ac91586263c1ab9277122e239c8a38abb270a4ae46e48ac4841323f4aae41538102067406d8ac915822b1c2b8941f155e057c03b408181b606741b2820b02a6082400980db06ca082c80b8b6f15b63cf40409538841700441c04209833a054c06d901713fe2b1c5608aaf1fce2b12103cb7b16fe07ae18d81ea83bb04340ee8b79256a2b720eec20706360772103cb7d2a9e2b7a0eec74f03ba07ae0ec91d706ba139417d891483bb2164571410d821a0c6c50b419d829e0674579801315620676103819d03d60772103c209040e067406d8b7316e210948aa857f02d249cc1468b1d122644fc8b2881b0e16483c17142099582081e0ce827f002627fc5638ac904072b0c24985711e5507ae0098ab6833b067464e833e83bb06245e5419d84fe07740ce8013165d067606d819d1e7907765628ac115862b1c2b888ff156d067618d801316dd06261928f4a83071d4c8bb417d98d23d3a0bcc34f06aa30fa0b1c35306a22b8a050c07500e1012626585330b121cb461691cb259a3ee43e187c12872151402490590ab61a7c9fe81250141053e0088f4a827f0d3c1ab8bd0824f15c447f8ac282432ac45018af715f62b2cae38af8823f2bd45658ae905822bb2086ca1b143228240868a0082330d8451c41178e9a1e44389830b28d104360aa88f723a9042623d8493145504065578f8b158d039e98a8b7c819b546ca2a40b585363f4a048c0e7190233fc3138cea80c71d84031408583b20d6c7d1407b888608a4222401380f60084570807b003a004c0428f8f012223345bd4085a4e22dfa009c07b00260214295965f012322ec84e93951669004e03d80210b3a004c0d181168027021403d88cd117a44fc009968304fa2c3a009c07b00262d4a042c01d16f601ee048807b0042578c042409180f6004c04281612b4e22f489f84030b1a22ec3c980b502fa047a042c07b0042007456f407b80f6021400e8163019901ee1758f65010a00747c78b7d0a5652641aa807a810b05840b3801d002600842b9859d0b1a1e4c0428f4b000236740d18119021a40647218091083e1054b574091965259845a84085810a0584010859d0646024417582a1003a04243928b7512e225d4080410980260bac150801d12c2257c5a881018a5607aa048d3632a3902167b2879302ce004c04295d7012209fc58840919eca004c08040859eca2d5200ec01d040e01cc3ae80752e3a035c04893b9003a004c0428b5308de2d7a042c57300e601d4b8e80d72a8200747c3834d2b864fdc59a909d117620a48e0875d002600842ce85a1010a2c8c2798f7d246a3f52048c01d00ea01ccb8e8f87069a035caa080130ae6570c5bb8b53284a4fda00ec073002604243c980752e3a035c7c3834d2a820084734801d15a224fc56791e30fd60244433411f80422b52084c0752e3a3e1c1a6853302121c2c92d831506da235a084c81b231a375448040b3890e3d9c220965c80e702cc938807316fd02ce103807380e6004c0849271004216740598b3722de2c92084d2710f2605a403a85330ae6163408488fd22861c2c40d814f231a242c2778529118622bc68d84150b490426938810196f21c945aa40738026008400e807322ae01d4299802111fa450c385881b121602464618ad502122b4a039c0750b3a0584198925d000209fc093401d8042318c56a4013824201cc00e8091002604040bc80d72a82047c6818ce12e8614ac6768fdf2c0e11f467c411f80ea15cc898812f2246047c22e813e82f3004c0488121003a49c48328d4e8203004c0488121003a2dec0808b76827f5d0c686413d9dee0a9477c401380ea0244090802124e204f40098b7e827b0484938809103062dfa048c13d024201cc7b2813f01ae0244aa08163a9325984589413fab962df209ec121003a01d409e8827284104860908206827b44fc8b292b723d2206a090c07300420484af18208824301d43e380210a6650c409e411fae86349a08bd27102c20c8ca8e8b7e815f0584387408182c20772039c59d0042047c00e405386ca3e1a016c32305c50076016801d0ede00840298ae1024223345bf88bb213a508c06480d128962d7a029c01d0a5601d426981170312597a016c0af005a0074295965f117642749ca88c111ce22fc43f88b5117a44fc0b480730b3201d42c3857316ee2cd450c8365027e035c59187e301021ab40bc812f013e448c5a28623091a4b3c9e286dd062a0c7428595470ce62be413795b100a504fe295965f117642749ca8b3502c25532057c02d033a0072016c02115c2007401082032bc605843c98169003a14ac3b780750b0e10440108573119a1f1c94f85a3016a22f4385812f0ce644fc0bc809f2b6200b414682e3065e1952016c52b0b4605a42b988cd117a44fc0bc802d1182239c2c688bb04f2218494f870d0e221e4c05a80212d96) (ReplayFast.packedGroup 6 0x6e402c819f0032039c06d827f04ee0ddc03e80cd00920214080404981ce01640dc819f04fe00641bb807d019a09dc2c285370692036c024814702320b7c04b872b01f2253c0dd875f04521e2c8618611021a016c3e2823f164a0d5c0bf8da480b7158cafe84692a02016a086c173164903e61618ebb00123eda04bc27f0372067c00c837700fa03340738537012e0d2406d87850f821e1c8cd868f049e047c8df40598032039c0dc834901b603e43b0827706ee068c0af8059062103e600c80e701b609fc13b80f90e5e26fc99780f70d3a1a3c12781ae81f306e41bb827703060064073834901b6085c0248147021a5a2c098812d0452078416180f906ae3e8c5cb802118f904363c287c10dd2422c11f824f021a03e41ab8fa302ff40ac1308fca823f596c08689a7023e27520b9c35719ea40aa07ccac9004233f204bc01901ce03e42ce809724265d8403889fe824f036ca9b827703e2310486f4097837203e40cf801901ce0d2406d812704fe0dac0668277017e025c0428048812f14dc0808096817f02fc0b94097812e3692080c3212dad025e8008119028e040404b8fea824f14dc2c2807d0eba0b3c49b834d1ede1cb4b459095028e040449340f9846e085a073c1b90032039c90980f9033e049c0bf8adf158a2df40b387952e5e09fc5ba417f942e049e00c80e701f206e40cf921304fe09dc1bb81270b0a05fc1018ae315962b74312823906ae5de2101d36716f22becb9983550c4a2d5481490710ca5049e5018a01143628541aa947f0c4a049a0bfcaaf26ce2b2207cc21702fe03e4101425f80e22b020ddd28b28e103e607380f90032484c1a48b7302130d5c22b40f981ce085c00c827f2426042429581eb01f2098a084c021003209fc0bf9213037628bca3192770ade15b448c8a290322230c34f829111f611ac0849209144d03e6a21927681cf06e407380f904be067c568425f81f2097c10b4269944a0084538425f956e0084597423982d241c4ac68ad508e22b5a101cb6f04062b7a0ddc1bb154107ae5b981dd80422b2207cc1dd01ce06e407c819f15be06e40cf827f15c62b740f58277159503e60dc81a301f22dbc101c021158903e60dc81a301ce08e40ee80f904fe098a07cc1b903461b4c12f8b731582080c13b80f884c72db40108ac284bf14acb1880211176552c5644239940208de5098207804227fa0c1c1b900325a940d140e781ce060c13f8b3114122ccc55b935317922cda0c1c0e70372006403e87971a260d34a0682fd1662282455b8c171651039e0c1820704fe2dd40738ac4840f00643cb8d13046e0bf450b8b75158a0b045a8418383ba09fc13b82071ed6060c57d423782fe085e0d181b8840f286c4ff9315142907760dc801906ee01f20d7c3330b92174c0d741d9869a0e020ddca43004228d20dccc67003104862db812082c7596ca8d8d4682a70d9410541218376348c2428d32823f032c1b08e8c81d303a45bd401984ee006208cc2992d161c143c3410d9fa6467417b41019efe235a07ad5ed0f1503b66da8daf09b235e205fc35d02310206174812905c1006600c8af904fe036c08680bf0ec2040429b878b010200640cf80f501da047c5658af52a9e2bea08fc019140502fe00c8081021a040405f819f024102fe0cf80db06ca55042aa8217017e583c28583050b5a505c00890111f623e82080c10d0032020406d80f50202008407983252a523262086c27f00320204086819f1562280c5658af515d2047c20b907110562bac44b84910e922bbc78c849915ee194ca75903c821b006407a80f900323f5207cc02115e503d600c8ab080af2ad45638ac129322b1200cc08106fa03e400c80810372067c07a8057021a260c4c094b316fe09fc0a9410d833e04344a0893f296654a4571410da82a1c2c916942081db14dc3f695411f1e583c0768563218602eca8d907280af0204a948019010206e40cf80db021a2b8c56f827f06ca583c10b8add017e0c14b76862500ae4072086d519010103e604081b9033e167407a80db021a286c5008a1920d65164097890100e252fc07c881a821b006404081b9033e0d944558a00810b1cd489487850ebe44ba00cc0810372067c07a80db04fe0ddc00c80850a6e058a042c019033e043200cc377033e165477a80850a6e1d74a718f2700321e2a042c377033e02144558ad082c707740b18ad1046e2cd20b1c1d902c63692042cf950636021456f41dd9402286c50c92b5141104360868b77040e2cd2086c10d03ba2b4411bd223166d04360868a0884531d7c29c964a837306e407a810101020084a948b7284072db40f58b2e8373040407a802106ce020406d80f31dea06e459741018346020207ac27f010203d4080819f13fe2b1c5648aaf15861e44a76419dacba124c5614101833a020406d810104fe2b040d183630b36057c10180630322414c45d917924ee2b0a101cac7158215c4a318ac4833b03d45644127ada640a2080c0f5024e02040cf8ab713fe2b243ab8100824f03d4560827f158e2adc564820313fd03d604080db01ea0d943b4827f1d22049ca5695412c1e155435682170a1616b48c0819d0faa1e2ca5990c3093e02ea0cec9ff033a0a545c9419d833a2b0a10bd5410f3e158c2af960f0ed216647908e311e1e185c87880610d9616ac231419d8a16))) (q (ReplayFast.packedGroup 6 0x5c740614077805a01948b9806f015e01dc061c0d706ee44d2057d2e706625d2439a943280ef04cc559406f82a22acc492806580220322016cab3005a036403880c3005a01dc0378b0f00ca1d0c6528f6280ef036403b80c3005a02bc6538cd1120a2c3a061c0d9005a2acc3d1815119a2329c061807d24260d3465b8319109a0a3c0808190818703640168071156501de06c802d156601c403b802d01ae030caa08c148187036401694ad015f3e3c65b407781b200b4559807100ee030c6684077956600b406c807101e6213403b80ae81e7329ca568c1281b300b4559802100ea00f458680d9182a304c18c80f30212455461041099826305403e834d051e0406b648b5681e72acc01e8021182a525c58740d9807a2bfc55990c5161900b658680d916122acc0168021218a2b32016c02d15fd03660b0806f019301947a540c3a95a307a016c0c3005a032406c8acc805b030c01680c980de0192016cab3018605441918153005a054403b871310362404a2c8b10805b335ca2c906b297e240401640af815e306a061c03d161100b640d812f051a1c2c01640b3a0ce061a057cab300422c2203bc19100df01bcb8f8a0480df01bcba78acc80df2acc995815080c7095c1b7806303b63c0c7a6828500dd018e1b7801906f20a14962405780320a248d44053830a3a9a01ec0db00a60a0c01e807700ea018c05980530b3a068c057801902c2095c79e96a9069a015c6398f0726720ac41118f630f722bc203bc03d24262b24031817b016600f403b8ac480c700645598019007a484c58880b3007a01d4a8585730032484c9478f5d00c502ce00c8021156602cc061803d02be0d8c1be801903565394b3592dc818702cc0298363050a057c0108019032e03240618ab30d62088493b835704e5030e00c836312363c6c5d840b3807a484c0ee4053807a484c2ce805303d6014c0af83630042006476e835704863f2a029c0530166167497580008167014c057c59d285d018e09a8cd680a700f4909805300ee058400c8063214a51d4afc8ec3018501de909812680c74aa41be801900c62b945da8b8317660d64915831d11e252fc9ac82ab1df1018e954837d1e7a3c1c0db82a3174a52fc5c04053807a0df40b0801900ea542c2c48c7900a60a240318f3d01662b92029c01902c201d401e858918f2542c1be921300a60dbc03b40538ae6167402940778032058403a858918f20df412b8f4f1e0e01be0db8e9880a72e9c57280b30292014c77c88bd056a4be2031c37d02c2006412b8c731e0e4ce40db934d29d2280a01ec013007a2b1a029c149161a22fc45a805280af3e9c0ff844c80a714aca0d811e807b03cc01e815f00ae066c3d18053064601da029c057007a014c195806e80a7066c1b181ec807b015c144810d007a0644291807500a6094c03140538f46006417280570b3a014c0df80ae80af015c079c03d00ea05fa02bc057021204047c78323050a03ca080c0570212167401e819100ea04043d1801905ca0cac7a081ef000104263c98109007a064482988bd22ca1e8c00c82e500ea01440c141098f46006417281090b3a23f4142813082131e8c01e807503220064172830702122ff202bc59d00ae068c057810d807a15c40b94101a542018e1838bf880af00f40c880751f1e414c45d8aaf13fe13e4564403d80c60a2401e801902020084559403d80c60a24031828500ae0c8c08680f3007a043402b801902be0d8c19181610b3a04ac2ab81990a9e3ba4000412b82b604acaa3403d807a015c0b0810d0042006403181830a560c8c2ce918d0e163e2400081c12d5a1bd492482230369060e0848c00821b018c144810180ae043419181610ae216740d1951d0201015e3d18013007a167402b417f80322aca037c7a30b3a008402b40638f460064037803d0f46004c56280632b4d056e85282dc8293233458641418bea426a06ed2e3235902ceb398afc80df004c5594063917a4594b2c8ac280c33c1c7af82351c2900f601e806f021a1d84195803d224e497400c85332eb651d42ce82890656068c79e8f07041207dc558403d80c60084561806306c6008401e80530a661d84195801901ba2ed435880610f12056c30f858701662eb2030c01900c6008401e805301ba2ed435887910996057c2cd853306c60cac3b08311223e5b7474896b30f461cc439180610bb219ec5d6858705ca09bc64240dd8cfa03743c980618996018c0af859b0a660d8c19587610622447cb6e8e912d66008401e87310e4601842ec819b2232460a030c5710e161e9448588c300c1018e3d1803d00a6004c031410d8f46004a031c019155e2acc561867d00c62b2206ec5332285018e2b8814880c306744ff403d8a661d8419584cb0e6a0aec07b810d0b360d8c0af96b32dba0c4428f829300c2018c01e832d05d2050406e410d8f46004cb8e810c82e701d4080412d8e2e3fa2093d50b0185048601082a122ad047e5bc877515f504662b9935316f21dcc5a3401984fa0062061c0c3032104360808571158d0406557941f1591030e8298ac9018622ea07cc57322fd039e09085fd14f6086454e40978ebe565a042c0cb019e2e3202dc585260241bc25f405990220bfa024c9a300ea27da00cc01901ce06e406d80590b2a14dc02487612ec250543f6878b0e4209fc1bb81268093) (q (ReplayFast.packedGroup 6 0x358a07ec36f01e6006404e80e702c2004401694e51f5e0b943dd87b321ce042c1418223258a001c04d810d01fa15a2086cce91b0235b41528d7e8217544c4b480cd1f19040600c866c81fb49bc6c140f38032039c17280f30b1219b43df40f381e600640b0947b044503ce1bc89a481cf00643538ead01e6039c1be801106de05f2079c0e700321a9cb5281610022097a073c0190d4e0584073819101e61b44971837d0f720e12079c16100321d6401e82990d4e48f43dc80f281cf006435387bd0f72039c0b08759007a0a6491e80f386f23b8a073c6d12c110366ba280a32475033606c80cd01ce11cc23e8d3281cf08f406cca9101b211ec23f8a8681b32a4454284931a55033669e8301091234b2064c011233102f6578802c81773ca4783822f1c2902be37b806480f301e41bc8079015e0064016923d036206b40d98ee30f720dbc0e180bb1ef23ed41188fee817706c40d682e6815f030c03c409f8cfa3f1203cc019250101de2de8cac80e715548f340618672115a010c377004d007e19983272dd6074200dc00d0f8201542c285370c1d005600c802d06a649cc147891304425522006c93d003e00844a0800d003e00f403c852b19e22562006c00d002a0e24030812f1d861c2c39d801f007a162449b801b023201e2030c015001a162449b807300c2262a039c01f00422502030c01f007a01e42958019005a003405d838902ea33c404f80a3015224ac88d89d8803f01e400a800d0b1224dc00f89f70e9a0064b7e802c80370a24080400d801a01cc00c802d0b9e170c35487b7003627d44ce89e50d0202a4730401b802a0e240088dc700ed00360398019002a02ec1c4800d0b9e0e2c00d85c30b0e018405e8f6d01925c7c351899d28760622039c0131279018600a80bb07120e342e785c30b0e02ba024c019005a0df4030401f9d2a005600a8019005a007c00880bb001a173c2e18049094e31ec0d081572676160c98f93330d525d02024c015003200b400f8011017600341c685cf0716170c02484a500e64cd4354969b148a0a140e84049802a006400f85cf0b861a8c94c89b9009101ce03991ff0192251203cc07912fd01262e980790b86005439f904713a2058480f401f927a0064016801500ea27d403c89f30d8606442e985c30e7e003400f804902c2052c4e581d5248204dc4518eb90a96241c11a87a68093005403a807913e61b0c2e985c30e7e408a00ac0e7009200540798019005a01d4066828902da27c403c80bb0b9e172c2e1849d0946279435287b70c960ae433f80a91cb5033606c80cc81cf012400a80f300f2268c4d0898d133a00f46778992809303cc0249405002a0332024c58501ce0056079800d003600640c8801500924a5405e80fd00420c94498801924aa00b207ec019001a006c05e899d007a264c49180fd23be392207ec389071a11ac24487411335005600c802d017600342e7801f0036170c00a8585033e4b242d991c509321a9457840f3927a24dc909807d2d4a01d42c281790221039e05d84a525ae4f7a06cc0bb071a0e2c08f40c9822603f40ab40798216006406487b701b2173c2e186a500f2003414181d101ce03cc96a40c98032036403c80bb0712173c1c585cb0b86127463b815726761b2408686a3088e03f4064410d8b1624da085c0d902da036403c810b28a9036614480798712173c00d85c300320364080822702da01e4bb884b5185a1a84262828b0c925a84a64810c80f3040400c800d003e170c0a2807903aa08542e18019001a01e40ea833103a2064406c810102da11ac06685cf005a02ec351821102423c640cf83370f0a26e4385896312ba5b944e7412180f2170c00c85cf0036089c00680bd03aa058406c8101019a5154016804906ae1a5c0c6974080f304042e780190036089c2e180790d46043203cc00d01b204040b680cd0b9e006400d82270176170c00a96d1021a1a9424b8079000213341c680192da2012401680bb0b2e003400f801b002a05841be87b501424f340b28f231321043600c800d003602f4086802c823f4f7ca8d86f308d104062e780190036089c00680bd005a170c080828503a2043603b810986fa26ea080c6f70dda4cea079c01906de01da073c5cf0b860b94354807681b3174c2eb85c301b21ae470183672d69036605d875d0b2e133400f801b01b25a943cb921302e24f7c0c096991e4d03663ae80d90fba52ac1bb80c881b3006c00c800d017a173c2e186a305ca01dca63875d01b20a2c108878b0a6e3df41c480c52d42039c80c40d98032174c2eb85c3066a0dcc14586b92d69032600c802d002a007c00d800d238a076c2e785c31c061a8c7af40c380320b92057d649088a126c35140778b9e006c113806480e702ec1c4838d2e2901be21e91cc80cb096c522802d80de2acc016801d00ea14cc2658077071201cc396858900ca05841988f6f137e0afc8e180f70a2a42e48df4065956601d4016801d00e6472c01e802100ca2e9c8ce81210fca13741b6927110ad007601e80752e3a1e0c00e4077805a2acc0378075185a0072037cb0900cb01bc559802d00ee41c478c806525ce11ac8b9819f2e3e05442ce838f015e01c4198974924ba1cd409787850c3e2b342bf87a302ce062c0bb8819103a427443f8b05076a0f4427a940b140902be016806522e6) (ReplayFast.packedGroup 6 0x2d945a780d312ce2d0405483911c7a4ed48094013958604e40098b6c850f04e45bb93a3003104e6143822d16f201f402e8ac300ea2db409c837713b904e61168b79050e058402e8ac300ea2db42c29525059e1ca439c9213166205540b5807d069a00644b986ad0cbe084c0b68053029a2d6c5a0813914290a1e1168b79163e0a1c598801900fa0d341479446850f08b49098b78845b1f240b7cac3015a01d401e8b3102de2de41af92b519de4a4c5bb926116e905be0b780ac80a708b40294281845a41b213fc22d289d007e116801e84fb08b486a4279845a116a088c22d022104be116812e82b708b498740dd845a056a016c22d01b9006600c802c843708b410d4277845a564213ac22d05d9029611680a484e708b44fd40b7816e00b2137c22d05e500e6116803884d708b496c40df845a037a036c22d00d9097e1169008812708b4049425b845a467a12bc22d2bf1095611693f484a708b4b26408b845a022a128c22d2361093e11694de849b08b48f2424b845a4c82124c22d25b9091e1169334848b08b45324243845a371a11fc22d247d08f6116914e847708b448d4239845a464a11ac22d0751087e116821e846308b4ac0422f845a5772114c22d2169089e1168f2e844b08b41894223845a499a10cc22d05ad085e1169736842b08b48874213845a4e22104c22d21a5080e116824883e308b4a6341ef845a4b8a0f6c22d056d07ae11683ac83cb08b4b7341e1845a27b20efc22d28390776116866c83ab08b4a9741d1845a22e20e7c22d20c1073611690dc838708b48db41bf845a4f2a0ddc22d1c5d06e61168ce4836b08b4a7241af845a520a0d5c22d2661067611690a4813b08b404e419b845a42da0ccc22d0ed9065e127802c831b08b40ea418b849600b20b4c24d00590566128802c828708ec016412b845a073a092c22d03a1048611681cc823308b41454109850200b2079c6990059034e11686a6817b08b435440b9845a1a8a056cac316da049c0568b1f026a006401680b9154a24cc553817902d2486455140b9963e006401680b916ee0eb40c885790c7e2064a2c8b7881730044b348adc815b2db405680b916f2006401680a3167a2b7205cc135142902b65b6801128d62db400c802d033e004448d92bc811f084c1978089045a537c0004053a506014a024c019011e17fc804804100020064020808f0bfe368c7218041003204ac0168f4b1f920684119828b0092407a047c019011e17ec0e88007216a42940238ec3008202b40c8404f809e2bda056c019005a08840f2408f80821f0202bc74d2939014e83886a480931a54b72404180a6015c0208379247a01247714053811e1c042e6805700820de41be8019247a05840299339044e0462047c05700820de41be8019005a48f40b0829d2aaa005c02987b90489015e02081610032073c0e6960301590106756836f01a60df400c802d02c200448c9804100ae1ee4b45803d18d2023a02bc057008204a400c8161261e0de41be80532479010602b84d1003201048c980c706260584987837906de0df4016923d017204947718161028e01e43dc84e109c61c9c39b8f930ab2101c0a2911f111d02e600c8161261e0de41be81212479015e00c8041018e02e40b0930f06f20df491e814302420584063804101720de40a18019261e03cc91e404182c20064987837906fa48f48a780570082014c465812080c7006405e405780320a2c00c8161261e3ab4069837d005a015c03180570032453c01c928906de0df401681df111d034e1be81090032058403c80c706de034c12a930f02b248f2069c0b901a5031e00c80c7019905661bc8159024104261be801906de246c1bc837d02c20dbc0ac80ad247a04243dc8ee282130df41bc816106de056400c802d137602b61bc8019005a48f40b090a52b06039c6729153219e57e47618ebd021206441198dfd026e02b4558415982b23ea414b4189a47a1f020c3c66b0289003600694b2806f003401b4185801a52da0c1c00d0d15060600691be82ff00346be417d801a18520bdc00d1eb105e600696d682ef00349ae4175801a42520b9c00d0f5d034e00680d282db00349ff4165801a4a2a0abc00d2559054e00691fc82a300348da414f801a1c0a0a4c00d20b9051600685d8827b53ac5a1862715ed04d60d0814e826315dca6b40498f720122097c5c52b9904ae00c91b6824f0a84038405380a6049c1578cae824f3cec15a8ef882430484154813c82433a9475382a31d41014e0298eae823f3f4476284d91f9904661be8019017600b2089c24d03fe368a088c00d13f61a8c2e8865f1a9100861b78019004200b2086cda91f11017e7c4805f203d042e00c84ff0059039e00c9204819b033400c8161240a0df400c802d03b6039a084c10902163f5c15690028217042415982a51fd9039e1be80e71ebd04267768ecd054e3b52066c0cd0203006491e82e481e7232c76c40cd81e60334073816100320b94782829d11961c1c3df8589199203f61bc8ed881e7039c02440cd81ce006401680cd0212058400c837923663aea066c3790202006404e836f01fa00b4a728faf0fbe0434085837d036e03cc0088223044a246c04d82e50f7615a4286840b019a0a0c74c8efc819b25a40668d7a8217145c28a830d021504361238ed08217039c00c802d24de)))) (q (q (ReplayFast.packedGroup 6 0x31e00c80c7280104feb9c8018827b0ba417b814c8243009c00c410d84e6197cb0e8405045d041e62e8a97148103aeba0801881a304f480d40b18bf6011c092408583425ce2010c085004102be2da85b30a1257a2051c17b0031008601080190022028c26f837f09fd029e3f087df0a123eaa051c01929c2004468e4085803204d4b9c407d90c6029c51940738b2a132c2c0817c804304d4010405b80be08e4b1e402180761dbc00c801100e6034c1228021033e0ddc03e805b0c3e55f412d821525f61994072973903665ce404280a301522a1451e810d01a239da042c16f016602145148a1d145638144504085810a3a7202dc01900e65ce401d80110156555c02d40ab9a3a006202dc31500220702010c019062a01ccb9c803b01a600441c0913d00b602ac283802108d2102c5f885f70e3d008660680208157034c10985f7059e548a039c01900220a2a034c0110b0a051201dc03b002201a4144802900325ce403980ab2e7a1bd427f40ab80e600ec03480ab0dea5cf2055c03b002201a4039828900520064b9c9387050a1dbcb9e86510bea092cba0407380760044144802900325ce41429387225a1dbc0398049016206c4ba0407380760044144802900325ce4896876f015e06c402f4069826a00ec0df8073225a02249c3802900320044034819d25be08d40e54073802201cc980406986e600a400c9739015601a401d912d032206fc9c3801101d628a45198a1d06aa4774389902481d703ac54d88631c7103ae389900f1c8202a41aa8a3c815700ec0148019002204d4b9c837302ce02ac28588952e8102ae01d813500520064b9c837302ce00440c985570b661bdcba04069807601a41b980ab2592337cb3840ab807601a407581bf00520064b9c837302ce5224a56912d03220044083850b02be057444a80e303961a5c4e28f550155041e01d806901d606fc01480192e720dcc0b39489295a44b40c88089270e0044892819301c6155c00289c10b660eac37b81cb0d2e048419180ab820e04fa034c029003203acb9c803b225a02249c3801100fe02ac12384a518124b24b3885530a0e0dcc23184612a0a1bb437881cb0d2e04841918068815700ec9c380eb225a022403f802900325ce407280ab03d602140518db883d703ac0728dca815703acb9c80ab2dca37aa034cc07017e0d5c0f580690c52378a0f5cd0f06a2313a0dfc03b225a00a40df876f00320044057953f0362072c20684fe8397006403282892e7106c613c9526815f00a400c801124164c04b9c81b1015d00b600c852f0b02093c197802c837f006416a8281049e02220dbc5850a0a4d3a058c5ff016254fc12541b3821a38aa0d8c58500320044124403b834200640149739002200ea0c3c0d32e725b944b38e3c82fb02740ee91092d61033e0678ae682f704d408c40cf82023cd47a28dcf03ca07dc77d40cb8196033c6144167847600620a6c14d00320404a5c414d803207448738019050a089c080805e828b07743e2413980525ce209bc2a104550376065962081b7036c79e402b805604e2047c08f003100b606e802c822f15dc08b408b81160062096c1b1030d0426035801881ef07ac00c40f383661c040a240b781ee07b2059cbef02dd01ce37b87c080b305943e2402fa93e2a540688a3e805300bc01485832ee612c402c814d23a647e41ec8a1b1432285c2908a0b0aee1c4c3c8874d1b8218a41428a02805f00bc0cf91fe805f03ac2c184b1005e1014838801923a64b9c28390912a0a06fc9d6402f80b200bc62e80eb01ca01cc0148583096201646a091f91d2e11e4694407380b200bc62e9773016601cc3a68b7a816700bc02c8ae080e701645af83610d6a02cc3e8402f80525dcc838802f16fa2d745a18ac504da2b7a017c0eb003212c483880e5005242241ec87131d2e00bc23c8ab9168e2da4569402f957a2d845b48ad6805302dcbb980590052285c5bd8019295a4e8c56f4029816e30240088029141e0064a5680e5005e2804068977c805300640398c0900b252b40798ae115ae033c01440f38146160c8fc8c0900b2059c0658029168a2d7c1aa8479213d00a660480b7295a039405184b125ce06442c191f900221c4c6f88e8527660a140144073816e016456389ff00324e8c05b858323f230242588011295a2e2450e8b8d01ca02143f94029a3a602dc0148509096247fc00c92e7021209bc11e95df00e61a4c0bd812c80e701cc079412d8d26072c0be8375065104262c184450ac603ce1bb87dc816f160c96b404ba09e08fa014c0b7156a12c41ec80b700965dcc02c801109a6051c3a182f7062a49fca998ac7158a00a456440b78032012c2c1977309620164008814d23f24b9c0a38743032202dc09b8eb71dbe06dc09640b780fe2c8c5908a0715ce2c5438980691bc901ee00882f71fa6051c094949a809712c485d807b01e602dc084804b088d01ee85d815b0372111a017c5830962027403d828d012a0114017428d813a160c25884490452474c29a852f2aa5091e252824685175ce402f42478032027412383c31da658d4232428788ce11942839452830f18340c3426385060102116cee3020105668d2815883eb17ec05c41f183e2000209cc5e1079a07d2009c01315ba08b45bc94ad04c5004e1438a1502720064561801300225c7c0d0808d1132) (q (ReplayFast.packedGroup 6 0x154c4e482711bf22c843a2807a808f166408a84bf04d606ac08c86c503ce57cc10e40438022007c00c81a70fc1007e00c963501bd004e019852f0032003400987db2c1e1e7439f80d7003e08440ff80368027003401985350282004a01ec16d02c634540178df48027006401985350006003400881870506004c4b380d08067000ca568019001a004401981a106ee5ce43ee87e1014a01943ce815102ee1a5c0b681630c2e00f4a9a8e4301b2027c03e403dae720704518802f1bda09746f74033803216c42da85550fb6005400880192c6a000cba04015822a5ce2006c0110a6e1d740068079002a00640ba811904ee0cd4019969502e604441bb8065270a5ce201ac1a52ad500ce10680bc803b004472f40158a6e12cc00680152ebe26da00ac01503424bfa00ac00d0eba14dc0088115023a12e425390930aaa4e7c6fc8077002a1e2c04b812d116e019200ac11d06e63a4a006c537001a3e1c1bb91f6801b0cc403c8156800300cc0068a130032007450c800114361e4400a89ff006a02b40c386b12c4e4e144808057142d00d600c8015003a28640148a0d00061a0480f4033801a284c0008a1b002a067c500836108ad00360008a1b003a28643c8820714020d8407c89fe80030004a5682368003006450080010022007450c82210f2607ec4308901001a285c0288fc900e62842006c01d143207ec433882d123a00344ff92a314110006500800106de0df40528f368003007450c8a130ae2280400080332b9e004a019c28500fe5ab4ab08e871f5a037200ec0331436247401a8a1702ea284c00e89fe806b00640198a1b04425a945009213141205543cb891d109e0404503803514261614167803b0f8a17dc394801300061a340a980530fb6282c0b68dc3141d00d60198a1b00325a945009213141208844278a0700ba01d44ff4033806627fc01a8a01003249c45099151007900ce4ff80350f9200640d1859d024e281c019803da44a285a01ac7c90032081c50996d1142e00ec4ff955f0159005601e8101002200d4021801504d100d601e8035020205ac93894f91449010e0f48a1c807b00f401ac0110f920c94516403382f20cc40704023899606446cf802300660b6c26580c7102e03b2019c0230da2367a011c4cb09a2008c01a84cb018e205c02185510066157c01187c52619010e0118161188100d602382c70295008e6d98035004607fc8588d871b3e04040c582192b0608cc0a24023899613440218047004605840a540238032019c021850f0a22008c187855d0aa2132c0638817006a112c6c28d891b2206bc1778d611b2e366c6ac8421054e342466c83cd016e3662033c043004615742a884cb018e205c01a844b05a2083c0e98019039e03f2021c03500860b44107815d0bfe097c00c4043806a15742a884cb018e205c22580190046143c288830f0996031c40b804302c204040f280671b26357c6ab80871b29019e03380e301523572071c2a505de35ba054c4cb018e205c6c58d551b1a021e21083cd1671019e26580c7102e019c04382a52b52362a043c4cb018e205c6b98d751aa610841e68d0880cf132c06388172b52359a021c50f0a220c3c6c28d891b220bbc26580c7102e2adc59495a90152359a01ad56902d2010c26580c7102e019c16682170069019e01a837d02b100d612c80230996031c40b850f0a2236440198d971b1236642ff9563022635641878d85079a0bbc5934023804605a40218203004605a41068043024a16fc162815b057a09fc6c382232a7a096426580c7102e00cc6c48d711b3235ac0918d97006a043c6ac4035870600d40fc833d10dd008e106802300ce021c0c5958304ae040426784d1053a090409481450466361a043c20d0046019c26584d101c657fc04340e38abe15442ff80e2810f0834011815d00cf06e40cb4023841a0c5426580c7102e0a840b082d3057a0b540ae8197040a361c0118d9b1b2e00cc6b08d891ae217a405481231029008e2fd81250046132c06388170352365c0198d611b1235c410f838317ae2e7c043812300ce04ea0aec5510996031c40b855d08960572063cd9f02c2031c0f7818a81fb143c28187891b2e366c6c88d991ac23614210877103e6323a05bc5f5016d031e06380fc82bb132c0768b4b1b6635842108d96828b356c6b482ad1ab904a66bb8db1055a363a07ec50d0a0603f41fc81e5003103f60dd801881c71f149a340c782c2367a05ec2110f1500ae6cf810105b60b6407e40038006051406394e106fa006401581a12dc900ae00c800122223472001c1670dda53840638e2b0032031ca70812902ce05141be837f06ee0a24142815d02be012405e8125000a001c001866304f21bd488886f7016206e4015953503ae001c00c801f007a09540cf95052cee00bc6fb82651be500ae00592e70001000e10d81e30dea067488886f703721b4ca2491eb05921aec18480e30326000c1308e3e800738a46de8e25000600aa0c9ce1b1c3a387c6dd81fd190d05ee67a8b2482cf05141bb801902ba084ca7080c71c56398c1328e4a825353840a280c7025200620afd2f3030a174405e415d803217eca708145018e04a61be81b280fb01f44318be480ab0dfc02a4081827a02040948fd302990516a708019028a031c144831e828b006406680d3018e34740248283063d) (ReplayFast.packedGroup 6 0x19403480191e7201aa009c01322ea0064008806b0155004e014858306fe0ddc0a3819f001a002c09a8019002214dc78c80271c1e010c31d86cd009600d4184801303a20ce4018401381ca004c07d80cb017d012e006801900f21c04079965302921e6c20380690ce1010e01480a2804f01e407a878b00da1d7c013400d8032010c127814700aa012c00880430bfe17ec2fa801903de093c09a805d00c20644b9c804f0112020c00640618016167402a80ad0096004402185ff0bf61f042fa801903de093c2df85bd253641c4363909703220d04029871319da0354683405d8016167402a80ad0096004402185ff0bf61f042fa801903de093c2df85bd026a0644030805d2e71018600c8043049e0644005859d00aa02b402580110bfe17ec3e085f503de16fc2de813506fe013c02ed29b0d8e425c1a080578cb22c8a027c1c1009d01560258011008617fc00c81ef049e04d4014803b03225ce451881470205013e51881028097010c2ff85fb0bea00642e085bf026a01e40bf878501160dfc9c282270019010e025805700aa012c2fb80032b4201e42de85c100861a6c02b814700220174b1d8191033e002c2ce80ad0b7e04d400c86c9009a2c8c027871302f6412202ec37f00af012c00185f700f216f42e080432b4204d400c805700f6022408c4057801601e42de85c10096010c00185f70bde568400c9385026a004402981c1074e0462029c0a11781013e5918d0514da33dc07f8c30809716fc00c8011003e0064023c01100bd010e0c1800280831454287816100f203d40c08165081d00f672a8e530daa395a01bc023009500ce02080c2805f053458f402da1d232aa015c43d01a5009e0b281490f8900860cc87c4803f09fcb1e401d810202d40a640158cca3472009d00b01de3e02006c1db0209002e00c800b002600b4044837306fe029c00a86f3001a045408c400d801600641bf8373014e0034008801f003a19acba0401f8016004c016801901120dfc1b980a7002a1bcc08c401d8016004c0168019011200541bf8373014e0a24253807704960034008800b06fe03aa00ac00b06fe0dcc0574013801a002c00c801106e60dfc053912d0112004c032801f0a121d9c2da86f31aca129c08c40138016003400c801106fe439cb00400d80160dfc0018029003200341678583001600442d885b30a1210f402185fb06e61f84b1a8026801b000c014800b003200342fb8013225a07842c185b10a12528c00540138032374c1ba812f04fa0612005c019001a004400985090ec61d9c3b48015000601bc8e6843703a2007405585f70b0606b40cd81af048605240059674803b00540098509000653043b380292bee160c2d887690ec652b40088079003a17ec1bb8184803b0ccc09b8060802b008400a80130a121da43b385190a1e1474a568019001a166400e826f2e7200e404980290b0641c48e681e704ea417c218814f0bfe087408c401d801a00640098763004200bc00e8769002201940cd802b225a0ddc7218fdb1f8900be0088069047201cc01540218066005400987690ec614642878509295a006400680110b320ccc09b8339006e02740da817d21ce58d4234858301f6008401740378032004403290112e720ddca6940338066004ca5680150a12530407280290ece0034008881f038200bc7434033859e00cc0098509002a1da43b387630a3200340088377006e4b9c2d68f550aaa1f7c01e803b103e070201ec0192e720b3c03c94ad001a28c40748047050a08440e383f30079011ea568019001a004408c8c090de2039401783f300fe013c6e24037859e00cc00c80152e7252b400685a9006e046401d8c0923f228c4072802f00fe013c6db40378022006400a9739001a08440e08a311c8500ce00a8033050a011a019c0192e72004401b4015802614243b487630032003400881a12e3e0a0c259913d0b6a000c00a811b005600cc01bc1c32e8100ce0088333026e033a015d53f0e7e01ac2ff80648027004c01581a1011a000c019402b8022004c2df8109295a0064006802b006e1f7406b80510bfe17d430081c700a65ce40e08a3100ae3024072802f1be1015e01b8019002616fc084802b0fba035c02881c70231014e0089071018a09d46f381c1009d014600c80112c79011e00c8011030d00de0098377005600ce2df810900c500ae00c81d1002617ec2fb80032b42160c34d94ad001a00cc00180190b3208f4219802b0126577c2b4827b01ad00ce00185830052004c34d85fb0b7e16f400c803306ee1f843658499021900ce0088120802701e40098289002600a400c9739295a3024072800d007600bc0148019002228c46f84013802606548fa4001a1120002009c0190086004c2c1803300a21f8402383770226096401b85b080a3007ca56801100a21e743eb81510416185c0d08163031d014600980330032008c2c1801f008600442cc87dd06ee023400c804b01d5011e83887e10fb60ddc062912d102d00ce00f8019008600440198064808702e413e879f0fb500ce00990710b06007c00c801100660ddc2d9843d2c7900ce00c87dd0fc2082c3ce815102ee068430b811904ea0872009c01f0032004400180330a06141c28585350a5e004c0328043010a082a021c0030042010c008801f00ca0064006837706ca011c2d9973904a2))) (q (ReplayFast.packedGroup 5 0x7c2015c0110042016c00c40218032074401040278d9a4d0a012c4050781008600c80112971007e09f80290232006200ec0112c49005600a878480370044b1e40158022005432281cd0036449c04c87610666007200dc645002a0734008813d0102577a00ac015002f004402f4015802618f43228125000e5ac2009cff3002300541be8011002604040b080c300322bc405d87b903aa036c7b182b31d61004e0b08019047a43a41be8019002204040b08af125ea0de463940118286074404e9635036a004403596b10472077404d8013050a00ca009c37d06f2033411293d108921414871801313ae005613180c28027171c2df816107360f848ba80410f150046008806b2d62173400b830280230de40b080e7045900360088135002600349c2801f00325ce4001810a801b00340178013001600542c2930120de006c001849900422ef45e08bc508ee2ee2010c00b0265006e006802103110056009912d0322003400580110b3a014c038802f00322f0c5e2867d022e04c418a81d8801b004c896800d0032004400a8253031a04ac00480890585005600a80190022006c01081d11a39006e00880130036000c2c185b3086e44b4012401b8022004c00c84ff002b004c006801903be005400d80508043004c896800d00f21d0c3a285c9004d006e2068013225a006400a809500361d0c00681df002217341158013225a006409a8089023204d409c8018802b000c21e85830b65004e00985810a5e00b400a934f0056000c21b84e72672008400c824f002208a468e402d8032004c12780110052008401a40158032004c127800d0022008400a802b8026006412780470043004c09a8019047a00b4b9c401f81ce007c00c40138032004c073801f802252e200dc0110b0a0082009c019001604d4008800d0322051c1bf8013027a006c00f97390056423c0de8045009a26c405080b28057006409a8011001a067c0c8814706fe004c09e807b0036007cb9c8583007258f413e802b076201344d8931d023e39e402b82671d3d007e02f8015802a02e200dc37f002601ec0088147027a0ddc0cf800d003201e43e080c90412006c001816520e2007c0e880190062010cb518091007d010e19c876b2c2d007e00880130f82000c1bf8019028e04f4104807b06ee06440cf8135047a01bc1d8829d2a8e0ce476d4013833e04d400c80132e72010c00f87b1018210cc04981b6803f004c0218019026a5ce42c180110f8a1e6c00f4043803204d4b9c8583047a067c00685950e8e1d0c9a386ff263a10ec827817080270064008801320e200d6001805e804f00442c280588027006400880130006) (q (ReplayFast.packedGroup 4 0x400c801b003208e40108019002e00060088001001a004c198800b00320674024808b000e003c121819f005214dc00192ab002a0ddc2ff930d0066049400281e306120722003c00f003a004c0008049003217ec0928009000e09cc0fa8003001a0cc40058595033e14dc2c1907120c6143c0b890b8803b004c000808b0055004e00c800100260462006c00d001d004e0078019005200ec51897390059002e008800b003200040ce804923f602c4007801923f6000c1218029270a06440f083848023006400081c28017000400f800e8003065400c800f00221654006800b005e071c0e280230422083c14281ff02de000400981b52c6a0744039817d003a01a42c185a900fa3d54143803d07ee3452009c001001e00bc0cf8019006a039422a80250006004a012c58329821264202852f27590006011800f005e067c0058595035a006411880932e72160c01b803902ca000421e806f004a009a000c00f005e003407b90710016067c49486cd0062000474e403182de000401886d51d3500e60078583001605bc2ca8019049a00740788201009a041c9438e9c8023004404740358022063a019c0110d2d00c60088e7e805f00441c0402d8022390a015c0130031007600e8018801f0084015802d0022003a016c0110056039c00c81c3038e) (ReplayFast.packedGroup 0 0x781350042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38834 : (runProg 6 (evenMask 217) (s38834,get4 s38834 0) p38834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h64 h76 h78 h87 h88 h93 h96 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R (R Z7747 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1017,(R (R Z4734 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u45 Z1892 45),(R Z5191 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R Z6908 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3656,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u88 Z1243 88),Z4874,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2060,Z5349,Z2060,Z2060⟩,⟨Z2754,(R Z7141 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z383,Z3873,Z383,Z383⟩,⟨Z1394,(R (R Z4957 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u43 Z2225 43),Z5648,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z7302 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4114 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u96 Z1674 96) u128 128),(R Z5057 u78 78),(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,⟨(R u109 Z2356 109),Z6310,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3098,(R Z7453 u30 30),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z4753 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1962,Z5221,Z1962,Z1962⟩,⟨Z2633,Z6960,Z2633,Z2633⟩⟩,⟨⟨Z249,Z3708,Z249,Z249⟩,⟨Z1307,Z4897,Z1307,Z1307⟩,⟨Z2081,Z5431,Z2081,Z2081⟩,⟨Z2781,(R Z7173 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z406,(R Z3979 u78 78),Z406,Z406⟩,⟨(R Z1437 u12 12),(R (R Z4988 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2242,Z5801,Z2242,Z2242⟩,⟨Z2973,(R Z7327 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u96 Z823 96),(R Z4180 u78 78),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1772,(R Z5084 u78 78),Z1772,Z1772⟩,⟨(R Z2457 u16 16),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3153 u93 93),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R (R Z7845 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1126,Z4782,Z1126,Z1126⟩,⟨Z1989,Z5254,Z1989,Z1989⟩,⟨Z2669,(R Z7007 u30 30),Z2669,Z2669⟩⟩,⟨⟨Z296,Z3761,Z296,Z296⟩,⟨Z1338,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1338,Z1338⟩,⟨Z2099,Z5480,Z2099,Z2099⟩,⟨Z2821,(R Z7218 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z505,(R (R Z4056 u12 12) u76 76),Z505,Z505⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5025 u12 12) u76 76),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2301 45),Z5852,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R (R Z7363 u16 16) u30 30),Z2994,Z2994⟩⟩,⟨⟨Z920,Z4422,Z920,Z920⟩,⟨(R u107 Z1827 107),(R Z5124 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),Z6734,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3206 u128 128),(R Z7598 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1161 23),Z4812,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2043,Z5299,Z2043,Z2043⟩,⟨(R u113 Z2712 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z3818,Z348,Z348⟩,⟨Z1355,(R (R Z4935 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2197,Z5596,Z2197,Z2197⟩,⟨(R Z2863 u24 24),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4091 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1592 23),(R (R Z5041 u12 12) u76 76),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2324 109),(R Z6066 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3035 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z984 u87 87),Z4604,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1875,(R Z5168 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2525 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3262 u128 128),(R Z7701 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R Z7771 u30 30),(R u65 Z21 65)⟩,⟨(R u88 Z1021 88),(R (R Z4739 u12 12) u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z1925 109),Z5199,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),(R Z6919 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3671,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1247 88) 96),Z4879,(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2064,Z5382,Z2064,Z2064⟩,⟨Z2762,Z7146,Z2762,Z2762⟩⟩,⟨⟨(R u88 Z387 88),Z3877,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1407,(R (R Z4961 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z5672,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z7307 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z750,(R (R Z4119 u12 12) u76 76),Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2361 109),(R Z6498 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3102,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R (R Z7811 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1093 u93 93),(R Z4760 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1967,Z5240,Z1967,Z1967⟩,⟨Z2648,Z6966,Z2648,Z2648⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨Z1315,Z4901,Z1315,Z1315⟩,⟨Z2085,Z5439,Z2085,Z2085⟩,⟨Z2785,(R (R Z7179 u16 16) u30 30),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1444 96),(R (R Z4994 u12 12) u76 76),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u43 Z2247 43),Z5816,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2979,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4222,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R Z5090 u78 78),Z1778,Z1778⟩,⟨Z2476,Z6629,Z2476,Z2476⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7579 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R (R Z7852 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1131,Z4791,Z1131,Z1131⟩,⟨Z1993,Z5281,Z1993,Z1993⟩,⟨Z2674,Z7011,Z2674,Z2674⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1342,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5487,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2835 u87 87),(R Z7239 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4062 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u96 Z1560 96),(R (R Z5029 u12 12) u76 76),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u45 Z2310 45),Z5862,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2998,(R (R Z7368 u16 16) u30 30),Z2998,Z2998⟩⟩,⟨⟨Z926,Z4450,Z926,Z926⟩,⟨Z1849,(R Z5132 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z6745,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z160,Z3596,Z160,Z160⟩,⟨(R u23 Z1165 23),Z4831,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2048,Z5306,Z2048,Z2048⟩,⟨(R u113 Z2719 113),(R Z7065 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3830,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1359,(R (R Z4940 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2204,Z5621,Z2204,Z2204⟩,⟨Z2867,(R (R Z7277 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4098 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1617,(R (R Z5045 u12 12) u76 76),Z1617,Z1617⟩,⟨(R u109 Z2328 109),Z6094,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3044 107),Z7412,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z989,Z4644,Z989,Z989⟩,⟨Z1879,(R Z5174 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2530 49),Z6861,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3322,Z7707,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u88 Z1028 88),(R (R Z4745 u12 12) u76 76),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1943,Z5207,Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z6928 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,Z4884,Z1278,Z1278⟩,⟨Z2068,Z5395,Z2068,Z2068⟩,⟨Z2771,Z7155,Z2771,Z2771⟩⟩,⟨⟨(R u88 Z393 88),Z3881,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1411,(R (R Z4965 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u107 Z2234 107),Z5695,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2957,(R Z7316 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z772,(R Z4142 u78 78),Z772,Z772⟩,⟨Z1742,(R Z5069 u78 78),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6534 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7492 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7819,(R u1 Z42 1)⟩,⟨Z1102,(R Z4765 u78 78),Z1102,Z1102⟩,⟨Z1973,Z5244,Z1973,Z1973⟩,⟨Z2652,(R (R Z6991 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨Z272,Z3733,Z272,Z272⟩,⟨Z1322,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1322,Z1322⟩,⟨Z2089,Z5445,Z2089,Z2089⟩,⟨(R u23 Z2796 23),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z466,Z4032,Z466,Z466⟩,⟨(R u96 Z1452 96),(R (R Z4998 u12 12) u76 76),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u107 Z2270 107),Z5825,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,(R Z7349 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4292,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z5098 u78 78),Z1782,Z1782⟩,⟨(R Z2484 u128 128),Z6694,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3189,Z7585,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1135 88),Z4797,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2006,Z5285,Z2006,Z2006⟩,⟨Z2678,(R (R Z7021 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u23 Z320 23),Z3794,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1346,(R (R Z4925 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5500,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2839 u87 87),(R (R Z7247 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4072 u12 12) u76 76),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u29 Z1584 29),(R (R Z5033 u12 12) u76 76),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2314 109),(R (R Z5950 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R Z7379 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z932,Z4460,Z932,Z932⟩,⟨Z1858,(R Z5137 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R Z6774 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3236 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3633,Z177,Z177⟩,⟨(R (R u23 Z1170 23) u24 24),Z4844,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2052,Z5310,Z2052,Z2052⟩,⟨Z2731,Z7089,Z2731,Z2731⟩⟩,⟨⟨Z360,Z3858,Z360,Z360⟩,⟨Z1365,(R (R Z4946 u12 12) u76 76),Z1365,Z1365⟩,⟨(R u43 Z2212 43),Z5630,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2873 88),(R (R Z7291 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4105 u12 12) u76 76),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u96 Z1654 96),(R (R Z5049 u12 12) u76 76),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u45 Z2332 45),(R Z6198 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,(R Z7435 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z997,Z4696,Z997,Z997⟩,⟨Z1883,(R Z5179 u78 78),Z1883,Z1883⟩,⟨(R u113 Z2550 113),(R Z6892 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R (R Z7731 u64 64) u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u88 Z1033 88),(R (R Z4749 u12 12) u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1953,Z5214,Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R Z6937 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u93 93),Z4888,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2077,Z5411,Z2077,Z2077⟩,⟨Z2776,Z7164,Z2776,Z2776⟩⟩,⟨⟨Z397,Z3885,Z397,Z397⟩,⟨Z1417,(R (R Z4984 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u107 Z2238 107),Z5792,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2963,(R (R Z7323 u16 16) u30 30),Z2963,Z2963⟩⟩,⟨⟨Z776,(R Z4158 u78 78),Z776,Z776⟩,⟨Z1756,(R Z5076 u78 78),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6582 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3137 109),Z7517,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R (R Z7831 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u88 Z1122 88),Z4772,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1982,Z5250,Z1982,Z1982⟩,⟨Z2662,(R Z7002 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨(R Z1330 u30 30),(R (R (R Z4912 u12 12) u76 76) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2093,Z5453,Z2093,Z2093⟩,⟨Z2815,Z7200,Z2815,Z2815⟩⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,⟨(R u29 Z1477 29),(R (R Z5021 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2276 107),Z5833,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,(R Z7358 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z905,Z4340,Z905,Z905⟩,⟨(R u43 Z1793 43),(R Z5118 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2496 49),(R Z6715 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3202,Z7594,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z4805,Z1140,Z1140⟩,⟨Z2021,Z5291,Z2021,Z2021⟩,⟨(R u49 Z2687 49),Z7025,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z333,Z3810,Z333,Z333⟩,⟨Z1351,(R (R Z4931 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2175,Z5590,Z2175,Z2175⟩,⟨Z2846,(R (R Z7256 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4076 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1588 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2319 109),(R Z5994 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3019 43),(R Z7388 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u23 Z941 23),Z4484,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1866,(R Z5161 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2521 113),Z6795,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,Z7695,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3641,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1239 88),Z4869,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2056,Z5344,Z2056,Z2056⟩,⟨Z2745,Z7118,Z2745,Z2745⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3862,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1383,(R (R Z4950 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u43 Z2221 43),Z5636,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u88 Z2885 88),(R Z7297 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4109 u12 12) u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u96 (R u88 Z1662 88) 96),(R (R Z5053 u12 12) u76 76),(R u96 (R u88 Z1662 88) 96),(R u96 (R u88 Z1662 88) 96)⟩,⟨(R u45 Z2336 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3076,(R (R Z7443 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z1004,Z4716,Z1004,Z1004⟩,⟨Z1887,(R Z5187 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2554 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,(R Z7736 u30 30),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z7764,(R u1 Z18 1)⟩,⟨Z1018,(R (R Z4735 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1913,(R Z5192 u78 78),Z1913,Z1913⟩,⟨Z2574,Z6915,Z2574,Z2574⟩⟩,⟨⟨Z194,Z3658,Z194,Z194⟩,⟨(R u96 (R u88 Z1244 88) 96),Z4875,(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨Z2061,Z5360,Z2061,Z2061⟩,⟨Z2755,(R Z7142 u30 30),Z2755,Z2755⟩⟩,⟨⟨Z384,Z3874,Z384,Z384⟩,⟨Z1395,(R (R Z4958 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u107 Z2226 107),Z5650,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2930 113),(R Z7303 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4116 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),Z6320,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3099 u128 128),(R Z7456 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R (R (R Z7796 u30 30) u64 64) u128 128),Z35⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4755 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1964,Z5235,Z1964,Z1964⟩,⟨Z2645,(R Z6962 u30 30),Z2645,Z2645⟩⟩,⟨⟨Z261,Z3710,Z261,Z261⟩,⟨Z1309,Z4898,Z1309,Z1309⟩,⟨Z2082,Z5435,Z2082,Z2082⟩,⟨Z2782,(R Z7175 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z414 1),(R Z3980 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1440 96),(R (R Z4989 u12 12) u76 76),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u43 Z2243 43),Z5807,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,(R Z7328 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4188 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1774,(R Z5085 u78 78),Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z6616,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7545 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R (R Z7847 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1127,Z4783,Z1127,Z1127⟩,⟨Z1990,Z5255,Z1990,Z1990⟩,⟨Z2671,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z297 u78 78),Z3762,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1339,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1339,Z1339⟩,⟨Z2100,Z5483,Z2100,Z2100⟩,⟨Z2827,Z7225,Z2827,Z2827⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4058 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5026 u12 12) u76 76),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 Z2306 45),Z5857,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2995,(R (R Z7364 u16 16) u30 30),Z2995,Z2995⟩⟩,⟨⟨Z922,Z4424,Z922,Z922⟩,⟨(R u107 Z1828 107),(R Z5125 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),Z6735,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3207 u128 128),(R Z7600 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨(R u23 Z1162 23),Z4826,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2044,Z5300,Z2044,Z2044⟩,⟨(R u113 Z2713 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3823,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1356,(R (R Z4936 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2201,Z5617,Z2201,Z2201⟩,⟨(R (R Z2864 u24 24) u64 64),Z7270,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4092 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u96 Z1604 96),(R (R Z5042 u12 12) u76 76),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u109 Z2325 109),Z6070,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3037 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z985 u87 87),Z4624,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1876,(R Z5169 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2526 49),(R Z6851 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R Z7703 u30 30),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R Z7772 u30 30),(R u65 Z22 65)⟩,⟨(R u88 Z1022 88),(R (R Z4742 u12 12) u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z1930 109),Z5204,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R Z1250 u87 87) 88),Z4880,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2065,Z5392,Z2065,Z2065⟩,⟨Z2763,Z7149,Z2763,Z2763⟩⟩,⟨⟨(R u88 Z389 88),Z3878,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1408,(R (R Z4962 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u107 Z2230 107),Z5677,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R (R Z7311 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨Z755,(R (R Z4120 u12 12) u76 76),Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),Z6506,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3103 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R (R Z7816 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4761 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1968,Z5241,Z1968,Z1968⟩,⟨Z2649,(R (R Z6970 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨Z1316,Z4902,Z1316,Z1316⟩,⟨Z2086,Z5440,Z2086,Z2086⟩,⟨Z2786,(R Z7181 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z449 65),Z4004,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1446 96),(R (R Z4995 u12 12) u76 76),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u43 Z2248 43),Z5818,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R Z7343 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R Z5093 u78 78),Z1779,Z1779⟩,⟨Z2479,Z6638,Z2479,Z2479⟩,⟨(R (R Z3182 u30 30) u64 64),Z7580,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1132 88),Z4792,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1994,Z5282,Z1994,Z1994⟩,⟨Z2675,(R (R Z7015 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u23 Z308 23),Z3769,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1343,(R (R Z4921 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5491,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2836 u87 87),Z7240,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4063 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5030 u12 12) u76 76),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2311 45),Z5869,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z927,Z4452,Z927,Z927⟩,⟨Z1850,(R Z5133 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3232 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3613,Z164,Z164⟩,⟨(R u23 Z1166 23),Z4834,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2049,Z5307,Z2049,Z2049⟩,⟨(R u113 Z2720 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨Z1360,(R (R Z4943 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2205,Z5622,Z2205,Z2205⟩,⟨Z2869,(R (R Z7286 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4100 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5046 u12 12) u76 76),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2329,(R Z6134 u30 30),Z2329,Z2329⟩,⟨(R u107 Z3045 107),(R Z7414 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z991,Z4676,Z991,Z991⟩,⟨Z1880,(R Z5175 u78 78),Z1880,Z1880⟩,⟨(R u49 Z2531 49),(R Z6885 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,(R (R Z7711 u64 64) u128 128),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R Z7778 u30 30),(R u65 Z26 65)⟩,⟨Z1029,(R (R Z4746 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1944,Z5209,Z1944,Z1944⟩,⟨(R u113 Z2605 113),(R Z6930 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3682,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,Z4885,Z1283,Z1283⟩,⟨Z2069,Z5399,Z2069,Z2069⟩,⟨Z2772,Z7158,Z2772,Z2772⟩⟩,⟨⟨Z394,Z3882,Z394,Z394⟩,⟨Z1412,(R (R Z4979 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z5697,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2958,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z773,(R Z4144 u78 78),Z773,Z773⟩,⟨Z1746,(R Z5070 u78 78),Z1746,Z1746⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6542,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7498,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7821,(R u1 Z43 1)⟩,⟨Z1105,(R Z4766 u78 78),Z1105,Z1105⟩,⟨Z1979,Z5245,Z1979,Z1979⟩,⟨Z2653,(R Z6992 u30 30),Z2653,Z2653⟩⟩,⟨⟨Z273,Z3735,Z273,Z273⟩,⟨Z1323,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1323,Z1323⟩,⟨Z2090,Z5446,Z2090,Z2090⟩,⟨(R u23 Z2797 23),Z7191,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,⟨Z1454,(R (R Z4999 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u107 Z2271 107),Z5828,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2987,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4308,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R Z5099 u78 78),Z1784,Z1784⟩,⟨(R Z2485 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3191,Z7586,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1137 88),Z4798,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2017,Z5288,Z2017,Z2017⟩,⟨Z2679,Z7022,Z2679,Z2679⟩⟩,⟨⟨Z328,Z3795,Z328,Z328⟩,⟨Z1347,(R (R Z4928 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2155,Z5503,Z2155,Z2155⟩,⟨Z2840,(R Z7248 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4073 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1585 29),(R (R Z5034 u12 12) u76 76),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2315 109),Z5962,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3015 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z933,Z4464,Z933,Z933⟩,⟨Z1859,(R Z5157 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R Z6775 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3237,(R Z7688 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z180,Z3635,Z180,Z180⟩,⟨(R (R u23 Z1172 23) u24 24),Z4847,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2053,Z5324,Z2053,Z2053⟩,⟨Z2734,(R Z7098 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z366,Z3859,Z366,Z366⟩,⟨Z1371,(R (R Z4947 u12 12) u76 76),Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z5632,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2876 88),(R (R Z7292 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4106 u12 12) u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u96 (R u88 Z1656 88) 96),(R (R Z5050 u12 12) u76 76),(R u96 (R u88 Z1656 88) 96),(R u96 (R u88 Z1656 88) 96)⟩,⟨(R u45 Z2333 45),Z6206,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3073 u64 64),Z7436,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z998,Z4700,Z998,Z998⟩,⟨Z1884,(R Z5180 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z6893,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R (R Z7732 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7787 u30 30),(R u65 Z30 65)⟩,⟨(R u88 Z1034 88),(R (R Z4750 u12 12) u76 76),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1955,Z5217,Z1955,Z1955⟩,⟨(R u113 Z2617 113),Z6949,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,Z4892,Z1304,Z1304⟩,⟨Z2078,Z5414,Z2078,Z2078⟩,⟨Z2777,(R (R Z7169 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u88 Z398 88),Z3886,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1422,(R (R Z4985 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u107 Z2239 107),Z5795,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2965,(R Z7324 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u96 Z811 96),(R Z4160 u78 78),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1768,(R Z5079 u78 78),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6594 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3139 109),(R (R Z7530 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7833,(R u65 Z63 65)⟩,⟨(R u88 Z1123 88),Z4775,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1984,Z5251,Z1984,Z1984⟩,⟨Z2663,(R Z7004 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z289,Z3758,Z289,Z289⟩,⟨Z1334,(R (R (R Z4913 u12 12) u76 76) u78 78),Z1334,Z1334⟩,⟨Z2095,Z5473,Z2095,Z2095⟩,⟨Z2816,(R (R Z7201 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4050 u12 12) u76 76) u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z5022 u12 12) u76 76),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R Z2294 u76 76),Z5834,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2991,(R Z7360 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z906,Z4348,Z906,Z906⟩,⟨(R u107 Z1815 107),(R Z5119 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),Z6717,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3203,Z7595,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,Z4808,Z1146,Z1146⟩,⟨Z2022,Z5295,Z2022,Z2022⟩,⟨(R u49 Z2688 49),Z7027,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z335,Z3813,Z335,Z335⟩,⟨Z1352,(R (R Z4932 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2176,Z5592,Z2176,Z2176⟩,⟨Z2852,(R Z7257 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4086 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1589 23),(R (R Z5038 u12 12) u76 76),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2320 109),Z6034,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z960,Z4589,Z960,Z960⟩,⟨Z1869,(R Z5163 u78 78),Z1869,Z1869⟩,⟨Z2522,(R (R Z6805 u64 64) u128 128),Z2522,Z2522⟩,⟨(R Z3258 u128 128),(R (R Z7696 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z190,Z3652,Z190,Z190⟩,⟨(R u88 Z1240 88),Z4871,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2057,Z5346,Z2057,Z2057⟩,⟨Z2748,(R Z7137 u30 30),Z2748,Z2748⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨Z1385,(R (R Z4951 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u43 Z2222 43),Z5639,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),(R (R Z7298 u16 16) u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4110 u12 12) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u96 Z1663 96),(R (R Z5054 u12 12) u76 76),(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u45 Z2337 45),(R Z6270 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3077 u64 64),(R Z7444 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1005,Z4724,Z1005,Z1005⟩,⟨Z1888,(R Z5188 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2555 113),(R Z6901 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7737 u30 30),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R (R Z7768 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1019,(R (R Z4736 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u109 Z1918 109),Z5195,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R (R Z6916 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3661,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 (R u88 Z1245 88) 96),Z4876,(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨Z2062,Z5361,Z2062,Z2062⟩,⟨Z2756,(R Z7143 u30 30),Z2756,Z2756⟩⟩,⟨⟨(R u88 Z385 88),Z3875,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R (R Z4959 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u107 Z2227 107),Z5651,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),(R Z7305 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4117 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2358 109),(R Z6366 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3100 u128 128),(R Z7457 u30 30),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z7801,(R u1 Z36 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4756 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1965,Z5238,Z1965,Z1965⟩,⟨Z2646,Z6964,Z2646,Z2646⟩⟩,⟨⟨Z262,Z3712,Z262,Z262⟩,⟨Z1310,Z4899,Z1310,Z1310⟩,⟨Z2083,Z5437,Z2083,Z2083⟩,⟨Z2783,(R Z7177 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z3984,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1441,(R (R Z4990 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u43 Z2244 43),Z5812,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2976,(R Z7329 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4196,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R Z5087 u78 78),Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6626 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R (R Z7848 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1128,Z4786,Z1128,Z1128⟩,⟨Z1991,Z5257,Z1991,Z1991⟩,⟨Z2672,Z7009,Z2672,Z2672⟩⟩,⟨⟨(R Z298 u78 78),Z3763,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1340,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1340,Z1340⟩,⟨Z2101,Z5484,Z2101,Z2101⟩,⟨Z2830,(R (R Z7226 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4060 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u96 Z1556 96),(R (R Z5027 u12 12) u76 76),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u45 Z2307 45),Z5858,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2996,(R (R Z7365 u16 16) u30 30),Z2996,Z2996⟩⟩,⟨⟨Z923,Z4438,Z923,Z923⟩,⟨Z1833,(R Z5126 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R Z6739 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3208 u128 128),(R Z7601 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z148,Z3593,Z148,Z148⟩,⟨(R u23 Z1163 23),Z4829,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2046,Z5301,Z2046,Z2046⟩,⟨(R u113 Z2714 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3826,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1357,(R (R Z4937 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2202,Z5618,Z2202,Z2202⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4094 u12 12) u76 76),Z618,Z618⟩,⟨(R u96 Z1605 96),(R (R Z5043 u12 12) u76 76),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u109 Z2326 109),Z6072,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3041 107),Z7400,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z986,Z4632,Z986,Z986⟩,⟨Z1877,(R Z5170 u78 78),Z1877,Z1877⟩,⟨(R u49 Z2528 49),(R Z6854 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R Z7773 u30 30),(R u65 Z23 65)⟩,⟨(R u88 Z1026 88),(R (R Z4743 u12 12) u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1931 109),Z5205,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),(R Z6925 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,Z4881,Z1254,Z1254⟩,⟨Z2066,Z5393,Z2066,Z2066⟩,⟨Z2768,(R (R Z7151 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z390,Z3879,Z390,Z390⟩,⟨Z1409,(R (R Z4963 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u107 Z2232 107),Z5678,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2947,(R Z7314 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z758,(R Z4124 u78 78),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6514,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3104 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R (R Z7817 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1095,(R Z4763 u78 78),Z1095,Z1095⟩,⟨Z1969,Z5242,Z1969,Z1969⟩,⟨Z2650,(R Z6983 u30 30),Z2650,Z2650⟩⟩,⟨⟨Z269,Z3719,Z269,Z269⟩,⟨Z1317,Z4903,Z1317,Z1317⟩,⟨Z2087,Z5441,Z2087,Z2087⟩,⟨Z2787,(R Z7184 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,⟨Z1448,(R (R Z4996 u12 12) u76 76),Z1448,Z1448⟩,⟨(R u43 Z2250 43),Z5819,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,(R (R Z7344 u16 16) u30 30),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4266,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R Z5094 u78 78),Z1780,Z1780⟩,⟨(R Z2482 u128 128),(R (R Z6649 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3183 u30 30),Z7583,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨(R u88 Z1133 88),Z4795,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1995,Z5283,Z1995,Z1995⟩,⟨Z2676,Z7016,Z2676,Z2676⟩⟩,⟨⟨Z309,Z3773,Z309,Z309⟩,⟨Z1344,(R (R Z4922 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5496,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2837 u87 87),Z7244,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4064 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1572,(R (R Z5031 u12 12) u76 76),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z5871,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),(R Z7373 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z930,Z4454,Z930,Z930⟩,⟨Z1853,(R Z5135 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R Z6766 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3234 u64 64),(R (R Z7617 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3620,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u23 Z1167 23),Z4835,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2050,Z5308,Z2050,Z2050⟩,⟨(R u113 Z2725 113),(R Z7073 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨Z1361,(R (R Z4944 u12 12) u76 76),Z1361,Z1361⟩,⟨Z2206,Z5623,Z2206,Z2206⟩,⟨(R u88 Z2870 88),Z7288,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4102 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u96 Z1652 96),(R (R Z5047 u12 12) u76 76),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u45 Z2330 45),Z6174,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3047,(R (R Z7422 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z992,Z4684,Z992,Z992⟩,⟨Z1881,(R Z5176 u78 78),Z1881,Z1881⟩,⟨(R u49 Z2532 49),Z6887,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,Z7728,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z4747 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1947,Z5210,Z1947,Z1947⟩,⟨(R u113 Z2613 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1284,Z4886,Z1284,Z1284⟩,⟨Z2072,Z5405,Z2072,Z2072⟩,⟨Z2774,Z7160,Z2774,Z2774⟩⟩,⟨⟨(R u88 Z395 88),Z3883,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1413,(R (R Z4982 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z5789,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2959,(R Z7321 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z774,(R Z4156 u78 78),Z774,Z774⟩,⟨Z1754,(R Z5071 u78 78),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6550,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7512,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R (R Z7826 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1114,(R Z4767 u78 78),Z1114,Z1114⟩,⟨Z1980,Z5246,Z1980,Z1980⟩,⟨Z2654,(R (R Z7000 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨Z277,Z3738,Z277,Z277⟩,⟨Z1327,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1327,Z1327⟩,⟨Z2091,Z5448,Z2091,Z2091⟩,⟨(R u23 Z2807 23),Z7192,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z477,Z4040,Z477,Z477⟩,⟨(R u96 Z1457 96),(R (R Z5000 u12 12) u76 76),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u107 Z2273 107),Z5830,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2988,(R (R Z7353 u16 16) u30 30),Z2988,Z2988⟩⟩,⟨⟨Z883,Z4318,Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z5101 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2486 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3193,(R (R Z7587 u64 64) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z4800,Z1138,Z1138⟩,⟨Z2018,Z5289,Z2018,Z2018⟩,⟨Z2680,Z7023,Z2680,Z2680⟩⟩,⟨⟨Z330,Z3799,Z330,Z330⟩,⟨Z1348,(R (R Z4929 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2169,Z5505,Z2169,Z2169⟩,⟨Z2841,Z7253,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4074 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z5035 u12 12) u76 76),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2316 109),Z5986,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),(R Z7383 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z934,Z4466,Z934,Z934⟩,⟨Z1862,(R Z5158 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2519 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3248,Z7689,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z186,Z3637,Z186,Z186⟩,⟨(R u23 Z1174 23),Z4848,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2054,Z5340,Z2054,Z2054⟩,⟨Z2736,Z7101,Z2736,Z2736⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3860,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1381,(R (R Z4948 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u43 Z2214 43),Z5634,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2879 88),(R Z7294 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4107 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 Z1657 96),(R (R Z5051 u12 12) u76 76),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u45 Z2334 45),Z6214,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3074 u64 64),Z7440,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z999,Z4704,Z999,Z999⟩,⟨Z1885,(R Z5181 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z6895,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z7733 u30 30),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3454,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1039,(R Z4751 u78 78),Z1039,Z1039⟩,⟨Z1956,Z5218,Z1956,Z1956⟩,⟨Z2626,Z6951,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1305 u93 93),Z4894,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2079,Z5415,Z2079,Z2079⟩,⟨Z2778,(R (R Z7171 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z3974 u12 12) u76 76),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1428,(R (R Z4986 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u107 Z2240 107),Z5798,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2966,(R Z7325 u16 16),Z2966,Z2966⟩⟩,⟨⟨Z812,(R Z4172 u78 78),Z812,Z812⟩,⟨Z1770,(R Z5080 u78 78),Z1770,Z1770⟩,⟨Z2435,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2435,Z2435⟩,⟨(R u109 Z3143 109),(R Z7531 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R (R Z7836 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),Z4776,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1985,Z5252,Z1985,Z1985⟩,⟨Z2665,(R Z7005 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R Z294 u78 78),Z3759,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1335,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1335,Z1335⟩,⟨Z2097,Z5477,Z2097,Z2097⟩,⟨Z2818,Z7216,Z2818,Z2818⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z5023 u12 12) u76 76),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2299 45),Z5843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z907,Z4356,Z907,Z907⟩,⟨(R u107 Z1818 107),(R Z5120 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),Z6718,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3204,(R (R Z7596 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3581,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1159 23),Z4809,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2025,Z5296,Z2025,Z2025⟩,⟨(R u49 Z2693 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z341,Z3816,Z341,Z341⟩,⟨Z1353,(R (R Z4933 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2177,Z5593,Z2177,Z2177⟩,⟨(R Z2861 u64 64),(R Z7261 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4088 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1590 23),(R (R Z5039 u12 12) u76 76),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3031 107),(R Z7393 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z971,Z4592,Z971,Z971⟩,⟨Z1870,(R Z5164 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z6834,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3260 u128 128),(R Z7697 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3653,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z4872,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z2058,Z5347,Z2058,Z2058⟩,⟨Z2749,(R Z7139 u30 30),Z2749,Z2749⟩⟩,⟨⟨Z381,Z3866,Z381,Z381⟩,⟨Z1388,(R (R Z4953 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u43 Z2223 43),Z5646,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R Z7299 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4111 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u96 (R u88 Z1665 88) 96),(R (R Z5055 u12 12) u76 76),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨(R u45 Z2338 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3078 u64 64),Z7451,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1009,Z4732,Z1009,Z1009⟩,⟨Z1889,(R Z5189 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2556 113),Z6906,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R Z7739 u30 30),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R Z7769 u30 30),(R u65 Z20 65)⟩,⟨(R u88 Z1020 88),(R (R Z4738 u12 12) u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u109 Z1924 109),Z5196,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z6918 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3665,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1246 88),Z4878,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2063,Z5362,Z2063,Z2063⟩,⟨Z2757,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨Z1403,(R (R Z4960 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u107 Z2228 107),Z5652,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4118 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3101 u128 128),(R Z7459 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R (R Z7807 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R Z1091 u87 87),(R Z4759 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1966,Z5239,Z1966,Z1966⟩,⟨Z2647,Z6965,Z2647,Z2647⟩⟩,⟨⟨Z263,Z3713,Z263,Z263⟩,⟨Z1311,Z4900,Z1311,Z1311⟩,⟨Z2084,Z5438,Z2084,Z2084⟩,⟨Z2784,(R Z7178 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1443,(R (R Z4993 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u43 Z2245 43),Z5814,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z7330 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4202,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1777,(R Z5089 u78 78),Z1777,Z1777⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6628 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7578,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R (R Z7851 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1129,Z4790,Z1129,Z1129⟩,⟨Z1992,Z5278,Z1992,Z1992⟩,⟨Z2673,Z7010,Z2673,Z2673⟩⟩,⟨⟨(R Z299 u78 78),Z3764,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1341,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5485,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,Z7238,Z2834,Z2834⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4061 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u96 Z1558 96),(R (R Z5028 u12 12) u76 76),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u45 Z2309 45),Z5860,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2997,(R (R Z7366 u16 16) u30 30),Z2997,Z2997⟩⟩,⟨⟨Z924,Z4448,Z924,Z924⟩,⟨Z1837,(R Z5130 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3210 u128 128),(R Z7603 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z151,Z3595,Z151,Z151⟩,⟨(R u23 Z1164 23),Z4830,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2047,Z5302,Z2047,Z2047⟩,⟨(R u113 Z2718 113),Z7051,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3829,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1358,(R (R Z4939 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2203,Z5619,Z2203,Z2203⟩,⟨(R (R Z2866 u24 24) u64 64),Z7272,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4096 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u96 Z1608 96),(R (R Z5044 u12 12) u76 76),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2327 109),Z6074,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3042 107),(R (R Z7410 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4636,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,(R Z5171 u78 78),Z1878,Z1878⟩,⟨(R u49 Z2529 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,Z7706,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R Z7774 u30 30),(R u65 Z24 65)⟩,⟨(R u88 Z1027 88),(R (R Z4744 u12 12) u76 76),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1936 109),Z5206,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2603 113),(R Z6927 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3677,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1255 29),Z4882,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,Z5394,Z2067,Z2067⟩,⟨Z2769,Z7152,Z2769,Z2769⟩⟩,⟨⟨(R u88 Z391 88),Z3880,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1410,(R (R Z4964 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u107 Z2233 107),Z5679,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2956,(R Z7315 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z764,(R Z4138 u78 78),Z764,Z764⟩,⟨Z1731,(R Z5067 u78 78),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6518,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R (R Z7488 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,Z7818,(R u1 Z41 1)⟩,⟨Z1101,(R Z4764 u78 78),Z1101,Z1101⟩,⟨Z1970,Z5243,Z1970,Z1970⟩,⟨Z2651,Z6988,Z2651,Z2651⟩⟩,⟨⟨Z270,Z3724,Z270,Z270⟩,⟨Z1321,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1321,Z1321⟩,⟨Z2088,Z5442,Z2088,Z2088⟩,⟨Z2795,(R Z7186 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,⟨(R u96 Z1450 96),(R (R Z4997 u12 12) u76 76),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u107 Z2269 107),Z5822,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2985,(R Z7345 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4268,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z5095 u78 78),Z1781,Z1781⟩,⟨Z2483,(R (R Z6650 u64 64) u128 128),Z2483,Z2483⟩,⟨(R (R Z3184 u30 30) u64 64),Z7584,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),Z4796,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1996,Z5284,Z1996,Z1996⟩,⟨Z2677,Z7018,Z2677,Z2677⟩⟩,⟨⟨(R u23 Z310 23),Z3793,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1345,(R (R Z4924 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5499,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2838 u87 87),Z7246,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z512,(R (R Z4070 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z5032 u12 12) u76 76),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2313 109),Z5872,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3009 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z931,Z4458,Z931,Z931⟩,⟨Z1856,(R Z5136 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3235 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z174,Z3632,Z174,Z174⟩,⟨(R u23 Z1168 23),Z4837,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2051,Z5309,Z2051,Z2051⟩,⟨(R u113 Z2726 113),(R Z7086 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,Z3854,Z357,Z357⟩,⟨Z1362,(R (R Z4945 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u43 Z2210 43),Z5628,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2872,(R (R Z7289 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4104 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R (R Z5048 u12 12) u76 76),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u45 Z2331 45),Z6178,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,Z7434,Z3052,Z3052⟩⟩,⟨⟨Z993,Z4688,Z993,Z993⟩,⟨Z1882,(R Z5177 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2549 113),Z6888,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,(R (R Z7729 u64 64) u128 128),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7783 u30 30),(R u65 Z28 65)⟩,⟨(R u88 Z1032 88),(R (R Z4748 u12 12) u76 76),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1950,Z5213,Z1950,Z1950⟩,⟨(R u113 Z2614 113),Z6935,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1301 u93 93),Z4887,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2076,Z5408,Z2076,Z2076⟩,⟨Z2775,(R (R Z7162 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u88 Z396 88),Z3884,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1415,(R (R Z4983 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u107 Z2237 107),Z5791,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2962,(R Z7322 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z775,(R Z4157 u78 78),Z775,Z775⟩,⟨Z1755,(R Z5075 u78 78),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6574 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3134 109),(R Z7513 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R (R Z7829 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z1119 u24 24) u30 30),Z4769,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1981,Z5249,Z1981,Z1981⟩,⟨Z2659,(R Z7001 u30 30),Z2659,Z2659⟩⟩,⟨⟨Z283,Z3739,Z283,Z283⟩,⟨(R Z1329 u30 30),(R (R (R Z4909 u12 12) u76 76) u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2092,Z5449,Z2092,Z2092⟩,⟨Z2808,(R Z7193 u30 30),Z2808,Z2808⟩⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,⟨(R Z1463 u76 76),(R (R Z5001 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u107 Z2274 107),Z5832,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2989,(R Z7354 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z894,Z4322,Z894,Z894⟩,⟨(R u43 Z1792 43),(R Z5115 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2490 49),Z6713,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3201,(R Z7588 u30 30),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z4801,Z1139,Z1139⟩,⟨Z2020,Z5290,Z2020,Z2020⟩,⟨(R u49 Z2682 49),Z7024,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z3800,Z331,Z331⟩,⟨Z1350,(R (R Z4930 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2173,Z5507,Z2173,Z2173⟩,⟨Z2843,Z7255,Z2843,Z2843⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4075 u12 12) u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z5036 u12 12) u76 76),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3018 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z936,Z4482,Z936,Z936⟩,⟨Z1863,(R Z5159 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2520 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3252,Z7693,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3639,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z4868,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨Z2055,Z5343,Z2055,Z2055⟩,⟨Z2743,(R (R Z7106 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3861,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1382,(R (R Z4949 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u43 Z2216 43),Z5635,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u88 Z2882 88),(R Z7296 u16 16),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4108 u12 12) u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u96 (R u88 Z1659 88) 96),(R (R Z5052 u12 12) u76 76),(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3075 u64 64),Z7442,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1003,Z4708,Z1003,Z1003⟩,⟨Z1886,(R Z5182 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z6898,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R Z7734 u30 30),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1042,(R Z4752 u78 78),Z1042,Z1042⟩,⟨Z1959,Z5219,Z1959,Z1959⟩,⟨Z2628,Z6954,Z2628,Z2628⟩⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨(R Z1306 u93 93),Z4895,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2080,Z5417,Z2080,Z2080⟩,⟨Z2780,(R (R Z7172 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z401,(R (R Z3976 u12 12) u76 76),Z401,Z401⟩,⟨(R Z1435 u32 32),(R (R Z4987 u12 12) u76 76),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2241 107),Z5800,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2972,(R Z7326 u16 16),Z2972,Z2972⟩⟩,⟨⟨(R u96 Z813 96),(R Z4176 u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1771,(R Z5082 u78 78),Z1771,Z1771⟩,⟨(R Z2456 u64 64),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3145 109),(R Z7536 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R (R Z7841 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),Z4781,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1988,Z5253,Z1988,Z1988⟩,⟨Z2668,(R Z7006 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R Z295 u78 78),Z3760,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1337,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1337,Z1337⟩,⟨Z2098,Z5478,Z2098,Z2098⟩,⟨Z2819,Z7217,Z2819,Z2819⟩⟩,⟨⟨Z495,(R (R Z4054 u12 12) u76 76),Z495,Z495⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5024 u12 12) u76 76),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2300 45),Z5848,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R (R Z7362 u16 16) u30 30),Z2993,Z2993⟩⟩,⟨⟨Z908,Z4364,Z908,Z908⟩,⟨(R u107 Z1819 107),(R Z5123 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3205 u128 128),(R Z7597 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1160 23),Z4810,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2032,Z5298,Z2032,Z2032⟩,⟨(R u113 Z2708 113),Z7032,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3817,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1354,(R (R Z4934 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2178,Z5595,Z2178,Z2178⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7263 u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4089 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1591,(R (R Z5040 u12 12) u76 76),Z1591,Z1591⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4596,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,(R Z5165 u78 78),Z1873,Z1873⟩,⟨(R u49 Z2524 49),(R Z6839 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3261 u128 128),(R Z7699 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3654,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u96 (R u88 Z1242 88) 96),Z4873,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨Z2059,Z5348,Z2059,Z2059⟩,⟨Z2750,(R Z7140 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u88 Z382 88),Z3868,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1391,(R (R Z4954 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u43 Z2224 43),Z5647,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z7301 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,(R (R Z4112 u12 12) u76 76),Z724,Z724⟩,⟨(R u96 (R u88 Z1668 88) 96),(R (R Z5056 u12 12) u76 76),(R u96 (R u88 Z1668 88) 96),(R u96 (R u88 Z1668 88) 96)⟩,⟨(R u45 Z2339 45),Z6306,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3087,(R (R Z7452 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1016 88),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1890,(R Z5190 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2557 113),Z6907,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38834 ok38834)
