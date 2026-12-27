import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31321 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7822176175558769311768) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 8265096207105371308084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 855765297222058004) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261111943) (lf 107213926793244) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 1144006672784883740) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 123159127523406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1949932) (lf 6936777502612443775012) (lf 1949932) (lf 1949932))) (node (node (lf 927828394321764490) (lf 107214598045750) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638464533) (lf 819741997895434270) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 122607492333618) (lf 1777753) (lf 1777753)) (node (lf 8523833451) (lf 846774590507515954) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330428896601853558792) (lf 927820693310242832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685041835) (lf 116559507521576) (lf 12685041835) (lf 12685041835)) (node (lf 1843423) (lf 9395896332) (lf 1843423) (lf 1843423)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 9150395792063801491480) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 9150503894947532996662) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 1098968479770247204) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767399556) (lf 139651063988252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739125901) (lf 819754091852234780) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 950340894362599432) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724918087124272316468) (lf 127554489745446) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88520417976457) (lf 1335360) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702859460757) (lf 8265060166213724373022) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950553) (lf 6936714436824497684488) (lf 16711950553) (lf 16711950553)) (node (lf 1148553160883421374) (lf 1044938474622943292) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269787) (lf 79169132544016) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 139649520484396) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 1044912086343876620) (lf 942187) (lf 942187)) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 8265042148516679974936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 1117002666804314176) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 15973220462) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143965709) (lf 10940039198) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123585039) (lf 136347495432220) (lf 61027123585039) (lf 61027123585039)) (node (lf 102762974726248130400632852) (lf 950367283447365652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 93463857528874) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83417800140907063963435012) (lf 1008919577168183374) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 11274666024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 7231970428395444469768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293453)) (node (node (lf 1302559) (lf 1008885487811166224) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 14227767342) (lf 69823216607263) (lf 69823216607263)) (node (lf 8929278100447367282850) (lf 9529917454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 89620398735384) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 86865713807388) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 17046683712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 91270471270436) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 1144008874291871788) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308920467) (lf 17046683676) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038938879508502) (lf 14966734898) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2039929) (lf 15972810808) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 16644595832) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 900812289283194920) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 10738565132) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 88521357598865) (lf 819738698689249304) (lf 88521357598865) (lf 88521357598865)) (node (lf 1613893) (lf 954862082686713908) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 90169885884436) (lf 15906676933) (lf 15906676933)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 9371702677753190219800) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302198343) (lf 9371954894725486215220) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 855765298430066708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325701) (lf 13086752796) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124898317) (lf 11543085084) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 9150593983432754987092) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 855774093315080228) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 954870335600754742) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299813) (lf 8264961087021922041886) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385241) (lf 630578718380752904) (lf 5973385241) (lf 5973385241)) (node (lf 2056435) (lf 9002857882564526833714) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560971784) (lf 1143993478645252112) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819259547) (lf 136350717116456) (lf 12819259547) (lf 12819259547)) (node (lf 1843297) (lf 134149814779916) (lf 1843297) (lf 1843297)) (lf 3457321))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 113261912113206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 846768000148668454) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 810737553727979550) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 1116991671687872540) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395921) (lf 14161117196) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724918087123332661300) (lf 846767993437749286) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 87970662170760) (lf 918844288233209928) (lf 87970662170760) (lf 87970662170760)) (node (lf 1098981675319574676) (lf 9150512888952648220702) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711884953) (lf 8560036922513145774088) (lf 16711884953) (lf 16711884953)) (node (lf 8523620417) (lf 8560172060188781084734) (lf 8523620417) (lf 8523620417))) (node (node (lf 10671579283) (lf 810727102059282448) (lf 10671579283) (lf 10671579283)) (node (lf 12685058221) (lf 1008906378532012078) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 10738581518) (lf 1990885) (lf 1990885)) (lf 3424567))) (node (node (node (lf 1105927) (lf 107212047613968) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 113259898847256) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 1117004865827602496) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 103364830920760) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017446539126980612) (lf 107213658521640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567594819598) (lf 927851479636181020) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206549) (lf 1826976) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 103366038880306) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 1144030866671910996) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161174) (lf 7527082322370501181480) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 855758701360300040) (lf 2056413) (lf 2056413)) (lf 3490065)) (node (node (lf 10551960982613777367054) (lf 7822320286348798918672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 1144037459110920238) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 9530114062) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 918823944382414872) (lf 22541666230281) (lf 22541666230281)) (node (lf 127554691580068) (lf 954849988058529820) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 7010528450110397169700) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43433863553039) (lf 112163272884270) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638579237) (lf 8264898036627138740254) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023641) (lf 14966816828) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 12617121852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893331) (lf 17046683715) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023605) (lf 1008898681950699560) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 1098966279404814348) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 88521290481808) (lf 954846689523630104) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 1144013269854847028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 738671708118220820) (lf 15369543845) (lf 15369543845)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 954846689523777560) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 900819985864589366) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 747687708834709540) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110511187435657) (lf 113260637044764) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723173) (lf 4295344156) (lf 59927477723173) (lf 59927477723173)) (node (lf 999912930287337614) (lf 139652204838996) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 8560136017098110894116) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 1144021519950659638) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 918821190502973470) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901705) (lf 78074452492296) (lf 8120901705) (lf 8120901705)) (node (lf 8523800639) (lf 1098982770468175928) (lf 8523800639) (lf 8523800639))) (node (node (lf 88520954912905) (lf 756683905322778640) (lf 88520954912905) (lf 88520954912905)) (node (lf 855787295240175770) (lf 100067101294636) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1013431976714764448) (lf 1062926485121597452) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440943))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 900803493190172696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 9371954895824997842998) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 11946688562) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403045515) (lf 107212987432990) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877763674252) (lf 954863182198259740) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1745107) (lf 1071979316256817164) (lf 1745107) (lf 1745107)) (node (lf 136905641205973) (lf 11408965674) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422773267) (lf 13423108168) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 9371954882630858309662) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 104462731952136) (lf 1007709) (lf 1007709)) (lf 3293443)) (node (node (lf 1269899) (lf 7379517363785671557136) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 116553870213166) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990887) (lf 87970460336142) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 9371954879332323426328) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1117005965339246656) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 127554087092280) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 13087604776) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 13690830876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 14161313828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 127555295051826) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136316053) (lf 15033720928) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 98967321215016) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 6936615359831718608908) (lf 1826971) (lf 1826971)) (lf 3293461)) (node (node (lf 88521357582479) (lf 116557896908816) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592313) (lf 7527091336166825705524) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 855761999895183374) (lf 7852564549) (lf 7852564549)) (lf 3408201))) (node (node (node (lf 79791760533807327459983364) (lf 954870333587488792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127554691563656) (lf 1144001175226662940) (lf 127554691563656) (lf 127554691563656)) (node (lf 1062970472097464516) (lf 113263388508236) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 104464611000356) (lf 17114718439) (lf 17114718439))) (node (node (lf 87420906365063) (lf 1597486) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538661834773) (lf 86865713938462) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728663) (lf 1826896) (lf 1728663) (lf 1728663)) (node (lf 136905641238745) (lf 134153036005436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671546515) (lf 83572547584016) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 7822320299542938452008) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 6936723446222775697420) (lf 15101305037) (lf 15101305037)) (lf 3490079)) (node (node (lf 1008894837821472912) (lf 711652308303462424) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 7822338320538517733428) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9932570644) (lf 7047274535) (lf 7047274535)) (lf 3473749)))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 7379508360984463310872) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 90170691354660) (lf 16712016103) (lf 16712016103))) (node (node (lf 7379382255801213173892) (lf 286748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 116553870065692) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 139654620758136) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 11140530214) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250834952) (lf 116561319460928) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322573477) (lf 1116979577060065310) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368585) (lf 747685508200841224) (lf 14564368585) (lf 14564368585)) (node (lf 140204310388927) (lf 9002866895261339729980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972865490711134356) (lf 7822176171160722800656) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126003272882405530) (lf 113261241024556) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 843877) (lf 7231979437793722482700) (lf 843877) (lf 843877)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 1008889885857677336) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044945627757707400) (lf 918844280247222336) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 13154648132) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 918841536971112478) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 112155286831132) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 1004406080526581774) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 11409162282) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 29139004497941) (lf 954875284275494988) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 92363272077352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679963) (lf 846751500763332616) (lf 679963) (lf 679963)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 100065222246416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823350956063) (lf 13422362670) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 91268994875406) (lf 1925315) (lf 1925315)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 107212584484888) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 756691601501437980) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 14227767360) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194458083372) (lf 1062952876890751036) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 918813498284261508) (lf 954870334929666092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 14227767324) (lf 12148170899) (lf 12148170899)) (node (lf 974937) (lf 14966636582) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 13153894456) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813074) (lf 1144037463741677664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558569) (lf 8264961092519480180776) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 7231790286609372577804) (lf 2056395) (lf 2056395)) (lf 3473689)) (node (node (lf 8191210140627843104918) (lf 139647641436176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 100067638165556) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 801728704534691860) (lf 16443580645) (lf 16443580645)) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 89620801110044) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234443) (lf 900812289282998300) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 136353133035596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 129753378816036) (lf 16040960233) (lf 16040960233))) (node (node (lf 113810124955783) (lf 1116991674574110772) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 15839518828) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 130854635290686) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159239) (lf 810727101253779472) (lf 12282159239) (lf 12282159239)) (node (lf 12819341491) (lf 9371864816135868874792) (lf 12819341491) (lf 12819341491)) (node (lf 794719) (lf 9395699724) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 7822347327737772490804) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 6936777493816350752788) (lf 16577798375) (lf 16577798375)) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 116560312827956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 81369229623316) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432581) (lf 13086605340) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898341) (lf 900814488306286620) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 9371954909019137376334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1949928) (lf 801730898994544676) (lf 1949928) (lf 1949928))) (node (node (lf 927828394321764486) (lf 900827140072210486) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64325255864357) (lf 7379517371482252951582) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 1004406082942500914) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 855781789896474674) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573011789929414664) (lf 1008885487810871312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685041819) (lf 9371900844932887904296) (lf 12685041819) (lf 12685041819)) (node (lf 1827023) (lf 127552744914956) (lf 1827023) (lf 1827023)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 98966247473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 112162400469046) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 11141382182) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 756694358199435294) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 98960341893148) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412305) (lf 14161084424) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272185396) (lf 129753513033766) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 720655664502898824) (lf 1597504) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322458773) (lf 9150503881753393463326) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272217) (lf 8560027915313891016712) (lf 15101272217) (lf 15101272217)) (node (lf 9408965512754617893054) (lf 1062952873400860732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080612379) (lf 1008885487811018768) (lf 2080612379) (lf 2080612379)) (node (lf 35738221912093) (lf 1008905279020367918) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 81373390077966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 109961363914776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 13422362688) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 16375873652) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 13087522846) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852390) (lf 524316) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134705007239381) (lf 122606553661476) (lf 134705007239381) (lf 134705007239381)) (node (lf 1117027413064843444) (lf 1098971775351849002) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 83418980840614172431630340) (lf 13826023502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 6715425583125804515368) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827037) (lf 846751502105542664) (lf 1827037) (lf 1827037)) (lf 3375377)) (node (node (lf 10551960965571011592206) (lf 1116971880478670864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 1144030862041055278) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 103363622961166) (lf 7315726437) (lf 7315726437)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 107212584779800) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 900806791724777500) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 112163608428616) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 747687701855387684) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 107214597963822) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 6641584558137745408030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 1728568) (lf 1777875) (lf 1777875)) (node (lf 8121147509) (lf 16375513144) (lf 8121147509) (lf 8121147509))) (node (node (lf 2080579607) (lf 1144050655733727352) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 918826688061112360) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321749) (lf 87970325921804) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 123705863954585) (lf 83567178907672) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 1008905279020466228) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 6567779561946705330196) (lf 15906676901) (lf 15906676901)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 136351522422836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 9002866873271107174420) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 109962102112284) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723179) (lf 1144008871808172060) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 123159530176596) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 90165322645540) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361898509) (lf 1008906383028650038) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299797) (lf 9150404802561591132190) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288969) (lf 6936606350433440595976) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 1044938474622779448) (lf 2056427) (lf 2056427))) (node (node (lf 88520954929301) (lf 711647910256951312) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819194011) (lf 139649252048936) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738600517712) (lf 846753699786588172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 8264961083723387158552) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 116560447045686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899561) (lf 855775199403425830) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 819744752982736926) (lf 10403029131) (lf 10403029131)) (node (lf 846771849111306380) (lf 12080021532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 14966423564) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320661) (lf 855775192826708006) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 87970662154376) (lf 927851487487967304) (lf 87970662154376) (lf 87970662154376)) (node (lf 1098977826827436180) (lf 113260301500446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9150593986187708924056) (lf 93467615510536) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8120967233) (lf 1044939574134571070) (lf 8120967233) (lf 8120967233))) (node (node (lf 10671579275) (lf 9150395787665754980368) (lf 10671579275) (lf 10671579275)) (node (lf 12685050028) (lf 1116992771199516718) (lf 12685050028) (lf 12685050028)) (node (lf 1876163) (lf 801728704132038670) (lf 1876163) (lf 1876163)) (lf 3473719))) (node (node (node (lf 1006706695) (lf 878301992559493136) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 116558433779736) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 13690830912) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 104464342564920) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 900827139132686376) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 13422362652) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 122607493185586) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 104465550524466) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 1117015863829921888) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986125593821334) (lf 7600869298665473605672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 8560145008904202862600) (lf 1810587) (lf 1810587)) (lf 3522833)) (node (node (lf 86441664369572064459407374) (lf 109960827043856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650796011678) (lf 16643981358) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852630117) (lf 127552879132686) (lf 7852630117) (lf 7852630117)) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 918841536568459288) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 1008893184392282140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793800333) (lf 136352864600136) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438094895) (lf 97867541135396) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 116559171977262) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579221) (lf 92369580261406) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777815) (lf 14966833214) (lf 1777815) (lf 1777815)) (node (lf 8121032761) (lf 127555966140476) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671562903) (lf 17047249022) (lf 10671562903) (lf 10671562903)) (node (lf 31339638497305) (lf 1116985074618204200) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 90169349013516) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 1008894837821472912) (lf 10200776728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681115943859833552900) (lf 7822320306140008218676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 9002749779680795328532) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 10200924184) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 918834384642506806) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 765702107344224292) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261177481) (lf 116559171977244) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 109955994992668) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998050958) (lf 136354475212896) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 9002857874867945439268) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389073414974177288) (lf 109964249595968) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996995749) (lf 927828389891932190) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973286937) (lf 720657313366704136) (lf 5973286937) (lf 5973286937)) (node (lf 8523735103) (lf 107757508788280) (lf 8523735103) (lf 8523735103))) (node (node (lf 119307817394313) (lf 6641584550441164013584) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004373065187498) (lf 11543248940) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1013431976714764448) (lf 7231970430594467725324) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 918817891968090136) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 136351656640566) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 1310776) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476787339) (lf 900809546275553310) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763625100) (lf 1008906378532012060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728707) (lf 122606285078542) (lf 1728707) (lf 1728707)) (node (lf 136905641205941) (lf 103365502009386) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 136350046027806) (lf 31339772796967) (lf 31339772796967)) (node (lf 761883) (lf 107761266884616) (lf 761883) (lf 761883)) (lf 3318163)) (node (node (lf 33537050976269) (lf 7527091316375616405520) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823350956087) (lf 123151745286190) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892547) (lf 1062937482520002574) (lf 1892547) (lf 1892547)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 136349643374616) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 13825065024) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 134151156957240) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 1144021519011135528) (lf 112711552868493) (lf 112711552868493)) (node (lf 11289920812058490978322) (lf 954876376337989660) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9002984002601856041108) (lf 14966620196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 134152364916786) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 819747495453573160) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 639588118269378572) (lf 1728715) (lf 1728715)) (lf 3375385)) (node (node (lf 105014166282391) (lf 9150593946049359642640) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362575929) (lf 7600878312461798129716) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 1071934784022380558) (lf 7852564517) (lf 7852564517)) (lf 3424585))) (node (node (node (lf 79791760605864921497911300) (lf 10939990040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 810740295393411100) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 116561923440716) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 107763145932836) (lf 16040911055) (lf 16040911055))) (node (node (lf 113809185431687) (lf 139651063988270) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325524299827) (lf 1008893184392413214) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827015) (lf 15570985064) (lf 1827015) (lf 1827015)) (node (lf 1121531563521933528) (lf 12751339582) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159251) (lf 711647907975233552) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 8265042157312772997160) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832804045) (lf 747674509326467084) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 123156108083344) (lf 7379409281792660979736) (lf 123156108083344) (lf 123156108083344)) (node (lf 125908377215173) (lf 8265060178308352278580) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 103364025614356) (lf 7449927719) (lf 7449927719)) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 7527082313574408159256) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 1116992771199598646) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 846766900637040676) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454313395251101828) (lf 1335324) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 136347495284764) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 122608163643452) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306159701) (lf 103365233573926) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 79724190736521) (lf 123156241842240) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 10603724830) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885013) (lf 10738532360) (lf 16711885013) (lf 16711885013)) (node (lf 1148555360443678942) (lf 882808886426894396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 972861642219094152) (lf 92368640737296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372394033306) (lf 116559775957036) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 876645) (lf 855760900383555596) (lf 876645) (lf 876645)) (lf 3195187))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 819747502366670982) (lf 1116976278525181976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262138234951729288) (lf 927851479636181056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 1310800) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 927831144039825438) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 113254932676636) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 1071979316391034894) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498612) (lf 127554758180906) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46731190542357) (lf 13691805772) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 927833887449923624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007691) (lf 74772159856648) (lf 1007691) (lf 1007691)) (lf 3178761)) (node (node (lf 10478164998020038606860) (lf 900799095143661584) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638307647519) (lf 13690830894) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925283) (lf 747675607227482126) (lf 1925283) (lf 1925283)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 774708756306296856) (lf 10134610055) (lf 10134610055)) (node (lf 10920724715757726105608) (lf 86864505847836) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928551661581) (lf 15033172032) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 1098981673909780540) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046280383705464964) (lf 1008900885470511148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 15033171996) (lf 16308936883) (lf 16308936883)) (node (lf 729111) (lf 14161362986) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 655416) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230218758660702340) (lf 16643981347) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 9150404808059149271080) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 738678309214519308) (lf 1663131) (lf 1663131)) (lf 3490073)) (node (node (lf 8191210140627843104910) (lf 756688302966538264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 900818886352961588) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 87970862792724) (lf 15638241477) (lf 15638241477)) (lf 3440973))) (node (node (node (lf 110510650499207) (lf 107212987154460) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772000427) (lf 918826688060915740) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 139651667968076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15973843176) (lf 130852890460196) (lf 15973843176) (lf 15973843176))) (node (node (lf 711647915559436422) (lf 12080930868) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538930286629) (lf 810734798640676894) (lf 33538930286629) (lf 33538930286629)) (node (lf 1630359) (lf 15973736558) (lf 1630359) (lf 1630359)) (node (lf 136905708339416) (lf 13153992772) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6715326495144419672198) (lf 819734300642738192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819341483) (lf 8265069178910537269288) (lf 12819341483) (lf 12819341483)) (node (lf 778319) (lf 103363488743436) (lf 778319) (lf 778319)) (lf 3260709)) (node (node (lf 417827) (lf 6641584554839210524696) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 8265069185507607035956) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 801722102901522452) (lf 15638257863) (lf 15638257863)) (lf 3473751))))) (node (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 9150341748868272947224) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9150593965840568942644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1098959680723943444) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 100066497314844) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 918828887084204060) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 136353267253326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1933544) (lf 9002812838871671652388) (lf 1933544) (lf 1933544))) (node (node (lf 927828394254614662) (lf 918841538581725238) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864341) (lf 7527091324072197799966) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 1004410481660166204) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 97861904039986) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573028832560988180) (lf 1116971880478375952) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845873331) (lf 123156577386536) (lf 16845873331) (lf 16845873331)) (node (lf 2089183) (lf 129751768203276) (lf 2089183) (lf 2089183)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 9371756720948718764056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 8265069186607118663734) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 801732003874881574) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885787659) (lf 878294296917508126) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884133) (lf 918833285130780700) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 14966390792) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434528969722038816768052) (lf 130853024677926) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 79724123619464) (lf 139648916504640) (lf 79724123619464) (lf 79724123619464)) (node (lf 846776247694688404) (lf 112160789856286) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711885001) (lf 91268592222216) (lf 16711885001) (lf 16711885001)) (node (lf 8523817057) (lf 9003056046445689634876) (lf 8523817057) (lf 8523817057))) (node (node (lf 1946378259) (lf 9664053264) (lf 1946378259) (lf 1946378259)) (node (lf 33538661785629) (lf 12080021550) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 738678309348737038) (lf 1892581) (lf 1892581)) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 112160387203096) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 927853678659469376) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 97867272749106) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 1144021518340046878) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328842320922066958) (lf 139646432968732) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704738771141) (lf 116009618112550) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 8707718980185845383210) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 14228414548) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 100617327796375) (lf 810740296198815784) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 8560136001704948105224) (lf 1810643) (lf 1810643)) (lf 3408145)) (node (node (lf 10551960982613777399830) (lf 9664200720) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 1117015860944044078) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 104463134605326) (lf 7852597349) (lf 7852597349)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 900809545872900120) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 918821190502694940) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 113263120072776) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 8560036937906308562980) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603766799) (lf 13086752814) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 1826872) (lf 1827033) (lf 1827033)) (node (lf 8121131113) (lf 104466221613116) (lf 8121131113) (lf 8121131113))) (node (node (lf 3691192343) (lf 17046683683) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542185) (lf 927833887450071080) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 846764700271607820) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 123705863954577) (lf 900803493189877784) (lf 123705863954577) (lf 123705863954577)) (node (lf 46734412128261) (lf 1116991671687970868) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 738671706507608084) (lf 16443547845) (lf 16443547845)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 810731499300438040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 9372062981116543303732) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757368004680) (lf 882786896194338836) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 110512261111941) (lf 109964249595932) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964941) (lf 98959536537628) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 9371954912317672259668) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 1044925280483213348) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 1008913531129298998) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 100066161770526) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967257) (lf 7231754255613330292744) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 1098981670956531768) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 9150296708473952649232) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845889707) (lf 11543101484) (lf 16845889707) (lf 16845889707)) (node (lf 123709890961569) (lf 882782497342423052) (lf 123709890961569) (lf 123709890961569)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 9150404799263056248856) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485877768) (lf 9150593966940080570422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016073) (lf 11409817642) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476770955) (lf 878301993499017246) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 1144013269854748700) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396644407632368042000) (lf 122604942393356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905641320629) (lf 91264834273318) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 954873083104755784) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 9127264264) (lf 761939) (lf 761939)) (lf 3187075)) (node (node (lf 1302683) (lf 98965710602256) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 12214255662) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 87970460139534) (lf 1876131) (lf 1876131)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 107212047908880) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 9371900836136794882072) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 954876376337989696) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 107762877497400) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787531) (lf 954855490918711336) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289650596080848748562) (lf 927853678659469340) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9003002018649834406084) (lf 14966587448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 107764085456946) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190661) (lf 1117015865977405536) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 8264952085320225423400) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 882780299124572168) (lf 1827019) (lf 1827019)) (lf 3178773)) (node (node (lf 88521357615247) (lf 112159850332176) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356260921) (lf 17046683694) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 134149948997646) (lf 7315693637) (lf 7315693637)) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 927831143637172248) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044928033423917192) (lf 1116979577059786780) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 9372062992111659581512) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 11006312484) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365067) (lf 123156241842222) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864371) (lf 94568603549726) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728711) (lf 14161576004) (lf 1728711) (lf 1728711)) (node (lf 113643491687329514818043960) (lf 129754989428796) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893319) (lf 684626312492679184) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119913) (lf 11274813480) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241755165) (lf 7010501415318493364236) (lf 6241755165) (lf 6241755165)) (lf 3440927)) (node (node (lf 123156108132504) (lf 6641539518842936737816) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747322053) (lf 8265042163909842763828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 93468420816916) (lf 1892455) (lf 1892455)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 6715425574329711493144) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 927841584031465526) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757367775272) (lf 11007164452) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 110512261243017) (lf 116561319460892) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723149) (lf 112155286683676) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998018190) (lf 9372063005305799114848) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 8707718976887310499876) (lf 16846315699) (lf 16846315699))) (node (node (lf 1225023080250851340) (lf 112163272884288) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460787) (lf 954849988058808350) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901657) (lf 81372987424776) (lf 8120901657) (lf 8120901657)) (node (lf 115457101795695841518534718) (lf 127550328799288) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 720660063086346376) (lf 6715371526736136437776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004373065187482) (lf 109962706092076) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 123709958095008) (lf 846753701128798220) (lf 123709958095008) (lf 123709958095008)) (lf 3506479))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 927825091357048856) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296258756) (lf 9372062982216054931510) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150634525732254580904) (lf 12617777212) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 900827138461597726) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743847) (lf 1116992771199516700) (lf 34637770743847) (lf 34637770743847)) (node (lf 1990867) (lf 14966439950) (lf 1990867) (lf 1990867)) (node (lf 136905641074869) (lf 104465013653546) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7748434236364146507923) (lf 1144024269602144328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 139648580960286) (lf 34638441930791) (lf 34638441930791)) (node (lf 778267) (lf 9127460872) (lf 778267) (lf 778267)) (lf 3326211)) (node (node (lf 10478020865789331144716) (lf 8264961079325340647440) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356146207) (lf 136347495432238) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892515) (lf 1071944681774759950) (lf 1892515) (lf 1892515)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 9372062965723380514840) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 1008922871206674496) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194860933164) (lf 882808891795603516) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 112711552835717) (lf 810742501865848876) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 13825064988) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1004406082002976804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 12616958008) (lf 17114783987) (lf 17114783987))) (node (node (lf 810731505810817156) (lf 15033983072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813337) (lf 7379517376979811090472) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 81373255860236) (lf 2056403) (lf 2056403)) (lf 3408153)) (node (node (lf 105014166282383) (lf 123154966773776) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 738678309751390228) (lf 6778560549) (lf 6778560549)) (lf 3457353))) (node (node (node (lf 79791760605869319544422404) (lf 13087473688) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 819747494782369820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 9150593979034708475980) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 11006509092) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124972175) (lf 98966985769012) (lf 113810124972175) (lf 113810124972175)) (node (lf 29140480991253) (lf 1116979577059917854) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 15571083368) (lf 2023647) (lf 2023647)) (node (lf 136905708437736) (lf 127556100358206) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671546503) (lf 756683904920027152) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023577) (lf 109962437656616) (lf 66524816023577) (lf 66524816023577)) (node (lf 123160135106764) (lf 93467883945996) (lf 123160135106764) (lf 123160135106764)) (lf 3178789)) (node (node (lf 303139) (lf 7526983234382605828120) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 9150503893848021368884) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663)) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 7600869289869380583448) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 12214337590) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 90170691551268) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793297612932) (lf 548892) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460059277) (lf 376860) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523155985) (lf 630578720192692232) (lf 44535523155985) (lf 44535523155985)) (node (lf 64329148440629) (lf 104464745218086) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88520417992845) (lf 123158389325888) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 1144001175226941470) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368537) (lf 1098966279136378888) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443547838) (lf 8560172059089269456956) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 972865490711134344) (lf 9371702673355143708688) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 8707718963693170966540) (lf 876647) (lf 876647)) (lf 3227955))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981128999074) (lf 10201071640) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1044953874296258696) (lf 954873077803057216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449960491) (lf 15570567272) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 954870333990141982) (lf 1155085) (lf 1155085)) (node (lf 61027123585063) (lf 116553870213148) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400632900) (lf 14161182740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004367540) (lf 129753781469226) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46732801155093) (lf 1144026468625399884) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1008898681950552104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 614427) (lf 1044909887320424456) (lf 614427) (lf 614427)) (lf 3293449)) (node (node (lf 85837127663780156267462668) (lf 918813493921579024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216672815) (lf 1117005965339246638) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990851) (lf 747675608838094862) (lf 1990851) (lf 1990851)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 819744752580083736) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 810734797835190300) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100344827939109294114947140) (lf 16643981376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 107762877595716) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828891648401546) (lf 11544059948) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388627) (lf 1144037459110920220) (lf 12282388627) (lf 12282388627)) (node (lf 581655) (lf 14966669354) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 15570108472) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087049461892) (lf 16644333688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 100066832859176) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056347) (lf 747685508469276684) (lf 2056347) (lf 2056347)) (lf 3522841)) (node (node (lf 8191210140627843072142) (lf 83565970948120) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630403) (lf 918833285130879028) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 846764700808478740) (lf 15638241445) (lf 15638241445)) (lf 3457357))) (node (node (node (lf 92919001325703) (lf 92369915805724) (lf 92919001325703) (lf 92919001325703)) (node (lf 15771984011) (lf 1116985074618007580) (lf 15771984011) (lf 15771984011)) (node (lf 1695823) (lf 116562057658446) (lf 1695823) (lf 1695823)) (node (lf 15973843176) (lf 134151425392676) (lf 15973843176) (lf 15973843176))) (node (node (lf 7600770206283894702214) (lf 13087703092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286613) (lf 9150395795362336374814) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023575) (lf 16376291444) (lf 2023575) (lf 2023575)) (node (lf 136905574121688) (lf 134153572876356) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1253401) (lf 79169132396560) (lf 1253401) (lf 1253401)) (node (lf 12819341467) (lf 113260972589096) (lf 12819341467) (lf 12819341467)) (node (lf 1040479) (lf 104463000387596) (lf 1040479) (lf 1040479)) (lf 3309861)) (node (node (lf 1351843) (lf 6715371531134182948888) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 9150512901047276126260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 9002812830075578630164) (lf 15638257831) (lf 15638257831)) (lf 3539287))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9002857866071852417044) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 107214597963804) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964965) (lf 927836086473162780) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 139651802185806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 846766893926121508) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 954863187500105782) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 7822239229252087496734) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 76974940848136) (lf 8120901717) (lf 8120901717)) (node (lf 2089211) (lf 1098976173398360114) (lf 2089211) (lf 2089211))) (node (node (lf 10330573028832560988168) (lf 9663905808) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819259563) (lf 9371954888128416448552) (lf 12819259563) (lf 12819259563)) (node (lf 1826975) (lf 130851279847436) (lf 1826975) (lf 1826975)) (lf 3424553))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 819738699360550936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 9150512902146787754038) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 91270202982438) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 107212987285534) (lf 2885804043) (lf 2885804043)) (node (lf 130303739076749) (lf 927840484519739420) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 1004380791624548364) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724904574675183108148) (lf 134151559610406) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87970662170764) (lf 139651063988288) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098981675319574692) (lf 8265069173412979130398) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564270233) (lf 747672308692598792) (lf 14564270233) (lf 14564270233)) (node (lf 8523817025) (lf 882809985938522174) (lf 8523817025) (lf 8523817025))) (node (node (lf 1946378251) (lf 6715425569931664982032) (lf 1946378251) (lf 1946378251)) (node (lf 1423172670715232300) (lf 100059853537326) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1925349) (lf 747685508603494414) (lf 1925349) (lf 1925349)) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 878285499884830736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 7822347312344609701912) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 1008918473160097856) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 97867272945714) (lf 16846282987) (lf 16846282987))) (node (node (lf 80999653353768227677749252) (lf 810740302842593320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328850567594852366) (lf 918844280247222300) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704738771093) (lf 1728672) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 11945836594) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 7379508369780556333096) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 7231979435594699227144) (lf 1810635) (lf 1810635)) (lf 3457297)) (node (node (lf 10551960982613777399822) (lf 1143993478645547024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 15033172014) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 107761669537806) (lf 7047258181) (lf 7047258181)) (lf 3260741))) (node (node (node (lf 1122313) (lf 900827138058944536) (lf 1122313) (lf 1122313)) (node (lf 92919873962120) (lf 927828389891653660) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886871693) (lf 116561655005256) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 93469494558756) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 109964249595950) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538930286643) (lf 756691603112132638) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777863) (lf 14161510460) (lf 1777863) (lf 1777863)) (node (lf 8121131065) (lf 107764756545596) (lf 8121131065) (lf 8121131065))) (node (node (lf 3691241495) (lf 17046986878) (lf 3691241495) (lf 3691241495)) (node (lf 35737953542169) (lf 954855485616947240) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 882793497290637324) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 123705863905425) (lf 927825091356753944) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 12080119860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 6936714443421567451156) (lf 16443547813) (lf 16443547813)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 83567179055128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 139650057355316) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004648) (lf 1098959680724140052) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 92919001391241) (lf 112163272884252) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124849165) (lf 100059182383132) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998051014) (lf 136353669906516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 1098968476816965668) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 900806791725056030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288921) (lf 630578719991365640) (lf 6510288921) (lf 6510288921)) (node (lf 8523833455) (lf 104458973855800) (lf 8523833455) (lf 8523833455))) (node (node (lf 88520954929289) (lf 86871082516496) (lf 88520954929289) (lf 88520954929289)) (node (lf 12013887643) (lf 98967589650476) (lf 12013887643) (lf 12013887643)) (node (lf 123709958095064) (lf 76971183112204) (lf 123709958095064) (lf 123709958095064)) (lf 3359023))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485861384) (lf 123157516910646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016041) (lf 846770199171924010) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624254603) (lf 89620801388574) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 100059853537308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696403) (lf 1044957718492545036) (lf 696403) (lf 696403)) (node (lf 134706483601589) (lf 1044926379994841126) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319459988) (lf 123155906297886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761931) (lf 103363220307976) (lf 761931) (lf 761931)) (lf 3285391)) (node (node (lf 1269907) (lf 819734301314039824) (lf 1269907) (lf 1269907)) (node (lf 35738356211759) (lf 113254932676654) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925351) (lf 846764700405825550) (lf 1925351) (lf 1925351)) (lf 3277117))) (node (node (node (lf 2617368583) (lf 900827137522073616) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 123155503644696) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 1008919572671742016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 10738073656) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 1008898686447255592) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920813158069854242) (lf 1008918473160097820) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8117540287063797563540) (lf 116011094507580) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114800375) (lf 11946033202) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235077) (lf 15033172003) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 9150395800859894513704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 78074720927756) (lf 2056415) (lf 2056415)) (lf 3277077)) (node (node (lf 105014166282395) (lf 113259361976336) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592317) (lf 819754092523339828) (lf 4362592317) (lf 4362592317)) (node (lf 7315693605) (lf 78070694739982) (lf 7315693605) (lf 7315693605)) (lf 3375433))) (node (node (node (lf 40134926082057) (lf 954852741401444376) (lf 40134926082057) (lf 40134926082057)) (node (lf 127554691580040) (lf 10603446300) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960629901) (lf 139651399532616) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 103365099356196) (lf 16040943823) (lf 16040943823))) (node (node (lf 113809185431691) (lf 1335342) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538661834789) (lf 819741997224280094) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023635) (lf 14966882372) (lf 2023635) (lf 2023635)) (node (lf 136905775554793) (lf 130854501072956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 7822104113566684741648) (lf 12282175639) (lf 12282175639)) (node (lf 66524279119897) (lf 1144006672785080360) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305045) (lf 91268860657676) (lf 15101305045) (lf 15101305045)) (lf 3473695)) (node (node (lf 123156108132496) (lf 6715326495137909162008) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840344261) (lf 109963242962996) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 97866467393556) (lf 7449944167) (lf 7449944167)) (lf 3424597)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 810731500105793560) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 954863182198341686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 801730904363253796) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 6198790635083801870468) (lf 123156241842204) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460059301) (lf 113254932529180) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 139653010145376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 93469628776486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1225023080250851336) (lf 116559171977280) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 1008893184392560670) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 7010429355525432049672) (lf 15101272277) (lf 15101272277)) (node (lf 140204578824383) (lf 130849266335800) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7969714099905612644488) (lf 756683906530738192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004373065121946) (lf 112161729380396) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 123709958062240) (lf 8707709956493916209164) (lf 123709958062240) (lf 123709958062240)) (lf 3522863))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 954846689523925016) (lf 127004935774343) (lf 127004935774343)) (node (lf 972888033719779464) (lf 139650191573046) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 12751994942) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 918823944785068062) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 12214255644) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 116008006647822) (lf 1728659) (lf 1728659)) (node (lf 134705544077493) (lf 107763548586026) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1220629) (lf 927853686511222860) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 94569274638376) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 9150404794865009737744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956079) (lf 524334) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990891) (lf 90169483231246) (lf 1990891) (lf 1990891)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 89620398440472) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 139648178307096) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 1117009263874179136) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 103364831084604) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 774698310208405636) (lf 954857689941966892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945179827) (lf 1117009263874179100) (lf 133602945179827) (lf 133602945179827)) (node (lf 729159) (lf 14161330214) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 12751192120) (lf 16577880247) (lf 16577880247))) (node (node (lf 954846693886673028) (lf 1144037461594194016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279136309) (lf 7527091329569755938856) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728667) (lf 7010429357724455305228) (lf 1728667) (lf 1728667)) (lf 3424537)) (node (node (lf 8191075032088930599054) (lf 136349106503696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 9150404814656219037748) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 10738630676) (lf 15906709733) (lf 15906709733)) (lf 3375437))) (node (node (node (lf 84122371432583) (lf 1144021517937393688) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736873683535806474) (lf 92363272028188) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097464460) (lf 123158993305676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144045712696983758) (lf 127554355527716) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124955787) (lf 1008905283517022260) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412517) (lf 10603577374) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 15839420524) (lf 1826967) (lf 1826967)) (node (lf 136905708437720) (lf 129755123646526) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282224791) (lf 79167924437008) (lf 12282224791) (lf 12282224791)) (node (lf 66524279021593) (lf 112161460944936) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 7010528436916257636364) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 319523) (lf 7600770210677578252312) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 112162266251316) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 801722101290909716) (lf 16040927463) (lf 16040927463)) (lf 3359063)))) (node (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 8264952076524132401176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 1044925284241702948) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793767399558) (lf 1597468) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884139) (lf 139646432821276) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412361) (lf 1004379691844468744) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528305913909) (lf 11140726822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88520417992841) (lf 136352529055808) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702859460773) (lf 109961766567966) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272265) (lf 90169080578056) (lf 15101272265) (lf 15101272265)) (node (lf 1148555359906676926) (lf 8707746011679214305340) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 972865490711117960) (lf 94567664025616) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738221977645) (lf 136350985551916) (lf 35738221977645) (lf 35738221977645)) (node (lf 942183) (lf 882782498147827724) (lf 942183) (lf 942183)) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1035920284480454790) (lf 7822320290746845429784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044953874296242312) (lf 1008916274136809536) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 15839002732) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 1008895937332641822) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 123151745286172) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 14966489108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9150688575524852891828) (lf 134151828045866) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801187861) (lf 954876381639639118) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 1116985074618056744) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007643) (lf 1098953083654176776) (lf 1007643) (lf 1007643)) (lf 3326217)) (node (node (lf 10478164998020038557708) (lf 927820693310537744) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823216672799) (lf 13825065006) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990819) (lf 93468018163726) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 878301993096364056) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 819741997224149020) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 1144050653250650176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 1099005863165591656) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 13087637548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 16643981340) (lf 16308953267) (lf 16308953267)) (node (lf 974871) (lf 14161428530) (lf 974871) (lf 974871)) (node (lf 9372063017957968363702) (lf 15838576696) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 954862087250813060) (lf 16643981379) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772715033) (lf 9371765736944066543656) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956932425629850) (lf 765699906978791436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375389)) (node (node (lf 8191210140077751713934) (lf 810731499300290584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 927840484519837748) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1098966279941685268) (lf 16443613413) (lf 16443613413)) (lf 3359055))) (node (node (node (lf 110511187370119) (lf 94568939094044) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 11274616860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 9150593980134220103758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15973843176) (lf 801730897383931940) (lf 15973843176) (lf 15973843176))) (node (node (lf 927820697673220230) (lf 1144021519816441908) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325524332597) (lf 98966650126366) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002143725928598) (lf 16376389748) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833459) (lf 15570108496) (lf 8523833459) (lf 8523833459))) (node (node (lf 31337759285257) (lf 900799095143366672) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845889725) (lf 9371873823335123632168) (lf 16845889725) (lf 16845889725)) (node (lf 778271) (lf 107761535320076) (lf 778271) (lf 778271)) (lf 3326245)) (node (node (lf 1368227) (lf 756688304577249304) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 113261777895476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 846758097833099284) (lf 16577847527) (lf 16577847527)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p31321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b48354f3b9d42096479d506b828e415a3cbc7bf0f2d3e1e11583408f27209c3c94f4f827606e23abc707078a06b48348f87072d054e2b680c10eae3d3c0db414b82a6052c00f50698b0e05dc0d681dea0cf13ec27c8348a0cb03040db5063888a157a830c149003d417e09f856b0d3e3fda82ec5490a960e52801c5872005416e2c08592a00b0f148024f5981223d6282cc5810b29415e0418077003d415625783e309791e9e41f87a68b27148c2c947f7907e1fdc27050538daa1b642e050518b02147c2c747bd8f7e1ef2421c8430fc7209c3f1504f80d6061a684c0c100d63422826c13b03093cce2c383c71e65412e25a855ea0931b4c37b504789ba060a822c06b0305410e2ee8220a083142c255858a9f8712c47e147738f7e1dca81fc76d067a1ea641a87a8a07b202481dc8350ead40e636886cd0b813276060851300d6102464e8187206f13843a9883f0fed40d633a848ea027404c3b450338e0a1c0c2e05031896a1c0c34b475189621d42817c2bb1ddd40b62c28707078e1c8a815c0f509211346258857309a140a625884d0899b0fb426650278f761dc40e3502589621332406c80f1019408e0dc90218ec21d527f2c1a302c63f940e24845908a0612050c175082213fa04fc09f000602827f8c6251fe1407e35686b30b81407609d8ff7895e3fda80dc2d50721406633690178ce2170280ac5290331404e41f88049fdf14a47f741ab835603b40eb47ed86ce1fb27fec509095e3ff2808c80d101e1eea3f6c4af0a12058c09e81850ea61d5441f883b0ed21fb40e285330981403e369900d8a4a402e31686fa907b20fc41e50098c5a1a12803c6d302ee401616a8348a0070f0c0bb8f329fa30f147e85001881a10f27ffc7ed0fa320ec3e847ef906a1fba7fec4c1030a3fee3f6883b0ea93fe63f6883b0ed53fde2608ff58fde20d43b181b89fe717dc38d4ff18d9e161430c85c10e0a19b438d4fef82de06627f6c4b10d62191c2e04771901e1dc23b0c83b0ec13fae3b4883f0f653fa60b786db06913f9e0d18f351fcb06e47f1c769107e1d7a7f0c16b1e653e062c08f809fbf1b3c7eec6b51fb7146c37b4fd98a1e162a7ebc1ab03b1082e018820a9fab15cc1f684ce9fa711347a14f85815a3e12303c6070c0a13fa7e8c7071f9f1b6c38e4f5d83fe181c7ae4fcd8bae19927e0c03b01bd1d6e407875a9f5f02b406b478d8f321dd2265c5e509961b0a3c0c5250ded03862fe8fae81bb037400280e08b3b14a40cd42758c7a0aec05382748b33013c15b81f50f0208bc2cc859d04123f047e3478183ea1e043c1883710721dd43c682090b363f1a7e5c0fb1f93016c27f4f6989ce13a47b447af904a1eba7e3c0a7056e09d27e2c1f30ae203627e1c56f09a13f063c587749f7f000c07d47c990061f227decf830ee93eee233846f0abd3ee62fc85c09f6f104400f465587ae12ec1f445d383ea174c18482088c6f18dc32a4fb58a3213fa7d9c65d0b813d7603182408dfb010c7ae46f58dea13a437e4fb1836206bc00f4faf80ba090a7d6c1af07293eae0fb8333059d3ea6322827e9f4f20ac41c881a880b0f6c236840487d70f5c2e884bb07d53e960fe8041063a089a231c46908c6157a3ccc8370f311d760c387398e721d72417c55908ed1cce399882e9f4718dc2f786550b46208441b88129f430f6c2024f9f80c613fa416c7c7104a20b23e0c5dd0bc61a12397c6450cc91cb6097868903f61f043e3872d0e5e1e643a7882d05a21a941b181429f3b07f401e82a3043d3e6e02e823e9f0720dc3c040a5814a116c7c182769f3307f402285e904493e5e1ee805f091a180420b4f958c82190c2af4f938d221aea7c8c3db008a17a42004f8f87b601142f484028ea3146c26947338e661d423cdc8290f1720dc3c5447b90721e6a23ac47b0a8e11d27c6c44908ed1d0640187408f8b20c43e24f8b83fa01142f482228ef3208c41887789f13173c016820e9f0f02cc7c2c64b04fd3e0e32b878b106e20827c0c56f0a2e16427bfc1f9009e0adc1174f7d8e863dee41f8768820713843b688350ff10406080800d02053de634883190d7d3dde1b9835d06ea27f27bac36106ee289a7b9c04d0be208ba7b8c0b90abd3dbe34885d90d713db605a855e9ed7180c31f86769ed3160438d8559091d1f5641387d49ecf160429085929e8f16047a34f6581b215c40f74f458b063d12677ccef19da13fa7b1c64d04fd3d861cc8f5f8e161c242e0443f9e6e077c0d5801e887310fc27384389ebb0f6c26585e50809191e32486470abd3d6e293819a9eb3149c0ce4f57900e185e41d87ec8c2b185c2cc86149eab15ac25f8f53836e3d463f78f4f906a1d8a3f2c44308bd09b60fe81ff04d91cde39b87e49e9b147c2c08f430a8e163a7a5c15103353d262c1840d1e8f11142484f45881a12527a1c40d0b0212427a0c7070e3d3cfe2c085710b1d3cf622284709e773494696824f1a6d3ce60c388458ed220fc3a947e98a520672256c771101e21120cfc64f0abd06560cf84eb03290e4e21183e7095a1f0c41c87e887230e4c2ae83909e6f05c40d481de9e6b15fc0d18bd69e6706b40ec4bd7876202ba516ca2d17ae306c1aa8be4945b28ec516835114412f5e1b3835b17ad02be0b381c4815702ac057855e9e6304cc1714f2f83ea082a796c03b01b1) (ReplayFast.packedGroup 6 0x1db43f0883aa273414c38d513789ba10aa89ac3e108e9122e323848b089d44ce2068490a2631124239512f82ca0d8c0c3512d881212023fdc60f0ff6206a895c03907fd44a62ef86f8a24f111c2af512589f61242891c0a901bd05ce0bc8172a24314842c7511f89ce163a88ec1630346070a88dc8051ef6070a88cc0930a4a18cc80050e98a4a18cc874447f908611fa88bc3e3097e117488ac7dd0fe143262b483e3219212fa889c171003d44460d681d6a21f179420046c3888a123a35ec6c30b521af2886c5210b2d442e2218480a21314f4240510782e204d2882cfff0855440e30182428ffb15b409d904d07c64212398c7310ff944063188438a1ff3fec0c150fd8ade145c2c750fb808a17a411350f9888611fa875c56721e943a621e90dd89f21bea86bc0430801425e2228490a10b3fec25f50418876407627c86f89fdb194c33e4fe58bb60ff27e3c40d08693e261af90e89eeb00d401c84ce9ee705e47aac05909fd3d2e1fb902482e705cc00f483f8d563fb241dc57b21d520e628e90d6814b1734052439387ae0e4a41bc529219520d62b59096906715fc7f2482b8ad64072396c2ed0e5910fe2c3843e904f12bc7aa48258d9642123f6c57f0fd9207e18590dc902f15e4820420b8baa082a050c587014118de2e18636902b07dc7e3481386e63dd2407c2511ee5200e0fa8f888f7f14747a541c78afe071a168c1fb05a10b3e0fd82ce85a707ec16942cd83f60b32117c1f7045d09de0fc827687cf0f5c1f343e987ae0fa2104c1f50411083e0fa820e890315ec24044c1895e130225ec4af0979072e2bf81ca838715fc0e141c98afe072238ac57d0e29121e2bd8486890b15ec242447f8af611fa241c57b090508360fa820c840f07d410347a58f7e1e923a4c80f0e911fee41c87fa900320e441547c390721f0a3bbc8390eed1f7641387dc8e8f209c3a34789904e1e2239ac8350e691e1e41a87868ff320d441947a1906a1e823ecc83b0fb11ec641f87f88f1f20fc3c7440b8f62102a3ffc7b1103d1f2e3d887ca8e7b200c39e474f904a1d3a2d1c8371026168a3fec8170b451fee40a85a28a8320042a047f98ffe1502270c7fb09c11f363fe84e08e6b1fe4270440b8f9a102a000c735000108c60fb8230a1ef059c0e2c57f038943d6287858b8af2162a266c5190ae613325ebc57f17ad3fce2c28ff2a16b14a485a4fd78b0e3f5a7f0c5871fc10fae01783ea81c307fc070427583f209d27cdc1ff1f353e161008f849ef3179c7bc4f6384023d8a7a0c5851e81089e0fe8226844b07f411243fd87b60ff2201c3db08051a5e25a8696826b12dc09a422183fa0882111c1fd0445087e0fe821e848307fc120424383fe090a2c8c5810b2108fe0ff823e847b07fc11e423b83fe08ea26ac4b109a9133e25884ce89a712c4269444f87be113a1ffc3db07fd10061ed84008923160c24845978b02165a20bc3dd082d09fe100827e8927160c249448f8b06123a24ac5830929125e2c184968e471614391471b8b0a1c6a38fc5850e3d0b8e10182e29e63080c79850f382de1fa20eec58703b9075e2c381d683b3161c0ec41db8b0e076a38ec5850e391c862c28720a0d30f0c83450318daa40c2878c51f1e7d3cde2c38f36a1df407c37a41df8b0e077a876c40f09fd43ae0e1853d090143a60b28fd98a1e15e40c3903d1fb1439e2228476a1cb18b437950e38066025a7f9c6d91fe543862b79050a1bf160c20684fea1bb0c141868e86a1b71b3c86cc6f70df61aac7f850d7833206740a490568357161c0d54431886213fa86ac3c302ee0d22869c4bb19f9434636786faa19f1a6437a47d188121f9421587d10fb143360b7819aa1971b3c37b86fb0d5a3fc2864cfff0851431e0b58f32a18b408c0c050c3888a15c423850c183c6400a85fc57f02c60712821c1fd208542f6289806f1e711f4e41a87d2a17740441ea50278af6409a3b3c7bf0ecd1da63b4883f21731ecc1ea502781d6409a83ac321033120c61ac90748f3b20c43ce50b78ec640ec0c04ff78ad614147fb50b58da61bea2cac58103ca1652815c587081a40aa859c22b1c453f3e2c383c91f9d42c62c3867501ea1c6c27c8494a15f1f7c3e750ad81a2007a25fc4af097d42ae06081baa15304e42b5869f1ff9163e2c0858ea14f04ec7fe50a580da0462851c7610f69409e81383d4a1431024216509f8fbe1d0a832c56d20c942762b58ff6a13714a437b50998df617ec27f5097827e3fda84ac6cf0ded424e09f81b8a1231db43d48340a11f1e7c398c00110061cc27f4c3c51fd142362eb85c0a117058c0c240af8afe0efc0574fd18b0a3f42844c4af026e1302843c57f077602ba81ac40d20693ea627d81968e8b1d843a247f3901e1fca3a5c7bf0e951f7e41f87de831308047d441818312136c0c05085877a3e1a2c9c58103c6164a841c6f320623fc2840c7a70f6541fe29f8531037141f681d87b6a0f7128c2b38579088641dc3a18747107e209c3ef880b0902135c2c544d989b613641a05079895e141c09f869f0ad61302266c4b1099941de060849d02293f562588fd4a0eb0ebc1ea507389d613f437b50718da21864379506f89fe1bcc316841685773a5c6dc82bb1d493fa616a8fe8a0db092469647578db61d5c816504d8a124132835c16b0b0e07840eb819d0332)) (q (ReplayFast.packedGroup 6 0x1a441714de99bd2380c74582f51e093a0e019811b251537ee18082eb1cd537a66f48dfb06023a0a6f4c2e905d637a202ac055031a4ada965c6730826123a964c573088a197c1fb8470a3af10cc2ed8039080541062929040a25312748eb4fa38bae44a22e1c5c31f454b1e02e9284a027135c26e858b20260712962c51d0106053c0cb52c39af639bc1498eec9d5f18ac37c4e8d8072176c21984009ccb0a6401e80de9a7b0a6c94b4d2984560ef47554d239a523a34732824d1a4534a669e824704a634a269ecd3d04923aba960c009002e035a951d2a304ae092c69252a3a546347a95fce7d051e362295ec0ad1f7f3efc06c52bb9dd639dc1418ebaa5733bac6c1828f1ced4ade01a809ca56b001400a8156a567000c0078156a563092c73752af839a02c407d52ad8bc6088a8bcc50322f14aae3a58810a433140c90c52a9818204626afc5e704411e9634f87a49ab7357c1418d5a9367031405f89b2a54f00f410f521ba4361daa952c7550ec206d23d2d079027e1fd43d283109d473a8c1438e60a547094473052a186a608ac713529f802a057294ec5670272431294dc0ab24ca035a94cd29925363a141828de2a5370c0c1808dfca5333c1c6fb830d1cfd417e283905ea52f178c1105193807605720dec56d018a06f20dfc603232506d60da8533037d4a56241852f8a5e162a949c71f0e421b6481952918c62400229bc5370e694a3e07c80f7003d4a3601f928b81520362944c0ad01b14a1e0208045099d4a1612186d90c061c8a19fc3ed220107ee0fb81fb067d4a0e3b787e30eda15fc07384090e6a4a0629b8480a2db45b43b5527f8ed603042b6916ca4fb1a4493dc5df0d7549e628b856f204a40a40218154a4ef15242a58396a4eb181c12152739e6e49c40ef843f0ab61054248527189f605d4248926f889a007a936c495092613ec935c55b03bd3f5628c8fd4a4d3146421e526784fe192c3228680a4cb00ec01f84ce88ff19ac204844308fe1c52931d0530e4149860428079003d48a601e9228a4bf02a407f525d8cea1114341848f0c3a18a427c91e0a45f12ac917525b8cea1a0a92cc7ff0efd076e0d681daa4af10540798490a203024c8805255a3a20f9a883c1a9220d494e39e881ca4a302b4927c03301b149363ef924b893649262218482a48f03041f18d58a36f147c8db511382ea444a3d1c13b0a12068c3d152458cd636d2921c7d30dca10a2920c57120b113862bd840909c1429e2b58165214d48fe0d190bea47b1454035912ea40b03ac422d20503951e8e0b3884521ed0c3e26087a3061d48ee36486c7186d48e691c923b1d660a3c6ba523b85060a146bd52399cde35ac1448e66a46f0a0c1438eec9d7f3bc46c482891d7d48d602092338bce089a918c163108a42fa917c06b1fb148b62fd85f909fd48ae2b184c09483140c2848505148148a62f182a7044d489e07a81d6830b05940c2522587c612fa911c9d90e4a2752910c00504fd487e15081888fe709ec2e047a38fe61e8a90ed1f9086947f609c91fca4371d840dd5219a02647ba90bc37702bf01a40c0415982be001c0ac52158a4a18b421a52139fe21bd2908c5fd0485483e16f82d50d8148362909048a22f141488b520b838a3fe426047b1807a035a229c4530f614826059801ea40f192c13f5205a2a21212901c5470b1d48063188684a3ff04f48fec355030947ee3d38752a3f300e47d051f781d6070a8fac06d022d47ce20480e9090947c6367900ca3df158c2c551ed8cea123a8f5cf7b100a205a8f4c5f72065479e27e81dea3cb17dc2ec85c0a3c70eec07281c8a3c340cc38d51df807a089a8eec5df0c7e17028edc707072945d607391750905476631986faa3af039c08951d581ce070a8e9c0691f1147463e5877ea39f178420051cd8a463cfa8e1c71b0e3a199c1d691c30909472e0d180aea393068c0e251c7882e13fa8e2c0e7225944562b487e5222a12f28e1c7e70ee6071a8e0c75f1ef61f7c8bbd177038546fe3e78428a37b0f8c6cf51bb8b621aea8dcc5e507f946de318843ca36b1a3c35d51b382da026a8d8c0a901ad46be0b7819ca35b103424751ab8a7611828d4c1a3037101f603e816d0b39469e3668696a34b00fc1ff51a38a52466c8d0c4fd0331467e2ad8476a33b00fc2f28402a1f3102487c519b8a52466631786faa32f03cc00f51958806178423b519380ba090a8c8c11d0921463e809858aa31b1b3c38d518b85be1a5a8c4c4e709f6066a8c3c5e91f41461604a8f5aa30712a42c55181864a3dbc197517f89fa0672405c7e3101545f60b5819ca2f345e4260517b897e45e630b88070b1545de26e848088770f8421d51758a7a070a8b9c3e1097d45c602b8268a2df147c2cb516d8ec206da8b5c16506c641328b4c3c903b1459e1f0845ea2cb00fc2005163a07644ea87fc62f0de910b620480e7085a44ea823d0ff098110b63e9842c885f10bc21684bb208d45861f08137099d457e26e8186a2bb014c04c515b878e45528acc09922af003c0aa51558e0e1c728a9c71d0e360eb433381c9090645463f1876e9ffb04f47fe50898d3242228a7c039006611d28a6c03b01ad452e7fd8180a2931b5c16b869689c313843ea842ca28f17048a2c44b0cde123a8a1c1ad03bd450601a8098a27f16c435c513d885e3ffe7ff84bca277) (ReplayFast.packedGroup 6 0x32fe059920696f733a4669828319b9150e6748cd3052233e2202c03f0bc21012014c029025a2e4c2a187af19d2334c141829119ba32bc67c4b39894e30fa2a1ccbf1992150c5bd8b388a870c8c27a84e50a8532fe0148cbf0446010401b8b39199132fe27a84e50bce150a65dc067023132e60018005020923be47788f10b8132d662f866b18a132c60748b2a819303245c54caf815a487a656c20304020e62407c6970b8107de0fb880e8f1b1e341694cab85aa0f2a653c00901bd329601e92ac993f407c37c4c9b8bba00f41114b7f8bfa08f25bec68905a51ebe6558cd3051e33a213acb9d0e522e82096ccc9025a09d45be84f50b0213dc2c384e503da2dec3d74b7d8b0a4b9c3948b8a8f5f1ebc0cd4275825a16042c3827503da0b0401484f709ca0c744ce819a84eb13d427286fb04e92dee2c0858703de023c0f6499d8bba267259cc58109ee161c27292ec933b099401b82228f5f0c842a1477d8e7a1df23cecce519a6094c652477b86be1e8a31bccd3194a095c67a45d399ca334c1238cd88a871bdc13a4029875200a2104d22313ad04b62e98ce880531dec1048b7b09ee13d41c3834b16e6080413d82790052091414082e50a86086c10e829b19c233ec67c812d047e26743d7832316723322096c3310b6617f411c801f19ea04b431b82cd859a1e744114b7b8b0a161c1e5877b805215442a78ce905823394675877b25ba0f341ca8317197e06cc56142758b0a16045bd827519321ca46494b7b8b0a16046308c5b0e4a31725bcc60304792d965e68bc70e4a2f2a469c05d04751ebe2a784f50f3f0b6c34b477b8aa2153c1cb4741975e039c4d0468b87720efc5d34577806a026a2a1c2c100510cee2fe899c8583334c672824704a6091419d8cd905823292229c057047d0b3e02b823a8583015c103c5fd047d03265c487251709031e0258072809f098c341402d9f7a013a014c029075200b405e854305560e1c0638ceb19d20f3467240c796da00a42a183a9005a02f415982ab040e03241c380c6840f0ea401680bd0a860aac1598b6d005223946648645040616042c3879f03da023c13382710bae17f416d85c0818f031c67d40c98cf2081a063c2c119d500a60148b6d0052160462d80290b0a3184014872518ba13d4272919881471ad462c4029875215442a780290ef60e52014c0a309ea13dc014834881470ea468183d31a0100a61d48209066233242a1802d05020b942bb84f509ee0c94193834b026e4b5c3cf81070ba6335464d8cb900524b6405187750efa1e643a082cf059a0324063868b026211442b681b90dfa1d7c2298d048f3f16042c381ee8ef716142c383ca8a871ebc10881fd075200b405e85510a9e1e7c1cc831705b233242a8854d0b0213dc2c384e503da07bc0be819b020e047c05d877b0a851e7e108821b03fa0ea413c879f11a60c5c16c8cc91672234400f4b398b0213dc2c384e503da07bc03b819a91a715442a784f50b0a13dc2c3839506960f2a3cfc54f0f3e0a6c13d8211043a07f427a8b7311a61a5c4ce85fd0cf9267611f80130b81234e16a823b00ae4baa3cfc3a9005a0a0417285510a9e13d42c284f70b0e0c641918399072a0f2c198834b25ae33a42c0858719c2332465f8cb5025e0b340f780270366028c3cf81070e82031a3d7c2110752160c2a8854f09ea161427b858715ce2dbc5b287af06320e641ca8b39079603ac335834b25ae2dcc65d47af842216045b484e50b0a2dbc27a87250dee2daa3bdc5810be71ca45c245438b0a13dc272899d1412234c82b819a85830b0415e8cb525ae33621d3c603047d00b61d4802c8463013411842758b0a1604393822f8e56325a027c04f057e08ba104c5850b0e4b8c1e5402d96f2150c14082e50b06161c6558ce904120ab466e802d0eea1dfc7c1878b0ffe0e9c67d8275196a02a4082805d0092336415c822e874f160c2c285870cf218fc7b5867719ea33642f685c90c2233c42cc8427196a329408d8100841332ac5bc8281054233a42e982e519f2173c104877b0f5e0e9c67445d387a63392103cb7304d100b60fa84f309ea13dc272820b040e174c677802d19fe11b437e8cbe845f17cc1174b738b0616145b94b798a86334a5b9c64b25c1150e5be8299199208442c184f30b0a16042c384e50a862e1c5bd8ae904f62cf433580eb1962329c33b81010bee047c6578c9f087a32b42138b728a872df414c829b042209ec2c1854d0b0a150c9748b7f195a11dc24d8b78a5d307f439288d125d22e225becb7d19554bb60cd81ec96fb0a8c66482110b06161c97692ef25d604845758b7d13354bbe2a8854f07314bae65284f709ca4baa976ccc90b06161c65a811d02014bae18b8ce5033632fc0bf8a06a5c715442a792e2a5d313d427292e5a5ca1bea973c58117094b9637b8619203d47be28191eea5c70b541cc4b7d81ce2df2970c6030ced4b7e30887858ffe1e1296ec29919554b6e3018f9aa5b300a410352d78b06161c059805d02090cee19d8ce4a5ab14a437d52d385fa0c04749433b99ea095466943398676137c19c52d184ae34b2967c5250a520272966c0b304fd4a2e031805d09211de63bc86569e5f00a479744019f22100401c82709bef4a2c6fb83071cfd4a2e17882ef1bc93c16204849f09010d1e27e871b0e3a180c1a382429c07))) (q (q (ReplayFast.packedGroup 6 0x104c27f54098776068c87b44ad895a072aa03d031203145fe274917ea80b04ec26050a982c60dbc85454038156037a977d2ef0e3950063cb8810a7ff111492b4fa18bc23e829fed3fd13fe0db450b53fd86de0ddc5a253fb826601040ae53f989ce12429fbc5e908054fd61e5905ca7e70da41b9837513f536260a38d88a7e30d741b48aa087eb149c0a783f4a7df080c0ff834ea7db068c09c9230a7d7080c1008390a7d30e8c9e453e78cc60aca9f2c583088a4b249658f5f0abe495c7d853e38812126421553e18e364bc480c4f8782ce0eec7c353df82ce0eec843822b21214f76810908aa7b713e427493758c624dd29ecc0bd00ce04aa8b3c44322cd4f5e1fc84729e73058c79c81c2a7ab428c0dd53d382c6059c51753d181820f8c41353cf95b22b2c1f18ad0a79b27444e583e3139936260d78d88a32b465423953cb84e2099c0b692108b47168c41453c98ada03140dd4bbf977e039c4d25381a702071a26ac6b707ee13529e3c6af0d2d4f1605f81ba951f0ed41d88a8ea787017407d537387c64dcc87c5265a4ca03621fac3f51eea49949438046a7833da433a85470a92123c27c871aa1f3126487c53bf855e3e6423a53bd89da157a9ddc3ed08714ee61ba9230a76f034c09552f78ae24bdc36153b59f320aba9d9cfb10abd427609b909ca7630ed41d88baca70b0f849c251c181ce110c8e081ba8877101c21d53af9f2e13fa9d6c7370f754eae283869f034604fc1d0909ca7530d741b4837514294e8e1ae8375145d442e24d910aa6e74dcc9d153a787c64e8a9d2c74b0fe94e36221938ca747141c2b484bc9f6b05b47da53a18dba43b29cfc37306ba2d628cbc299232d4e7636d83c50e414e6e2f083fca73308ac5e3539782de46129cac64f089d4e4e24e87e4a7233d7c2af4d959e36116c6ca538f87c2019c9c4538d893a12028e2c4a7088647129c5c4ef0e353f0e28b8fc2a713147c20684369f6f0f747db538786de0d8c5e75385826e332290ec40d0a3e487498c53838bc2175c21a53819efa04527b4c6751ed2163a9bfc6db0e354d5e1089356a6fb0ee41d88c30a5d70cbc2ef92eaa6f70ee41da8bc899570e646558396a6f30ed41d88ba8a6ef10540325375812610f29b9c7e30fe14dc62d685bf0d754dbe0378186a6db00f499951bb8b4a46ea9b5cf0d060e3a3a6fbcdf71d0e3c0417a8dfea6d3090c2098603092d4d9e2d985bd0dbe4c3a9b2c26701c209c29b1c00301b5280602980fa92df2804036896ea6c301148c3535f808208929aec0a901f54d6e34986dea6b308ec11e80610c0d443e28b8fc3221e33227dac4111f694d5e03c823304cd4d560fe820105554d4e76a82f11d8d4d4627484eb06954d3e10882b2a69b178c112534b89d213ac1a453498b4e16dc35d534781ce12029a2c053012d4d0e36d8720a68313942af533f8d224c8a99ec66b01d2492299dc41108794ce62f18226a32f02b406d40ef81de465a99bcf9908714cd624e9152a667179c11253319ef646a2194c33d0d320b2c19451398cea44e292dc583081a3ed289cc20b24b615642258627227145c68b88270a65f307c03589b8a65b1af470253258dae16fc992532b84360aca8b8d17101314ca60728114a64f070c0718496a64b103486f8cd902e54c8e2f386baa64307f4192531f81ca071a98ed3012637000c00280faa633147c80051ab8886039c0e19151a2a21202298c53123554c5e30e862920654c5673c92371d794c4e5f3869f18b14c461088266a61f0f7425984fea61b032c067801e9b130b649834d559b1212ec6aa530b9af2115c76d53098b4e16bc31a530782d204d28d0c4e923414c1610181ff06954c0e7738ef1097637ca7d4c4e71f514c0621e84370bb63e8297fc0531fff00cc04d48959126225400f4885910e221400f48ad9ffe10a2455c8ab115a007a97ec8c11186007a97dc6db0daa0b8a97cc07b08714bde2738590a5eb164427384eb09224ba62ad81d6a44b15a4912433b83fe0cea855c56d215547f60b291fc8917151c24550c98a0a4322969c51525d11a2e1e0868aa5a3095496851798ac645e28f1c30525a546a60b391e2a25f1454897440b8ace46a21ecc3d908154b862c292e0868f01841a34e65815a39928b4c521212940d60bb91688417161481a41f583ea082a979c7eb1ef642fa8bdc5030ac645ea664c517199148d61919234a5e30b6c818526f892a124c20a926ea5df1b6436a903320321c7a7dac4b11f694bb62af848b816a122a802c6db20094bae19783250d221ae2974c6c906c61bb2973c1e102d606740d590569e0b110c78252e392461cac4b052e189660f7429486cf09fd0f3671b83cd1c654b7628b856f20494b662b88590a5af0f6c2de85ab0a3a133c81281510d754ab694c8e0505d237aa951d2a31a45488e0348fd8a43f03946a752198716157a90ac505106933d62b58cf49a0303046ac49378db63402495c937093612944954937926e127c494520b87be0f748f64fbd87b60f7490a4d058a36133a681c52909660f743698d0182de13fa67fc13d0272225267cd219038933d609f81a3241533ae1d08cea99e308441384cef82f613fa675c13f0ad63f9a672c91507c62462670c93d126a0f8c4a44cdd875208441934cd981de11342484cd58cce182c33e4cc98ade133a415c5091055) (ReplayFast.packedGroup 6 0x519687c850b0aca532291bce6f246e3aca67ac50902c6068c09f947b24620bfc67a536ba3963c967f190929cff1bac792481fa8ca207c9b54309861239fa179c2f31e0d3c0678082ed06063a02780ce8705ee3c02792c6e71e4944f625383e32279537e33791aca9bb102425080e710894cde31693372545424e2b59092a9b7078486354d983c620b2a6bc3a10ace3f9aa6ac0230b8a109425d83e9283a184a270c4090a2a13843e686eb0e72413aa69c279003d53467f790f3006a0572a67c6c927bd48162049204a99b210c24054cb82ba066aa64c80b0b15210e2bf87e10fce1cd43b98842a98f449c2e054c580c608faa54c3af07aa3faca5454c38a424342a60cff10e064632a5fc5210d9e1bcaa5ec3510ed243da887c2d50735272632f85c08f1b15bc7ba910e8b43175c37a459b8d9e1c82107c59b0b421e3410749999332377472d83051c9126664cc8ddb05fe377a4ccc2fd0616394a354c5d10d5125be4b7899900de01a44e4496f92de28faa5dc5db080552e622a842307cd20b629185968d5312ec32a882d0d5152de25d8655105a1a92606c5fd181952d63318474981b3d74120806109fd2fa66068be90e563022784d2e312a910ce21994a4841b2f2c5e3872b176d00b6016820c9d2744441e54b399c8236a415f8e2293832ce44e04e85987e12846274dfd801a001404d42f185362672177c2f11e1252d418482ef1bf90bc6a5b82f11d260be474042f185e20c2c74254b79bc6379c1798deaa96b3c246fc82f71c0d3c26186830705ea3c22a59c10b1ac152c60068005012d1df6012877d00e508c61998230a95f4a3474184368e4705dc39194ad8aba077aa55c3b9106506161ad8184a95303ac0b381c8a94f19d482991e0a94b176c31a504f8a26413a7dbc5271f6e007c03f8436a947159425490f4a45704dc91554a180a6497a8a5d14b244946ce3ef8f7b034645da8a8c0eb076a071c8099150a26305b40f080f103ad0fd604885270ae60fb47ea83f5086e05247db80cd22611cce0cc91b303291a9e09784bb0d12050c39986a6828304bc0a0549f86363cc2a4ec5d90dde1aeaa4dc44b092d5266007801501fd1df63be81f4a92f15b463b4637a6b208f42fe8636a92b4aac08a549384e209a402b82429f070f1c0d691551e8213f465f81de84633e0c3cc82310b3e0b42a48c037291f1774112535f896e12c40ae478386464d7a0fbc5c703ee0f9c3e18782a91b41e409f87f529171d9c0da5481800a03fa961d2c32901479e97691e6a58f01b42538d34a50b07948b74175a50a4b1c0ba81de9e0f522c7428f0905f63c1aa45d48b1d260ba4786548b85ce0bbc747548984560b22a43c6450c820e5aa42c48f0926105407d54838d82341435d4de59bca0be474752c3a906361414792c2a9070a441498d7aa90339e46b58295258551fe30391c6a7534ea4516547d8d960d02a3dc1391065427e221849d01d2120c84f9076a8f312c425a86c0a8ef078c0b59110a8eb12a48c791a8a8e71b241b08f868e471b6c39152f581ea4bd40f285470a961244a38c4fb03ad210e29c81ca89bf07240e384dd09be14f429f848710861c52a37c4a328964a54a36c805282951ae383871aa8d310941f35467868606faa32cdff1c0a0c246f2506ba0d606a497354638d9e466a327c64f04fd518609d9230a8bf04ec419532782c213ec993545d82de1b4c982545b86a20f52a2ccc590e523242a0ac1c9038e136ca0a51758fbe3dec8ba52958ede4a543f184d709093d2e358851b1e954bd60f292f48917156c245522b8a0648aaa13c1af284d508e2819422a3171b5c8c552258a0a489297fc11b25fd41be838906e885f144c217529b89624a6a941c4a1250511fe24c847ea4e305c4938513d8a0a44f23fec5090ff9411e28490468fa312643e840a583f202921c9c0250725513e28584ab01ce513aa2bc31928ab1a4436050dd89ce43725dec0e701ca2ef25d5c3b1076a2eaaa29c3cb07295146383918ca77b19d49de544f881214baa26c6250df1512e25191088c3f187c20784348a6703ac299544998861ca4637544786ce0d5460e544598ba1ca464c54438cbe1a1241dc4a301ce142c40b8409100a14bc3ef883a96e31b4437d4999933201ac5b854418bbe1b02a1fc4b7096a0b8a2d1c5a30d4150d60759434a87b202c240482586be2092a1cc069287150ee28d84d0a857140ca154f8980de3e22a1cc35f030d50de31286f4a2131f7c7bd80e70392071c26e9108a77b160c22293bd0d854e1e9c38a1706ae289aa19c6272865465e01e9196a86b0ed40e44dc581ca3712a19c61b0b8150c600f8089231150be33a941ea85b198c23b542b8d3248aaa14c4a318751afe25a86bea84f0b74983532184064c82a12c2650d09508e2b184bca84318c421a541f888a124a9c8c4b10b0611149659390a0c7160c83143f987f2133a79ec583088a4b2c79e865f0cb6412a4e7c0eb139d50763e1881aa2eb039c8ba84dd0909506e22291aca833019c866452f8ede3dec3f188050a5e1202a0bc5832596412a299c71b0e3a199c1d69295038e14cc29e858b1016120a8c1c56523054e469649390a09717047af904aa82b14cc2c551778886039c8bb52958ede3dec3f188052529504e22291eca823189c21a420b888a082aa07c4130929503624f8de8a817)) (q (ReplayFast.packedGroup 6 0x1f82a21d02120994fde0129468a75b03049c0539186c63da2969c60b0d324b4a96fc6272885133e26792538d6a0552919c013003a05ec98752318a361bea902d549209d47a60e1880509b6162a8e0c6cf0b3647a438e51878d9e530496a4feb87aa3fac79a513d9d36370c15b8eb2a16f0f8c3e850118b0a2de4a9f93588087010c1ff4fc183ce44327d2c13d22953dfe03490b69ed3068c28494609cbf143c8fe4e518ae64e42720c7ad0eb6413271ec7a9067138e62ec86b91c6316c431a4e2f8952474a709c56922792fc603490c4903b1da40e3481997421c9c5cf47c98ad6517a3e1c1a329b91e162b691c08e9b068c918473d94162e4457687a317351cee2bd84a100d61382396c66b2a611a9e1ea901123dd19565ce872b173d183635885cb8d5640622cfd3ad07a914667b4867508f715248c643e980d6452a1a2d03d03090b462b2858a8463068c90241438cd6427a039c13929ad012e025842500e6494c30a40c786fa0dfc7dd4075a90a0402011cbf100463852026c5db22c9008e0638e390caa0a042f480451f163e941139233048a0b941898e331c86375c718812f1c760b4471e826504c2346c711817f004608c4026873b0e9a01d40a1841909724fda168c12f0d12172c12286e9068a346c12f8e230be20ccc30782d108f6206a1a2c6e9084e185440c87990e5906762f886110f0a3dfa063cbf1018e3852038c04b004a173421194b9021a01c2063c0c71c7a067432a8e2d051a358414085dd1f4a00942e6803d23be48cc17283131c66375c7218e3102fe1a9a0cec0c7033a346c140899d1c7906765f88e14828b147481240c7818e108471d40c78caa38b41468bf10502031c70a8d61007a3e7491982e5063a390c6eb8e330dd21832063c6551c5a2fc40638021004a09142e6828d0502385468d923304be384c7218e231c661ba42f885191efd031e32a8e2d051a2fc414080c70b3e17c470a8d611c4600f412f92331c66346c7218e2f05ca0c1417691df1bae38c42d481331e620d140ae81550a3a0672063c2450caa1734716828d17e20a040638e151ac2384c01e8d1b246638cc72186e929aa184c6eb881b063a0fa2063c2451c8217347168f7f0f92206c40e87c30e7a0f9c228824517e23854711814504be041c0638d1a8f9309143e44e418b9a4b7a709c2811c2a35846d480371c251f262e686108cab38b41458e348c1b00bc2e68655296e1f242cf881d0c1938be37485cd04b21a847d386148cab00bc32a4231825e08c21f4c7c3004a10941f49469097211440ae80151f81384e08d91b097e30a1c7164b7d8132261600680d6900302ac06b472d825e2df2352c6a51c260a3c71746a585120a1470d45b78b6e1b0228cc7850c250fae1f58e530dd6397a1f5c6e70dca394210bc2810bc619920a2d5512a9e0a047168d6105120a1471a8e150bc63e946eb80270cca18fc72095571c8605147c88f8b008a461c20c8631048a4ce425c8e3d05ca0c4c2e285ef1c6238cc30886890dd2206c40086a4828b0a041448e35050a38542f18fa51bae009c33295571c8616bc71c84bb042e274405f80c307d61f1c3a7814517e20c14719414585ca0c4c0a2812f1c61085e7218e390ba20a1470a82891c6a0a042f18fa51bae12ec01384d30a32146c10b9339062638c4719872d07d6030c06286e71309085e2e885e31f4a375c25d80371a360eac18982171c6238cc31a872d1c7a109432a55578b6e0c7c6af923326921b041228045006e1b8431784b91c72346c71e85c7084a0fa4aaad41d0c29554e2db8664aaa30a0406e554f8502553c06e8d60a4670c7c919554f9c7e0a34716525b811e1fa21f9c40d1f8e496c8a283f3207155360f29002aa9705447e15549a0fa0f52aa3c51f240646b28ecc5250da647628e8c5d507d247440fa55459c4638541248d1a8aef40342bb5531aa62489281ad0350aba3f3aaa1c1f303de05ac8a147a387620d6c3d15113a22613faaa0c40909421212a9fc555231950ae30b942aa1071b3c841553da55647d2a9dc62d219d54e63948727180954de3928be4aa6b0e8c1ea5533827612faa98c7eb0fbe43e2a97c6cf22a954b62b59404aa5704e485bd0b7036944a606091b30e8644a2a1dc6b5287554a601980992a4f003406c41b78ad604ec0db55258c6610f2a91c66b0e2954862b680c12725547e367915aaa3b0584a8dcf7b239154660d6816b03c20762a8bc16b03c24442a8ac52920d5544e0f3882ca2ef12748bb55118112066aa87c0e52a1b0f040e3550b80ce16727bed31f1efa4ca28e0c1a3018212748e05509a3661d7aa83c0bf02315416047819aa63f0ed498f5503827a48c2a80c649089d1d263a487baa9ff176c37954fd82d2405221ec52508791e0e2f38782a8d3171ca3454fb835a1c1c1e38396a9f3530433d4537894a47ba243c76f0fc61db42bf840901d614dc24354f78da614a485a86f70bb2515234ad43f1e621a542af54f586e253ce09d806f229553c63698fdaa9df0eb48aa54ed8022005c07f54eb840608041cd47cb816a03fa39fcd610212346a038c7cb0e7e01c249bc585126d53a60b68f54a9cb539470a54e7851a399aa72ce2d050a3582a71d31318b9506609b9418a9c319d48c650078786401aa64c6d31fb914b60b291fd02720e843a987550fee1d8429c852d0371) (ReplayFast.packedGroup 6 0x3ac6e44db19b6255ec2c483db001616cc2d580130d9e3f440f68243233655bcaa78223297223426d8c0192af6004c08289432a9e230c6d880eb11e1374e00c8013020a250c2dc85bd0b6616ac46188ef01d619acaa78dd2aafb04ec0c2557baa3e55e6491872912d5252609c894911fd47de0b181a323ed47a62b381a30946039c94a917523d13d3e2b38f4eaaef1024499557581d2229a7acc1e102d63d62ab9c35b209d55c6393896aaadf034ca5a52d78ae64b5aab6c1e51f0155ae664923525b955a62c481ec8e470f2439154ad87b6002c1ef80190ae23cfc8788517232a11c433180d691d30f247e78177295914ce29988e8a90321d40358932921b5114486494987b604dc09d948112914a6624f8e8f9f7a24d2297c409093e14ba6f2ce8f25320bb417b8de4aacf201416855658a16558e24f945eaac313d437b43099e0e55841848f00aac33c1c17f8f00a31f463c8e44e458602391297ec00b003a006400992fcaabf25542b3889eaab3078caac555da95624eaaadc35907a955662b8905aa20b0784882555782d64b82aa7c943093e54fe7de8932aa131d849f4488f8016007400c8013110a2254424888f111a05941ad8509209e01ac1f1875927c71f549f144cf87b6002c00e851b0ae6133c8124851a9562142168c49b05a11cf60be950924a6227c39e8946aa131ca44aa54ab8a423cfaa4ac69922d1494e1ed800b003a332492992dca9231b4ca3f530f8a361b4c98754818a361ad426952ad8d6a2cde28e8b369d1f4a6495682eb05ea3a3aa3fc5810a424c3aa2bc26529215116369858702ee4c3a93fc1a324fe47229d3cf9b06994e9632292cca73b52542c5422f845e511464a422f845e31827d9c6611f654e062f39456a6c7057492dc003290142be054936324bd120620483e308864f8c8578480a4231f7422f51f38276209a8ccc31f266546266b78d79048e35aa894c6630d01443e133921104e144160b5925a9f4b18bc3424b9f8fc643e25cdc06b1f492e5e1238edc8b4754b4a9985d10b452e563698a0a8eaf41a40d6939d0e0e1d5c65f910f07552cde0a884d295db0544a1d4a0b8a42466240cc14d23110fae24e912884eb09d437083eb10322e4a216c06b0a22058c21686eb166d267e2b58513220a54ca43fd12b1b3d09d643f8b9f133e443413a499f84ea2a244cf81e314152a260f2910c933f47cc13a85211e7e23744cf447f8d960ef423f499f972e2a245ca899f1736237e25393a490ff2e7c57682750a4221fc46f4b8d834620d229cd2830e6a14e48ea487f971a2e4c9c08a0b10fe09d487e8a890e7a2e6a9c0c2751f82267a7d2c3671f494d0e1b3813d211547ce87e8274971b114413a88dd1719458e0d1950920c9237629090510c5a40342b786f509f223725c6cb95094e2a240d180c117263df45c650458da64662726c51320891cf62b5813b077252ac1e98f6887d71c3443f8b9f04ea2e4c39e899f2a26282c87e8b8d06ea2a245cd8b9915da16540f292850ae20faa5ccc3b51ed11cf613a873d171a4f045cc80e91c9a41445ca84a123e61f9c3a58a8920ee045c5cb806b1e7e148c5054e4d84ea1cf45c693c1173203a43338571172e127492487e70e9641dc544473d84ea1cf42c784e928d52e461e4934287d709d47c08b9717260dd41f5473d8a924dfc38d84e90e790fae1f58b9b07c62e5239ecb9104ea15c45cb856f27822e642cb873d01ba267c24e82750ae22e5c5c98e4d06ba2a240608d8e9c9b1c3443f8b9e8e7b2e4c13a951303ca1cf45444bd78fee1fac9d34b3781ce1284204816322c6413a1f5ce4d23720ff42ed83ea908b059c4224a8b879e4e02543c1ff03fa09a2542c56b1e9d2a0e2b680c10346486c5eb48d79ed20f4c3e4487f91ae21fc545488186a252a243fc27522d2148436786fb0bb21604440887f1e7e18b428c862f1fe2432c5428a83150e2cdc6af84b5093251fa545c8d7151547e66e18ba183aa040246bc8d704ea148446fcf3f172d235e46b8ba091bb10d421e85e523f1236627c86cd228d235e13a851904ea148436786fb22d22e64a9f954f172a126446e8fdf0d5a236446b8ff091bb09d429086cf0df618bc59b91690bb21604a3c8d5f11be2374a3fd4d50d9e40cca5c8347868e3e7e7cf947eaa9f09d4805c5210d9e402aa9fcb9904ea45a429086cf0df6182c34c856d115a18b45ca54dd84560d6474c48ad8a0a0f8c24c84091159535e34c949f86b6429a9d2c13b00d648949d292a89057068c415546d8346102c7f181c49c2701b43058e12a89f13d427786470cf9067e0cf839a8cab1a44a4f42758caa09d45c9544b81ce513ca25946ca9ab1b4430c86faa9733b6ca5bce75048e3a7aa3ac99d1a6951a6806862d0da21b348ac86f4a3bb1b4436691598d0a477434150d9a042060a412c16510492e7601a9158971f02a47964655973a2e4c32a8b8f21b147ce3338675173247cc5c650d98d9e40345ca88dd11be1bd484d94c10c5e282c33a8b3706e251a45cc4b8f973a2e4c32a86cf201a2e5446e88df21b21bc4a60862f219619d459b8b8f17320d94a34c49f1db5436686c8b930caa54bc1d686cf25aa282c34c86cf11ba237ca35915b0ce219b4576901f0fda2e3a86ccb931736237446f86550d9e146c86c54618aca51d2a2fc5670346463c8435243a486)))) (q (q (q (ReplayFast.packedGroup 6 0xc443b492f838255a2456c569115924ae2b28e2e92531284a2549278062474248ec5092a651e3628b878c922b039ca3740a5851a0292489c5092a59244622594de921f1a34a4e49098ace525a245c553091524161538ca4817302e49ca464f8172193a481c5731e952406905800a91ff002c83748f38e0e4f82478c4b5264923be28a93b891cf12748d548e58ad2445a052c6390149238e06993e691a34fcc9fe48cb9fc642aa462c26308a5230e36885fd25a922e62d285b10da2188445ad2310d8122ae2b3918e914f54f440b48a587464f12450c6992139225601991b0911f289409d8aac91131c248c54887a586220e159827490ef175492a81f490e300fc202846d24d2473a1fcc57307f121ae4358f3b1d3221ae4358d2d04a23b72435c24f049a34da433c86b10ce39b41278e7690d7398474c82551d41219e1258b968b6f169c2db42bf9cc239ec15f8db690bf39b43758e7690b30bd472248559c2238941748e2690a329cc1158aa08b673ccc27e902c8b57023c2ce40fd82ba007c0b688388017002c37092e301f9071e07583b5038d03f600580fd113e068c2dc85bd0b6616ac4288955124621d41ba8855128e2e64477485590ea14541ed85b90b7a16cc2d58cc9026e4ee41da88ee90a325544a1800b01fa227c29181a309660f74a8989232ae2215449b8f3f01ce4ec449d884f893a4eb2426c2112301212e28384af0af610245eb48478a4607a241dc167088603ac20485110932533207ec83b01fa255241dc00b118620ec42384eb0b2d212627e915a908f13f40e9892322aa55c241dc8c30032004c41d83c71e66450c0f280fe9077248cab8800a8e7b1b240b287f68a67550c0ed40fd80161b84971400b80164bf407e8922846314242b5876b0c2e5254a0240fd92c214cc07e85811a063ef45ca955d21fa227c43a893311a253d44a340fd92c214cc4a180fd29563ef4482890309321cf448886cf29de51aca3f866711c6058411888868e7b52ac4828fbd12061cf441d884a8e7b3f0439e885e90770ee407391c50fce1dcc44387d18346071a07ec53312c2250c44f8f350ede1f8c07e88551f82494c43a87a3128d03f67de94ab12764714499400b81fa002c4aa401d804638fa005c84d110625844a1800b003a1484a22883b03c6494c0ab88470fa2212429094451286002c00c94ab1f7a0364447951f07b624f467089491a012126a8f88768fa31484a2281e3108e494c424885910e252ac7de856b10d6219c06083e30a0a52043e84849a4a61484a22884929562222424c521288a211c005801d24a6055c1ed801910922424a558fbd027603644829247120521262909445108e05941ad86cb24a615ec0058019002652ac7de80d90132212449c8c9d125d21260b2835b0d9615ec2578509209a1d4cabb87f6908f494c42589d1108e2124428835b02ca3ef43fe884e9077213444189610a4251144a1883b121e21d4a558fbd1ece0d6c0b28f81127624cc44a87fd128d22562b8856f10b222267de888e909b220c4b0889507b6002c00c801329563ef406c884d122a244c44480c11142078c4319253013201ac6728d0c9143213448a80c107b63e046728d66912b03f448e488392c22a24299c0fd12a90d162b881e51ecd03f64b0894307b6002c2dc801d0b6603f444185330b0e225424d88a5114e3ef4a8f8677068a51148038d030a3623fc0aa887719c233fc70643458aca126ca8f8fbd126a142c2d980131222090c45581e10b1621dc1a288a09157547c2b2849b1f7a24d428588f30b1620143ef8f0501c62ce21a2c9490689229ea8f8926914b1c34abc4895912a547c49e48958e522452299c96101fa14cca2895788a673ef449589430cce14cc45c9465116914ce7de88951252142c49589430b7216cc299870d0ced14ce49e86cf0e0e14ca44acfbd1256250c33394652a7d223628590f9110b1f7cab3488392c2250c42a8885111a199c4a1888325f9223625185b90b7a16cc2d588c328a225ac0f588ee910b55ec4b0483b82d60064009888c83d703ac33583c1252a137a07ec9611b6221544b08db10b1207ac41d81ef01f9220e8f4889e81fb004c6d88019107603f44a1800b003a16cc44a8cb31a06090c6d388cb09fa220c44288ab0456466c45248859286220c44a80131b62006407e85b30486369c25185b9114e221433b9245122122162c4800b003a006400987071202557c44283b511e1229e25191a9252a199ca3588c4910722542518589114e238c47388f30e0e2394aaf8883076223c60d190132385239e25183bf28963ef447348cb928620ec44a80131b62006407e85b30b724b8433b88cb1b692316251866b057a2314a258e8e919725ac33588f0912b039caba488d81fe444241dd5572af107ae43a8961107636c400981eb0032223407f9068911b250c26781eb121e143c25185892abe162c404903b100e185c402857b0016007400c801302ca232c44a888d095e1024a8f87f70d962282465c50f119604ec4a348cb82ca50e4726892f119654b445ec62f219d20ee7de896083d736c42c489432abe133c7de850f0946162c4028f7b001600740ab858903d6004c04c88bd02c6475441d81a3111922f645a887b117a01ac09d8d129ba713f48cd4db1aaf6250c2dc80190b66004c0828db10cee374c94c88f3118a) (ReplayFast.packedGroup 6 0x2a060678125055e19e424984950a8e139c27c8d0d1eea1bdc34c8a3d15020d7c1b58bce950328f45ab8a8118392d5ea2c8c549503429c561429f848a03d49f9927324da033c5bc82af0cf2219a097c3ab050203d483481e128ca512c9f992f5053e0a7414b837b070204949399143264a49840108039010e453c27584fb0922151c7ba8a811a1a41cc34c8de1155604bc5e78be1142e0d7c853412f825e1de61ac820f86e22852097cedf1be239b4763930b025e083c3bc4a8196a237946f4869916ae2db45af8a8096af2d645ab84a516a92d7e1d983511c023a2417a8f0295032d7c5c18a8114120d4485353fda4ae11149fe546f85464d040924ee39b820adc74c42f99be23b8c17c8ec6a6174c2c76c4a0591a20d9c1b28a0497d32fa4a9c953717c5519607a8675078e49b2a25d2f51242259c3948950a88718bc68652e981ea124c24a855b28e1364607a801f24e24ba492b4a2191a228846c88be4a87338848c952bf8a960e62778d2bf1de12d265a68b47094a2d22a02ceb91cea0a0c77446df8d1a1b7a718c5a91c614ff6001800d01bd4d8e69782831a55012e1cc855b26c63ec2012c02500954fce1ef93628177151c2a580ba8d531b9435453e79c6a38541418e2ca62b0f741ef848f001548de13a8e79a46e4c5473c828b1ccd4c5691b8291262936c66d882749f5b0b647d653e1a7aa123a80ec4e720394f5665f864f09214bce30e85c095bb28843168a1894a330c45e48b31191a294456e81a307764bcc48953c58ad235529dcc66d0d014eb676a8eb1050639b29cac6810bee1a129c5ce9b05063a5a9b1c3dd0922002a990c0090036055c99053538346058ca2181b6994f005c6534ff992263fe491f4defa6a637bc6f853539bde4d4a9a0d4570d0937be6f782fd05d63b226f7cdf305ce37ba710c015000e037a182c3051c410a4e004801b02b90a1e007800302b90a1614282870526539a143cd6b050e35d2824c5290d3241226fdd22d0c6937866f08dfb1be20bd47634dfb86020ba46f74de19cda37ec6f0529f800a4a7a992c191006a0552977c3e3094a45ea970c03f297544fe2d2913ea3cf2f2c1158c328ef7284c5d68af717821dec54e511b86ee3da2727c1630a1e22aa723d4570de9386e2df86c0860f0c1c7248e1b06023772183ce471c320c1c6ed4e4785f60bf46ea4e1d9c3a393c1748e46a14b167409090149197232c8e54ed38a921c6a762c70725dd12b624784910cce038c25687149d7b52649b141538276054c8264e95817e429273ec19b032a05ac0f74d85a946058c88d42859cf23af41428d849cd33e7c1a54d9da7aa0f526bbc27f0c9e06c42af4d6d8346417a146cd9d1aee39a41468d6c9aef0a4c1438d769b3b367474a82851d892ad653a8373156939ae27791e685db4b841768ed305d239f2176c30305da39aa970cee31cda0bdc76352998a4a1b3c872526989de191c81c5263a1fe477437d4fc3a5ba435c7e15255874204fc849915f9ea24892215c5130fa640ec8af842a92770f1c49d402b8b9a00ac1f35253816603fa68dcd1b021a36a27bbd25313fe3ddc5025253a4a62d4c1b18b6aa4a70d6c7bb8b5a901f08041c3880ea48f146c27f52458ae6439a80bc6b720511c163818705202d48c687f85e7292548668d8800324bd136e3af84db2a35455e001915697e304e41b58bf0a4175174485508d8f0642328f2c2350699478e09f8139146d476e303834ea39f146c8e751d1917a45e28e7d0250d621bca8e2c13d157946f61b7813d0d3e38128d5c0e9153940962ed85d92049463e33a8c7ca24b44940ef472189f21c828c5c007013546062b38816a22f179c8195017a02e498a867d0fd02b142763008416a11b3e642f39482a0df0104a4750558f0a30a2816c13911dd404e37d92d50a4207b2155c2ab1f7b48e413a4fb9855a48dc13a4fa18bc6177c40f4f679a5e094477548038a5241223bcc5cf0ef2200a7a5c4ef09e20d2279dc6191a193c1e14f82749e030a6c13a44b3840212d42598f009d43154c25885451d413c1610084b5096619142f185c09e0319148464ea188ee4d82747c4b509664792726c3a904e939160ea81ec9c5f15549c54e25843609d2708c2a504e9381e10882749bd7047c9a24d8d80723e82308c5c9049617c43084d0d9b1a34320fbc42503ed36de1578274994700ec9af431b896212dc01a831b02b905fe65e817f194536d627193409b6336c46da8d75051635ea6dac295051a3aca6d8cd851d7a0a247764da78bbe51e26c8c371169d3636370822f19c21c9462d4d67903e0de46f24d558a0a4152689c137244934366708c5c9a03129c8de45278a4e02548004cff89f21c642474a7394e61bea67ac4a71ef933962a3848e8913160c27684890abd33861178cb38e521c9c6494ca59e260f4c78d4c9d816603ea5cccc0b0e4e303a59ccd8f1732364240fc81f1672478c6f383031c0d2f5e62183e318b12efe3938ae085e70bcc7808f06973311546c64309801e005407d42f385e60c225cbcc0307c62fba59cc81f23c60bec17f8dea955b148c2c74a738da61b3c1e54a25871a48624e7c6d71f7125260998156928735546bf493d9af239b41428eb0927706b48ed4939977e03944e7493787fa46e4a7f49358322549c8a046a9805e1aa2499c56b19e907de01281f690ef)) (q (ReplayFast.packedGroup 6 0x47161d182748ca3112c32851998c5e0844a4950f7a5120ab2244c521091142c62078676a15b19843138684a0c7000ca934845881212640758844a0234f043c28c7c9f9b1b2c9ef4fa98ab2156c1ca4fa18dea1b343604f7581ce102425091c29e673d1c98d91952362198c7814f178fca322a78ac36127bd3c0e342847125c211da763c1b50e8a0462754c58728ba340ca8a4b499692003c11f4e93a9ee39a2744c6632ade475c342470587921c147e74e6b8bb61a126c8c35b2a693416a6086829803198c80447e58fca2b625f9c1e120052ec68f5950e8fcb1f945d849c98cb627225f4c0d526552f8e8cd906907864e9a5a4c52929aa466c5a44bb19762216a426c3a904224c44134819110992f3e04a952497635164a8f8b2c9687198c5a1956f01a60dec9da4b5fa9ee0d22540c5dd0bce1be23f2cc730fca216c54094590a52514433a86710cda42540058945203d2a063e58a80969308fc229800329952d161d08c0295032a041ce83ab0cc6068ca2c8c032a5e51441d686670cea2d140d18c171762313487b80eb252a127c8048c3c968755bc7cc88e2950314a4a2c94632a5e404460183ad03462a045a18b45a97a30aa5a1cc1717622d9c1a9822b1d512a061d08c58892f125c00548f98d9a48c436047e58fca1f2e3e588f893f704e41b38e0091f33f4464848f782c60ed48e448f5819a42b23f2c5890fca07b4a2c951f10b523867c194fa918f40e480647e58fca1c8ca2c4849817e06d23f2c7e51496212442dcc8f0e563162424c94728b25144a9783ad0cda19c4596894515b2463c727901f093e4a6463347e5949631645968c2b15b201cc60147cb8e1a51623bcc0bf1af51c8e4248f3288771c1c21d44898c5e498a216c4a1085910ee0d68587078e456c7358f408687112c249426d8a42432a120d38d08761f92097c0b91449048e29181e302d6065a032c57120c500b602f84ed0abe12243e5402181ea4fcc0328123025e216c0108b5f048200b41369261068619e4138434381ea04949f9941f092649bc22580cf1f421992136c2011b222d14136862f26e100b607a93f310b60084016824183fa48a49308124805b008407a93f325ea00b40ff926104e218bc3918be8805b09a4133862f24c223e447a872b11ed008607a885b025e048c03293f304822a045af80210cf22de44708343179e2d42010c0f516be4fcc97a941f24da3d1424a81cf03a63d741a1877911c22f3c5a188c7169227ec1ad926f1d163c546e78ead1e2e00842e4802c979f207c14f8e031bed1de607a93f3092a3d741a184f909ce124c22585590aa63d14a0f88d525ea161c2eb8dfb21621bdc70187791bee0d9414f4b5f82aa4c9401d81248ef332b42e08b510d562aac3bc8bce868707f41a1934c968b04841554a8181ea41a246ac673281d0d0e94b803717e509060328123025e216c07a93f30b0e23545c98661068649b42498f45092a1a0c0e781d30aa6156427384f9082a104c6fd86f720d209047018cad07322f9c5f9829b264a2d7c6fb43439726198433180f527e64bd433a86730cf22a045b688e103fe08fc229800324ae10540928155044a49cc2a3887106864be46868a3d1a0a2f8c1b58df6950319e45408b6d11c3219c4358037269923560328123025e216c07a8281252e2354339867924ce48e49d6812127fa08fc83492a3053e2d1246ac0f5283e124c341844b1f99216e09780650d0a216c46a80f5024a236c6008e9304e9236e01e948e91ab0484a2b888690b71a14097812300ca03d49f988db02424c94930945725860acc10188d510b62e4c1b38df691b7019497a8e8903fa08043918e79055a238446d872917253a2607a81250d0a18a49f98e8904c22fcc8ef472381ea1c8a744c0f51d121c8e33a84950e4610548874e93850239e43278f8509253a26342862f25ea343246ac12124c24b0c15988d49b23080c0fe82ee97c72a8c50b8bdd17c62f6c5f0813b25dd2d7e5af829e980303d49f982b3055a0484100906915022fca502d1e3238a278a0eec6f51a1904be07a812f03b917ce5028a2083bb03d403281dd09f612442ac93f31b22156c65641dd81ea4fcc6c892e90cea075c2ad849109f217cc0ee412381ea4fcc0f0816b25d2075c0ee855b0922048c6c8855b092213e433a85f3a60a3a4a091c083258a048c8c98fa880cb03d403293f328ca512c6c8812f825200cc093406580ca03d4a32944b27e64bd417c9261025d0be65b682a58be62e2a14fc29f06ce0d444fe412f875603d409282a3025d0a7e5a9835513fd04be1d580f520d251949f992f517e62a04a21827080cb03d483481e100ca04bc107c35906ca083a097c0f527e65194a2583ab20d209145408bf3264a04bc15282f9053e0de46f042f9806e0914939837923320be25f9c0f5024a033c986927126ed0a9603280f520d2091454081e1025e0eaca32944b27e64bd4152829f10ce074c5f9812526ee4c325f9d3f302420abc3318679092649bc7a284950a8e139c5558f75179f2f3c5f6c729181d2f3e6008bed179e2fca152c0f505492f3ea798a1e80cb03d41d58065054b0a94a374b5f96be0dac1a98a2696bf2f3c1af8a1680cb03d483482451502078409783ab28ca512c97a829f03a60192540cb791eba1252032d3f310ce2a0400f926f082a19e40328121055d) (ReplayFast.packedGroup 6 0x27b442682c717121e448f383591c79258600e8c92851b189c00e84b9051a09d2105cc6b041631e2146c16b0b0a1c1ca6d83c7035a450c8aa82af1f0653ac4b089ed09de1b5436c867524e253ec146807093db30cc1d78bca934f169431494929327102424c90c8851b486418989c9051922ee6be8d87057a35ba454c14d2a2121b69a190212125189e7e8801d14a60074436801d0c4e4f0439181e5055e199c8ad84e91e7e2f2c4eb8c85213e31e2436cb330f4630ca313c01d14a6189c00e886d075a235c599486d83da22a47194627803a294c1e3801d0b0a12e445d86db02ee2e447e7903527de3c2433885550aba40cc0f981df10da047c31386850bc210e2494c35b186522ee00e85850e0e06b48ad82af0e46083ca7584ef0daa1b6433a81f3023a002c619835b097230cc9388165139244d443448b382ee4012454c3d11c6d21b629593ae90d315ac8268ffb12391f0e13f800504451b0602992528b3307cc3914519875253ea23dcdc3205e3aca157c3c71e8108c6042910e841f456c1e384fd228501c61e381ad0735007625c820f003a544c43680710b5a16fc11886c1297d08c6a55886880e3083c00e86cf00e24b52052c0331bfa0362038c519001644342c286cf0a5212e4a6c886d0e0e4634338862d1fe212d445b9121295624dc23d86252a260404333952f075a518c7e88b79046245a434c86910f860e741bd807126da02942cc84db06ca0d4457240a59af23b6475880a51dbd01c6140817d0b0a12e41579193115201c4a748ffe915337842ccc70711520d6457c8bd117a61e144d340719bc204042cc8d2d1db23b7c0388dc091532b8c4c98b4b168e068c7ba45999b9e3a2c7568ec1297216623e1c17d052609e4454878328ae1f0a454c17d05663d948c980330f87066c0b088a9074249b45ff8bef0f8626b2454cdc31a5e3bb477480711dcd21b628c800b2956544c367883725aa21a600b800903fa080423d8868803b0074107473381d25222149c2ad11b60ac200ec01d0e0e4634338866d0cea54bca3186cf0b0a12e484d92d50c4a0a4c70d81c1097222a496a86790c4a403484d83ad1d1e1ccc11883a1238621b49748bff12522fba454d00d25aa426c294816f28ba3a3c74942938e0e4634367900d0cea19c4336952f28c616148ad829324da1cca149c20303fa22fc14988a91166503445d4733a5aa19e4312900d2136002c2948e8f046221b40f78e3506f60df445b89ed0aea412c2278005253e1cca4f6d3bf01aa464c39948b7801e05a48e3486d80162d0c2ba812f050a0df4825844f000a032c11282ae850b0ab49b682b084630eac11088a304ea3e14961401d84620704367900d25aa426c2b584b928a2455433c8901075a20dc00481fd040252ec45183a904ea007414281ef194e0e7443648a3855a48da436c1a32ade11d413a80bd1cf206ec190875f2a3a4292118c5290d9e535484d86b30d5a08c2434c0d910cb0a146db43c9a0ea333a118c6cf28a2456c336890111821702107c20f10ca0f24118902d2a5e0eb4a5585190a4245a486886990c16136c56e8a1d115a286a432c3c904621c1c8c686672956146446e951f13da27cc4fb92f913e908c6a9783ad046204ec28494ab0d9e237450591690d32244c3fa8739030a1b3c8ad8fd10a5f2b9458194f516090f2629086cf0792163c2a4871d075a14bc118c231247d0f261e4852f8a32002ca55852111ba45a486890cb0d32182c4368869115a219223dc67908f644821e4c6cf22b6146400594ab0a421b3c46e8a0b219622cc45194f5116d083e29783c91fa212e40ac952f075a07040f688d70e0e463433a86cf201a2904506813f19d6376c10783a11bae27f2506ca1f141a285450e95631431375e367900d148254bc1d688d7034643fc34c883514450f26297952f24260f240f689f90972056409d8dd6a42714bc90953058cc63e92909d51f145712e40ac81ed145627bc4f6813f06a2376a515c13b1bb60d9c1ad8af88a5f28ac98241c781d614bc0e34a2ba616484a501ca0314554c2e34c84b928a219b43388901203e4c841ce882b10e5484e25c92f112024c2c9094a0386b2280a985c2030012006c0fe8157065541f60c2907d10614c16a28867500161b3c8ad81ed0ce219b498286f51182407a982c6cf201a514433a800b0ce219b47e8915b0c4a18bc5bc9305203e23ca982c011001207f4451809d2a894be609f953089b7068c84984db10694ba64d68ceb13714b86819918c997704dc0d98cbb0b394a5616387930f714a061ac83511699075e2ab81d686670ccc16450a3a126428ca2d509781ea425a938c57525d949b61d08afea3870e846034eafa03e222475785c0a2a7110c07591c309ba454a816c3a114453ce604991b6960f323c525926d18b24a5493893c117823f44583851506ea2cb463e8c2b034623dc0b188ef205a03ac36493df0eda3dec09b8c031e722e043fc87a90f66019c19e83412a6a0b2c114928104e94b4e33086290d092c1e1d783b5160d4a566478c5924da49c438383c727821c743918f4109d207943338f3f13a231cc5e0909f18f94a2642d8c88a5030ea4108826b25a60cb291ec57b0a2a48f425084090ea61f7c940873ca4e70d9c9f652718e4e3242936c85b191548c642d8c54a3d703a4aa051e3878e14ca8e4d0a30369))) (q (q (ReplayFast.packedGroup 6 0x40542d18f59026e4bbc49845b598f61ca463b45a380164414294906b0b6a16ec4ab890b11da233c4a086770cd6168a2d6c15f2a3244140d6913104762b94a8b81e1003a16b45a183ab238a38a472b894f1eb231bc3ea8c1e929f17443ea8c29093e30ba3eac72927322e1239ccc31170e08ac5e445d1992e127c64345ad801644140f08529097241ac7ac917d0b5a00240fe820125fe100ca728531aade09d2000c001074207ea12ec4a700da4aa20afc25d151252ac290858702be14c43698177200e0f0ca489069172a1744828862d0a8a1bcc9d093ef0d06456496d82df069d174681687d5148914c60af825d151252ac2e88739205a291429888dd0fab25c45218a0714460304253806d027e3b1a298d4ab148a40b425c862f0faa25c45178a2301821b2c1d9813f148206d43af87650d0a1a0c856883d0fba194c333921d0e2a292424e85308fab52ac522902d12e2290c51180c1027e1e268af81b48e7352ac46e94ab15121ce4522809f12e2290c9638a068e7352ac290862f21fe1a6435986fb29aa2a1c522897110ea290c060850507c6129c88a88d9149117460af801d14ad057e12e94ab0ba223748038b9502762a24a55920d0d32244c3fa87390ece057c3ea83a10f1206d406089ca8fab2d44a7a8bee82bf2fdc5bb89cd06ce057a3c4d4f51736266a2e8c13b04ba2a24a55856b0ba21a64a4f89130fe21f5461188dd137214249978c1f208e0f8c25391368ba30974a55801d0d8a1cc42e88789074207ec5ec4789a9562a2436290ff0f11174617290ff03f6308c60f94f516b907ee2be8509095e527c0b2884f06b61b2c1d988690ea61d5481d87f707ae17443d3883d0c2e51f40fd8a1f06791e2609d87891846253c06081b50ec640ec3f7922516aa0dc40af494f936253d44ca4789909e0d6c1d995488e63258461b46c5a9562372334c067200117d63fa80bd29150f6631689528003142409d857d0ad612bca4f8165109e0d6c36583b30e9221a43a987550e721f341eb85d107ca1e9c41e8761067a51f40fd81b920fe1a2402885f5034e069438a80010e6219a41ec425d803a0974362878915ea12e40ac813b15f21ca41e18c07178e0d9c1db8e008f1312e40ac888f14ae303c1b38df08d8b097400e86c50e52293c603822d178d1b1625c81590ad6295c447850902ca213c1ad88690eaa40ec1f087611012325c607858b074206d405e845718f611d433183ab1bfd0976803801d15f2007417286c5129e15ac4ec8a57293e0594427835b10d21a643ac903b07c243fc3c4880917162f3464b822b244601a440b84a304ba5124643860b12a714947e346c5803a0b94362894f8e521e065e3894f149d1b1652b949f02ca213c1ad88690d321d4c81d83e10f4e1edc87f8bcd17160ebc6c8822b04ea0d04ab786c50f0225824a7c953129e04c257ccc370e5230ba57ac729149d28261ad835914112bbe834802d09fd2b9607a951695c74d6474c422d87420edc427903b0f6e516a098c3b70d96213c1ad949f02ca1d4c3aa903b10d21e9c41e86170ba251f419e822d026126ae82484da835305ac2c3852903c24b9c4d581a9244d1a2e1d9868b15dd21b6604886d16612b762a0834a94830e8450687610f6a287250fc5f5026128761d9945a943704ec42790211419286646b83cf034615ac0dc87632076142441983d1211528560c1810f036d10be305842e905315ac25c80c1172e117a31dc21119ba422419245a386b23b822a0c4ff0c0e5312098c6890a1215f42b584af0b461a8438088290e2a1e6431d82d302621502506d1c5109209d2447c13f111d27d65758359161926ae0b585290da63aa47f794d11eb212dc0998e6890db068c28483a110d926367fa922482071b2c2be91cb02ce040a4b0cc7b14ae1d24637484f8a1255f23a4c16506b61ff2313c2d50da614a40b7834b0b3a5414199c8c308a50a36369816f16bd007614683a1141a189c4b089b70a4600749e08f3f1fa21d2467583328e930e844c68b0b16522bd45918351075e03a41ea874920ed0a36506862712c226dc291828d003a2bf44d581a327823cfc7e88bfd177a2eac4278bf492c33f4450689f5051a007460583a112c2082c61989ed06a21a9a506cfd1051a00745068b33181633ac6194a0da9b6189a4fec44309364542146c6271fd20a324fbc6751e8927d600e89d6914b068c79a8fe311490a36313828d0a46007461989b713ea2ccc4eb8f350ede1d1c79f8c792782321449c907693eb544c31349f38a0a4f424dbc1e3218d0cce61389b70f0a3082146c961066600741468f0918662ccc4ae81a31e6a059c1d8876b1ef633e430b88050416275c4f98c790cc655bc340868507c2176c336942320a61a6447949f392ba3c24281853705a22136635913919091e4627484fd2a090cce00e8c3304ea0e8c00e828d0c4e15ac25c879103463cd47f383b10ed61dbc7bd81370ec21e4c3d993e90376229405e827507463c24106895d18f2275c41895351712023c1994791803a2cca199c12501c60ccc9b28219063e4bc442643338f22086442686d505b651ac76486670665213635c901911e61a0436c89c88f234bac961428d803a12e431387910519082e25184ab0952082c642479182d61c1c86383c7035a450c28c83a912760abc0ba80e304e60b2c3338c331796) (ReplayFast.packedGroup 6 0x3f048cc8275047226e460f8bad184626cc67a423983463cd4452876b2a122732119d4ab11ba3f0425c898f164a2c7c06083e304662e5440190b515d61a647094233a9562c947e0898f11ba2c7c2538b0d076608cc57589f500da34ec8958f12846714a4a6a94ab11ba3f0431790ff14e646e48cc80dd1b31086e2978d89025a08d42948117003a16b41e686d328ba05bc16a8d03069608cc2a085550aae200c1e4839d238a32ac13d8279203e08e400f814d04360c921e4c12d1a0608cc0b785290da60b541a5854110060f240f787290da6200c34c81a30c4e403409b8ff718d10f3611a801d022e14bc3d1877b03de0f2c1e6477b8a5e045c11a87a3238a16b43bd8729034630bc5c286cb06b24f7c5e347a38b5a15ac3948c2f1e6a3f9c7bd81370f661e8c5c28831178d1dee317877a90eb198c471956f0cfe18b47c742358a5e045c00e8234906b196c23a423786f60e041a442358a5212e411b86d302de08d441a8581172a42d440194f70c4a21b61a594790a8120d611a8237166a068c64b8c0f0a060e8482488348f03023c8664235846e05bc3698529025a0b541a58235172a09f62a08545224108d611b816f0da60b541a5812d1a06517459a81a30a5208cc2a085550aae325c11a839d238a0e6413d92e4846b140c11a88031142189a11ac1ef198d08ce0b786d305aa0d2c6c4945d0a5218bc4548233046a1e0437c8fb1003e3abc19086b304fa3d8211bcb35034608dca558fc111ba31ec4ec8c6f0182129c7be8bcc847708ec85547bda0724b9211bcb350a52325c61b83b11e6a1dac30b94d50f7a2e2c1ac83cb179a08f411b47bda33643fc27e869924561e023d1cdd30f0314a4a8281ef20291dee0478cf08e8b1b443668fb28b7346e4a1b83fc8b5b1ca4597452f822e00743a28729003a045c2d687450ad614bc36985b90a4252ac46e858f29aa1bec37b85470c161a643bd81a307723fe443a8a4310e629146aa9255115a1fac5118a491ef6407c3e8866f01c6124a3bdc9f9163e2baca7a8b248b732cbc1dc8a4f1ed20dc45c2452f803a045c2d68745097216e4a5588dd0a5e068c1dc8781145e281c365835927be1dea3c0c7a31ed20dc45ae452f8a5e27e40008b248a5f14bc4f745b98b720b943de4745966a295c353c13b143116b608b801d0b5a1ca42c481ed09721a9c0ac888f14ae376c1b38bec8d4f1a9c3a28a5711ae2cd231dc3a90c751d1616a86d30c5e0eb49a586fa8d4f162487f8a5729ae2be22d6c117003a16b43a28781097205643178117003a0f2c34587bd0a4243fc50594d5150e1a6436686a7293e27ec5ec47bd945616e43cbcceb185d1d1600e81170b5a1d143c0cb950f0222f452789130fd63dec91f8b2e8f030edc1dc8af28e8b0b9431781170b72148487f94d5150e1a643569199238a1a9c415949f16191a9e317887522b11a2e1db868a8b731e0461745ad8c5e12e42d685b90a422e5487f8a0b29aa23e22dcc86d14ad16b62d68b95192d16b625c90ff0d32294487f86ad0d6618bc29094ab29aa2a1c8cc8fa50cca16e48ac45a381821e2229fc4f9179d12fe9408b5906ca2f5219bc3b707662ea20afc52929aa05ac3698be2822f057ca6c81168593078c886423b8e8a097211bc22b1d55045e0af84b9022e401c1e1828c822f08ec0af801d022e08dc394856b238627546038c2f027e1b2c1d98bc7143a428c3d987b50a7e20f43b086170e2a28340da86670cd602f40608c8118ee506c3318c6908ea14148b942378a5215ac64b850313b230dc607813f07420d4411b8b8b179a0ebc41886a70f6a12ac251861718de321c25f862d07c23f1a11bcc0f06a20e8409f8bcd075e0f543da942b21fd045e11d815f003a045c39482370a5230bc5e382c9170a0d6411594d5047a3a62164c95112aa36240d685290b0e12e431785a30aea466ca6a90ff09de407c7ca944e846f1ca4294823713aa2e146408c2f178e0d64074822b29aa08f469485ad1b7508de0058d8902d614a431788a913aa32044a88c2f178e050c63b82c9073a4714108866304d20ab4a49823729a50b26074866b07661b2c317857d095e43745e78c690a0a1024aa087e10fce1cd43de879707aa0cdc16441178a52045c4988c97128230dc4ec8c7b179a2e2c254822b06b2535411e8eac9283140c0b585290ad618bc4ec8c7b0952162c408874b2552019c0cd9001026e4bbc6374931822e325c4ec8c7b190e2f34476c0e920f5045e08b8445259623b4498823d186e27645e68b8b075e0d641158eab1c4e3ab40ea84ab1e925122498cd8912ce25ac2d148ed888a4b2c6c4895912ae30c45e485a3170e08f4a6e45a382d614a431788a9251e1114965941f092219bc27c8c9e822f05ac294856b0b46038c64b850313b2321c251858b10221d2c08b811500ce02f405f819b04ea04dc33188cfa26a45ea2ddc6d1233116b60ea8e268b4714a42c38c970b4630dc4ec8b8b190e2f341ac80e9045632dc9ac8dba8b47140c2b589d9190e2f3425180e90b1620443a58115017a02fc13a866306ff0ea49a7423b82be00742d6951715ca54641d685b5097215d488281ad226208ec0f085870b4616ec4678af907421f543948e29198a32045e3837f25da19ac75248cf97da301a2ddcc0f186e0e841a88c97190e126c35345a3801607840b5852920d6)) (q (ReplayFast.packedGroup 6 0x295c1ad90bb21e90cde28d919b21fe535427c86cd0d621704337949a8587547c19880210a3612c40d68587054a159c15d957912ce31ec72889030ae6321c11684a30586295c0b5919b09fe2e2c7ae833701c6229c8069448866f128c5e680e9045636f2161c35b02ca3f64917806703f6512215dd51f13b10a96a8f8c96845b1b4481c8f5f224d0086a8f8440803b2a2400e80010042133c39482a5238608b452742a5854a2fcc52742a5835a146c258870d0b0e293c0b5910503c22b947f092c522624d640d5800b15f225445c28bc7003e08ac0a4910706f238a20b8c36706e22d32010c01d0e520082053c4fd1fb90086000801d014e470c267851b0962161c01086d302ee400c1e1906909fe047c07880f502e22f1c6408b850a820edc33593371f2e3be20b8c51b09621b4c27f91d92132105a010c4cf0e1a255457c835b07661b2c0d6851b0962161c6038bc702720a9463b84db04ea05c4010870f04ee28720b8d3590faa3a62010c951180e1b2c28d84b10afa161c01081710d561ac415d8c690a2611fc2968c81080e03d446a88d909fd0aee9009375081e3eca0b8c62f12a21bcc3a28fa4804313ec0b8937518d211fc6408cd900410a965e3895107661b2c3868e51190219ac13b9535106209d498282a484ef1ecc3da883d0ec241fc38a40a780020074267851b0962161c17286b5200e14bc1d18955066e30bc8e28bc70d960d145c2935920e2209411587ab0f523a747118ea70f2621040ea8db905761c5416187010dfe029c351879b04ed0aee4a886670cd60aec640838d070e125434084f9278e3eca297d007099e1ad43868af921fe2f1c5c28825210220c226dc0c5239254d2267c70d09035164645401d9512547c00e80010882146c2588587090244140f08bf326b22e2c5e690b315f1120664b8c7b0a3612c42c38a570a1e1204369817720d213fc07180f5080e321c442910a8903325c52b850f09022fb409c83a118f62be472f8bcd207641f44048b8b21d60b442528c8722325122240c51b1212401c57c86b5045a43fc52b8a09192e55e44b38c7b17162f3424091c5095a512431686850e8a1bca256c4a51f1112062878165106241f43db87bb026e40ec4069029030e0b442a3806f190e40aca244441a8b232321e6d45d1a0620e21e4c149260d0d1631785bb0df108b60b581e102a2405210dc35b06e22d6200ec00108a20d14a8f801d0a3612c41a28587035a086c1e6957917da259c5e683a11ca208b457c8441220a0784a8c935917162d0c11583c888832f3457c83af0742295c09c850f1cbe41f481d82f90f6e3e946c8827c879b0d1464b43c9875638a2116c51b0962161c3698177200641a427f811f01e207ec7cb84170c321a0a10dc1ad200e1ad457690ff15f213342678a57192e159ca248967171639442e88f8883f718b49dd41178742303a00ec7e51919000610d801d0a463cfc08b9513000212e41e489d716662f2c63c81a301ca050c060931f190a3df43b784a70e8e31ac0888f4d081a019c98e41318ad6263200ec001022e0f345994001843653641e48131045a086c08b801d13ae31e45298bcb028600046428c33078641a407181fb073a0e845cc82d520ba414446f8c6a83f704ec060856b036a1e243b1876518d61fbc3a3891d271e0442098c22d035a086c2b8859307923cfc28094ad022e00744eb8a531796256c4af813b076e11041ce83a10746471409881fb17320f0c16a901b1f520b32220c13b21e231ac4ae8f3f09ce138c2b8856b088232143618f3d00ca111433983e10e12272448e85f508ed1106035813b081212844cf8ec707c202f405f847504fb198c13a422d8436079492092850382045caa69513088207ec5298bcb045a09f2220c117003a295463d8c6d0e9230d21e6c6a714a50f2608b801d19310d0e282849909010ca62b8942c859b1144331942d08e202f414c83e11d963bdc73888270b9e0694166865883f7045c52981fb18650536078814c84fb2cccaa68c3284731264a5c414d83ce05ac0d592f50016415c00f814d024508d63378342843700746708117822e14bc11a821b047252ac7e0827d03460ee419483a109b6424c34c875f10063dec3e880e30742068c849875f0fbe3dec67592e9184645dc92a8c291e9a307a194c27d09720ca41198bd886530ee47e094ab0d963cd40b38bf7135a23743b587d90eda068c2be84af17de141425392830e6a20a45ff84070a761104256427d84fa2bfa119cb9529ee08ca13ec3a1027e3f04a558b25131e03043c488dd163d08e611a81170a5e086c2d687290772470c11c89ab180d08e63cb8c06846714a4a6a816f0da62d241a54091812210f210dc52f025a08d42948117043608cc11c86d302de0b5411dcb9504fa0d2a11cc1a3295623747e0856b04720e741e4823b1372307c61184a701823df45d6423b8772068ca5588dd0ad61b2c79a81670ed61db43b786170f521d1c11d832901820f341ac8f8704ba2ee21e6cb75094e3df45a043299e6a1db43d486cb29562ddc1ac8f87177508ee4e589cd1a260ca211cc1a3295623747e0856b079208e44dc8c1f184608ec5ae4239877215ac3658f3502ce3f9c11c876b0eda3dec09b82750c2e1ea43d983a906522a0caad8b768653272c4cd89cd06b20ca46aa43c9834614a4a6a94ab11ba) (q (ReplayFast.packedGroup 6 0x6e00d81c70e1a0fd4267851b0d6a1ca49e981a3077207143b687a920761c341ce89d5149e30bc1ad86cb209e0cf463482cb099a31dc93f813727ea40a20e3c1c727a60ce435a8fdf14ae30dc64b89d90a1e0d6c1d88567245e22aca2484a9099a31ea19cc1a313a2322c78b821b818212a40bdcf7d1781006e00d817b046a1ca435a83b90e1a2be487f8f3504361da20bdc5ad0037071c11a83390ace006c61b89d91fce2a0c09b943b18f5006e35a851b096204b4367923309b223cc008801b02f623fc33a918d0b3615241d69029026e20cc7f3885c86733f7c64b423593a2322c3f28a831855071e5968b350d6a146c09686cf2466136446088f282bf14a435a815115da4ab40ca91a102bd01ce1d88fea80430074010834500e611fc29381c70e520ee436984d902de136ca2e81a30a36470c19f8c07178e200ca6a8b850d5617041b2881d01c603ac11a8c80838f1b4c03984d902de136ca2e81a30672146c08b852f067e2fb440194d5201a2e2c5e68c6f0d5617041b283b50a1620740e380e3046a321a297c339022e05bc36981a30a3612c4604937b17920cfc5c38365103a038c0758c830b0615041a6834b070e0de489e452788fe00740108345067216ec29785270b9d14be0d1852e8b770074010847f068a01cc2dd919b0b9f1ca40d184bf170a30bc7e68bc68b7711fc0d18345003a008419c852f822e14bc299cbed15f20ec4a5e452fa6fa30c4a5e8c088a5b08a484845278e5218bc54390ff12aa477226dc00b0b064c3a26cc51b0d62513223fc01d00420ce45978729003a2cd2039c33900e611fc19f84d90e52136408b8a570a1e2fb409c836727ba102a26ccc97149e05c61dc91c3247e1db481d8171180e04e4a3d927303022424289806703f631a223fc33907e90fe624c912c867f146c822407383da0cfc1fa8073238612fc9be8e491c960eac5278b43180e2424a3d433f87ea0cfc039c72917da2be40398a56867f470c9be8a4f180e51ec93989090a260cfc63443f585922cba1a2c021299200841a282a58d6a0a921a2c0210d6a007419c851b068a0fd43948af921fe2e2c52b83b102ce3cd4504850f0eda3dec3a6903b100a04dc0c3943b00ce01bc63d944905a218b48008c8687eb0ce41644345803a07b401086b5025a0ce428d84b1165e068c9be83cb15f243fc9ac821b1c561ce43658bc727be2e1210dc21b14050ce67e88fdf28a219d4a97834528c60ce40d183f90ace0fd41d091c517fe2e945a189fd17ed0fd60d1945128c654bc1d68675081e0fd46148bad16ba03ac1b2881c87eb068c1fa4441968609d2207cbff17b22e945a880eb06b220721fcc1a328a2518ca9783ad0cea470c25f834907f22ea48138c2487f3068ca9783f5875a52f2048c62d01210d2625f8bd5174652a45fd4339868a518c7ef952f075a514433a890124da0ce42b388c1161a2bdc4fa8aeb165620c411587b30f761e9c40684d905a2162c592849f07ea2c7a19cc51b16122ba445f8af3097e20c411587b30f4e0ce4165860d21050d16a2886710cea240436785850a3612c484a86ab0d624064008801b02f613fc8068416866f053c1fc42f5874251ea16ec3ad28f50b263948b34854b41cc1524021803a0004645856728b21f94a288b2d178200848c7425ba03e43fa010c1a313f90076000801d0042096c2b7912084ef526479b425b85922744a558c730182292c12d8c2b200e2e545a28c03170204e41b38f7e84b7292ca558c7304b62374633425b82ca0d6c4e884a700d6413c3ac87472551029e0d68587014d00860108001003a1ca4267851b096206b42c3827702d6096c4ea920b121a30bc5e386d3078641a41a484ff069a017416e82df0c0e3e6c16194f118ee1ac40a18f5f190200b407b84c92861096e28d81ad0b0e0ecc1a291c313aa25444aa8c0706a22f1c50e87b30f6a1edc3dc878f0f4e1d843c38747066e2e141158339081e32047288c77018209740da8c6905ea18b4334825a881f19ac399433792aa25448cd90ff11721b3429f82c318d231dc25380c10286045464080e3066d0d160b582a484ef1c340f9900315f22754267851b0d960ecc527835b02ca0d148e18c0702722f1c50e87b30f6e09dc3d3903b0cd60d04827818119021f54634806725210d16527835b03e6400c4ea851b0962161c35a90ff170a01a41a28bc726b220941158d190f5a027c3ad84cd0c5a06043798137036613f42698d5d251a44421a2ca4f06b60ecc1ea87b30f4e20945e342a58d6a0a920afce8d0df1029e3698aee8043000400e802102be0e84a8f8c0f0d6a029c0b582a595da0544956859d1d1a1bd2053d007186e1ad464b856713b207cc52b835b02ca48bc63784cd18f60304254892b1fb22e2c03380a70c664104888928d1ac5057e00e82a52a3e0d140af8af8868b547c0f9900315f10b0e25889030ae60aee7af94c6854b000400e80212a3e0b0c2b682a5068a0aec06084a9081e038c5e688ed022a4e7464387470a161ee4a2488310c5a149c5c5440faa3e259cabc82bb09520d142b68533075a2f344768c87066e2e2c1ac822b10621ecc3dd87a7101a13642c543458ada547c28d82bb018212a41a280e314ae0d6c0b290f512563f649178805100e2e2c03394490fbe1f6431792910482321a1a2c56d057612a4a8f8533075a) (ReplayFast.packedGroup 6 0x1c5418786590e67544c4c74715936e1c3ea8989d88e03056499646a39fa2276232cc0010e4e1964351830e8dff536459646a387420004351948d018231ec4db8b248d4743f459690fd136e324232cd1cd061f00041b483a121fa006c58385070ad604fc34f87a5061e0b2c10282e502b21af46f246519fa231ba319d1671991189e3f983968c1b2e743c645f5893a458a2e8c0331269173e0d188e68b7b16f447845cba62a49ba2ddc0cd1f1916b624e91b280e31c1c038402b88b600aa2cdc7090f3d15de08d88948a9b0c6499f45338ad62472297d3ab00010cde28e83368917153424545278e56000200dc6e100351386338866d0cea002c2e044db8af61382267c3c30ead12fe36888d8892f4c54a7c447f8a12540a207c5150e790fe639f8da887eb0d741ba89ee87631b741d843dd815649921d8c4f90dae451a0cfc19f0dba476a0d8c1b10892412a1a4cb0d20aa308a1a2c727000103fe87d956a8003000400d80ff191d0cfe0b3903f1e6903fe87e80fe82930524a1343398cd647aa07fc01b01fe05ee7e88d0c82e319bc13d8650825b160c36e940a81ff03fc00d8cb281ff05c40bd80ff025908be2248fd507da05247db412d803608ba07fc01b23c6038c19f80ff055e275c33a907b190903fe00d91e3068a04b419c8c79035a0f1c383817529d605ac2c3851d096215cc96b93bd005a157c13b84ff088e112497d905301fe24ec038902500a60eac14b886b26ca2d3c5ad8b3f06a20b0a19fc01b025a30146168351178a0b0e1d7820b878e3b5a0bdc339068a006c0bd81718416006c5d581a3025a05c460594bd1865082e00d8b3282f714742c3816b035a0784a6d81ab02f64d9c89892c512c641820afc44307f104b619f833900360d140a882c30ace2ccc6868bcb1fd230cc79a876f1ef61d1c402812d13ae082c40b932918d603047ea8c78825b006c19c83451a1a3fa46198bcb0a3a12c4096834902be4d64a6e8b888693006c19f8339068a2ccc6868fe918663cd47bd87b30ed61d845e583b512ba068c78481510a3a09d48e293e92ab631e41a48b8882bf054428e815e86931e442b984d128d6405c3579018868b006c0009288867f006c19f870d1a190cfe00d8c99067e06b419c801b00021c1c1e394db22b60abc10794eb09d219d4071800b190a216c4eb8ec502a21adc83d84d118f10cfe19c801b000232244a6894b192a14740a883c729b6274c1578ec5178a199c33a86b718fe134484f8c7486730ce400d8ce086733f4400d89ed06920ce419f8349120207b400d82c313da159c599895d14a630cc1a281a302c648fc727850f0eda3dec81d87b3030e364403382750256034c63c89fd094a21321a4c01b13da0f1c76b83459252294a19fc01b04190ce6161801b1666294c4eb820b1c9d0b26a75826f0c524bca161c01b192508e6969827484370f741ef849682f705ac0f0819882e3006c1d08c0a82bf5414108808f2795007636784d90d560cfa00dc001003a006c87e815f1f8252ac63989d10182237459681a318ce129c0bd415fa956148487e815f02e2411410d417182be43f459681a302e230ac5258bc10d960d6c9ef8b810c5e251c4a2910d23ba404a0b8c1a31856292c5e086cb06b64f7c87f8b8082bf14842c7854b0a9243f416182c9068a0ce4822815f149a2f0c5c183b511ee0dc43b4415f8a4243f42c785490a960b241a283390da60b0c0af94ab18e64f04480918d0e3a199c1d6823911ba05c452542398ce219b49e08521208a52ac63986b30d5a407c46e90d1067607f449f88cd047224b21a2c39d168a32b464889470d661ab419fd01928a10ce687e8c9105920b0c290858f0a9243f40af94ab18e64f040108901231a199c3368671067223740d18171145228fc5088845148d0ce680f890710de24fc47582f586b652a2164c52121fa425464842c3a1fa2cb210dcb2d077223745258b8118ce058c91f83712179067e7af819f0b81071e7d882c282e3068c85f947b0ede2fac5cf8bf882bf15842c7411787520acc158821d04f6203a010c3ad2a5d006e00e8001004207bc00d86d302be05c40e384b10a363f4410d82c9022e3fbc879814f0e522fb4822900d1716026c1b28ccd1ee5045e0d1851b0ace1ca45f68a57208a045c5f88b8a8593000400e8021003605c47e882c8843705c47e88234838f1f2c0b8c15f0da607bc64584b10a362cbc7e88c07192e05c45278fef21e641145c28365199a53a42bb41718a3641140b8415f82be071ca64821a846b1ca44ec421b8346274410d87e4838f5324596415fa992322a00dc021003a000400d823505ea159c0af83a1168a23f447d89ad17b23cd47bd8805102e2fbc5f686cf28a2071c94c415f85ea08d40d1815f03de14cc0d1946328a254bc33a83ad0202103c49c87d11b5e1dac1bc87611b56102c1758dac85eb08d40d1815f23860bd49be8af9297a301a17ad46328a254bc25f8675075a0d2417a94bd103a03945d442f5a97a26d20afc15f046a0cfc2b3872905ea30dc08b8bed14ae0ec4a3d42f5aa5e0ce41d688fb05ea21ca19fc33f15f2242c19c433fa3860ec479a8f7b0f66293c1ad83d48673146c2c286cf28a2425491981c6846b057c597851b0e522cd497e88c121b5071e26c85ca82bf2d1411a8b2c8037007401081ef0002006c0af83391659)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262c0608b108c77008c72c462780662df2297c03322e114b609d8ddc8a4f14840bb954d014d0fa6160854087cb16a4aa943dd8f0a31321e7c13323250d065ee83e317b50cfe00080bf018a26f2161c3c112650ad625883dc846327142d18c42834f1e14628407380e6265c03789ba80e701ac0348b6080a33d7c313401b8006084c1184001834e47142938051003600040bd8c2e800301cc2938051165e014400d817b00020ad41ba805100361cac686820d058630ba19ec6dd23c90c3e3648165061d08a62298124834f0f940d3420b842209aa0d3c2b500020dd4028801b079e1cac784820d12a230bc1d786c902ca0cf41d481a7056a0144617816500021b241d78375170a08ac1a087ad0ee223dc1058b2e834f08440d38b2f03463cd419f88ef0eda0b2c09b87f920761ea4196912f06821a6403382290c7609aa19ec051185e0ebc4a882b5000214548e18c07027249cc83e8b2f170a0f1c7628215134d0c3e1d7833c856b149c000872707d21944187869b0cb20ad4328852f061e01449bc80510002470c8e289d5185e084404786c906ba059c79a852d04cd19661f48651061e196434dc0511fd2470a32cc2b503460144000939f178e2e14a678c2e8bd7086431485ea8ca30f3c7e882b500a201cc617463b8c1618c4376851118d10ad602882b5165d14be15a8051020e07bc18780010a5e470c64b8fe9185e0d74719452f80a20ad42978c2f00a201cc597452f80a23f4464b43f5801603d49f943a39a5e04246e142b58a4e0c3c1e794db079e0f1c1fa88b30e0e06b40ba805123c60e8c14080010c7614bc05f85771af235f46b7835d175222ec15a8cbf1ae915de2bb80a90f62099a297c9b506ba14ba31dc3c7116601448f1863b061d14be2978ed68c770144000939f05023b5c29780bf1af203742bb921923622064a09452f93460ebc4da43f5879e0e8c14083f48a3303742b9929a87eb1c1c0d683c707563e0c1cb43a38a4e0f941d141a5800a06921f4c051192d0f96028801b02f50f569b9924321f10e8e18783d500a2536c1d143d584ea00040288c2f06ba06b402883cf078e1c1c8f1871f22b653ac07186670cea1b5413b84e107aa4bec28c8bc704e6275464083af213e0b1c63b87950e6e550496f8c6887ab24ec038839d04e62f1c1d7929507a90f3e02883a3803633821a2c4d11f210c3e02880010e56293a0e2c4450ced04462b5856d18e501ce000835d00e501460008727038a544c0008051038a044438781a3068a15ac283830f135a26947f483b513721b241ae8f35067e4f7c3b58f7b0596266c30b87b32a6a0b4e31d827482230c3c0e28051022226dc399411193b22cd44b38c0f022251da0e2c05100020d1428384af05a615fc0d186a714ae25c47e893c127624f4c5178a1314920714364835d0ee64f7c3e68a07080e102479c8a4285a701441a284af21fa00041d183cf27820b4c37386e307ca0d2457b89f9161a2cac1d78165109e21a42bd875307c21e9c2078341081208ac58f910115d50f969e0800b12e2214c4c789b902ca21a41e3915b07c23b1427484f91e7e50449e643cf80a20d144ec8b3503ca4a14920873087471a8c7e8954d16690b4e028834500020b4c1a489f9161a0fd4853434983ca1c8a169c00112e226e41ba90a6829b4e5c7cf41119b120532028c051068a04442b58fd10382041c9e08101127236a40f485231e7e0b4c1e98dc085a74ec40e0800105a60d741a442d38346041c6ce881d0182038c49c80e5285e2eea088c051068a1a9c0d181c1020e43f45e68a57263e0394291876f1e7e1d1c63d80c120ee3df40888c87094e019c637840d263a3d32166c0c11a010696224919480a30d1402881a5059a3f4458642cd95ee4f0459580e9020e0404000835d059a148c79f8b25093a373a166c107000227e40f4923d22de2c7a0d3c3c725a63b120d2d0fd22b60abc7e884e90cce0b340d2839d238a0f3ca7d8279055e199c8ad84e9078e26dc391820f020e4f0479f92530876069c0018053256604ec7e28d171c12043c6ab42cd975a4f0479f8c29213e308a0d2c00106ba0abc333915b09d226dc1078107061e43f49e08f3f034a069c09d8a1b0a320ea492992b31bfd069e5098a49213e29120d2cba517fe427c5fb4185939211c2028cb350ca214bc0d683cf238a0e8c1e9839d00020c3c00d8b99068a141c09d805106620f0c16a905d20363ea482882cd18de0fa463d4051868a04ec000896912ca55c428384af061e30dc91d90a702ca061434d88690ea60f843d38341067a196463d815307ca14d40d281a70fee0b4c028908e8cb3259c2b890f11e7a31bc39d8c8689b7128426d452f8a5e1946a6c8a568a5f0d1432c8c37061e006c5cc83c320d20b54071852f0dfe31ea297c3450cb230dc09d80010182237c0da86510ec61d9428f903b0e8e485c297863117151bfe9a58f3e8cb300041ba813b0a0e05940c28a1b10d21d541f08761036a02f406094b518f514be0609077022a044464384a700ce400463743a1826e019c0914345a1fa006c58383452a2627421a2d0fd00362c1c291834503463cfc6488c732782030463e878501ce12745454345a1fa006c37f8b06861f43f4187852f0002006c583951313a21c9c87e801b061e14bc583852307423cfc648901118e50c3e1a28659061e) (ReplayFast.packedGroup 6 0x35c443873f106618a431c812508ea20bc05983db1d420114a5d881d0d0204ac6868f970b0a3b1438c879503aa13147e481048c73035c0099201110e3e441c980011151115634280d7110e004c31782651181035e34280d708aa15de08e8e3488ab115431c82990aee004a31cc68501ae11540698013240201341408393000218e40908831189518e6900804d048a3bb47378d2f1dd23b9c211873088ab1a1422a80ad24cd1156009862f04ea035c31d85cc81af035c34244318726000410787b481af20cc009862f0c6210c401e80d70152115406c40d7802600f406b82990aef18bc2e640d78c5e15dc06b80ad0b9b44f41064431802618c431788331f7202b4218924f08ab3c24686925d111e3ba2219c8411dd110c6133801287fb1094aaa93f6849f26840008976848f00dc999401380261a1205cc00116d9004e00982470d02093c1c9800111920be43cf88871f723e1447180b8849f18b41c9800116d2265c5b084ab1dd1091e0098610828f1bbc37884310e7500be14080d680273a6c45f8013048e39bc76a824f1dd6515c2ee8eed10660e4c000802f1246175439f8d7b028e11d445a86810c961ef20a3c77b189500be2ea814680273a6c45e802f07fa1cfc45f8833109a339c67480370bba2674316809b0e76004c13d903887fb00bc45e88bf109a339c6748037193618b414c92ff0e7644f436787f887cf27140368c42805f22fc0178147872600049ca868508660ff423a8c4a805f22f445f93950d021a14219878d0d0a326c14c82810832236c01b88331dda3ba47738eb30b9a115431c86571042208c3c587c5102a0f9c6e1802f01524d146f981471f6e24043d148c19a5e3ba46bd810f0e6922fe697824d1da922f674d8e6f048f091c76a4249849239ba45dcd711b16093468542218442087c2d39220916b146c2928f8e905f152441748b3940a285a455c54b233d077e0b581de91530ff462548a78c5a213a21ec525087a400485848a59fa22de2450c6fb0a4a027a3d2c7a51f95225686e9524911f1cd4442c885095612846404885910a30ec2518c3e8c1307f4304488598d61cac634487790ee3c742138d4090ef10842118d4488b3095474082eb1bcd095617483011bf1094e1298e911a420964743425388b2094c12a8d4490a323442f9836b1475116678582571a710ff61fe8f2308b2365a304c6cf231a1bd486e8609222d17c62f885c90c1e4964797484592722bda41cd4d504851fe65db8bc70e522f323ccc4b1248d1b8e1f1848088b3115c78f43fd9b2a116422a8d9287271a143fc8eed10661a0477490fd10ee19b433a890107261484a5586250c5a47041fe86e310a23b9c414845528ae2b1c2118d2e87270e4c43b8fd116fe3a6c3baca7f108a2a721c9c6810ff221dc480867521fa3ba42c48eed106618a43188ec50eea3e3c1328ee71a5e173422a842307262b1c083810d23f249023bac8330c52138434389011d8a18c498b82451dd23bb47dc88871cde20e43ca8f851d921af48ce828105ca3b9c0fa87310eea108c3cc8d2f04c63b547d58e9a90ef1fe487e87bb2956189431683fd10e74f3c773486f977e2b7a42ec9c513ae1c9c4ec47f98e922a743fc868490a707b471a47f98f961a04419867500161b3c6738ce90c4a18b48e08ff110a2214c39f87d51f1e1fe2429c6710cea002c31290331fe218bc33687ab11b6452441b89eb14fe2adc1af8ed490a320cc338867500161894819862f0d9e19b47dc8e6f1072203c7e88ec9203e2de476a8e9b05d22142427d44918d11e5e3cb91d90f0d09261248d2e87470e8c6bd484d9dd6093c76a484584562ada420c10d1b8520e61c38fb88327064c0c784fe906707f41008fb89063396472a84551cad206646d8818905307f43de4827801a001404e481d9f2249147c74819a8ae04923cfc1fd120219d436785850c4a18b47f88ec5096a20643ea8f8f0f3d20660fe89010ce23fc4336873f0f564bc446d479f8f3e1fe623a87e58aea04ba3eac6ab1fb502e633a80b92a5e0e2c38382010ce219b42c286251fe21e5482586ab0ae91f362b990248f972b0c56f872b15b51eee56f8ae10e4e2b0a3dcc8b90de91ede80f859a8eaf1d5c1f18b56846b271411a89d48f6b1a8c6d747ab83fa407c9b647a58b0e444a3d1d57912a91e7e14c8f848f3717fc33b47978a5e42d43c347958cea002c338866d20a6203c762463b823a18ea39ac73513890d1e33a800b0ce219b42c284e120a640cc25a83468f1f456c080478d8bee177431a478784d2180ca49452f8a5e09c23bdc4591dd116d62da8c4a8c2318445b646c38d86139c79f477195aa039c5374769807a011423c4765a0664dfa3acc0b327851d5ea248c3e8e932b0c3a0cadb0e522b8239fc2b11b611cf637a918d0d9e1c0c45a473b8136027c29494e88e73148437d47378daa1c6a308c61117111cd64eb872b13a918463958b848bab048471a40318baa00c41f3941d0c211cce2fb88c48e63115443b471f8bc2459238ac97513b601ac53c470f98322ecc1158b688dff14249a14117a8a219c43368707203e4bc47d981168ddb311c62a83e3187d1b8e54a8a9709322a4a353c96d146201b44ff46a38d461d0407280eb137d1a8e4c58b1301d22bc234dc69b130203ac4bb469b81ca039c54b4659800215b462546518002)) (q (ReplayFast.packedGroup 6 0x12c33a913d0106264459e8b3b09463ba2041c083010b00c400c801300f2012c48086710b0a18fc0fe85e3007a0a9c27090330cca12d4237880080f3012c01880190cea021403c82ab0d82004c00c80790cf21d5c31c826901b501e60098019006219d402581fd1202178c03c863f20a61e3a03cc0130bc6021401b804b0c72082403c82228413004c00c8639006207f42f186711202021401b804b0c7e01e4113825b0e69021600980190cf21ed4410808504d6036e025899a810b004c00c804b0062240433a863f03fa178c829878f0026178c00c867910421ed4025863f010a264489e829b0f8501e614d913d1349012e00c80130cf2012c03c8209120a32bc08d875701b5082603c852d00f2012c0188013003219e413782ab0eae08240c4800d000a184496790d08413004c00c826f0cf21d5c02582810c221b84104426f80f2012c01880130032240433886790c7e07f42f180370446089414d913d21de083208bc00114fd01e603c85770032004c03c8caf0cf2208402580da80f3004c00c86791042012c01889010ce219d431f8125025601e41558201197e02cc33086631f66540482984b50c221de415b407983fa178c8298ec503aa32e41118225022e1842025c0190026012c2ea80788097012c29680858026006403cc67904dd012e00980190cf209a401880190cea19c40098125012601e420b8085011e24042c2863f03fa178c2e09053206612d402593390cca096c2e68fd1031235dc00a88e10ae614aa025c019006219c40fe80131202178c819863f20a6170433c829b227a083487f87792702012a15cc2b9112d0ade2c28575144a54ba0fbc2b703ed14ae2958cee9063046ca50482f83e238d2411c585144920767908d43084a3c6a01cc09f268a149401c84348f8b0304a954609806e0892296c11f1c6908261048d7a81b744f45a040838026006433c826880b3016421a40318026006433c8609006219843318d0d0f4616d43e28053010607f415388230e8a403420087b68063182400980190cf218fc65f881d006207f42f180372672088c68687a321fe1ef491a86b50a521494240915d023e1d24000852d147900c613a82ab25765014054811b0066036c228846d1d3639bc77384210061207600980190f8b19e4410826f05f11ede40e8d7a8c13004c0418609053620ba304c0130106178c0fe801927e618fc68690390ff244f413f87c3000a466c99c90ff1fba48d424087490002182451e40838026006433c826901051de628d86ab0de50ae6000891a8107006400986790eae0be200cc2b9002600642f182490105006604182b90026006405982490cc2062200cc01900260ae404182010c8a086c134873b8bae0f6a00cc0130572020c00c866104930924a288f0884931914100905328d5006600982b9010619141008189003202b4059873b049234143084249803238bc2c287570492175c82981270e361c0c81994330bf6064c413473b80260ae40419451195e1cd431ccd7b1b86042c77442f18536178c32287c284131d5c74d8e6f0be23baa041c6830572020c00982f10536191498a8caf0f6a18e441982088c73175c32282010c5e186481c8d3d0f6e1702041cd0d0f8a004c15c8645040218642598ce91dd218e404182a10cc63a342da8ee708ae35ea041c01319d2191410085d7262a40e430c84b30c5a18bc657873b010601dc0c480150166172c093841703251cee41381888c7318b442785d7262a40e4317873b006618e433185b5094e12944ea4639a62a09d43a487790c711f1612488310f8920ce9668124906318bc17c47c584ce0924064477d92025302304c13b1be50ae63be82b903fa1f1498a94c10c111f163be87c5006e0ae40fe80130f4620bc02986830c5e18b430c899d28ae02747d987450d5a426a411c0370bc607f411192cf0e8a1bea3e2c2b90efa1f14410826f104520be89e87f890470be453f8001119218223e2c2b900261df42f181fd0c5e186498a92e10f8a0be2410cf671d35207677384571dd1205601e82a723611f1645f8e9a8f6b34bc6bd810f1dd1104e2478cff082647823cfcc3f0932313a3bec77d05721e2e317868285730ae410643dba0a60f6a3bec8bd05722d022d0c5df0b411dee3528d6485733a6c75982b91ddd1d5e74d92b11dd509261248e9a8863047421847338d1a4c8a218c05d03aa4d7212cceeb1daa09646974393a5b60492009c0130d0904be7378d2f1dce04bc3be40259a5e370c76a8ee71dd61bac012412f9dce1094775401380261a0430181ff0726098431786310c52221c7dc8b730c963e14686867512024c5c1a38ec520a6203c271843101a604bc261857488631a041c9862f1a1a004c398820f0cea07bc21843938d020e4c000801325b61d5c39981250f151d5e0098681114a1a04009877b0eae2dcc3258b79040e0cec0308889096a1b5c2a087958de234323abc77b00260e4c0008fb91936236c5bf879501a6343431694c922ca16d43ab8ee68f2b004c340860308a60e4c0008d0d05f22714316884f00da34ba219c4331a5d1e2e1d189c48ef7189468647319fa206fa38cd0b51141195e85a88c3048518ee00189848c731cd4a608234898b04849274455815a0a643d843dba62e1c6a06bc0c12919004e0098fa501ae221c0099425002609bc00984552402) (ReplayFast.packedGroup 6 0xe743788701a1fa0092378cac30f0a181424e80c1020e130409d806900d606d45b6852d0ec618c43f78da10dca244a371c6d30aff05bc1a54539881214442bf81670d9214e489d421ba39a086c4f586c7800228f2361cb0715ad1b06290852a84373cfc290821b0bab2b7c2e6c00118b9086e10d90fd1e7e14842e6924103ca0e742bb93c1043649040f28f3f0a420e7487e85cd0aee181427485d48caf2b54321c00118a5181658d85eb800229ba2eac39d1fa245541d687c915862b5455b8a9d06ea52a22e6cb0715b115de3dd800116360964373882a8acb295c3938a528a5f3174629842d163514b66218c6f0e4e31aa10dd4ab0435136e8ba8713221112b60d181630959086e10d92411e7e07a4274915a8437086c3618673295a16042b88f3f09c641640f484e71e8e03e4957864700ca14ac3848921088a3cf4a0b89c91cd5086e2958c610a5649040f48ac310ba43f401284af001643c451e8c5d18a6310c09d86c7094201ac26d8165183a086ca7186bd02b2383a259c165096514ae000886e89870f2c1cd44c1947a2b0c09d89c50f1206d42598c430ec6059428f903b0fde307490b853307860b545b683e120ce5082259c509027643640da41838a1204ec0c144ad8a122a1409d90d888f72c540008a68883b262c000897287fb2c3c0008a6287b726ec000897e87472f9ca238a3c85e30f84203841d086e310215bd38714590a860be881306be306a14dcc5918860f8c625426fa9c61c0212fcaab237a27aa12cca3d04a62c6a0edccbf03b5094e0b181a30ad604ec811904c849304ec952904c846b00049f8422980ca2b4210dc177158615ac09d8515124215c42c0839d035a0f0c1d4954d05aa2e4c4e280bf036a1d8c81d87ef242e13042998b6d0d320f8419e8f4b11120aec4e485ea841315a485b42078a3e4a42087cef31afa043c698417b821e353a05ac8131eed01761dc8a5a804b2c1c55e4019996a2ed2009c019004a004c96d805d040e1a0a058c5650959004e00c802503fe004c10480b104be02d415588311a1a3c2492e8e828163082400c802500ba07fc00980b102f602d4155935d24be343478486751722090c2d29293086238d20bdc0b10412009400c8013016a15dc15540b5a74a19846868731049102c61048019004a004c13080b1054e02a43d880a900ba047434181bf1a1a40d433a810481630824460801904c21a0c1048d0d003207fc00985e31e123b142c2802504c2091402e863f037e519c33a84e10e2e501c0958705020a12d405a80b10abe086c332846302f5086e10886bd098613243c08e4482f73bac76a86eb02f5082600c802500ba18bc104825f0cae08a4292821b023614ba10dc01300320094104805d0452146c29284e904be0aac9d286631b1a086c3ac915b00963b9a10dc52d0049012e02585b4841318bc34182090c5e09c40128013102a086a104c62f04e243fc00985a1003207fc10492290d061ab430184e10f464562114d0451071086e104862f04e2009400c81bf0f6a225482289cb116a21dc40e42098c5e1a0c31782710032009402e865721fe06fc09590450a364e04722934a82f734bc7758ee70f6e0ff2024cd0d1e123b12012c02500320824167817b0032009410484530c0a015c10382cf00921c62104c0250032098c34180250032097c13180490f0e082439a8d0d0cea23a44178095110a3ba2104c019004a098c12f878700921e5c31c8fd1046900962198049004a1cd2042c5a5041100960428019002601240128433043607fc4cd89a508f619141788ce904a617f42eb820716fe0cec25989cf00c215043788888810b009402480130cf210cc042402580260094657822908f6012421989a48453012411484330e6908a600c8603002618fc012804903fe19e49f9825b24521e5a012c04907461cd43c583a30092004c01286791dd6275c3758ed4804b006400983a3048a07fc33c827127e6498c45a8024844f178c1538664825f0a9c06e41298b42231a042c2591335012e371884e80930124341804927e6012c00c81ff002617f42eb8b7f0eca004c0248085195e11ec3fc40db817229fa024c0130096021448280190c0619e422982530c22004c33c804b0032180c229812916f242d402488e903d9012600980850096006430184530cf208fc03188710092241412981071ed604bc14093fc810b0214025801901b61a0a104c5af0cc9036e2fe8228810b012c00c86030451013e00087408097012c341804f00964fcc00c81ff002609842eb862f0c62036c397808481b718bc2eb865b07b63432042c275002650142eb80190bfa07fc68686651d8a40cc38d864319fe1f2c0008c4b01071e7c252849b1875013e0258019009e004c32e866100964fcc00c81ff024a0a9c150827107b618bc23d8b648097004c33c808304e2023c025878711d2214a041c013003219e431f8245020e178c12f8083024a0844332846d0049012e00986790032180c31f93f303fe3dac686825b21fe168481c90dd0df64b5404191590d221aac2488cd909d609c42ad804b24c1020e12f9229024901e600280150d6a055a025c159026900c627384f91f4500660098019006219d4025807901060214330865f215d021601880190cea020c02594ed12023b145d08e34810700640098679010a1d5c0188079195e))) (q (q (ReplayFast.packedGroup 6 0x530c86589370c5e0044004888b1126224443e8857013a0f8c24c806f1a9908ce00c900b033f00649e0819f00320e747e88adf15aa2a745618ab706ba52a2118c0192782067c378821b075203740e0810115aa261c13a8939093a030c6a9419f833e07968b7801927823e04378821b040e4f3c56a8acb093239720cfc19f03ca29ba0cfc019033e1484a8f887b10f2432a0cfc21b075203741d480191fa21bc42ea898704ea2b0c55b80c306ba35e2098c7f10a7a4842096c0bf1ac10286098871500da2792021c00117be1e1457d40198086000463080a1008608ec1ce821b00020064096951321fa0bc40cf8c58840f3f949cd8684833f0e142bb80010c0a1c4c621412d84360e741c2845f025a43f41198206825b12e411983be81af0f744e840a1a9b208ec05080191512010c10d839d05e20e1406b821b070a0e7487e8001182e2f8451b89d1187a0d5403587c481af15dc11840a180322a2402183ab0a42086c1ce86d30786430420b944502ee4fbc050838501ae04b42b7819e825b00045f08a3713a225bc5b380c106d654aa06bc3c302ee1b4c9f78521288a43048348a890002160425c857702b224dc1af80d709fe04b47cb858f0a8215241a782df1f6605c433d86250b810d7e04f8ca1198201cc1f18a3081430f0c0bb86d320d22a240d685210b02414431685450a9215bc37980a121be4e84929839b05be483ca2085a70cee19ea11dc043003208ec1af94d904360e747e08385077f0efc0d18001138a232c60e43bf80022c6a1afc23b008600641ed800104360e7487e86c5147a00041df847b187a245c60b891902c6472c28984890eda2d9c81d835f26dd0efe000813b0a4e14cc0b283bf115e22c41fe87fd06be1224573453380022c043898c108a4f00046098b11077f0efc3e44207800211ec4e88c73040e305a284cb6d06be30721edc23b0436010c00080190a422a2487e82f107b628c44308863146e25b451983e30a0a030425385090c5e43fc34c86b30df6445425f8a348a1328c4519896d094e28dc1f1809f13fe01b468791a51a990f6e87e8a890002316410d83db0d32244c3fa8767027600041ce81b5067e12ce1d48b9287b7086c1ce90ff000201cc09d838507b6168c8a5899706be26ba1edc00107b6304406084b28463000411843858002312a11dc0190a421b4c37d86f7062a0c8411d816f219a0cce1a58263066508ee00c80430476086c36985210dee0c5434c86fb0c16532400085810b1e403c5ca85450a8e0e14430886313e228dc5198a3125ca068c9e288ad0fd628d47bd866f264e2b721c2d4c90a421b4c1ce86f70d32000462c8367800220ac58d423b80321b4c29086f7062a1b4c0bb85210b0208ea1adc36713be0d444f0404395c2010c561432b86be01bc41291fb030d010e021951313d60e141958ab706b61a2c1e58ed6870b006429083850da6086c1958ad121fa27ac56c8a6f15560ee43f6813d0d32439456543858032086c1958ad10da6148437b869929922e5480789eb15b214245658a6f14fe4f140b1837100de1d743fa432b80322a2402142098a0a082208ac0e722121d0c061811480872b844c383850de2006456189eb29b229bc3628acb094e14842c78545043643f49e783b906562aac2938ab706a23c3c789837900864d846f44527a9ee149a195c3a901ba09d40618d9b1b3e0de402191b926c20caa293c5210b021b4c0b78b9515b912b6253849d159104f6289813c870b0e144c343b39a9244ac7934385870a2b0a0cfc4d91f861aac0cf438587662b820cfc3c3096214840d6858102ee067c1c280a6876705f400c83b308bf07a488643b38de200641d98aab224215bc56c8b9b05e22b2a1d9c39d200e1b1455b8acb02ca0d6c1d99204882f1b4c29090d50df61bdc1c2862b241e51e42b7852686cf0d6c1b38aa085e31b1400c413182fa01a438a40d78da613fc7cf805f069e23fc20b85a5241d006622f87bb0002006487e8c5680331eec000845f01ae270c10d8c492a2628ec1ce84b90a120064620928505e22c64a718b8d17c9006609d800102624bd462880192a6104c609881a316310bc628484af08be1eec0008c5f0afa086c62480d713860e74942851f1632068c3e48163095a2a1438883a900ce1d7c3fb827505e214ca389c1a3026115de25c8001027622ca296c6671fd9117e3dd800101ae2174a8990fd004a086c32c8c4b073a28f42bb852d17ae117c5c983a917ce1c160ac86bd2379117e09d92250fe21f7400080c50e0a14f40d1845f1636126497a8c528aef4a142bb470587c614ce09d85331ea206f209ec569027a0f8c84293428de3086c56840d781ae14ac62e40d78a56035c63044c181821d7c3eb81b5270a54821b7cc7317ba35b458840d7a1fa035a103c1a31195035e295821b073a035c1b7852b040e148c083821b073a0ea45c980dd15860cfc6258c5918862f5c25394d91636068c4658789183a04dc43f90cc81af2b0c6258c5901ae2f9a1b7c52b040e086c1ce8ac31896536458d87850346314c8558f4d0ebe038c5db8f7b2a19081e2958c5d0a5628f4295821b073a081c5618c4b17ce03041b7952b291a01ac01290e10a59081e295810704360e745618c4b01821bc432b90fd004a15dc09d84c10b46019c034852d040e2db2378c52b0436312c08383a901ba) (ReplayFast.packedGroup 6 0xdec11a40a38e52070c5db8a3d1586159c287808f0032343451e8c1d02ca028c31790ff0d321ad418f81cb18b1028e60e816516da1424412832b0f5a310c3ad862d209a028c37a41c383861c942ea41c39c9a0e748038a3d176e2b0c58d81a303860f0413742dd8cc6034c45542c99832000455942b580321d22137cfe3217d09b684d86f50c4a12fa108c16f0421096653880011639094e18f831d0dea41cc4ce859c849f180c34142498d021a0c30c89c884772c5c0008a6a8423200c85a86d306420c54199859c811f084404780010476240444d8836847708ec108808f00020e74a288fd10cea29bc4f58a9d156e0bd432b423baa3e08460b3808f811e08444808921106d08d67518e968437080c100807084233f4410842198962146c2a04211947a023c3678211073a14245618fdf18b2456c12c40d7888a035a076c43f003e03b40f98fd68423023c367862f21fe1ab43598a8709c251aa0e5c2710276019c823408f811e31720e1c1a308163d3c9e4813718b250ec625408f8dc2023c72641bb82a208443df9185134e3a3420041a7834e316a0dac01918b5069e0008ada811f023c0b3c0010369023e491892100320a045618707011e133c1e381ad02ce536c0d38a3c82cf316c56185670a1a478c4e280e3017e0abc33a865709464e72047cb1b03963fa460e816703862714561801918b6068c2b3892312420e745db83bb210e51b43b5876d026e1d843d481bb28e602f40478b6c83872b0c00c8c5b0346159c1ce80bf03761d7c3b08f7b100e070c8ea918101c6195c4fb8c4283972b0c00c8c5b1636068c2b3839d147a24bc0e589c51fa22edc60e90870ed61db43b0903b03764f6489741cb82c62b0c00c8c5b0346159c1ce80bf03761d7c3b08f7b100e44748ea94a301c6195ca178c4a837b12ac2548c38836b00643e540d78cea035c67f946a811f023c3c8812528d645549b28379063e0864a03419f82a2067a0d3c175050206b41e3870700020064391915b041e0abc7c186d5023e0474336807105920c4c30882a11279067e2b984d481af19d43909412808715247ba4019833e006412793c1073a06f4a8981cb036a08d402190fd01ad010e0be80432a264f04000821b034e54bc1d686a30346424c7f187d08437544c9e0800116322c4c20e94510cce427c57841b5849e06f40e580192a26067c9e0821b073a06d412480d721c2094c9e080011fa21a8c13689bf137626bc4d085110812057c0b386c9047509b60d180010f0a42ac60a8baf26621d7a129d0e127820004589841d07fa13043ef86a302bd092687e8248836b093c0de81cb0032544c0be819f04360e7425c8249008604fc83c87f50ece35b432881b4849300041b741cb936e00620dec24f033e000400c839d046a15b40de824921fa072c3618a3708f62f8416e952e8397067c12490fd037a08d41278019278200041ce82530a4254bc1d68fd1212a1a641b389f1008628d45138a0f0346059c0758f250395094e0008b191476538c4154249837a08d40cf80010032093c383821b0b023f3c1248a3b04da0adc36185170ade4384ab682b51882270c3068d088493547c00c41bd833e000437087010dc208d40cf8001037a2e4c1278019073a09b412481a304a6417c02142498032067c12780010dc209b457d824913e109b625c85770e0e00047e782b704dd0926370824884a74f0400580010f92094c1d6837712423b149698b6c849f067c00081bd096509260be84b90e0906f60de82810755010e9e080010086285ca8989a8837b09240cf823500320e740de824f136e09b41af41a78002069c4e1424f833e0004430824f147506f6124819f000205f487e81bd0d86245c12741bd8032092411a93c1033e00041ce813b04be0d7c0d1882b037a1a643af91691ef631448fb8bb486bf067c00088af049e2c6212fd51f0ba9035e06b847a849309240cf823500320e74136825e81af000406b425f849200640cf800104bd09b69e080010cae28f43c295131389097e30289b7147909260be86e1046a067c0008019073a43f401280c51fa2000460e816506c60922127c0192782002c1364235833e000410d8c4a846708cc621419f846a067c00c839d1fa20d249e0951321fa093c290952f224242541d685610d32097c1c28a6f02ce0d7c1aa8ffd157a2a64a548ad286bf278c4f3835f13b90e165518a5d154e2a341afc35b2951097e5578a5f154227843f68ab0849f2b7c35e815904be2b6211ac235033e00641ce8fd105e20d7c4bc824f12e625ec4be8351278252a44c0435f846a0d7c10d8019033e0bc4383839d27820e141ea83af0d36059c1ed83bb23523dec3d9945b15820efc55d43db95362a5c1dfc6cf077d0ebe00c93c106be0bc4383839d14c229b45338a5b06a2463424e83af01d2199c2cf924887ab1c1c5548a5d154e1b3c0b3869b077f110c99a4385954a2ae45328acd11022a521afc01906bb3f4455b42f1aa3e2b7a11ac987033e0eac00c8fd104360e749e08ad105e229bc5618235151e195c24e910921710bc600c93c1033e1c1c39181e322b60f1c0d682af0daa53ac27092d311a23b6c85684ac84770eec4214233938a14bc51e41e587c6141420483d4833f067c0f24231956a0d641ae8a7c833f1bc400c821b2782002c11881e721fa08cc0cf85210d9e)) (q (ReplayFast.packedGroup 6 0x244403f8fc7096e0f8486f917b207212a41f785b4811755e425580dd22f101a6000800b010e02c42c480a7183a1fe44e295790a5205ac2c38c5301161204258814f00d206140a185b4829f1624000884f038e202c8c04087800202c45f38589001614a40b581e1220a03f417c8087183a4a843fc41498c5a0fca08cc52902d6161c83486d30786052407c80f7069a007c10c814f2a2102c60008c610002401c60e800b1b12162410a94590a52535404780132af2061c10e87f90116314c03f884f09564604408874b0162466417c83e704ba16d408c866303ad02c68c088110e9612ac2c4800b042a5164047801302d600045c98e951976474417c408b894603a433591ef100a1f7c41e84830a7602c203fc5290c5a4004045807f003e03dc2269132830f0004005821d1389029e29486e102d6161c0c386d3100642d41e1834d0bb20a3410c8263118651e42ce8f5f0992029a10ec52907ea41aa10ac2a51a1907eea988cd51325075e05e81b3119d06162b983ed099a08bc3558184838f31846218c5303570ce45db41a9811e2fa20c3cd03123d052e87b82b281fb05ac0f081ab0b0e09b468181a881db000c00780fc810f161c46981d726b101a636890ec801701a42c4800b0b3101a62c48d0d010e002c03481870d8e04e42c48001138a052c3aa903b0ec220240769181294609d44278c010b69061e2c4800b03e6400a07ac03d01b103c610a85c081db0e94424407b84320d32005c069000201ec38380871f9e1b1c287951f078e455410782af0e46086c36c86d501c603d408e8667001603b47628643057647f43a987df2496312c4e483f708e903b615b813902b237c2043c06900022f9a03dc0ed00d2161c2b38589000228f468695791242143c0788c53010e51640a5903b101243d4168849f0b6a01ec427414b8a1e00045f391fd1839021e0008c61095e16240008a3d17ce34340438c1d07461024853953b109d03c6000806917ce162451e80ed0ff203c42da8c610a1e16246868567000230748fe875320761e9c404822d21ea4464252884e81e306b400089212af2162472890970902101c2578c61010f143c2bc8001183a05948fe86cb206d01ee0fd84cd07da01ec04386ab06ce071a076c6c720d2400c07180f5023e16240008d0d0ff2314c076884f0c5a4024341863f087903b6000849f081243ac40287df090a19ac63040b18d960ef4a914069830e02c42c481f30e4616246868589000207cc51e89c501da03c42da94a30182201c30b814b1226516435a90ff1ad20be483190e300d234720a5c5890d3243fc60e892b05f103c62c48001147a2714076856701e2516435a90ff099a0be442784ab23a63072078c66301da16242b38001027603c4804884e81e312ac035881722f2202434c903b21fe14240c040ed8ace1624a64900f0902213c09d84ab00d6205c8bc88090d321f4c81d842f0de902c60c382dd0162162419b8b071202023c1e3893b29f6456c107872304f2086c16c84fd01e2047408f8ec501da052c10e83fb008d0cde2c48337097215d421d43379202023c33180d32ade1a149ca935506fe52941f783c71d890b7605885891a1902c6a8f80b08563000462c42358002310a058c6c7030e161c2c480012af2248415894590d6a146ca64907121fe0be411a85b505ba213c0588c1c85bb18b419b8fb30d090aee0008c1c846b146c25882dd2252240c2b982350c8e4b92158c001124255e40478589097204ec15885b525de213c292862d215a1a1432e87bc8563198c43a80d31d120ac4092939504f603d433b422d904a2db20c3c08f11c2162468686c7200e06b42c3850f0b120004abc87f91242318460e816506ee516435a851b21fe41c417c8509045a209419585b50f5a5124406875b0c5a0b440c3866918a508b635a84b10ae6240c116859b05750dde0008c1d02ca3184365850f0ace16242bc84af02760ddc31790ff21ba1a648bc8913208e1fac03387f72a4a107c6214377800230740b28c6105f21424720882483b716cc0ed94fa83cb12640f24115893a0452125c24b0be10dbe122885086b718843dc422f87be08ba17dc00106b50a861b882a0856f4ea415b425585f609520b8c70b02e10d9e292861e86bf04842e843378d9a1de2199c6cd0fa90cb6047832c865f023c1974327811e0c9a192c08f06490c8604783aa863f11b438f431d811e369a18ac08f194509060478f9c8053023c0144155893a090207ec0fd02a9029e0bb80a6845b13bc11643138c96203a0d8c01703610bd637791dc84df023c655422f866e08ba136c16f079906a6a2e81a884a712dc45b423589ea49a2118c6d1213100b6279802c84234e2c73041cb917246ea0e1c0010461031e25289ba811f006404781a681230064686408f811e0244057cc610147000457040918e52031c1ce83a904ea2b0c5db8b1b0ace068c04889c5017e486ca874091811e00646868ac3018e2c6c0d18bb71242248c05182a50422316460e84af0a0602bc081945f0ed6101c30b80911886102420d86572846037634c826c818f023c00c8d0d014605ac2c385290752401c13a892312422b0c5db8c1d2a2a159c1de89c504a65354063919b21fe0c8429f859d1886019c25588172556541a063cac304ea271405f8bb7183a2db411e822b2312335c74e80dd018e) (ReplayFast.packedGroup 6 0x7160e282748297052c13a4085850202120edc28103b5189e14086268ddf0a04960463b850218ea36ec28122991466140851882e305c413a40ff850203fa105c20b04e91b2e9db827489eb13d413a418985020622194c32904e90a4e1498274850b0a1413a46c3a15a09d235bc28128051ab614091228d4b0a04a1c469d8502388234dc28127a91a2e14093e08cd30a04ab5466585021ec2331c2811aed12ee25d82748cc30a04821465d85024e92328c28128e9193e14090fa8c930a046af46438502477a31bc2811f0518ae140864e8c43238c13a461fa6ae09d2306c2812671100620082748be70a044ce45f1850232fa2e8c281240d173614091b08b870a0494b45c18502499a2d9c2812469169e1408f848b4b0a047c545a385023d8a153c2a704e9084e109827485530aa413a42a3854609d214cc29904e90a7614e827481ab035413a427b84f609d2111c2810445167e32e82748b3b0a0433240df8502037a13fc28104fd162e330827486430a0419040cb819609d2067c0cf04e909e613c827481a7034c13a457d899a1be2141ccdb19ce0a0c668457985aa0c9a29fcd8305123aea175cd07051234aa110cebf26060bac4a140118442004229ed157256d0d9e32583dc85bb0d9c16e433786ce0cda028c36700a1021e1b3808682330d9c08c453b86ce4a3a0e3c367038d14e61b3946884930d9c124453786ce1cea094c3670251104e1b384128a670d9c3d2452f86ce20a2293c3670f5514261b392928a070d9c3de425b86ce096a1d8c367076106c61b381b0803b0d9c00e44f586ce1d12279c36725c913961b388f489ab0d9ca0344cf86ce2722266c36720710c4e1b3831289830d9c76244bf86ce273a17ac36705e912ee1b38fb289670d9c93044ad86ce12fa244c367238112161b3915889070d9c8c340ef86ce03ba23dc3672105117e1b394a6887f0d9ca19443d86ce3cf221dc367209510be1b39416883f0d9c728441b86ce23ca20bc3672271102e1b3931688030d9c986417386ce05ca1fec36725cd0fee1b38fb087ef0d9c80f43f586ce20fa1f9c3671fe10fbe1b3905287cf0d9c7af43df86ce3d821eec3670b81007e1b3801e86db0d9c2b984b127c90c361a9836d18350c161cf8ac2853f0a7c1a9836506d6289a180c36709ee13c402d8fb11eda007a034c1ef00d20c341808304861b394c1868e1882930f7442c814887bb37646ed82e91ba901a60348dde87b7177ca2a41bb848a06ea1eac8d10be62daa1e6c3cd14ee0d4c55743cd86ca0d4453a43bf99da434c65e43bd9fb6426c0ac43af89ca55821d5c36729aa3eca1d4c4c90ae90e3e49080011135095612a8458843f08040fe93551f7901de1b382012411004694b821f007a1cfa006c01100ee00340ca438597ce03b60008aaa801b0d9c00680ec86cf0d9c491437f8842352a1bbc70729c10d9e000889e85fb3c4470582fd1e310d6e0b291fe868b4d8419740e98d3a170a06ec0dd0cea211206ec345131e03a406e43458cea24e219ccc4700022b3a19bc2010fe50cae36e8303869a0de41a5406980d2376a175c2891bda12ec75b42e785123ad2171c64f071e36d216ec4b10ae603449d942cfa5863ebc73c418586320612162c6a51ab61dea15dc16506550ace0d1916d247d0ab63558888837706ec433422d845a48fa12acdf704aa0bf41738de2854b3b543758eea828b14747cc92872666051214bc56b20f204fc7a9428d918608f2136c62116e1098e7d086fa8103020499d40519ebe3ec400f839505c2014212ec32f02660c9a128c6f510d6091c433422d82c61db481d8182843b14a403f86f50dee515c8bf421b8d923c5210ccfd3249d005e00b800903fa08049aa80d90cc60ab20e2d0f10cc615c47818681272a19240e241d781ce14e20e3d05322a906ee1678636833f377c72d81b31ad1061e287874c80f71b4c03d4185862e0d1426941758d5e4bc20a7c471195e11ca0a4ce1705d63862089c00f2315037633a8b2a816304ec3b5876d0ec240ec50a40a7811e3eb2045c5371eae4f1203fc783048e0652034c3031ba9002e2c48001001601a4058808b020e06b403f821b078e478c3838fd122b60abc97181751d8a038c36a86670cea09dc06e82e3127601c419082970226312c053850d2306314c9268804822714743e680f184d2219c30840dd80fe0abc33a806901624b8c000821b078e3b147e88707035a05d42c4808b020e478c005816b011e067c35b94fb18962cdc9298f83095203040dd85db251a014c3088da11a6a09446b940b1801605ac2c4808b020e01fc1e391e31fa2456c15784e90daa19d413b80b11d7a0b8c038925300a6066a058c07f055e19d433385890116041c8f180e31fa21c1c0d683c702ea00040348567011e53ec42d820d04e6494c7c1850300a64c443088c1d18a608ac25182c52802162a053c0690b99022e034800b0b1201fca6d8734810f3ecc0b880f080d3021c000951f124a01a2043c70d00ff000449080698b1234340008c610002021c4e295790b12002c294816b00d201fc240808b0292213a045c589016255e40d68e510b6a12a406084b1001605ac2c3918110221d2c12e82f90c5e43fc1ad90dd06661ac47af85c10cde112ca4d855f01c61324a85811280ff00040588be72af2002c294816b0b1204fc045884f0c5a)))) (q (q (q (ReplayFast.packedGroup 6 0x52ac29092f500024f041008ae1130e2a744f58ad915a20edc01c84931e8612443258acb279e13e40358b9b094e24dc5558d4d04b6027a01cd4ab15a244340f189eb25ea261c87e81d500722b2c9e7806b094e0eca01cd1210a8e43f4a5591ad0c5a103490e93190be208e401c433ba78214aa0bdc70502f508de11b8a2086572d842538b62863b111432f842e8637358471a828f1c290c5600c92c3059e554401f90c285ef19142eb859c85d307a4357954a8583125424984e724050afe0058a76857b3bec2368d8085530fec1cc42758bee0d9a0edc3c703b5092e60c800b155d090e1b28353160108de172836f07a905e67bd88050ede1f8c16884d72215015e04781cb0a5205bc11f86d3066a0c0c0bc91af1fde015c01a935f03ba15020bcc06102de1b4c11b808f039614a411f801903de01fc0bc879d017108fe3c18247033505e60b78303046e018403f819b1b6e0c542a0407f824236da02bc3790da605bc18181cb0a52023c8d78fef00fe0c6c0bc8057039608fa0fcce030caa53f20eeccc3199a0ba466541cb8c5e01c6342806180c201c4047873c82f305bc1a6833d07d202e2038c38f0b1605e42608071003207720adc3350002059c1b28a5b04b20edc76b40f19dea35f4738824b1d3901c6030838f01e212ec348869300e209f42cf801902b64034199909b0b7212a40258ed902ef05dc19a417986f201820bbc36506d628f20adc071012103c603880191e7501c633c858b0b3e0e3c0c5406182b60aa47088d6b19a63344038874304fa0cd4047801901e219e43018e7505da018437e82431ce6115c7e885b481e3056c3a1827d1c220cd417686fd1ce603c41eb8e111e0e399c73d863d03f2162c2cf808f071e00642548e7710be1cec2f785c705f21fec0e58687097503c670880710b16167c122868302f20cea038c0f102b638440388e1f071e167c2c5867902ee062e1f7946a82ef19e40ad87430b1609f42cf8e11011e0e3c00c84a91a1a16d4027872f109e52e427a8619077a435c25284bb0d561bb473940718b16167c1c7801900e213d41f78d0c80e338443a1815b01e205dc0c582c11cee19e4038946b079639b47308e711cf60f4415e40719c223c1c0ad80f11cee19e42c5838f003206b403880910c320f9c1cd81d5057e1fe20bbc7431e0e023c00c815903da01c40bb838f003213d468641779e0e01c4078815b1c220064686838f02ee12ec355869682ef186473b40f1871e006413a80f109ea15fc17b81ed02ee0f0c1a742f782b6384470a40f18c16384400c80f085830e3c1a5832b0dae12ea13ac60b1c220064433827504d2184213ac60b1c22056c19a82750a5209a414f8e6c84eb0e3c27a86fa82b7056c70881f585da0cd20adc5b104ea023c0ad874304fa1bf417b85c90b160aa400c81f50efe1ffc16091b50e62023c2e482a904fa1bf40fa877f0ffe0b0435e84c70972162c18e89270c2a1bac76c431d871e00641a342c18c16167c370860f0bda17bc18e82c119f6160c33b431d811e0e3c25d86ab02b60c7470885850c0e466c0ac434788320d1c68642c1811e056c18e860b1c22181c8cd82c08c0f018411f45b184ea023c0ad874304fa1bf417b85c90c160aa42d8860725aa0b02303ce1105ee182c134801904ea184202ad2b700aa3d522d8c5c910361ddc0fa42c18dc2023c1c7860f0bda12ec355815883eb07d47978d7e84eb023c3a1831d05ee182c7088867048a182c16092d100c20e3c01a84530b6246ec967827485ef0bdc392875a82b70e3c27a874080c30e3c030805704e2056c30385410d1a12ea0adc00f0006131c35e852902b51c962c5859f1c220e3c33c85fd097612a40bcc4b50bfa0e3c00c8245047a08fc25f817911121a3c38d82c10f2a2b7217bc7350eb619e43a1858b04fa167c19a875d0e4a0bdc37e8ecd05d23b6217bc3350e5e435c77e82f71d991c9633c858b04fa3844154833505da023c00c890f2312115c2da8725236a1c6a3aec59f09511d6e19a8ed105d23b7239ac73506691d5e0858d068e0b0434382417b82f6372206ec0dd0ced1d0e7088de1066902e605c87428eab0cd400c81ef029114de33c85368e8b547c3a246978b1612ec1f386968e8b00641f2474394b2059c53b47418d1a49ea1add0f5207a0d6a39ec58b071e51543488f930a3609d239dc38f07de1c6c39e91b48e6f0f9c1cd47359d9e0ba476d47318e363432254c679071e0064254862f0a6e3432254c38f003218443be82f8818f270425480c68e5f0e3c00c86830c5a10fc68687030e6d1c961c780190b6a1df434147239576059c533472180322c9c0b38c4e8e3f00645908167188d1c6600c81ec82cf059c00080190e9200041ae416782ce1c5600082b482cf059c3838001066a0e74a708a9d1102195a389c01d08f50cd6047833517cd1c4622188e50ca607ea19ac001011e2aaa15ec2bd066a2e9a382cdc902123602321c5dd0c861cfa1aac1e122f90bee17d89e315460d545574637899a1e621f2c04f0e920db60058c5a86470c8c9c0910685bb15cc964844524ae4b2c2c183e706da0b749eb42818c6e53ea008c28100210eae14083e484eb0eac13a470185024a9a171c28105c5006e00d8274866f0cdc13a42cf85020b3a378d42d04e901460288274802f005c13a4087810e09d20d4c1a904e9) (ReplayFast.packedGroup 6 0x41c17b80f70b9a07340ea90fd0ae2163c87891950ab23ea4171839683871cfc33288a2816b3ddc0e180b5054228ea07bc2f7039a03dc083925a86570ca41828aaa865300041d28be681ef43f417b80f7020e15c41948009065600fc21e432b888a15c400c90e708e606241f88f8f24710ca622285710b9a43c48ca4315a39a0a5ca55856514790bde87882f7020e11142b890fd0b1e139c7994235846a2b2a17bd4ab21e215c42c78523020e08cc127c297049d0ba60838845127232c214bc2971e7e13a42b8915b04710a5e14b8ac3053643f4a558f3f0a460a5c01285710b2a13a451e8b1b22aa3f441d6939118390a6ea5585d4852f52ac2ea85710b2a3cfc29185eb000214042749051278227ac565865702c60004a358fd1153a199c55b94350d92121a143c5311f1e1882127d4ab0a5503b612794ab0032188407642378032207c1798159026649e2076c01921fa43c40ac86bd046e207c076424f9f32093c13e847511b61a12127cf990e02170c23a4237846e1af404f94e300e634fa0d2c5fd049d01ce03986a682e73344673829119ed053e2b8862b029e05cc05681a4840f02b42b8862b029e069601f802e82e718ac2b8847703123cfc28f85170349049e02d90fd0072049c88685212956078c0ac817309f2103449b8207140a0a1c14d8e0c850f2714105cc4b094e310a103c159154626a45f08bdd17b60d042bb84a71c1905ce02d8127221a44842a385450a421604100868b0922074427f84ad09ea1894342412780b643f401c94d902b2009435e8be70baa46f451e410b9af237040858eda80b7016c2b8823880b700e402d90fd18b1016e093805a81e30fdc37a405b81e2016c01c93c10c0a31745618c61189627145db86c5018203941e090b518860f2c2538dd1257a366a093c4b901e2148c02d80392782141c3028ac318c2312c4e28bb70cb2068c06082972a1e2f9c3b5876f0ec2185c3a39065026e049c25e869902e6310c253932882e7148c1a28fc6824f0f847e38bd681e303c401c81e9221a3e0402d89c5024e05cc11c8597033f151c9fc417383d22714059875914024c6471d886b0655049e09380b30eb2280410586bd29c6390a093c0fb24a2043e71d94b31b5103ee68d8e3a81e307a4315868b0147139c2cb405f8c561744a42405b8032016c02f80a301664c6c0a586790675028e05183290921028e27d805b00be0064051814b000a220c92784e70076165c0cd81e8814719e4160405f85ee0c5202dc039232e016c31585f30d16105464e810e80b7028c05980fb00b6017a051c5dd232e4f0410080a3024e00dca2b80f102e63d343c641739e8a044c2e54127a32e00e4087c065138903c610085210582192c28140a38c5e099442e806582f6081c69a405fa32e00e49e08019040202cc07d8a0100be451403291b70c3a18bc703808701e2145c29180a30d7a0a1c0f48999154503c625a80fb00be4c6c50085dd003216042998733097e1a4c7e183cb050e41740cd81e90b21028e00c85170a461af414394e303d2067a032c0b301f6017c8a2931b14023c042ee8201291e019405182750d01028e2ee8e310a4214ba032c51f087e4c041748f8080730d3c0b98065007202cc09380a301f6017c8a2827f00b61d6498d8a0101e24f0402e80190402052c2ee833d021e0f2c1c383b106950d3e0b98684867b00044c3417380ca02cc01c8127014603ec02f914504fe1d645008f0102e60cee03a83298a8e08e62c7884720b105ce000867904d64a8c53f412781e201940598571088a0ca40c490e6814708e40b9812721fa3f9407880650402544c051811f067644843128619095a151c2a5833d0c8a3c0433c84bb091e13ec1a7815906cf0fdc2cd434f808e03bc1a6c2e102690cf6312852101e200e4000801911061a04325852f04f6181456589eb15b204f4555427b80022b4211cc065016617020b9d0fd02e508a61fd842e82e7019405981730be2062433d417382e63c043424173845203c401c80650166080413d82390b2e006444193c10b02047c0f3852b224213d434185450a92152c3798673091a0fdc27f90cf07b6011c0b9945284734f043604229824e03c403282291f2202cc00c8189258508a60938f9101e2006444190fd2735049e03280f301e202cc01c8201122209fc093811f22dd049e488851f2782006498c93890bb610fc30d8127008a220c33c9546824f01442de83ca81e3019401c80f10ae2049c1148aad03d108a601c84450ae24f0402e858125b2138c5128e36824f047406985f125ed03c6032803901663efc08e80a3a7824434295406581e2000454e862b1e862b2c01c8605092612442d380a3278201742e880b70c9613b4965820100ca0c145558127130e37141a6838d0451049e093812503ce209c393825b0ba9019624884ed1e8600642c086391dca261c1c68a25024a01942b7912b10e5028e9e080a281e300e49e0805d01e214aa103c7571a210176000823900ba2a7a078d1210a8e0cf420690fd2956081c88686e1082a00e49e0834f06ce2e543178fa507964da47808caf01e10d9e00089eb14fe4f3c1b88ed8869f43f4a55800103ce261c103800115a22b2c9e784a71df50d3607284a71b910d1e1098882867b12442a39121067508e61da83b704b100e619d91210a8e4b2c87e910d03c6)) (q (ReplayFast.packedGroup 6 0x261c3028ab72a264f4c1a8858f13d643f484a856115b21a647fe417fa8a219b433886cf02fa226c0bf420782fa163c2a58cad02ff0fdc1f994be81db05fc00086cf23e2148405080ed126e041c9e0951f0ee204049e78dc682ff47c405093c10d9e547c383860504162b0c6298c4b176e068c8a940ed81421b3c2b791cf1f860e3c00e40818102271400087291305020607b89c4805702846864027804e12c49b0802b011e193c1518080805712c401385e9096a00ac076862d0d7103b601584b1004e17a425a84ef09c61bec35c402b82fe1a14076802b004e081c16a864e840f12c4013827d26c105fe076802b004e0b543188f9881db00ac258802709e250fc18b80ed23ae3d6c1038e0719c605fc5038a2f06b228f2103c02701da18c42d240ed805650fc18b802709de13c427186f901da16948c28ce30baa4e8c0a0cc1d06c628f2076c4ef09c61be4015943f1c0e175467180ed04b902062a985450de100ae013802b01021694122864f05ca10642588cfd19c6337c67b8689080a085c66d8f050bda188c67986e90b8a184c7d386a08103155c2aa814119ed00ae01580270b4a194c02281fd096e138c1458223195202b400f8631010100ae3298555004e155c13d8ea0804f155c2aa8207049e023c0138317005609cc676827508b632a413dc299073109d613d8c4a84e7093c0138317011e155c2aa839900563c0467b425d96da0d8460e402b89c600ac27684348447339c14a8cf68057009c02085dd0c62088a013c4e309da10dc127825d0632023c2ab8555004e00ac0a0cf01073100ae27684e30be610d2013c24f011e009c6738cf705160a5413a8ca8804f093c12e8319011e0b9410384191c0e339c1398cdb04ea338c65e8ced19be33dc65481b3004e116c0158a7b15721f1c1b8874f028109ce127808f04ba0c642ab855504e60e6213ac2071cc9097612e84b100020efc62c425d89620efc56c424f849e138c2768436849f13b427194570869085e654828919cd081e2a984ed0a8a138c2388473086e10d42f982a6840728dc00089e883ef18fc2ce41d78b4216720e9cd791daa0a3c73641c98386097409982f30709071619682ef0709070e197881f070906c61748939131d06a63228216833b0a940ce82890a7e1bac758419d9af21bac6c141799cfe3c2c3728f0c81cf0284aa84031a9c2156433a91ed092e00c407340eb8886126c1da80eb02f20724a0a84dd287906161e9801282fb16fc1b3417b8a361c4a0b8c38f0af9057e25081d682af144c15d414f874a0c1209ec11d171d04561008274821b167c0b8410984061a441ee40e98b5214ba073c4130a1100be386802f0d8a14aa017d0fd00022b2c050827b0e1a14ac0008ad90a4203dc2538107000202841f180e7113600bc32b910d027a44840f489eb0a8e01ac54e83b70766075424882c109f219bc279402f8a0a0f8c07b802f0d324f143f8810927c500be23e800101ee43fc53f806d005e0d0a073c00115560f8c07b84a700022e6c4f58899113a043409e8ad501ce18140f1947702d6038c1a180670fd1039e221850507c615a425383b9268e136c07381150fce1f3c3eb87eb0ee610a422e93c501d2137a09ec52101ee028400c912129b2151c09e84f9126e329209ec10709224c6c1ff8efa821b1c3400c84090cae00e489094d924ee0354a7b83ca82131fc43ee87eb0fbe0f8c2b493930212057a07bc001130e03dc87e800115b22a24302951313d60284568810d007214842c7854b0a921c341378aab0d8a04f411a410d821a1c34544805d2a2614842c7854b0a9243f400089eb15aa2b6454e80eb0cd6137c3b6876f20761e4c37f82c7155609cc137410d951217aa07bc70d0a5503b600085d506e629fa06ac549257d028606a824f0142271206ac0d5049e0c540be94ab053614540768ac321fa009409d8bb7078248fc3a6876b0c2e1b9c48940ed8ae2093c2ca8b1a81ab0a5c05740a180124902017d1ab0cad00260e28107029e028417b801929560a5caac80f721e20cec0d6802f0cbe0024083817b0132003c06a90fd0805035600c92390ae211cc334855902ae0e647bc8221160e1eea017c0a10cb6197ca5582f72ab203dc878906901da002408385710b02189c01781b10c3a0baca5582f7052e556407b90f120d203b4050865b0ae2160432f8107001200bc0d8861d035a1bbc18e831f0c4e32bc05e82450c1a19a417292b5227e1a0c2288f6b01aa061408682bd1d723bfc0fb8e9e830b372c6e68da31b92371c21386a881ab34d46888d331a5634dc69285c708420672050d4ab05ee0a5caac80f721e2006483480ed035a002408385710b020b8c167847708e207f47c784550c7617a432784b10a2e14640c2841f07ce1c2c1c8861d03a619f484e80d480130bdcaac81070ae2006400280a100120b8c0e1820708ed002600c810729560bdcaac90f1014206a407b833b20d203b40d68009000a15c42c0865f0cb606240bd803d08ce10ec30e82eb834a09aa150d3631a3d05ee0bd82ea83530014313914f006e062491c40ed820e027c05a82a08143006413e81a9014203b219dc1070c72189c219428b99b6339c1458cf685c7112431581c285433704696810d1db503de07b81c59e7e0a5c28b81c481ab1e6c27f40a181aa0d1a039c10700e6000405040f78032) (ReplayFast.packedGroup 6 0x380c0b486550a5207e403f819a806b012c047800f005a00640f781f8805b012c047800f005a0de4294826d1c06195401a80191cfa044c02694550bca0f6413b404d82d600d4136804b0b0e023c007802d287e380c00380190a5219541bc8e7d028e4374190838f0d6218dc0868276805b00d40b58587001e012c294808f071e1b4c85a94f70bb212c491683e7005a0c0a01ac00f0096023c07e81e103f100c60278b1a801f00d400786cf25aa023c1c7804b0bb212241be946b0e0e16141368019064251e4030803108820074336857524e2157c40c8063089d003e0368035009609b4047828d0642003c03d804d00d203742a4854b098501ee00c837b2a32024405c4069801e0c84030826d00da0a340258699066a023c00c804d040a3e6406e908d028a0f2c05c868f02b60e6c18a81a10ab611e40888069027e1202034c335073a06e43b187a100d20c42026c0611b6d003e190826d00da0a3401a800f009614a4047838f00324db414e80cf0196034c200804d07f612dc0b483c9046216dc2ba807b0bb206ec05c83552a2e2b94418407b87f601ec21d83cb15ca113a007c26d0a520e3c00783fd0172006414683cb0123013c3fc8069183a34a476b83bb04b101b601a804b01fa015e190805680d30ba419a404d8032174c17c40358a525354025826d064200d411e8f9b20d2015a01ac04b04da006429480351cfa1e0c02686e3056a00040348335003207bc05c885502da1fe2034c001048a0cd400c8117049602441a98e631a4e095c03688a71a4500d6136808f0096091c19a8de100960e3c01a82f5201900d6047803526be06440c6852929aa09b4229804b048e026c029911100d2051c12880b880d3077419a404d84da023c1c7833500321b3c241867522b60c140f78101043a052407d8035031a012c136808f0b0a1b3c96a85d928f2051a025c04b03f607d2025c6f50c5a0e04401838303f60c840308529011e36dc025803f009a52ec23284d108d60ebc34a404b811e200c025875106663cc2025c321070207ec0308db70096034c1bc952f048a023c190838103f601846db83cf0c5a0e0c136833500320be43a4884f090201b409f8d1525fe077c034404b811e0c841c081fb00c236dc1e7862d06f254bc19a801900961d220fdc32100c209b42948335011e00641208f9903f60de4a978749201211d437a906f09a6012e240804b027e37d20fdc529064209b403081fb0dea023c7cc8241003241bc26984750ae907ee047838f0a5211ec00c804f0e9241c4190806104da0cd40a28481027e1bd42ee948f0c5a0f9c42791a707ba043417685b503f6314a176c4470ed10ba61b28353183909b687f919b0d9a18bc136838f0909072e19081ca85cf002c56142e58d66130214ac2951a923c9c2128f2a852b0a546a384271e510a56211837e85130be4342890510cd093e6a78dbf0512370a117cd611c6a0a24716422b9c7e38d414a8d60829b0c5c9fd41199dca0b9c6be407b87f61cda016d06907861b4c29481ad02d6161c258879900f600b408c84c902990376294816b047d031e4f1800b147102de25886be812306f4387800b05c9003600c8d0d0122023c38380b71fe63f442c28061071e006406385d9099651e435e9349121e130435d845f0992062c8ad837b06fa157c6db8063001a113c8ab82b703da14c408280dd1b5905b61158c1c8267135434040c7866a024438382ed016f023c099837925f61c72048c38f066a006405b8091018e1c1c6b382bf0e3a130427485db09a648c2063c335016e02442ea869f066a00641c787cb1ace3f4409f84c11c0a18a412740b78bb2023c7c980191a1a0cd42ec8061011e0e3ca3c890f0d7613048ad8fd106f60df46db800d0e320522034c335003201a2031c0ab016e36da006c08f0d7a1c1c2c28321071e14741e480c70196034c200800d098a05b47da806304ce38c2063c08f0d7a14741c7875505d20bbc26489c50abe02ac932822f018d00361c7800d0801018e27f806324e90c561e68ac5155e34a4548430d824a0194182c41d02ce271217bc08f00320adc0f68e3285df0064000816714da1cac11d42eb95ae000462b42e9866a00640f78e1c85cb2abc1158a9085c7033c1a342c780021d240178ae0857f006400081670f96547c53740b198b6143c5618567015e18140b181a3176e2ec41e0950f01ca343411a8e4f016236142518c591896195c1f683d8857b4f0432b4299893a0a6205bc0b71ee109b6294826c8577068c9b54131818215b44f9922507c604c2152c9131ea206da14dc1fd0402228a14cc56d018217d42d681370fae18ca14bc6850f1a1a02147c5232199030e19f80c28447088c1928384818725f40618ab8812f1b4c39c4059806e027c04b851f00b1045e08b81bc8517039c686427b8142004a13ac7071a1909ce05686dd03850976294850284ab0c9c1c2424f849e0d941b4835116b5093e1868b6b06ae2d4a0dec2bf16d1031e1c78019018e093c20f81bd0e3d093e74284ab2851020604089c6848b02044e380011311088e12a8df6842f00044e2420ba8ae1bea103ce6d20da3a620bfcca919ce0a3c66840ed8d9e148400c870728a219c433682072a5e0eb47e8951f02fe000407683850c0a27140d19513074643f451e847f18b105fe56180ed0a42547c7e8817f070a))) (q (q (ReplayFast.packedGroup 6 0x61600181848313000c18d4187800606720bdc003050d035600180d482f3000c15441778006190a0b6c003044100460018010802f000c00b416b80060bf20b4c003043d059e00182ce80a3000c028414b8006052a0adc00302f105460018292829f000c142414980063bc20a3c0031275051600194048267000ca7d412d8006521a095c003103d046600193ea822f000c656411380061eba087c0030a8503fe00192b881fb000c95d40fb800649da069c0030555033e001905c8197000c1ef40c980060e5a063c0030729030e0018398817f000c1c840b98a46065a055c003075a0e42041d063220501d662289bd18922c4461c842d1465017e00188a2804717640844021800202dc0118083004201d400193c102021a8c12740218006020c01180b70042000419489c516363fa405f8c1d176e017c1dd921f025a04649e08ba080bf000458d89c5017e2edc1dd921f025a35f45d080b300bd01d6001800101424f0403a80c30d463542042c0a10351020e0738023816e1c1c2c281ef010a55443778cc7004611bc7dd865f01561304332838b0105008e04280b703de000caa8863b00024d74a1786a31b5e36cc011829108aa3692042c0b703de02c404280b30002043c4e240b1800608ba042c0b70e0e02142e8871a810b1b5436c800303de02c4042822b099e06a205bc003050102c600181fd04020b12010c0b1038207a401080ed00024f048b78232816302c4001828103d102c600181db0c09008600181f303b618140008a3d00f202fc00081f30042316c2ea850f1fa230745db836328be0eeca30818726a600b462581371faa0092010c0bf01620ac42b5813b00420aca058c0030d9e02fc38385850a3614646b28329071e1ad426c841a80f3085c4c34055800609ea009c0030b66015415586450bbe16740508013043e053c1c281d3031201e468685d503161bac33c92b880f3097403c4085800607bc18d4055871e000c2ef85b300aa021401d8caf16f602c4320865b0d6e554406f83a90992544c95a40b1800616cc2ef805507ba1a3c34680b107ee16749d680a11a1a175438d86eb0cf24aea058c003070a177c2ce80a1029e004a042c003096a0a0c100864507b9015600185b3195e02145bd82830142069410880b1237644fc0a884c7275a02dc30d85f90c3a0154150824d0c2102de0d2868304d2219c33880c88163021430c86830ce216cc0d280a104d20a22041c1ef0105023e00181c88107000c9f340758c5602cc2f8807480e3000c0e1404980060124443406180060bcc12a40498006228c0018272805b316c4e284ab188500660018012801b000c44340078e7e000e001832100c1000e006808f2682001c0b386050e8a000a004c49f06b5001e0018009005a0f1c001832100121c1c8c68667005a0eb41bb8007001a0a8c02480b1064200341518003000e00241bb802d075a1c1c8c68667009200640f68071010604041fc898a81070c840018007003207b400682a3025501c62b3800d05460cd41ce947b146a47a40958970809300640f68abf14c21c8c48a812b12f9000e342808f00921af400c8d0d001a177419082a3011e0e3c38384c11fe601c4a4786350006001420b83c7020a0c32038c00d0c620c84109808f0e0e3fcc2ee838f0982161402480b7054600643e582bf0e6615349a483c7078a0df4a35845f041a0bdc186851d07923e5c2ea84ff00e20c042b98c4a809300342ee838f003234340248379026501c600c808300e2143460e945f163501c600c823b05921c8461f86c9077620ea006c3210172003419080708173023c004802d000e0e3c19a801906f20f1c0f6814902f60562058c001036902462ff935a81031894a2a886c80ff28f457a8a5680db169c34040698c96071a024c38f00320122016d52f0011003e57c8c1c8013006438a800906da0ad2004c0190e92072c004832100c2006409b8001000e07b4047839d006228f4007802d05f2068c0409009109e14f403786cb0cb24312004c0010032001c19a808f073a0c8403081cb001201a401882f903464024427806f253a316a034c0070d8d0026004829f00fe01a4036809080d30004034409183da0c1a03fc019046e116404b862521fa5152004cf9900120a7c369807f00321484664920d150251546f7407f80120a7c009806d9fa200b2004cf990a5201b403f84f109ee13f45408225007a00dc0b5809106a6090c0d181950a52001c00080130df6426c0768cc903ce303434c8c17010222ec90a80c10012403461c409180da001c7cc800115ce2d4c00980ed19922dbc15d8b6680ff14a40cd823f1c8d01b629486d302de2a04304819a80d3031c1b581bc80c71814057802f18b22edc56182c31479013603480a1071e006403683ab010a01342f083dd0c8a0aac20290e1063d0136050806d075601a400c80630556013487e9440809b028496e86a5009901ee050869c80c7018c036c0690032228c443807b007600fc036407b815a028406f406d80d20064664804d0b6e1a149ca86250212088a034c0690cc2192437a406981fe148431782630bce43fa031c6450142075a02bc6bd0a42098a026c0190385012e0738019110d00d62cd83dc805b00640bb82f8801f013c0588a3c800f001c025802d00ad001e025826d011e003c701800726660e0401a832100c2) (ReplayFast.packedGroup 6 0x2b0c1668c4a803f148c416858f0322151c038819525960422008c0150b16028487e921d1b1a01549e0858103fa00dc78086830ce612ec25a80570a465364416858f031e064400f80531f2e026c0c98e070d9a1b5c04886df070a17541e580ab0022056a00fc54b0a8e00dc0fe80bb092210541a6801e80af00dc87e80790142016404c915d1c0e4acc085838500ae007444482fa802b005405081f70d05005634185df0bc601b2002c64504fe197400280150b95015602a85e30bbe162c341806d81a603fc0a4869b0dca40742ea4055a7820154341863f01621a0c33992f52a2607f41ee90fd00ce4f04022852101d20372030c0a10b3a3c0202ad0fd01424bd4a8980672782015408f82c102d2034c31f80390b3a04cc0224055a5ea544c87e93c1221a034c01c8045804a00bc30280af07822b0c1168a3c802f005c01dc11b0242165c0cf9058802f43f4050921d01ce167c3418673007620b4052801706be1e1c0a883dd032a025c16b927c807743f4050921d2a5100be5db802f179900ae02f8061015a43f403880a100763cb4a8989488053175419c872b1895009e013854b0aae15442ae804508da196c014866301a500a6022865b071e193c2d2802b0c5e00a2015c0130055011601388ab008a01b402f40458b4a004c0508fa51a1900a645a819c8027009c02280130b4a015402f93b90051015602280130b4a009c236865b0052034a022c19708da05a2009c0130cda196c3404013804e15742a885570a96004c32f85e90cc6017a009c0270aba0fbc38d84e1005201542368013008a034a009c0270aba0fbc38d84e109820e248188029014211b429b801300fa061c2ea40558d0a017c0bb863102ea3e3a014c55d0aa2155c2a58662804f05fc02a810f0c9e009c0148462821f0154087811280ab043c02a817f08d217840b380a103fa04a40d086830c5e05ca0d0c1fd0a9e06940d08f8f1a1a07f445a90ff29aa0fd20d0c09321d23432094c17f0bc2059c0d08f8f0c6207f432d80a1025206a20d0c64f02fe17840b380a1035a1ad40d041ad83fa06b430e83e6835b028487f81fd03531a0c68681a58e2e13020bfc10f02ce001c0bf80270bd207f40508fa524023e3c68685730c56208c26041a19a1a00843e5417f821e00320b3c5a5021e059c08941718346086a089c113001a05fc2314167821e169402ac0d30142015413a410f88d611b408781670b7605c42d281a082e311b40b885e90bb6017c2d3867e82e3059c235846d0b76043c0b881a18b46017a0b8c46d02ce11ac08780a10c9e05c445a81a082e3153c2aa817103431a140cb817282e3065c317867f0c8e05c435a83f7233a18049ba4167821e059c0fe85e907ce059c0d081a50ce216bc2f4864f03fa140c14541a582ce169430e846d0cf506860b388b50b4a07f4087846d01421a140b9c40b1a19059e236803f02cd043e236810f02e6009e25880271f1d043e236846508d6157c014864f021d063643580da81fb03f421c823482c300043e5415f835a0f0c16a80c68173051482885491f9d010e87e93c11586051411a8043017207a458d86570a4601e4050811101da05841758c7302be0fac2fa9419182d058603c80a1031a312a05ccac301da08d4a898b0701420af4625951300ea04ec51e407589321c42021d3c1158603b411a80432a262c1c32b80a11896165c27490590a921c6c333951301da0624a98813b1475010e0a28b1b2782195c03c8ac30142044407682350086315c0c68c48808708d42048ac300f2068c0508111028a057c216804307d6173c2fa818d00ce058409b80b90405010e03c93c1014203b411a80751826416c36d8042831b03042d683e30fae4e4a0c4c59703ca13a482c86671da505e611a84090af62b4424c851115b24f3c257884b0fee1b948df415184e20644038414fa61238c42fe85dd07b905160bc8151029e000411a8adb0692261c1ae8001136e27ac0a382cb028a1d4c3d38a9d030b0dd4187417982a21cac0a7415182a227141a4816a82a308d40a889b702d70b9c62d4151820e166412f8fd12782083c0718a3d183a48f432b414f80020bc20a2c1652ae501560a2800d0cbe193410080a100aa0f9412e81ed03110516006865f04021c0c270824881fb051407e84270319015613e832b00a904fe004804e826713d439c40eb829e054437940dda8ae098a058c02f015d00760008c4b17ae3164060813f1ab100460b582ff06163802004c38f00121b3c0768585070a0ddca28952f0ce219b480690d10dee18bc33c80231d1e007405881591bc23e64008852708ea1f940a840b18dee008c12980b11bc2464c00640b18dee037483785272666082c65c81251cf9002600480b1000203b456d400986ee547c38380090162146c0008ad8801302c429285290a3603b41c2800900320e7c0bd81f1020206c40c28dac8013463433380b10a4a14a4280838501da3f4400c81330012318c5dc8c6501d62c7a004c563034229140048c70826730a4611888d183d02c629285290a36140407683851fa21c1ca708c43147a316c62c8c53183a158c004407d82d204cc0bc807d03da02c2034c2af078e01a409941a181160c2c977419d8dea1bec36883f68007000c171419780060a6a0cac0030445063600182a082ff000c0bf4173800605ca0c5c0030389)) (q (ReplayFast.packedGroup 6 0x1c34286810f8202cc093805b0cde17c471280f9006614ec028801f064613a4189402f80360044001856f000a4f0497a9513005e001c09280b30b82381c020402faa26000c97a8017002215bc00293c1000e1a1434082970bba0454337852101d2010200dc0030a8e00bc2488415003500be029801b806e005c0029425013a544c04d401780220284001856f26c2151c002840d0a3e44cc9c4843500a600dc13294570b2e001c6f58d8900ed004605080030ade4d842a3801122663a0c9c440118142399401e81fd0036005c356811d01de443400185472596152c00287c100220a5a00bc01b014239940018547092619bc97a92cb0a9615240fe80052782005c342401f83fa177400f83dc8037000c0508e65007a151caa880d90152124c337801b0006151c965854b0a9207f400293c10d0a536400bc5dd002d007e0748e071bf5006e0018547092213e427d84e7092619bc965856f0a8a07f400293c10d0a17741ee801b0c5e03a4075401b8bba07f42c085d51bf6006c70386bd111214ac01782b726263b8c7614003800600143424003a24202848288003003e11340238079009a099407a8064809b177431a878d0bf61252023c003003e112c2ad8559014241442ee912103fa4f0497a88d50c6a09940928e65002f005c1ee401fa23e1242001d0510bba44840fe800501420074337878d0916416400f80f3023a001c2f880030451007e00e858f0a46416405086730cde17742c0848b03fa07a40e6843a803b0014340401b84c2053a008c1fd01960b840434005803a004433c801b058207549e083cb21fa001402395130a4608e4184931b003e05748664047802219e400d801d27820b040ea800521fa01060318384800b010400e80110cf2006c16081d527820f2c1d69547014243f42eb82d5000a4514247859d0a8e15642ad858f01861404291803900c2011c71c8578808f0b540718025158604440234005803a004433c801b058207549e083cb05aa01041d69547046a038c87e85d70b02139c27d84ed0b1e37ec2a4854b0ac2035408b85d50072001402d85111586544c583804785a61fac7bd87d10c09010600e80110cf2006c16081d527820f2c87e91210a8e15242a5848f022e13ec023804104dd011e36985210c3218bc2c0804d0102222425d401d871e015400e801f002219e42a3848f082a4b2c2a580a12a8e43f49cd82c10bae04b407d859d195e0184059804700a101060088679091e13e496585d70c8a0fdc02040558022028433c82c1003604f40b4801d0a8e123c27c92cb0a9615242eb80572a2601548674057803a152c2a4805729b2016c06440578022028433c82c1003604f40b4801d0a8e123c27c92cb0a96152487e85d702b201560648645008204240674041800a166c19b401f802219e42a3848f082a006caa382c121fa047c020801f0322450200fc265003e01c2020c0110cf20b040508e830036047c2a3848f082a551c04d809f006e536402d80d2803f18bc1328f6f0329007600886790036551c16085d70b1e139c2919145003a014c08f809f2282187413280710212065200ec0110cf2163c273848f0ab615648a2852322420284aa390fd27360b042eb81190192031c65780611ede023c00e823901de011c86782d501c2099c06d80b5040d007600885d70b1e139c8a280612242148c33c848f0ab2551c16092f500f2049c0af80e104ce01cc05a8d2c8037165c82c84e719c900460088683003e151c00d8015251609c41d3401b803e152c2a480110082006c34186730c7e4c6405090fd2736178c030822707ba43f49e080a1002e032ca6c92f507860b6c0a68079070a007403282fb03aa38ca00fc0110082006c341863f2632028487e939b2782163c273801f0b52015c03080590796015416f935080b3015c82c801b0022028497a81d500f204bc03240558d0644842ea858f09ce416402093c10e12015411c80170ab606bc24880ef08624b6c0c3821280ab1c249e080a125ea07540e7807900aa019202bc01101424c6487e939b0d06163c2738041003e148c2719059003618fc11a8581002a0164657838b071a4bb4092805b00ae0f0c5bc4059a78202840698431092215642ad8055802e41a497a8082808307fc0fe8014803f19cc31f804080371a0c339863f0142004498c90fd2736006c00f858f09ce0464020c4bb07ba1a6c2f180fc803f152c2a4801b0d0619cc08b80fb09761214657808500d9006e00893190d0618fc2d4801b003e03ec0678caf00b6018416f8125037e005200fc54b0a9212d49e08581003e3e5c01981d90b1a13fc36686d70122031a019c4eb03a2165a00fc54b0a8e449200dc6830c7e41642c784e709d6006c00f926b0921007e2df85a90142122c0e6842e8037163c29184e72242416425a85bf0b520284008931921fa4e6c11a82950d0619cc9e085810472017401283e7003e156c0d7849101de047401980d3017e3de402082df02da06fc00d818c806716a431f8061002a09c41c9401fa5da03246578124802f030c06482df07950056951826b01b500460088015002e07f4153890501ce01ec25981210146336200ac0330142162c07381210b2e037c2738cd88023028402a80150b3e162c87e8d8d243a08d4008801f013e015e06980390d0619cc0b490fd00f20284093825b004a) (q (ReplayFast.packedGroup 6 0x1d411a90510a96152485483850026031405e8bb7000a09bc1e0806704f23da488d8125020a050430f80da802343f462c80a118964a145db872d0469002603c8009001600040068c5b001e028462580c10006195c2ea80af0c0a068c2d685f507d60a643af87d7026e019c62c81b72a4212bc2838a3d07c22f5c291828f086e307420381028013002c000800d18b6003c0508c4b0006195c03c849d0182110c32c85d5015e00242b78c59002208d48b781e3147a005c230865300321f8400a4019827601e481d92172402036a00bc00b0002003462d800f0142312c0018657093a02bc3eb87df002b4cf45db4011801600040068c5b0142312c0018657093a03041048011074204c2004c00b0002003462d800f0142312c001865700f2127406086590baa02bc2c99051147a08d428a806b11be316400490a10f9e1f7c0d540098a2e01ac24e84430c161bac00487e10fb643e42968460801f001c0058001001e010a009c00b0c0a000451e81a321fa31649a986e70549003e007807901da17540058001071e3f440509513250a43846258a3d0282181462c93531ed203141d686c30981003e00580010086005c0058001176e147c00580011fa23074007860528121dbc3f1876b0fb203b42ea81a30436036c0728107014245bc3188659189607a4060809502a9003e0058001001e02e460e400fa9b2002c0008a3d02ca0cc407685d50282051428f8107071e43c462580c1001e3164257916b02a621a43a9853507c2103c203820f00d252bc9c18b38801f43840a2400b95860b1c005800d15b603b400180a122de175432b8ad1046a3e040c48ad880172a74005800d15b6079c0f180790c0a039400180a10cae0404568849d1b9100362c480068017001c009800d071e002c0a286c300d1002e007800a801b2a744f5800f156e05945618013001a1db400180b70cae50d4302400d801e2adc4f58a9d1586004c07685d50f52061416581470017181400680ed0015004e0588ac2801f001c56180b10172181456181c103da07a408380f71fa202ba006c1c103d207b408389eb02c62b0c00180a101ee195c56880af093203b411a800d21fa147c04993750c624404208868326c2440c00a400d958617544f5837519c62adc36485810006028432b90fd02f2147c3ba8ae2801727ac56185d506ea3b6a004d03b085645840c04007834e002400985d50f96001c0d3800b163601e42868009041a003c7e88021183a5184006945f00521844016827d2401004e0048160800f0024007820d0032001c3e580010baa14343028c1d0346421ca2f8f7b100a004c11a84a52aca00a406b865680333f440074009801e0e3ca2886710d9e0024336817d07e603c2007c1a71a1a003c11a801f0a71003e00f8d0d0032106400784a50956127c2da8079009e314c22293ff25960074013832b0036034406684e507f6170416c80d50879007616e817a8037009c1958475106a197c00e400f8a16008c03f8025005600c410a801b003e1fe468680190e920caca2f800f015e200c85a82ad03d61ac430c83dd021a314a012c025006200ae0058748804b008c03f8481004a0be48f788110e9620147bd8d0d0a5210643fc801900561d24a04800f100642d40b786990c3245e40458137036616d40cc819b02f6048403384530ca252dc6c7402b8ff201e407291f4804b343487f919b0d3213f48bc8137234616ac3a4800b03dd008e28587f91a1a008c17c8749009e002c8758b1b100e517c30b800f208a43fc28d869912261202011c04f1a1a008c007806f004a43d4404802b070a5324240903b0e92002c0c18163163500ae81d806f06d6060409c8748804b159c3a440238ff2055c057401f92421ca44b3401d87ee133401a401b827e058200bc0030cad001e0038144802717542868589000e005c33a8c1d0cae003416880db18964404900801304f9005e2ea946b27b6036c60e800d963605c41064007878e005c0009285001a0ae40034017a50a05aa006c00d05cd001e00387ca801b1caca9785d4800f00241729298800b14ac0224003800a000c003801700f200ec0064017802e08d4083800700060014050801d10ca016ca6c801a803b147c20694af0431006e08380070006001405090fd003652c4927800c8037005c11a851f081a041c0038003000a0284318808d086a48742f280490295005e20c8107000e000c00280a1002e006c00e80a510ca536402d401d8112052a00dc003000a012a00bc419020e54a40064007803608d487e80070072000c00280a1003a14042908523004a003405e801700f24bd43028ac3189628f45eb81a323e50076003801d000a000c006866f015a007c24684fb003608d433990fd00720804050858f0a92152c2b0802300f2049c02d8f2d0246450c1c3818b07ee005a011c0050d0a001c00e8003001a169c33780bd082a13ec339803904024bd420095130046029c16c83ad026a04dc3028ac3056628f2011c385219e04d4011812a803f000c002800d003e163c2cb85472321007e0028003001a001c00e867300b619bc2c785970d0a151c24881d5019e008c015401ba1fa000c00280a1081a147c9c49301007e003200bc02500232b0c62588df1479001e001800500bd000e01780790036005c00880030a8e4b2c2b785490a8a07f4002858100ca) (ReplayFast.packedGroup 2 0x400280788003002c0008bb7000e003c0508c4b0006195c0a180ae800b002c00080070142312c0018657000a544c87e8a3d18b204ec03a86c504690016004800b0002003462d800f0006195c87e8c59015e1754a898a3d0276004430280a11896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31321 : (runProg 6 (evenMask 217) (s31321,get4 s31321 0) p31321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h87 h88 h92 h93 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31321 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4946,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,Z5638,Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z7249 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z177,(R Z4132 u78 78),Z177,Z177⟩,⟨Z1095,(R Z5087 u78 78),Z1095,Z1095⟩,⟨Z2018,(R (R Z5845 u62 62) u126 126),Z2018,Z2018⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z7435,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4476 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1321,(R Z5248 u96 96),Z1321,Z1321⟩,⟨Z2242,(R Z6496 u92 92),Z2242,Z2242⟩,⟨(R u45 Z3119 45),(R Z7688 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4761 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5406 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6976 u24 24) u88 88) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z931,Z4988,Z931,Z931⟩,⟨Z1849,Z5684,Z1849,Z1849⟩,⟨Z2663,(R Z7305 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z193,(R Z4188 u78 78),Z193,Z193⟩,⟨Z1131,(R Z5115 u78 78),Z1131,Z1131⟩,⟨Z2056,Z5962,Z2056,Z2056⟩,⟨(R Z2968 u62 62),(R (R Z7507 u24 24) u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z390,(R (R (R Z4582 u62 62) u96 96) u126 126),Z390,Z390⟩,⟨Z1352,Z5287,Z1352,Z1352⟩,⟨(R u107 Z2274 107),Z6784,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3262 u128 128),(R Z7782 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4816 u87 87) u96 96),Z618,Z618⟩,⟨Z1531,(R (R Z5508 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u49 Z2499 49),(R Z7022 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,Z5024,Z986,Z986⟩,⟨Z1890,(R Z5758 u96 96),Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z262,(R (R Z4246 u62 62) u126 126),Z262,Z262⟩,⟨Z1168,(R (R Z5154 u78 78) u96 96),Z1168,Z1168⟩,⟨Z2178,Z6206,Z2178,Z2178⟩,⟨(R Z2997 u126 126),(R (R Z7591 u92 92) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z480,Z4654,Z480,Z480⟩,⟨Z1385,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1385,Z1385⟩,⟨(R u45 Z2312 45),Z6849,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3378⟩,⟨⟨Z724,(R Z4863 u96 96),Z724,Z724⟩,⟨Z1592,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1592,Z1592⟩,⟨(R u113 Z2521 113),(R (R (R Z7108 u24 24) u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4082 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R (R Z5063 u78 78) u96 96),Z1019,Z1019⟩,⟨Z1967,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1967,Z1967⟩,⟨(R u120 Z2773 120),(R (R Z7399 u24 24) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4366,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1299 93),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2225 43),(R (R Z6452 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3052,(R (R (R Z7649 u24 24) u88 88) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z512,(R (R Z4724 u62 62) u126 126),Z512,Z512⟩,⟨Z1422,(R Z5373 u96 96),Z1422,Z1422⟩,⟨Z2329,(R (R (R Z6920 u16 16) u24 24) u88 88),Z2329,Z2329⟩,Z3452⟩,⟨⟨Z808,(R Z4909 u78 78),Z808,Z808⟩,⟨Z1731,(R Z5611 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R (R Z7190 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4951,Z905,Z905⟩,⟨(R u43 Z1789 43),Z5646,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z7266 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z181,(R (R Z4152 u78 78) u96 96),Z181,Z181⟩,⟨Z1103,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨Z2035,Z5854,Z2035,Z2035⟩,⟨(R u49 Z2902 49),(R Z7445 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,Z4492,Z354,Z354⟩,⟨Z1325,Z5253,Z1325,Z1325⟩,⟨(R u43 Z2246 43),(R Z6721 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7703,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4767 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1504 93),(R (R Z5415 u62 62) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2435,(R (R Z6980 u24 24) u88 88),Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z4996,Z936,Z936⟩,⟨Z1858,(R (R Z5691 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u120 Z2667 120),(R Z7311 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,(R Z5124 u78 78),Z1141,Z1141⟩,⟨Z2064,(R (R Z6054 u24 24) u88 88),Z2064,Z2064⟩,⟨(R Z2972 u62 62),(R Z7522 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4592,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1356 u92 92),Z5295,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2278 107),Z6801,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3274 64),Z7798,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4828 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1550 93),(R Z5527 u87 87),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,(R Z3980 u78 78),Z88,Z88⟩,⟨Z992,(R (R Z5040 u62 62) u126 126),Z992,Z992⟩,⟨(R u109 Z1925 109),(R Z5765 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R (R Z7353 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z270,(R Z4276 u96 96),Z270,Z270⟩,⟨(R Z1173 u24 24),(R Z5158 u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2200,(R (R (R Z6248 u16 16) u24 24) u88 88),Z2200,Z2200⟩,⟨(R u43 Z3009 43),(R (R Z7634 u24 24) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z489,Z4692,Z489,Z489⟩,⟨(R Z1409 u92 92),Z5344,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6857 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3397⟩,⟨⟨(R Z749 u16 16),Z4870,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,(R Z5580 u87 87),Z1617,Z1617⟩,⟨(R u49 Z2526 49),(R (R (R Z7112 u24 24) u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5067 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1986,(R (R Z5809 u62 62) u126 126),Z1986,Z1986⟩,⟨Z2801,Z7415,Z2801,Z2801⟩⟩,⟨⟨Z310,(R Z4392 u87 87),Z310,Z310⟩,⟨Z1309,Z5203,Z1309,Z1309⟩,⟨(R u107 Z2229 107),(R (R Z6460 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,(R (R (R Z7654 u24 24) u88 88) u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4731 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1426,(R Z5377 u96 96),Z1426,Z1426⟩,⟨(R u45 Z2334 45),(R Z6930 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z4915 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1755,(R Z5616 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z7196 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,(R Z4973 u87 87),Z920,Z920⟩,⟨(R u107 Z1819 107),(R Z5663 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),(R Z7293 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z185,(R Z4162 u78 78),Z185,Z185⟩,⟨Z1113,(R (R (R Z5105 u78 78) u87 87) u96 96),Z1113,Z1113⟩,⟨(R Z2044 u104 104),(R (R Z5862 u62 62) u126 126),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2928 113),Z7456,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4512,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1333,(R Z5269 u96 96),Z1333,Z1333⟩,⟨(R u43 Z2250 43),(R (R Z6736 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3218 64),(R Z7746 u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z602,(R Z4785 u87 87),Z602,Z602⟩,⟨(R u93 Z1513 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2483 u104 104),(R Z6997 u92 92),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R Z5012 u96 96),Z960,Z960⟩,⟨Z1873,Z5701,Z1873,Z1873⟩,⟨(R u120 Z2673 120),(R (R (R Z7332 u16 16) u24 24) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4216 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1145 u88 88),(R Z5132 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6092,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2986,(R (R (R Z7568 u24 24) u88 88) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4614 u62 62) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R (R Z6821 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4840,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1578,(R (R Z5545 u87 87) u96 96),Z1578,Z1578⟩,⟨(R u113 Z2512 113),(R (R Z7062 u16 16) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z5050,Z999,Z999⟩,⟨Z1943,(R Z5771 u96 96),Z1943,Z1943⟩,⟨Z2731,(R (R Z7357 u16 16) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z286,(R (R Z4308 u62 62) u126 126),Z286,Z286⟩,⟨Z1278,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1278,Z1278⟩,⟨Z2204,(R (R Z6302 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u107 Z3033 107),(R (R Z7638 u24 24) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z501,(R (R Z4702 u62 62) u126 126),Z501,Z501⟩,⟨Z1414,(R (R Z5350 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z6892,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3418⟩,⟨⟨Z755,(R (R Z4892 u62 62) u126 126),Z755,Z755⟩,⟨(R u64 Z1632 64),Z5590,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2530 49),(R Z7146 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3653⟩⟩,⟨⟨⟨Z163,Z4100,Z163,Z163⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5072 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1990 u104 104),(R (R Z5821 u62 62) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2818 120),(R (R Z7426 u24 24) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z331,(R (R (R Z4416 u62 62) u87 87) u126 126),Z331,Z331⟩,⟨Z1313,(R (R Z5225 u87 87) u96 96),Z1313,Z1313⟩,⟨(R u107 Z2234 107),(R (R (R Z6472 u24 24) u88 88) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3092,(R (R Z7658 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4749 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,Z5384,Z1430,Z1430⟩,⟨(R u109 Z2357 109),Z6950,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩,⟨⟨(R Z828 u96 96),(R Z4927 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1770,Z5626,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,Z4982,Z924,Z924⟩,⟨Z1837,(R Z5667 u96 96),Z1837,Z1837⟩,⟨(R u120 Z2659 120),(R (R Z7297 u16 16) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z189,(R (R (R Z4181 u62 62) u78 78) u126 126),Z189,Z189⟩,⟨Z1127,(R (R Z5109 u78 78) u87 87),Z1127,Z1127⟩,⟨Z2050,(R (R Z5872 u62 62) u126 126),Z2050,Z2050⟩,⟨Z2946,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4568 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,(R Z5274 u96 96),Z1342,Z1342⟩,⟨(R u107 Z2270 107),(R Z6765 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3255,Z7774,Z3255,Z3255⟩⟩,⟨⟨(R Z614 u92 92),Z4793,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1517 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2490 49),Z7009,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z5016 u96 96),Z982,Z982⟩,⟨(R Z1886 u104 104),(R Z5753 u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2688 49),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4224,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1161,(R (R Z5149 u78 78) u96 96),Z1161,Z1161⟩,⟨Z2155,Z6136,Z2155,Z2155⟩,⟨(R Z2993 u126 126),(R (R (R Z7572 u24 24) u88 88) u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z471,Z4628,Z471,Z471⟩,⟨Z1381,(R (R Z5330 u87 87) u96 96),Z1381,Z1381⟩,⟨(R u45 Z2308 45),(R Z6839 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3339⟩,⟨⟨(R Z694 u16 16),(R (R Z4847 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1582,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2516 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4052 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1009,(R Z5057 u78 78),Z1009,Z1009⟩,⟨Z1959,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1959,Z1959⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7366 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4348,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2213 43),(R (R Z6356 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7645 u24 24) u88 88) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4708,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1418,Z5358,Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6910,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3436⟩,⟨⟨Z773,(R (R Z4903 u62 62) u126 126),Z773,Z773⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5596 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7177 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩⟩,⟨⟨⟨Z173,(R Z4122 u78 78),Z173,Z173⟩,⟨(R u93 Z1076 93),(R Z5079 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1994,(R (R Z5835 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2867 120),(R (R Z7430 u24 24) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z344,Z4458,Z344,Z344⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R u107 Z2238 107),(R (R Z6480 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3102 u92 92),(R (R Z7664 u24 24) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4755 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1493 93),Z5396,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6972 u24 24) u88 88) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4935 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,Z5632,Z1775,Z1775⟩,⟨(R u113 Z2603 113),Z7239,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4947,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R (R Z5641 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R (R Z7251 u92 92) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z178,(R (R Z4136 u78 78) u87 87),Z178,Z178⟩,⟨Z1100,(R Z5093 u78 78),Z1100,Z1100⟩,⟨Z2020,Z5846,Z2020,Z2020⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z7438 u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z351 u87 87),Z4480,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1322,Z5249,Z1322,Z1322⟩,⟨(R u43 Z2243 43),Z6500,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),(R Z7689 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4763 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1498 93),Z5407,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6977 u24 24) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R (R Z4989 u62 62) u126 126),Z932,Z932⟩,⟨Z1850,(R (R Z5685 u62 62) u126 126),Z1850,Z1850⟩,⟨Z2664,(R (R (R Z7308 u16 16) u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),Z4190,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,(R (R Z5117 u78 78) u96 96),Z1138,Z1138⟩,⟨Z2058,(R (R Z5982 u24 24) u88 88),Z2058,Z2058⟩,⟨(R Z2969 u62 62),(R (R Z7508 u24 24) u88 88),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4584 u62 62) u96 96) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1353,Z5289,Z1353,Z1353⟩,⟨(R u107 Z2275 107),Z6788,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3263,(R Z7783 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u45 Z622 45),(R Z4821 u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1533,(R Z5516 u87 87),Z1533,Z1533⟩,⟨(R u49 Z2505 49),(R (R Z7041 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z988 u87 87),(R (R Z5027 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1892 45),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,(R (R Z4248 u62 62) u126 126),Z263,Z263⟩,⟨(R Z1170 u24 24),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2193,(R Z6236 u16 16),Z2193,Z2193⟩,⟨(R Z2998 u126 126),(R Z7595 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z483,(R (R Z4668 u62 62) u126 126),Z483,Z483⟩,⟨Z1397,Z5340,Z1397,Z1397⟩,⟨(R u109 Z2313 109),(R Z6850 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3392⟩,⟨⟨(R Z746 u16 16),(R Z4865 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1610 93),(R Z5576 u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2523 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R Z5064 u78 78),Z1025,Z1025⟩,⟨Z1975,(R (R Z5794 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2776 120),(R Z7401 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z300,(R Z4376 u87 87),Z300,Z300⟩,⟨Z1304,Z5195,Z1304,Z1304⟩,⟨(R u107 Z2226 107),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3053 64),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4726,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,(R Z5374 u96 96),Z1423,Z1423⟩,⟨(R u45 Z2330 45),(R (R Z6922 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454⟩,⟨⟨Z810,(R (R Z4911 u78 78) u96 96),Z810,Z810⟩,⟨Z1742,(R Z5612 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2555 113),Z7191,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R (R Z4964 u62 62) u126 126),Z906,Z906⟩,⟨Z1807,(R (R Z5650 u62 62) u126 126),Z1807,Z1807⟩,⟨Z2628,Z7270,Z2628,Z2628⟩⟩,⟨⟨Z182,(R Z4154 u78 78),Z182,Z182⟩,⟨Z1104,(R Z5101 u78 78),Z1104,Z1104⟩,⟨Z2038,(R (R Z5855 u62 62) u126 126),Z2038,Z2038⟩,⟨(R u49 Z2911 49),(R (R Z7447 u92 92) u104 104),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z357,Z4494,Z357,Z357⟩,⟨Z1326,Z5255,Z1326,Z1326⟩,⟨(R u43 Z2247 43),Z6722,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7736 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z592,(R Z4774 u96 96),Z592,Z592⟩,⟨(R u93 Z1506 93),(R (R Z5417 u62 62) u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2457 u16 16),(R Z6992 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z4997,Z941,Z941⟩,⟨Z1859,(R (R Z5696 u62 62) u126 126),Z1859,Z1859⟩,⟨Z2669,(R Z7312 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z4206,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2067,(R (R Z6056 u24 24) u88 88),Z2067,Z2067⟩,⟨Z2975,(R Z7523 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4596,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1357 u92 92),(R (R Z5296 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2294,(R (R Z6806 u24 24) u88 88),Z2294,Z2294⟩,⟨(R u64 Z3283 64),(R Z7803 u104 104),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4835,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5529 u87 87),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2509 113),(R Z7057 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4004,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z993,(R (R Z5045 u62 62) u126 126),Z993,Z993⟩,⟨(R u109 Z1930 109),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z276,Z4280,Z276,Z276⟩,⟨Z1254,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨Z2201,(R Z6252 u16 16),Z2201,Z2201⟩,⟨(R u43 Z3018 43),(R (R Z7635 u24 24) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z495,Z4698,Z495,Z495⟩,⟨(R Z1410 u92 92),Z5345,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),Z6858,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3399⟩,⟨⟨Z750,(R (R Z4874 u62 62) u126 126),Z750,Z750⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R Z5584 u62 62) u87 87) u126 126),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2527 49),(R (R Z7113 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩⟩,⟨⟨⟨Z159,Z4092,Z159,Z159⟩,⟨(R Z1038 u88 88),(R Z5068 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1987,(R (R Z5814 u62 62) u126 126),Z1987,Z1987⟩,⟨Z2807,(R (R Z7423 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z320,(R Z4398 u87 87),Z320,Z320⟩,⟨Z1310,(R (R Z5206 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u107 Z2230 107),(R (R Z6464 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3070 64),(R (R Z7655 u24 24) u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4732 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1427,(R Z5379 u96 96),Z1427,Z1427⟩,⟨(R u45 Z2336 45),(R (R Z6934 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3462⟩,⟨⟨(R Z825 u78 78),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1756,Z5619,Z1756,Z1756⟩,⟨Z2574,Z7200,Z2574,Z2574⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R (R (R Z4977 u62 62) u87 87) u126 126),Z921,Z921⟩,⟨(R u107 Z1827 107),(R Z5664 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z7294 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z186,(R Z4166 u78 78),Z186,Z186⟩,⟨Z1114,(R (R Z5106 u78 78) u87 87),Z1114,Z1114⟩,⟨(R Z2046 u104 104),(R (R Z5866 u62 62) u126 126),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u113 Z2934 113),Z7459,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4556 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1338,(R Z5270 u96 96),Z1338,Z1338⟩,⟨(R u43 Z2251 43),(R Z6748 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3220 64),(R (R Z7748 u92 92) u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z609,Z4786,Z609,Z609⟩,⟨(R u93 Z1514 93),(R (R (R Z5471 u62 62) u96 96) u126 126),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2484 u128 128),Z7002,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R Z5013 u96 96),Z970,Z970⟩,⟨Z1879,(R (R Z5705 u62 62) u126 126),Z1879,Z1879⟩,⟨Z2674,(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z232 65),Z4218,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),(R Z5133 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2987,(R (R Z7569 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4616 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5310 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u45 Z2301 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3326⟩,⟨⟨Z688,Z4841,Z688,Z688⟩,⟨Z1579,(R (R Z5546 u87 87) u96 96),Z1579,Z1579⟩,⟨(R u113 Z2513 113),(R Z7064 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4042 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R (R Z5054 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1950,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1950,Z1950⟩,⟨Z2734,(R (R Z7360 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z289,Z4312,Z289,Z289⟩,⟨(R Z1279 u29 29),(R Z5172 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2205,(R (R Z6304 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u107 Z3035 107),(R (R Z7641 u24 24) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z505,(R (R Z4703 u62 62) u126 126),Z505,Z505⟩,⟨Z1415,(R Z5353 u96 96),Z1415,Z1415⟩,⟨(R u109 Z2322 109),(R Z6895 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3432⟩,⟨⟨Z756,Z4895,Z756,Z756⟩,⟨(R u64 Z1638 64),Z5591,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2531 49),(R Z7160 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩⟩,⟨⟨⟨Z164,(R (R Z4114 u62 62) u126 126),Z164,Z164⟩,⟨Z1042,(R Z5075 u78 78),Z1042,Z1042⟩,⟨(R Z1991 u104 104),(R (R Z5826 u62 62) u126 126),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2819 120),(R (R Z7427 u24 24) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z333,(R Z4420 u87 87),Z333,Z333⟩,⟨Z1314,(R Z5230 u87 87),Z1314,Z1314⟩,⟨(R u107 Z2235 107),(R (R Z6474 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3099 u128 128),(R (R (R Z7661 u24 24) u88 88) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4751 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,Z5385,Z1431,Z1431⟩,⟨(R u109 Z2360 109),(R Z6953 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3467⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z4928,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1771,Z5627,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R (R Z7229 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4983,Z926,Z926⟩,⟨Z1838,(R Z5669 u96 96),Z1838,Z1838⟩,⟨(R u120 Z2660 120),(R Z7298 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z190,(R (R (R Z4182 u62 62) u78 78) u126 126),Z190,Z190⟩,⟨Z1128,(R (R Z5112 u78 78) u87 87),Z1128,Z1128⟩,⟨Z2051,Z5918,Z2051,Z2051⟩,⟨Z2949,(R (R Z7503 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨Z380,(R Z4570 u96 96),Z380,Z380⟩,⟨Z1343,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1343,Z1343⟩,⟨(R u107 Z2271 107),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3258 u128 128),(R Z7776 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4797 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1518 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2491 49),(R Z7010 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z983 u87 87),(R Z5018 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1887,(R Z5754 u96 96),Z1887,Z1887⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7337 u16 16) u24 24) u88 88) u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z244,Z4226,Z244,Z244⟩,⟨Z1164,(R (R Z5150 u78 78) u96 96),Z1164,Z1164⟩,⟨Z2175,Z6160,Z2175,Z2175⟩,⟨(R Z2994 u126 126),(R (R Z7573 u24 24) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4644 u62 62) u126 126),Z472,Z472⟩,⟨Z1382,(R Z5333 u87 87),Z1382,Z1382⟩,⟨(R u45 Z2309 45),(R (R Z6842 u92 92) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3351⟩,⟨⟨(R Z695 u16 16),(R Z4859 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1589,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1589,Z1589⟩,⟨(R u113 Z2517 113),(R Z7085 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1010 u24 24),(R (R Z5059 u78 78) u87 87),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1962,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R Z7368 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z296,Z4350,Z296,Z296⟩,⟨(R u93 Z1287 93),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2214 43),(R (R Z6402 u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),(R (R (R (R Z7646 u24 24) u88 88) u92 92) u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z509,(R (R Z4721 u62 62) u126 126),Z509,Z509⟩,⟨Z1419,Z5360,Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R Z6917 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3437⟩,⟨⟨Z774,(R Z4905 u78 78),Z774,Z774⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5608 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3674⟩⟩,⟨⟨⟨Z174,(R Z4124 u78 78),Z174,Z174⟩,⟨(R u93 Z1077 93),(R Z5080 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1995 u104 104),(R (R Z5837 u62 62) u126 126),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R Z7431 u24 24) u88 88),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4462 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1318,(R Z5237 u96 96),Z1318,Z1318⟩,⟨(R u107 Z2239 107),(R (R Z6484 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7667 u24 24) u88 88) u104 104),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z559,(R Z4756 u78 78),Z559,Z559⟩,⟨(R u93 Z1494 93),Z5398,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6973 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4939,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1777,Z5633,Z1777,Z1777⟩,⟨(R u113 Z2604 113),(R Z7242 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z4949,Z883,Z883⟩,⟨Z1782,Z5644,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z7255 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z179,(R Z4142 u78 78),Z179,Z179⟩,⟨Z1101,(R Z5094 u78 78),Z1101,Z1101⟩,⟨Z2021,(R (R Z5850 u62 62) u126 126),Z2021,Z2021⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z7442,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),Z4484,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1323,Z5250,Z1323,Z1323⟩,⟨(R u43 Z2244 43),Z6576,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),(R (R Z7691 u92 92) u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4765 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5410 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6978 u24 24) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,Z4990,Z933,Z933⟩,⟨Z1853,Z5688,Z1853,Z1853⟩,⟨(R u120 Z2665 120),(R Z7309 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4192,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1139,(R Z5119 u78 78),Z1139,Z1139⟩,⟨Z2060,(R (R Z5984 u24 24) u88 88),Z2060,Z2060⟩,⟨Z2970,(R (R Z7509 u24 24) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4586 u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1354 u92 92),(R (R Z5290 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2276 107),(R (R Z6794 u24 24) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3270 64),Z7789,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4824 u62 62) u87 87) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1536,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1536,Z1536⟩,⟨(R u113 Z2506 113),(R Z7053 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,(R (R Z5034 u62 62) u126 126),Z989,Z989⟩,⟨(R u109 Z1918 109),(R Z5761 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z267,Z4252,Z267,Z267⟩,⟨(R Z1171 u24 24),(R (R Z5156 u78 78) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2195,(R Z6238 u16 16),Z2195,Z2195⟩,⟨Z2999,Z7608,Z2999,Z2999⟩⟩,⟨⟨Z484,(R (R Z4686 u62 62) u126 126),Z484,Z484⟩,⟨Z1400,(R Z5342 u96 96),Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z6851,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3393⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4866 u62 62) u96 96) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1611 93),(R Z5578 u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2524 49),(R (R Z7110 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,⟨Z1031,(R Z5065 u78 78),Z1031,Z1031⟩,⟨Z1976,(R (R Z5800 u62 62) u126 126),Z1976,Z1976⟩,⟨(R Z2785 u126 126),Z7406,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z308,(R (R Z4384 u87 87) u96 96),Z308,Z308⟩,⟨Z1307,Z5196,Z1307,Z1307⟩,⟨(R u107 Z2227 107),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3063 64),(R (R Z7652 u24 24) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4729 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1424,(R Z5375 u96 96),Z1424,Z1424⟩,⟨(R u45 Z2331 45),(R Z6923 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455⟩,⟨⟨Z812,(R Z4912 u78 78),Z812,Z812⟩,⟨Z1749,(R Z5614 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z7192 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R Z4966 u87 87),Z907,Z907⟩,⟨(R u107 Z1815 107),Z5651,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u56 56),(R Z7272 u104 104),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z183,(R Z4156 u78 78),Z183,Z183⟩,⟨Z1105,(R (R Z5102 u78 78) u87 87),Z1105,Z1105⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R Z7448 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,Z4496,Z360,Z360⟩,⟨Z1327,(R (R Z5256 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2248 43),Z6724,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,(R Z7739 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z593,Z4781,Z593,Z593⟩,⟨(R u93 Z1507 93),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2474,(R Z6994 u92 92),Z2474,Z2474⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,Z4999,Z954,Z954⟩,⟨Z1862,Z5699,Z1862,Z1862⟩,⟨(R u120 Z2671 120),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4208,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),(R Z5126 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2075 u56 56),(R Z6080 u104 104),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2976,(R (R Z7525 u92 92) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z406,Z4598,Z406,Z406⟩,⟨Z1358,(R (R Z5301 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R (R (R Z6819 u24 24) u88 88) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4836 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1572,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,Z5046,Z997,Z997⟩,⟨(R u109 Z1931 109),(R Z5768 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z277,Z4290,Z277,Z277⟩,⟨(R Z1275 u29 29),(R Z5165 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2202,(R (R Z6256 u16 16) u92 92),Z2202,Z2202⟩,⟨(R u107 Z3028 107),(R (R Z7636 u24 24) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z499,Z4700,Z499,Z499⟩,⟨(R Z1411 u92 92),Z5347,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6863 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3412⟩,⟨⟨Z752,(R (R Z4881 u62 62) u126 126),Z752,Z752⟩,⟨Z1626,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3651⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,⟨(R Z1039 u92 92),(R Z5070 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1988,Z5815,Z1988,Z1988⟩,⟨(R u120 Z2815 120),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z328,(R Z4402 u87 87),Z328,Z328⟩,⟨Z1311,(R (R Z5220 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u107 Z2232 107),(R (R Z6466 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3076,(R (R Z7656 u24 24) u88 88),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z547 107),(R Z4741 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1428,(R (R (R Z5380 u62 62) u96 96) u126 126),Z1428,Z1428⟩,⟨(R u45 Z2338 45),Z6938,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3463⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4924,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1768,Z5620,Z1768,Z1768⟩,⟨Z2575,(R (R Z7215 u24 24) u88 88),Z2575,Z2575⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z4979,Z922,Z922⟩,⟨(R u107 Z1828 107),(R Z5665 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u56 56),(R (R (R Z7295 u16 16) u24 24) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z187,(R Z4168 u78 78),Z187,Z187⟩,⟨Z1115,(R (R Z5107 u78 78) u87 87),Z1115,Z1115⟩,⟨(R Z2047 u104 104),Z5867,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u113 Z2937 113),Z7464,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4560 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1340,(R Z5271 u96 96),Z1340,Z1340⟩,⟨(R u43 Z2252 43),(R (R Z6752 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3237,(R (R Z7754 u92 92) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z612 u92 92),Z4787,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1515 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7003 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5014 u96 96),Z971,Z971⟩,⟨(R Z1884 u104 104),Z5706,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2678,(R (R (R Z7334 u16 16) u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z4220,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1159,(R Z5135 u78 78),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6124 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2988,(R (R Z7570 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨Z1365,(R (R Z5312 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u45 Z2305 45),(R (R (R Z6823 u24 24) u88 88) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3327⟩,⟨⟨(R Z692 u16 16),Z4844,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1580,(R (R Z5548 u87 87) u96 96),Z1580,Z1580⟩,⟨(R u113 Z2514 113),(R Z7065 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4044 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z5055,Z1004,Z1004⟩,⟨Z1955,(R Z5774 u96 96),Z1955,Z1955⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7363 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z292,Z4318,Z292,Z292⟩,⟨(R u93 Z1281 93),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2206,Z6316,Z2206,Z2206⟩,⟨(R u107 Z3037 107),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4704 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1416,Z5354,Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R (R Z6905 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3433⟩,⟨⟨Z758,(R (R Z4896 u62 62) u126 126),Z758,Z758⟩,⟨(R (R Z1646 u16 16) u24 24),Z5593,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2532 49),(R Z7173 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩⟩,⟨⟨⟨Z165,(R (R Z4116 u62 62) u126 126),Z165,Z165⟩,⟨Z1065,(R Z5076 u78 78),Z1065,Z1065⟩,⟨(R Z1992 u104 104),Z5829,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2821 120),(R (R (R Z7428 u24 24) u88 88) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z335,(R Z4430 u96 96),Z335,Z335⟩,⟨Z1315,(R Z5232 u87 87),Z1315,Z1315⟩,⟨(R u107 Z2236 107),(R (R Z6476 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7662 u24 24) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4752 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1432,(R (R Z5388 u62 62) u126 126),Z1432,Z1432⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6959 u24 24) u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4929,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,Z5629,Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R (R Z7231 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z4984,Z927,Z927⟩,⟨Z1841,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1841,Z1841⟩,⟨(R u120 Z2661 120),(R (R Z7301 u16 16) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z191,(R (R (R Z4183 u62 62) u78 78) u126 126),Z191,Z191⟩,⟨Z1129,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1129,Z1129⟩,⟨Z2053,Z5953,Z2053,Z2053⟩,⟨Z2956,(R (R Z7504 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z381,(R Z4572 u96 96),Z381,Z381⟩,⟨Z1350,(R Z5276 u96 96),Z1350,Z1350⟩,⟨(R u107 Z2272 107),(R Z6777 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3260 u128 128),Z7777,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4798,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1519,(R (R Z5501 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2495 49),Z7012,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z984 u87 87),(R (R (R Z5019 u62 62) u96 96) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1888 u104 104),(R Z5755 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u49 Z2694 49),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨Z1166,(R (R Z5151 u78 78) u96 96),Z1166,Z1166⟩,⟨Z2176,(R (R Z6186 u24 24) u88 88),Z2176,Z2176⟩,⟨(R Z2995 u126 126),(R (R Z7574 u24 24) u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z475,Z4648,Z475,Z475⟩,⟨Z1383,(R Z5335 u87 87),Z1383,Z1383⟩,⟨(R u45 Z2310 45),(R Z6843 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3357⟩,⟨⟨Z696,(R Z4860 u96 96),Z696,Z696⟩,⟨Z1590,(R Z5569 u87 87),Z1590,Z1590⟩,⟨(R u113 Z2518 113),(R Z7089 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1014 u24 24),(R Z5060 u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1964,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1964,Z1964⟩,⟨(R u120 Z2764 120),(R (R Z7377 u16 16) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4362 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),(R Z5186 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2223 43),(R (R Z6404 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4722 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1420,(R (R Z5361 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u109 Z2327 109),(R Z6918 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3439⟩,⟨⟨Z775,(R (R Z4907 u78 78) u87 87),Z775,Z775⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5609 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7179 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩,⟨⟨⟨Z175,(R Z4126 u78 78),Z175,Z175⟩,⟨(R u93 Z1088 93),(R Z5085 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1996,(R (R Z5841 u62 62) u126 126),Z1996,Z1996⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7432 u24 24) u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z348,(R (R Z4464 u62 62) u126 126),Z348,Z348⟩,⟨Z1319,Z5244,Z1319,Z1319⟩,⟨(R u107 Z2240 107),(R (R Z6486 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7671 u24 24) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z565,(R (R Z4758 u78 78) u96 96),Z565,Z565⟩,⟨(R u93 Z1495 93),(R (R Z5401 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6974 u24 24) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4940,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,Z5635,Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z7246,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R (R Z4950 u62 62) u126 126),Z904,Z904⟩,⟨Z1784,(R (R Z5645 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z7263,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z180,(R Z4144 u78 78),Z180,Z180⟩,⟨Z1102,(R Z5095 u78 78),Z1102,Z1102⟩,⟨Z2022,(R (R Z5852 u62 62) u126 126),Z2022,Z2022⟩,⟨Z2893,(R Z7444 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨Z1324,Z5252,Z1324,Z1324⟩,⟨(R u43 Z2245 43),(R (R Z6719 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7695 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4766 u62 62) u78 78) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1503 93),Z5411,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6979 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R Z4992 u96 96),Z934,Z934⟩,⟨Z1856,Z5690,Z1856,Z1856⟩,⟨(R u120 Z2666 120),(R (R Z7310 u16 16) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4200 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1140,(R Z5120 u78 78),Z1140,Z1140⟩,⟨Z2062,Z6032,Z2062,Z2062⟩,⟨(R Z2971 u62 62),(R (R Z7510 u24 24) u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4588 u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1355 u92 92),Z5293,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6796 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3271 64),(R Z7797 u104 104),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4826,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1541 u29 29) u62 62),(R (R Z5522 u87 87) u96 96),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u113 Z2507 113),(R Z7054 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,⟨Z991,Z5036,Z991,Z991⟩,⟨(R u109 Z1924 109),(R Z5763 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R (R Z7347 u16 16) u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z268,Z4262,Z268,Z268⟩,⟨(R Z1172 u24 24),(R Z5157 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2197,(R (R (R Z6246 u16 16) u24 24) u88 88),Z2197,Z2197⟩,⟨(R u43 Z3005 43),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z488,(R (R Z4688 u62 62) u126 126),Z488,Z488⟩,⟨Z1403,Z5343,Z1403,Z1403⟩,⟨(R u109 Z2315 109),Z6856,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩,⟨⟨(R Z748 u16 16),(R Z4867 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1614 93),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2525 49),(R (R Z7111 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5066 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1979,(R (R Z5805 u62 62) u126 126),Z1979,Z1979⟩,⟨Z2787,(R (R Z7411 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z309,(R Z4388 u87 87),Z309,Z309⟩,⟨Z1308,(R Z5198 u96 96),Z1308,Z1308⟩,⟨(R u107 Z2228 107),(R (R Z6458 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3065 64),(R (R Z7653 u24 24) u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4730 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1425,(R Z5376 u96 96),Z1425,Z1425⟩,⟨(R u45 Z2333 45),(R Z6925 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨Z821,(R Z4914 u78 78),Z821,Z821⟩,⟨Z1754,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7193,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z4969 u87 87) u96 96),Z908,Z908⟩,⟨(R u107 Z1818 107),(R (R Z5652 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u56 56),(R Z7281 u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z184,(R Z4160 u78 78),Z184,Z184⟩,⟨Z1112,(R (R Z5103 u78 78) u87 87),Z1112,Z1112⟩,⟨(R Z2043 u104 104),(R (R Z5860 u62 62) u126 126),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2924 113),(R Z7451 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z366,(R (R Z4508 u62 62) u126 126),Z366,Z366⟩,⟨Z1330,(R Z5268 u96 96),Z1330,Z1330⟩,⟨(R u43 Z2249 43),(R Z6725 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3213 64),(R (R Z7742 u92 92) u104 104),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z596,(R (R Z4782 u62 62) u126 126),Z596,Z596⟩,⟨(R u93 Z1509 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6995 u92 92) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,(R (R Z5000 u62 62) u126 126),Z959,Z959⟩,⟨Z1863,(R (R Z5700 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u120 Z2672 120),(R Z7323 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4214 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R (R Z5128 u78 78) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6084,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2982,(R Z7526 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z414 1),Z4600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1359 u92 92),(R (R Z5305 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3324⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4839 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1577,(R (R Z5544 u87 87) u96 96),Z1577,Z1577⟩,⟨(R u113 Z2511 113),(R Z7059 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4016,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,(R (R Z5049 u62 62) u126 126),Z998,Z998⟩,⟨Z1939,(R Z5769 u96 96),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,Z4294,Z285,Z285⟩,⟨(R Z1276 u29 29),(R Z5167 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2203,(R Z6258 u16 16),Z2203,Z2203⟩,⟨(R u107 Z3031 107),(R (R (R Z7637 u24 24) u88 88) u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z500,(R (R Z4701 u62 62) u126 126),Z500,Z500⟩,⟨Z1412,Z5349,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3417⟩,⟨⟨Z753,(R (R Z4887 u62 62) u126 126),Z753,Z753⟩,⟨(R u64 Z1629 64),(R Z5588 u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2529 49),(R (R Z7131 u92 92) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3652⟩⟩,⟨⟨⟨Z161,Z4098,Z161,Z161⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5071 u62 62) u78 78) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1989,(R (R Z5816 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u120 Z2816 120),(R (R Z7425 u24 24) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z330,(R (R (R Z4414 u62 62) u87 87) u126 126),Z330,Z330⟩,⟨Z1312,(R Z5223 u87 87),Z1312,Z1312⟩,⟨(R u107 Z2233 107),(R (R Z6468 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3080,(R (R Z7657 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z548 107),Z4745,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1429,(R Z5381 u96 96),Z1429,Z1429⟩,⟨(R u109 Z2356 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4925,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1769,(R (R Z5623 u62 62) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,(R Z4981 u96 96),Z923,Z923⟩,⟨Z1833,(R Z5666 u96 96),Z1833,Z1833⟩,⟨(R Z2654 u56 56),(R Z7296 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z188,(R Z4170 u78 78),Z188,Z188⟩,⟨Z1126,(R (R Z5108 u78 78) u87 87),Z1126,Z1126⟩,⟨Z2048,(R (R Z5868 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2942,(R (R Z7489 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4566 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,(R Z5272 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2269 107),Z6756,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3252,(R (R Z7756 u92 92) u104 104),Z3252,Z3252⟩⟩,⟨⟨Z613,(R Z4789 u96 96),Z613,Z613⟩,⟨(R u93 Z1516 93),(R (R Z5486 u62 62) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2486 u104 104) u128 128),Z7005,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5015 u96 96),Z972,Z972⟩,⟨(R Z1885 u104 104),(R (R Z5707 u62 62) u126 126),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4222,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1160,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6130 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2992,(R (R Z7571 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨Z1368,(R (R Z5325 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u45 Z2306 45),(R (R Z6824 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3337⟩,⟨⟨(R Z693 u16 16),Z4846,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1581,(R (R (R (R Z5549 u62 62) u87 87) u96 96) u126 126),Z1581,Z1581⟩,⟨(R u113 Z2515 113),(R (R Z7070 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4050 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R (R Z5056 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1956,(R Z5776 u96 96),Z1956,Z1956⟩,⟨(R Z2757 u56 56),(R (R Z7364 u16 16) u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4346,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1284,(R Z5180 u78 78),Z1284,Z1284⟩,⟨(R u43 Z2212 43),(R (R Z6354 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4706,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1417,Z5355,Z1417,Z1417⟩,⟨(R u109 Z2324 109),Z6909,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3434⟩,⟨⟨Z772,(R (R Z4901 u62 62) u126 126),Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5595,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3671⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,⟨(R Z1067 u29 29),(R (R Z5078 u78 78) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1993 u104 104),(R (R Z5830 u62 62) u126 126),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2839 u87 87),(R (R Z7429 u24 24) u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z341,Z4450,Z341,Z341⟩,⟨Z1316,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2237 107),(R (R Z6478 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7663 u24 24) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4754 u78 78) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1433,(R (R Z5395 u62 62) u126 126),Z1433,Z1433⟩,⟨Z2382,Z6963,Z2382,Z2382⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4930,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,(R (R Z5630 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R Z7238 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z4986,Z930,Z930⟩,⟨Z1844,(R (R Z5678 u62 62) u126 126),Z1844,Z1844⟩,⟨Z2662,(R Z7302 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z192,(R (R (R Z4184 u62 62) u78 78) u126 126),Z192,Z192⟩,⟨Z1130,(R (R Z5114 u78 78) u87 87),Z1130,Z1130⟩,⟨Z2054,Z5956,Z2054,Z2054⟩,⟨Z2962,(R (R (R Z7506 u24 24) u88 88) u104 104),Z2962,Z2962⟩⟩,⟨⟨Z384,(R Z4580 u96 96),Z384,Z384⟩,⟨Z1351,(R (R Z5283 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u107 Z2273 107),(R (R Z6781 u24 24) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3261 u128 128),Z7778,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4811 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1530,(R (R Z5506 u62 62) u126 126),Z1530,Z1530⟩,⟨(R u49 Z2496 49),(R Z7016 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z985 u87 87),Z5023,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1889 u104 104),(R Z5756 u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2708 113),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z261,Z4234,Z261,Z261⟩,⟨Z1167,(R (R Z5152 u78 78) u96 96),Z1167,Z1167⟩,⟨Z2177,(R (R Z6188 u24 24) u88 88),Z2177,Z2177⟩,⟨Z2996,(R (R Z7576 u24 24) u88 88),Z2996,Z2996⟩⟩,⟨⟨Z478,Z4650,Z478,Z478⟩,⟨Z1384,(R Z5337 u87 87),Z1384,Z1384⟩,⟨(R u45 Z2311 45),(R Z6846 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3359⟩,⟨⟨(R Z697 u16 16),(R Z4861 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1591,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1591,Z1591⟩,⟨(R u113 Z2519 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R Z5061 u78 78),Z1018,Z1018⟩,⟨Z1965,(R Z5787 u96 96),Z1965,Z1965⟩,⟨(R u120 Z2772 120),(R Z7390 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4364 u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2224 43),(R (R Z6450 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3047,(R (R (R Z7648 u24 24) u88 88) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4723 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,Z5362,Z1421,Z1421⟩,⟨(R u109 Z2328 109),(R Z6919 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3451⟩,⟨⟨Z776,(R Z4908 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5610 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7186 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩,⟨⟨⟨Z176,(R Z4130 u78 78),Z176,Z176⟩,⟨(R Z1091 u87 87),(R (R (R Z5086 u62 62) u78 78) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,Z5844,Z2017,Z2017⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7434 u92 92),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4468,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1320,(R (R Z5245 u62 62) u126 126),Z1320,Z1320⟩,⟨(R u107 Z2241 107),(R (R Z6488 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3117 45),(R (R (R Z7673 u24 24) u88 88) u104 104),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z579,(R Z4759 u78 78),Z579,Z579⟩,⟨(R u93 Z1496 93),Z5402,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6975 u24 24) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4942 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R (R Z5636 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2612 113),(R Z7248 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31321 ok31321)
