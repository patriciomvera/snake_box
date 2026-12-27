import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s36226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 1279072873654419468) (lf 954875284275494988) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028272) (lf 9371810767442782191646) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 7674728318260832927758) (lf 1990819) (lf 1990819))) (node (node (lf 10268778631) (lf 3490145) (lf 10268778631) (lf 10268778631)) (node (lf 1044931881714614408) (lf 9371765723749927010320) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8560262142083443753096) (lf 123158187999296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315497005) (lf 129755123646526) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124972175) (lf 810737553325326360) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523155985) (lf 9371864823832450269238) (lf 44535523155985) (lf 44535523155985)) (node (lf 974903) (lf 134152364916786) (lf 974903) (lf 974903))) (node (node (lf 117110136283269) (lf 12483584058) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543159) (lf 864791188308672540) (lf 4362543159) (lf 4362543159)) (node (lf 794713) (lf 7674485122781442850828) (lf 794713) (lf 794713)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 7526956208386795044880) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 116559775957036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 9002812830075578630164) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3359091) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416811) (lf 819738698689249304) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663182) (lf 8707655926492527198244) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 44533509398541) (lf 107213926793244) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 7600923333064909127704) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 8265096210403906191418) (lf 6510223377) (lf 6510223377)) (node (lf 2056315) (lf 129756331606096) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 17046986878) (lf 10268893319) (lf 10268893319)) (node (lf 864792845495992472) (lf 954873077803057180) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 614427) (lf 90169349013516) (lf 614427) (lf 614427)) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 7379409277394614468624) (lf 12148056197) (lf 12148056197)) (node (lf 6912811079) (lf 7822320301741961707564) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 1359910) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304007577741) (lf 7526983234382605828120) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 7527136372163099492404) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657384043480219696) (lf 8707655929791062081578) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 936845489248256140) (lf 116559171977244) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1098979476296319124) (lf 10603446300) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (lf 208915397443676)) (node (node (lf 10330573028832560988168) (lf 954862087988478004) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998013082) (lf 102265185058846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761941) (lf 107761535320076) (lf 761941) (lf 761941)) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 11879637129) (lf 116557896908816) (lf 11879637129) (lf 11879637129)) (node (lf 99135754527527676485877828) (lf 112162400469046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 129754318340146) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 819744752043212816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460881) (lf 109961363914776) (lf 12953460881) (lf 12953460881)) (node (lf 12322920480632667160590) (lf 7379535399074901999670) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958517) (lf 127555160834096) (lf 958517) (lf 958517))) (node (node (lf 29139004497941) (lf 11543085091) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 12885426204) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 6125057697579801018376) (lf 581655) (lf 581655)) (lf 17114603713)) (node (node (lf 3959660571) (lf 900827140340645946) (lf 3959660571) (lf 3959660571)) (node (lf 106115691405471) (lf 9371756724247253647390) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272273) (lf 6125057700878335901710) (lf 15101272273) (lf 15101272273)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 1288063580369010702) (lf 1008922875703066708) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953575601) (lf 7600977379558972555294) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 8781713106670514438158) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 3195235) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 7822257235954015617040) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 116561655005256) (lf 5167996939) (lf 5167996939)) (node (lf 130307833233580) (lf 129756331606096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7600770206283894702214) (lf 878301993096364056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929043885775664726162) (lf 7822239225953552613400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223439) (lf 9371954895824997842998) (lf 6510223439) (lf 6510223439)) (node (lf 17114783975) (lf 130854232637496) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087049461892) (lf 13423108168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639449) (lf 954863182198259740) (lf 3825639449) (lf 3825639449)) (node (lf 729113) (lf 90169349013516) (lf 729113) (lf 729113)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 711647907975233552) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 7379508371979579588652) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 114359142055956) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 918817891967795224) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 7527091336166825705524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 8707691955289546227748) (lf 7449976913) (lf 7449976913))) (node (node (lf 10035389090457605750792) (lf 98966985670684) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973740197) (lf 7527172385566955733016) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573321) (lf 7600977398250670227520) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523833451) (lf 130857453863016) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671546503) (lf 819754092724666420) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957843482) (lf 954875276826345500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 8707601870102859120652) (lf 2056413) (lf 2056413)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3375437) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 100067638165556) (lf 13490512007) (lf 13490512007)) (node (lf 860261) (lf 129753781469226) (lf 860261) (lf 860261))) (node (node (lf 42333143932933) (lf 3408255) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 9371657641756916432920) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 9371810779537410097204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 107763548586026) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 139651063988252) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 900806791724777500) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230484) (lf 76974940848136) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1720444884832141422)) (node (node (lf 101715094446217) (lf 1144021519816441908) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244535) (lf 113260301500446) (lf 35738356244535) (lf 35738356244535)) (node (lf 761885) (lf 134149814779916) (lf 761885) (lf 761885)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (node (lf 12416589989) (lf 6862999522521609830416) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 139650191573046) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 107764488110136) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 837748700024881168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 63225610018867) (lf 123155503644696) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 8264979114614571089974) (lf 113813078204559) (lf 113813078204559)) (node (lf 134706483601589) (lf 8560226095687728234544) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004465157) (lf 878300894926897196) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 14227767324) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 93467615510536) (lf 2023641) (lf 2023641)) (lf 17047486656)) (node (node (lf 10671579283) (lf 1008913531397734458) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 7527091324072197799966) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 8781388847497343172622) (lf 1925349) (lf 1925349)) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 105014032031887) (lf 684626310076760080) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 9371900839435329765406) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 129752305074196) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268844169) (lf 3285391) (lf 10268844169) (lf 10268844169)) (node (lf 837764100167843978) (lf 7822320286348798918672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980235) (lf 116561923440716) (lf 13758980235) (lf 13758980235)) (node (lf 130307430383788) (lf 134155988795496) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 927828394254614662) (lf 918841536568459288) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638579237) (lf 7379535382582227583000) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 7527172404258653405242) (lf 5436448841) (lf 5436448841)) (node (lf 7986913337) (lf 8781713129760258621496) (lf 7986913337) (lf 7986913337))) (node (node (lf 2080579607) (lf 14227767331) (lf 2080579607) (lf 2080579607)) (node (lf 101717107974297) (lf 918836583665713180) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272265) (lf 107761535320076) (lf 15101272265) (lf 15101272265)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 837748699420655632) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 6863008545114027376684) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 8707800032884510294036) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 11068532859376786292748) (lf 1143997876691763224) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 9371765743541136310324) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 129753378816036) (lf 7449747505) (lf 7449747505))) (node (node (lf 114908697059469) (lf 107214597963804) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 9371846792941266337816) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 9371864833728054919240) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114816699) (lf 134156391448686) (lf 17114816699) (lf 17114816699))) (node (node (lf 1253401) (lf 878304193998700596) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 1144030862041055260) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 6789167508031340363788) (lf 2056347) (lf 2056347)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3490125) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 7379472327789397770256) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 112162266251316) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 127555160834096) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017453136196747268) (lf 3539327) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 6862963498122637312024) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 9371846808334429126708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315699) (lf 134151828045866) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 819741998096760862) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 1008893184392282140) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573102740) (lf 6124958618387998687240) (lf 990910679573102740) (lf 990910679573102740)) (lf 14093884496544902529086)) (node (node (lf 972878684850667668) (lf 900819991971561526) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823350956087) (lf 6715425577628246376478) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160135106764) (lf 81373390077966) (lf 123160135106764) (lf 123160135106764)) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880997) (lf 8264952072126085890064) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035269) (lf 113262180548666) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1556542) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 918841536031588368) (lf 43432789811215) (lf 43432789811215)) (node (lf 92487031301390908245950482) (lf 7084360455804573614104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 936862535504150670) (lf 7600923349557583544374) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134706416484532) (lf 8781695110963702595632) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 83418980840614172431630340) (lf 12080021539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 837768490630152220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 114358336749576) (lf 2023575) (lf 2023575)) (lf 3252619)) (node (node (lf 12550627467) (lf 918839888039215168) (lf 12550627467) (lf 12550627467)) (node (lf 140200551833759) (lf 9371765731446508404766) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 96766553096206) (lf 1925351) (lf 1925351)) (lf 3457325)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 104464276209806) (lf 6641512492847125954576) (lf 104464276209806) (lf 104464276209806)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 93468420816916) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 9371873810140984098832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 6494019616045590200356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898509) (lf 1008913529116033048) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 8264979098121896673304) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 7600977394952135344186) (lf 5436448785) (lf 5436448785)) (node (lf 1693418338862825528) (lf 114362363281476) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 2080563207) (lf 15033172003) (lf 2080563207) (lf 2080563207)) (node (lf 12953526453) (lf 1144016568389681180) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 134149814779916) (lf 761931) (lf 761931)) (lf 3408145))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 86871082516496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 7822239236948668891180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 104464611000356) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119232770189) (lf 6715326495137909162008) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 7600896326860307644468) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 107763280150566) (lf 7047094321) (lf 7047094321))) (node (node (lf 114910844559501) (lf 109964249595932) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025301) (lf 9371873814539030609944) (lf 134702591025301) (lf 134702591025301)) (node (lf 941365585509941392) (lf 9371900862525073948744) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8255348845) (lf 8781713142954398154832) (lf 8255348845) (lf 8255348845))) (node (node (lf 10330428896601853558792) (lf 900818886352986164) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 7379472335485979164702) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 96766418878476) (lf 6510321741) (lf 6510321741)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (node (lf 12416508069) (lf 102264245534736) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 139650057355316) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 101167015591986) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 711647910458277904) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474381414416) (lf 98966247473176) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12322920481182758551622) (lf 8265096207105371308084) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7852679253) (lf 8781478938181588418608) (lf 7852679253) (lf 7852679253))) (node (node (lf 15944596496403) (lf 954849988058570782) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 837764092583575580) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 1114120) (lf 729159) (lf 729159)) (lf 17114783983)) (node (node (lf 1269787) (lf 954870335600754742) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 7527082316872943042590) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556802136) (lf 114358739402766) (lf 193520556802136) (lf 193520556802136)) (lf 3309861))) (node (node (node (lf 9740205143287027277828) (lf 3375457) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637815433) (lf 7527091316375616405520) (lf 15637815433) (lf 15637815433)) (node (lf 7969930299079227113608) (lf 109964048269376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693645) (lf 1933420) (lf 7315693645) (lf 7315693645))) (node (node (lf 87420906365067) (lf 774702701744513048) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602945179827) (lf 7822230218754297856024) (lf 133602945179827) (lf 133602945179827)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 104465550524466) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 12214255651) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 954862082686615580) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 78074720927756) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 10478164980977407000588) (lf 918844288233209928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 7600896314765679738910) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891)) (lf 3227955))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 7527172388865490616350) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 8781532962685419290638) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279761125512) (lf 7379535378184181071888) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663051) (lf 139650862661696) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 114362363281476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955787) (lf 878300893584719896) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945163411) (lf 7379517368183718068248) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 7822347328837284118582) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 104465953177656) (lf 8523800631) (lf 8523800631))) (node (node (lf 810731505810817156) (lf 13087752250) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655833) (lf 900819985864507420) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 8781289767206029213708) (lf 6510288921) (lf 6510288921)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 7600743184681767469072) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 101165002326036) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 837753097467166744) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 6863008549512073887796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017630414) (lf 97867541135396) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 44533509398537) (lf 1335324) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 7822284261949826400280) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 9371954898024021098554) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040507) (lf 130855843250256) (lf 1040507) (lf 1040507))) (node (node (lf 12282175639) (lf 17047249022) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 1008916274136809500) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 7231862344203410636812) (lf 1007643) (lf 1007643)) (lf 3391763))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 7526983229984559317008) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 9371864818334892130348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 7600770210677578252312) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 7600923348458071916596) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 97867943788586) (lf 1990771) (lf 1990771))) (node (node (lf 936845489248256136) (lf 116553870237724) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002839869819446395028) (lf 810734797835190300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 5239505895649074839560) (lf 64327135043605) (lf 64327135043605)) (lf 1711434936395595868)) (node (node (lf 10330573028832560971784) (lf 954870335466537012) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126002723126591642) (lf 105563719991326) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 114358605185036) (lf 6241820701) (lf 6241820701)) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 15637815463) (lf 123154966773776) (lf 15637815463) (lf 15637815463)) (node (lf 99135164195684672269221896) (lf 113261912113206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 134152364916786) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 878301992559493136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995944592) (lf 112160387203096) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967751) (lf 7527109351664846848054) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564533) (lf 129754184122416) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 11544059948) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 13422362652) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 90169080578056) (lf 974871) (lf 974871)) (lf 2080992)) (node (node (lf 2080595987) (lf 918841538850160698) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117051) (lf 6863008537417445982238) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709823844560) (lf 90169483231246) (lf 123709823844560) (lf 123709823844560)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 1288063580368977934) (lf 1008922877850550356) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953526449) (lf 8265060166213724373022) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 101165002326036) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3228003) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994736873683535806474) (lf 8264979093723850162192) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99740291179273090748661770) (lf 123158724870216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1067481769849749676) (lf 134154378182736) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927820697673220230) (lf 878304192119652376) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929061900174174208146) (lf 8264961083723387158552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412305) (lf 7379562422871689527354) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783927) (lf 134152767569976) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087250813060) (lf 13423370312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543129) (lf 1008906378532012060) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 93467883945996) (lf 15101272277) (lf 15101272277)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 9663905808) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 7527082324569524437036) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 129752305074196) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416805) (lf 927825091356753944) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 7600878312461798129716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976881) (lf 104464611000356) (lf 7449976881) (lf 7449976881))) (node (node (lf 10035389090457605734408) (lf 98960543219740) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973740181) (lf 7600959361861928157208) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858284177) (lf 9371900858127027437632) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523833403) (lf 134155988795496) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282224791) (lf 878301994975412276) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 1144026463994478620) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 8781388846397831544844) (lf 1810587) (lf 1810587)) (lf 3293461))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324087979878400006) (lf 6641602564839673528336) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15503843527) (lf 102266661453876) (lf 15503843527) (lf 15503843527)) (node (lf 7047258185) (lf 101166881374256) (lf 7047258185) (lf 7047258185))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 94568200896536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117504253868195217548) (lf 7527172400960118521908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846332147) (lf 114360618450986) (lf 16846332147) (lf 16846332147))) (node (node (lf 10109040946669330530323) (lf 13087522846) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 34638441930803) (lf 918821190502694940) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 7231754255613330292744) (lf 134704738771093) (lf 134704738771093)) (lf 1720444884832141374)) (node (node (lf 119307280490633) (lf 837769597188259894) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356244511) (lf 116558836432926) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 8707800028486463782924) (lf 15101305045) (lf 15101305045)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 7379508356586416799760) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 105565599039546) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 114361557975096) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 878304191582781456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 63225878470707) (lf 139648178307096) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717199) (lf 9371783759039157452854) (lf 131405532717199) (lf 131405532717199)) (node (lf 134705544077493) (lf 8707800048277673082928) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509573) (lf 837764092583575587) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 15033171996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 96766150443016) (lf 1777815) (lf 1777815)) (lf 1835200)) (node (node (lf 10671579275) (lf 1144016570873266234) (lf 10671579275) (lf 10671579275)) (node (lf 105015911309471) (lf 7600878300367170224158) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 5829855753602429288464) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 134150351650836) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578930204834) (lf 8265042144118633463824) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772278987) (lf 123158993305676) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 130857722298476) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 954870333587488792) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 7527109335172172431384) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 7600959380553625829434) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852597305) (lf 9003074058645175894072) (lf 7852597305) (lf 7852597305))) (node (node (lf 1677910023) (lf 14228414548) (lf 1677910023) (lf 1677910023)) (node (lf 12953526455) (lf 927843783054671900) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 114358605185036) (lf 15101272217) (lf 15101272217)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 900799095143366672) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172896167502018) (lf 7379517379178834346028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 9003074038853966594068) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 11068532859376786243596) (lf 6346391613663047041048) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886871749) (lf 7084387492795500675124) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726417) (lf 134151425392676) (lf 7315726417) (lf 7315726417))) (node (node (lf 114908697059465) (lf 107214866432028) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 7600977376260437671960) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 7822347338732888768584) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315707) (lf 8707800059272789360708) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301653) (lf 864790095440904244) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911211163) (lf 94568603549726) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453719077018) (lf 93467883945996) (lf 137453719077018) (lf 137453719077018)) (lf 3473689))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 15503646887) (lf 7527046280379342618640) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 113261777895476) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 129754184122416) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743115) (lf 878285499884830736) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477613) (lf 7379472332187444281368) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 7600977391653600460852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126035163149394098) (lf 101166881374256) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 12013756563) (lf 878301993499017246) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1144001175226662940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716052) (lf 78074452492296) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 17114816759)) (node (node (lf 7969822186296669536392) (lf 900827140072210486) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956063) (lf 6862999530218191224862) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (lf 3195173))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637717129) (lf 9371756716550672252944) (lf 15637717129) (lf 15637717129)) (node (lf 114912455598217) (lf 116560715481146) (lf 114912455598217) (lf 114912455598217)) (node (lf 893035) (lf 1605700) (lf 893035) (lf 893035))) (node (node (lf 43432789794827) (lf 1008913528579162128) (lf 43432789794827) (lf 43432789794827)) (node (lf 92487031319405306755432466) (lf 7379508360984463310872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071971074416656526) (lf 7527172402059630149686) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1103514964915290292) (lf 8781713125362212110384) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840616371454885892) (lf 12080930868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 900818886352863260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254427353238) (lf 127552476479496) (lf 135254427353238) (lf 135254427353238)) (lf 3260675)) (node (node (lf 837756402512576650) (lf 918841539252813888) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299327646) (lf 7084387480700872769566) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990887) (lf 97866064740366) (lf 1990887) (lf 1990887)) (lf 3211569)))) (node (node (node (node (lf 1335435) (lf 3211583) (lf 1335435) (lf 1335435)) (node (lf 104464276177038) (lf 6715299469142098378768) (lf 104464276177038) (lf 104464276177038)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 96766955749396) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 711652306021744664) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 139651802185806) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983758) (lf 93469494558756) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854089) (lf 1144003925751349272) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 9371783742546483036184) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 8265060181606887161914) (lf 6510223433) (lf 6510223433)) (node (lf 1693418338862694456) (lf 127556503011396) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3691241495) (lf 15033720928) (lf 3691241495) (lf 3691241495)) (node (lf 106115288703129) (lf 954868679756480540) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007709) (lf 6125057699778824273932) (lf 1007709) (lf 1007709)) (lf 3440913))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 6641539514444890226704) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 7379535393577343860780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 3416479) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 6862900447727854010392) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 8264979113515059462196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 134151559610406) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114910844559497) (lf 112161125400604) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322458773) (lf 8265096191712208519192) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229322190992) (lf 8265069198701746569292) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1711434936395595868) (lf 9003074071839315427408) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10330573011789929414664) (lf 918833290969448500) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855786745484361882) (lf 7527046288075924013086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794717) (lf 8707655913298387664908) (lf 794717) (lf 794717)) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3490127) (lf 10134560903) (lf 10134560903)) (node (lf 11208532105) (lf 105562780467216) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 102266795671606) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255266859) (lf 1458226) (lf 8255266859) (lf 8255266859))) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460909) (lf 100065759117336) (lf 12953460909) (lf 12953460909)) (node (lf 12322785372643846045710) (lf 9371900851529957670964) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7852679221) (lf 9002839867066505691184) (lf 7852679221) (lf 7852679221))) (node (node (lf 46730922074131) (lf 954849988058832926) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 12080021532) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 114358336749576) (lf 974937) (lf 974937)) (lf 17114783935)) (node (node (lf 2080612379) (lf 1008913531129298998) (lf 2080612379) (lf 2080612379)) (node (lf 69823216672799) (lf 7600869293167915466782) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556802128) (lf 127552879132686) (lf 193520556802128) (lf 193520556802128)) (lf 3326245))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880969) (lf 7600878292670588829712) (lf 15637880969) (lf 15637880969)) (node (lf 8560226109437932765320) (lf 112163071557696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893005) (lf 1949806) (lf 893005) (lf 893005))) (node (node (lf 113809185431691) (lf 878296495538143256) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816485367955) (lf 8264952076524132401176) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523156041) (lf 9371846809433940754486) (lf 44535523156041) (lf 44535523156041)) (node (lf 974963) (lf 114361155321906) (lf 974963) (lf 974963))) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 1008905279020367900) (lf 31339772813337) (lf 31339772813337)) (node (lf 729173) (lf 6051171644292049518604) (lf 729173) (lf 729173)) (lf 3326211)) (node (node (lf 1279072873654468628) (lf 954873085252239432) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356228145) (lf 8264979101420431556638) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 129751902421006) (lf 1925315) (lf 1925315)) (lf 3277107))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288046537603203086) (lf 1144026468625399884) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 175926222979120) (lf 7600959365160463040542) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876069) (lf 8781587005880947834894) (lf 1876069) (lf 1876069))) (node (node (lf 13490004103) (lf 3539297) (lf 13490004103) (lf 13490004103)) (node (lf 1044936280432230536) (lf 7527109330774125920272) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302231115) (lf 112163608428616) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 134153572876356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 819738698689306648) (lf 113810124955783) (lf 113810124955783)) (node (lf 6863008549520194945170) (lf 7527091320773662916632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465225) (lf 8265096208204882935862) (lf 5436465225) (lf 5436465225)) (node (lf 17114783987) (lf 127555697705016) (lf 17114783987) (lf 17114783987))) (node (node (lf 954846693886673028) (lf 12886237248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542169) (lf 918834384642424860) (lf 35737953542169) (lf 35737953542169)) (node (lf 729161) (lf 81373255860236) (lf 729161) (lf 729161)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 7822104113566684741648) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 139649520484396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 9002839851673342902292) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 864774695634042904) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 7084369478396991160372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983758) (lf 8707664933691781955620) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389073414974177288) (lf 1597468) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716797751741530132) (lf 8265006119719660945432) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085573325) (lf 7527172407557188288576) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 134154378182736) (lf 1007723) (lf 1007723))) (node (node (lf 10671546515) (lf 819754091852234787) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 1144024264971190300) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558312547454107674) (lf 7674584201973245181964) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 7600770206279531741200) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893181639) (lf 7822347323339725979692) (lf 13893181639) (lf 13893181639)) (node (lf 860263) (lf 96768432144426) (lf 860263) (lf 860263))) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 792728653582860428) (lf 7822131139562495524888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 7822284277342989189172) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679219) (lf 101166478721066) (lf 7852679219) (lf 7852679219))) (node (node (lf 936845489248239752) (lf 116561319460892) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1098977826827436180) (lf 819741997224149020) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544308438262711230532) (lf 76974940848136) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 208914994790492)) (node (node (lf 84122774184073) (lf 1008905283517022260) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 109961766567966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761933) (lf 127552744914956) (lf 761933) (lf 761933)) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (node (lf 12416508041) (lf 139647641436176) (lf 12416508041) (lf 12416508041)) (node (lf 99135754527527676485877768) (lf 116560447045686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 1507384) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 837748699420712976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 113259898847256) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 7600896327959819272246) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 130853695766576) (lf 7852433461) (lf 7852433461))) (node (node (lf 46730922074117) (lf 11543273516) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802505322675) (lf 13690830876) (lf 135802505322675) (lf 135802505322675)) (node (lf 1540295949652901910) (lf 7231862342004387381256) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 2080960)) (node (node (lf 2080595979) (lf 927843788759089210) (lf 2080595979) (lf 2080595979)) (node (lf 106115691372703) (lf 7084369466302363254814) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 7231862345302922264590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 10551816850382935736334) (lf 1144030866671910996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115624272048) (lf 7822347315643144585246) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852630117) (lf 1212436) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778629) (lf 3309923) (lf 10268778629) (lf 10268778629)) (node (lf 102815948431499) (lf 9371783738148436525072) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893214411) (lf 139651399532616) (lf 13893214411) (lf 13893214411)) (node (lf 130307833036972) (lf 129757942218856) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 927828394321764490) (lf 878307490654584856) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8929061901273685835922) (lf 9371765728147973521432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465169) (lf 7527136375461634375738) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 8707908139066776682552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 1144014369366392860) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368585) (lf 96766418878476) (lf 14564368585) (lf 14564368585)) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 810727101253779472) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 7600869300864496861228) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 134150351650836) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 954846689523630104) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 7822239241346715402292) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 114360215797796) (lf 7449944145) (lf 7449944145))) (node (node (lf 79724190736521) (lf 107214463729692) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 7822320290746845429784) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085573265) (lf 7600977402648716738632) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114816755) (lf 130857722298476) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282159239) (lf 837768497676632116) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 954876376337989660) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 91268860657676) (lf 2056395) (lf 2056395)) (lf 3375385))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 1324114368157466630) (lf 6715389541134645952528) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13893165191) (lf 105565196386356) (lf 13893165191) (lf 13893165191)) (node (lf 860233) (lf 1441840) (lf 860233) (lf 860233))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 6641602569237720039448) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 7600959377255090946100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 127554758180906) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 819741997224189982) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 927828389891653660) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 78074452492296) (lf 134704470204565) (lf 134704470204565)) (lf 1720444884832075838)) (node (node (lf 828746454143238280) (lf 878304194132918326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956091) (lf 123155906297886) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 8707908114877520871436) (lf 15101305037) (lf 15101305037)) (lf 3490079))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637815461) (lf 7527082309176361648144) (lf 15637815461) (lf 15637815461)) (node (lf 128106595147913) (lf 109963645616186) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 129754720993336) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 878307490117713936) (lf 1171471) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 6715425574329711493144) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532684431) (lf 7379562420672666271798) (lf 131405532684431) (lf 131405532684431)) (node (lf 134706416615636) (lf 8781587024572645507120) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 17046683676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 101164197019656) (lf 2023623) (lf 2023623)) (lf 3162371)) (node (node (lf 12550660251) (lf 1144021520219095098) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866551) (lf 7822239229252087496734) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 93468018163726) (lf 1876163) (lf 1876163)) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 87421510402190) (lf 6346364587667236257808) (lf 87421510402190) (lf 87421510402190)) (node (lf 1614019) (lf 100067101294636) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 90169885884436) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490069641) (lf 3408241) (lf 13490069641) (lf 13490069641)) (node (lf 1053936882281627786) (lf 9371846788543219826704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 139651667968076) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 134156257230956) (lf 8523735119) (lf 8523735119))) (node (node (lf 9346855575561) (lf 1008889885857439768) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 7600896311467144855576) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223437) (lf 7822320309438543102010) (lf 6510223437) (lf 6510223437)) (node (lf 7852466233) (lf 129755123646526) (lf 7852466233) (lf 7852466233))) (node (node (lf 3691192343) (lf 14227767363) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 954865381221548060) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564270233) (lf 129751768203276) (lf 14564270233) (lf 14564270233)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 927820693310242832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 7527091331768779194412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 86871619387416) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 7379535397975390371892) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726385) (lf 7674728330355460833316) (lf 7315726385) (lf 7315726385))) (node (node (lf 114910844559503) (lf 107215269134364) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973625493) (lf 9371864807339775852568) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 8265069196502723313736) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846250171) (lf 8707908152260916215888) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301641) (lf 878307492533633076) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001528610987) (lf 6715389548831227346974) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 8707628891700623392780) (lf 1810525) (lf 1810525)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3408207) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 98965710602256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 116560312827956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 130853695766576) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787531) (lf 107212047613968) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 7527046284777389129752) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 9371864822732938641460) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 8560118009296671146032) (lf 2007157) (lf 2007157))) (node (node (lf 801725406134829203) (lf 837759151492251678) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 93696104703966975552176150) (lf 11543085084) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098997070629994644) (lf 8781289765007005958152) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17114816751)) (node (node (lf 972878684850667656) (lf 918841538581725238) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576148511) (lf 7084360459103108497438) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401323098192) (lf 96766553096206) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227941))) (node (node (node (lf 9740205143286557491204) (lf 3490139) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 6863008529720864587792) (lf 12416589961) (lf 12416589961)) (node (lf 128106595131529) (lf 123157785346106) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 1704016) (lf 7315742797) (lf 7315742797))) (node (node (lf 43432789794823) (lf 1144021517400522768) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816619602099) (lf 7527082313574408159256) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071971074416623758) (lf 7600959378354602573878) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1103514964915290292) (lf 101167015591986) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 918833285130780700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 130851011411976) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 15944730714125) (lf 954870336271843392) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287689398) (lf 7379535385880762466334) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1892547) (lf 107761669537806) (lf 1892547) (lf 1892547)) (lf 3162419)))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 6862873421732043227152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 9002803822876323872788) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 10200776728) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 123159530176596) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017663206) (lf 8707628904894762926116) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 26939175837705) (lf 1144021517937393688) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 7379562404179991855128) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 9371864826031473524794) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693418338057388088) (lf 130855037943876) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10268893331) (lf 15033172035) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 918844280247222300) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 6272631652368769122316) (lf 761883) (lf 761883)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 6715326490739862650896) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 7527109346167288709164) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 130852890460196) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3441021) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125901) (lf 7084261376612771282968) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960662733) (lf 9371783757939645825076) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657385143260282928) (lf 6789194546121779052586) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 792713258540826760) (lf 112163272884252) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 828761849185206420) (lf 9371900836136794882072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008921229322158224) (lf 9371873843126332932172) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 208915397509228) (lf 8781713156148537688168) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10330573028832560988180) (lf 918841538447507508) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998078634) (lf 98966650126366) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321693) (lf 101164465455116) (lf 6510321693) (lf 6510321693)) (lf 3440925))) (node (node (node (lf 11208302727) (lf 3539279) (lf 11208302727) (lf 11208302727)) (node (lf 15637733541) (lf 109960827043856) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 105565330604086) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 104465550524466) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552868493) (lf 810737552788455440) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 102264782405656) (lf 11879686289) (lf 11879686289)) (node (lf 12322920481182758551566) (lf 9371954894725486215220) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958565) (lf 107763951239216) (lf 958565) (lf 958565))) (node (node (lf 46731190509587) (lf 954870333990141982) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669491) (lf 12214255644) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 129751499767816) (lf 729111) (lf 729111)) (lf 17114718399)) (node (node (lf 1946378259) (lf 1144014371850010678) (lf 1946378259) (lf 1946378259)) (node (lf 11732696719620923899934) (lf 7822230222052832739358) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 193520556769360) (lf 130851414065166) (lf 193520556769360) (lf 193520556769360)) (lf 3162407))) (node (node (node (lf 9731907719) (lf 3440993) (lf 9731907719) (lf 9731907719)) (node (lf 828759099600830600) (lf 7822239221555506102288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262138234951729288) (lf 113262583201856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 892973) (lf 1998964) (lf 892973) (lf 892973))) (node (node (lf 87420906365063) (lf 10939990040) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213615283) (lf 9371756720948718764056) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412365) (lf 7600977392753112088630) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040503) (lf 127555295051826) (lf 1040503) (lf 1040503))) (node (node (lf 117108257235077) (lf 12214362166) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 1144013269854748700) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 6124958620587021942796) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 1279072873654468620) (lf 1008916280780783688) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047669808) (lf 9371783745845017919518) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 130851414065166) (lf 1925283) (lf 1925283)) (lf 3309875))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 1288063580369010710) (lf 1008919579315667022) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953575609) (lf 7822320294045380313118) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 8781695092272004923406) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3162467) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936280432214152) (lf 7600896307069098344464) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7181279307) (lf 113263120072776) (lf 7181279307) (lf 7181279307)) (node (lf 130307833233612) (lf 127557308317776) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 711647915559436422) (lf 819738699561877528) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929061901273753084066) (lf 7600878297068635340824) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523123217) (lf 9371900852629469298742) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880247) (lf 129754720993336) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813074) (lf 13087801408) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543157) (lf 927841584031383580) (lf 4362543157) (lf 4362543157)) (node (lf 5973286937) (lf 81373255860236) (lf 5973286937) (lf 5973286937)) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 9371630615761105649680) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 6862999537914772619308) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 104463537258516) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 900803493189877784) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827885064449117683724) (lf 7379517383576880857140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976937) (lf 101166076067876) (lf 7449976937) (lf 7449976937))) (node (node (lf 10035389090457605750796) (lf 98959536447516) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363716797751741415444) (lf 9371810764144247308312) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912858316945) (lf 7600959383852160712768) (lf 114912858316945) (lf 114912858316945)) (node (lf 1007675) (lf 129757942218856) (lf 1007675) (lf 1007675))) (node (node (lf 12282159251) (lf 819754099167117364) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 927853678659469340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 8560027917512914272268) (lf 1810635) (lf 1810635)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 9371657637358869921808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 9371900847131911159852) (lf 15503794375) (lf 15503794375)) (node (lf 7047274569) (lf 1392682) (lf 7047274569) (lf 7047274569))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 8264852997332330070040) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629901) (lf 8265006135112823734324) (lf 130306960629901) (lf 130306960629901)) (node (lf 13651140118578579005490) (lf 104465013653546) (lf 13651140118578579005490) (lf 13651140118578579005490))) (node (node (lf 1204243) (lf 123158389325852) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 837756396002066460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12544200349672429617172) (lf 6051162634893771505672) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2089087)) (node (node (lf 101715094462613) (lf 1008913530995081268) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 112160789856286) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 129751768203276) (lf 6241755165) (lf 6241755165)) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 6715425569931664982032) (lf 15637733513) (lf 15637733513)) (node (lf 99135754527527676485861384) (lf 123157516910646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 104465953177656) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 837759150552727568) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439284441139) (lf 116558433779736) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 7822257256844736544822) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852433461) (lf 134152230699056) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 13825064988) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 8781388844198808289288) (lf 1777863) (lf 1777863)) (lf 17047486656)) (node (node (lf 3959676955) (lf 954870335869190202) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117047) (lf 7379517371482252951582) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 7674584203072756809742) (lf 1892581) (lf 1892581)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 87421577519247) (lf 1144037463741677664) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 8265096195010743402526) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 127553281785876) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (node (lf 129205167038635) (lf 7527172381168909221904) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 113263388508236) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 130857453863016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927828394321764486) (lf 900827138058944536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482805) (lf 7084387477402337886232) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144050111280365750) (lf 9003056044246666379320) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1677910035) (lf 13826023502) (lf 1677910035) (lf 1677910035)) (node (lf 12416639157) (lf 900822184887795740) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 1146892) (lf 14564368537) (lf 14564368537)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 819734300642738192) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9371756731943835041836) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 9002866873271107174420) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 1008889885857382424) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 8264961099116549947444) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944113) (lf 127554355527716) (lf 7449944113) (lf 7449944113))) (node (node (lf 97316511015053) (lf 100066497314844) (lf 97316511015053) (lf 97316511015053)) (node (lf 99517816152213) (lf 8265042148516679974936) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114816747) (lf 134156257230956) (lf 17114816747) (lf 17114816747))) (node (node (lf 6715326495144419672198) (lf 837768491234181172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276699) (lf 1008922871206674460) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 6494019602851450667020) (lf 1663131) (lf 1663131)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 6862963493724590800912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 109963242962996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 114361021104176) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 6715389545532692463640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 7822320306140008218676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 129753781469226) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 819744752982736926) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 954849988058529820) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269854716100) (lf 6051171642093026263048) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1720444884563640382)) (node (node (lf 972861642219094152) (lf 878307492667850806) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211743) (lf 139648580960286) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 9003074034455920082956) (lf 14832804045) (lf 14832804045)) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416491657) (lf 7600869285471334072336) (lf 12416491657) (lf 12416491657)) (node (lf 119311039013061) (lf 112162668904506) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 134152767569976) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204103) (lf 900827137522073616) (lf 17043571204103) (lf 17043571204103)) (node (lf 92487031319406406334308386) (lf 6862999526919656341528) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416656582) (lf 7527136373262611120182) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 134706416615604) (lf 8707908134668730171440) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83417800140907063963435012) (lf 954870334929666092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 819754091852234780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 107761266884616) (lf 1630359) (lf 1630359)) (lf 3227907)) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 8264961087021922041886) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876131) (lf 8781415869095107444750) (lf 1876131) (lf 1876131)) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 104464276209814) (lf 83572547584016) (lf 104464276209814) (lf 104464276209814)) (node (lf 1630403) (lf 102266124582956) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9002758786880050085908) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490135177) (lf 3441009) (lf 13490135177) (lf 13490135177)) (node (lf 8633913990596238000266) (lf 9371864802941729341456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 116562057658446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485263) (lf 134156391448686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854093) (lf 1008889885857701912) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 7822257240352062128152) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 9371846811632964010042) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693418338862825560) (lf 134153170223166) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 2080563219) (lf 14228676692) (lf 2080563219) (lf 2080563219)) (node (lf 12416639129) (lf 1008908577555300380) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627771322520) (lf 130851279847436) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3375377))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 954842291477118992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 7600878308063751618604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1343524) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 6641539518842936737816) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 7527109350565335220276) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315529777) (lf 8781532974780047196196) (lf 7315529777) (lf 7315529777))) (node (node (lf 114908697043081) (lf 109962102112284) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 7822347312344609701912) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229322191048) (lf 8265096218100487585864) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144052310303654074) (lf 8781695128555888640080) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 31337759285257) (lf 900818886352863267) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 6862963501421172195358) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 6789194529629104635916) (lf 6510321749) (lf 6510321749)) (lf 3522841))) (node (node (node (lf 4764852231) (lf 3440975) (lf 4764852231) (lf 4764852231)) (node (lf 11879637157) (lf 100065222246416) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 134152230699056) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835723) (lf 711647908310794256) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 7822194189957278826520) (lf 4362477585) (lf 4362477585)) (node (lf 61028331806735) (lf 9371873829932193398836) (lf 61028331806735) (lf 61028331806735)) (node (lf 958579) (lf 8707691961886615994416) (lf 958579) (lf 958579))) (node (node (lf 1220629) (lf 918841536971112478) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 810742494416699420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 96766150443016) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17114816703)) (node (node (lf 972878684850651272) (lf 927841589735833654) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823216705591) (lf 7379508364282998194206) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401323098192) (lf 1163278) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260709))) (node (node (node (lf 9740205143287027277830) (lf 3318163) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637881009) (lf 7379517363785671557136) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443769540) (lf 139650460008506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893029) (lf 1900648) (lf 893029) (lf 893029))) (node (node (lf 9961593089371192508422) (lf 107212584484888) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 100617462112403) (lf 7600869289869380583448) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071970524325265550) (lf 7822320307239519846454) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 134705476960436) (lf 8707691962986127622194) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 927840484519739420) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 134149546344456) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 1279038238836817932) (lf 1144021520621748288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196298398) (lf 7527109338470707314718) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892515) (lf 114358739402766) (lf 1892515) (lf 1892515)) (lf 3195187)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 7379382255796850196496) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 113261241024556) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 97866467393556) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 810731499300290584) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877774) (lf 96768029491236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 44531361882121) (lf 107212987154460) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 7527136356769936703512) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 7822347331036307374138) (lf 5436416017) (lf 5436416017)) (node (lf 1693417238545760312) (lf 127557308317776) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671562903) (lf 15033983072) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 927851479636181020) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 6493992581253686394892) (lf 1007691) (lf 1007691)) (lf 3490065))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 6862900443329807499280) (lf 15369347237) (lf 15369347237)) (node (lf 5302198343) (lf 7527172396562072010796) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217674763) (lf 3473789) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304007577765) (lf 7379409281792660979736) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 7379562419573154644020) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385142991847472) (lf 96768432144426) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7674638247921714299016) (lf 116553869975580) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098979476296319140) (lf 9371954879332323426328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008921229187940496) (lf 9371900865823608832078) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 208915397509212)) (node (node (lf 84628054252196339615170568) (lf 927840490224205876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998078618) (lf 100066161770526) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 8707691942095406694412) (lf 6241820749) (lf 6241820749)) (lf 3473693))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 12416589991) (lf 112159850332176) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 109963377180726) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 114361155321906) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 878300893047848976) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 105563317338136) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920481182758518798) (lf 7084387493895012302902) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 958549) (lf 114361021104176) (lf 958549) (lf 958549))) (node (node (lf 15944596496389) (lf 1008913529518686238) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802505339063) (lf 12482723868) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 134149546344456) (lf 974919) (lf 974919)) (lf 1148555360443678910)) (node (node (lf 1946378251) (lf 878307492936286266) (lf 1946378251) (lf 1946378251)) (node (lf 106115691405495) (lf 8264952079822667284510) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305041) (lf 134149948997646) (lf 15101305041) (lf 15101305041)) (lf 3211559))) (node (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936280432230564) (lf 8264961079325340647440) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8560262142083443769480) (lf 116561118134336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 114361960628286) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431687) (lf 13087473688) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816619585683) (lf 6863008534118911098904) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 7822338321638029361206) (lf 5436465229) (lf 5436465229)) (node (lf 974951) (lf 129754318340146) (lf 974951) (lf 974951))) (node (node (lf 117110136316053) (lf 13087719478) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558553) (lf 837769590141796380) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 78074720927756) (lf 6510288969) (lf 6510288969)) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 7527136360068471586846) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 134149948997646) (lf 1990851) (lf 1990851)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p36226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef2877c64d21db19ec79350eb87de3d7a874c17f0aa5439e2c290e58c9a1c722eac57f0a361752871c1011ef943867a38022a1bf157c23250dd8e4641ea848c16103f5409e0ed872307b207ec8139090a1b70f9486c8059043543661f29097204607a40114f6f8e463dbc7a750d78afe14742eb50d58ae2434e1f08f5ea1a316f483b50cfa0ee064444282070f9f20ac3e750cd9cca39f418f8e36a197173429985e2901722ac40550c98b7a160c83b81bd218f21f43d8c8ab0f613dbe7b7907aa18b40d410350c3917622e43a0507387a241cc83f5031a0622312857c81f07f942662de90ae8f8b42643e250c189ce1a7a85fc72f0e5a180a413c03f0306006407447cd8f9a209c20050bd8e620fbc3af50bb820213c285cc5cf0aa542de213854ea16b066c83450b38c2e1a22440c883110142c60a88304a15f160c845d08b0bb142b60f081faa15707ec854c7bb0f5d40ae0ed81912056081a853cf75037942960c89068a147058c82450a185ea0eea84fc7270e7d42761738ef8a1370dec1a95099918e21e284bc3e5212b06ac10b50938bb221e446390918f8a23147bf508f91061f040fd508d83d603e410a504d8afa4132407c82b101d422e1ff90899102209e4418826a09f413c430508790f2421646388c4a1070bd41b75081822a07e283fc70307a21d2a83ec1ed1ebe0efc0d281ab061141ee38183db0e9541e61f581ab1ebd41de2c185d8a0eb1d2c839c8c5118e207c1ff507183ce1c9c0cd82e707aa0e9c40988bb0f8e081a837c44508fd41b645d88b8a0d73e442a450698796079c1035067917a218c2a4506590f63d4a831c8671106230439f506188ce417e430905d917620f282dcf851ea5218e4558862a0b315dc82bc5491f223d4a82ac723205a414e3a590519172413e45d88c8a09b15240de886111761eba7bfcf7f040d412e43088bb0f8d41262a4886311561ef40fd50478e7e17647c2cf85117141160d181d0a08703c409450418daa1cfa81fc8830f9940f67c381fa8f7722ec3dd503b8e3640e64408883115d40de1e78f61206b0ffc819c7c52063231c40f502f83461c2c1b7502d8e461cfa815c1fb20531f14813c8c70f7140960cf8f5ea04707ac10b4235806e08d2810c5cf084e154280fc38b0b12070280ec0a71f8d406e0288fbb02361f7603987dd11661e1280cc6410c7e15ca80bc66b0d3940562fc85fd02a60c2a809c03f01d1404645787b591061ed2807c7b70fa13fbe31c8feea01b12d416240eb816216ca073c0e7001203aa805c6650525401e1169006a0131894377500782a20ccc7e550058b96154a801c0ad05294006116832d0d9a0c22419c87710653ffe3f087d0896b12d426385b29ffb0ad414b4ffb8892008a7fcc3cb07922f427fbc09d022e03327fac58d0ae519a602386689fe7197c3444ff183e207bc0114fef80c609527f6c15103051e3e45a878e8edb1db40024feb83de0efa7f4c6230d113f9e33685b288771054262843a9fcb103c309854308493f8e26184b30b651fd63d287b791661fd23c1c7830f6d1fe63fc88a30fd53f8620a843a911f01a42b947e191661f723b8c7710fc11df62f2877d111d3f7e20b806509da18ec2274fdd8d0e3f6e33086630b653f6632f869c9faf06b41b94fd58d9a1bba7e9c7df0fd322d43f44fd18cca0a523fdc14905d91dd63ba87fa8fcf1f9c3c64fcf882a012431484368f571054024862908711de60b887790f551f9e45987e69f9b199434547f78fbe22d43fb44d38ad60dca266c4d30b4e13323c9c8770f253f2e366830a8fab228c3ea46118c2200cc11c488b8ee2222c2f24fc9815a3f1e33582948d23172c2c585e28d1b1a342f486909f8b231c3e24fc38c663d9a087c61b0ca504360868011021d3f0636683310de53efe3708cca9f7b14443268f349f770144317824c9f730a1413e861d0ca53ede05985b29f6b1b3430c86ec9f6702ac05785b2908302b433282988d4b197c3524781880622a445588228eff22b4457877f0f0221043da84650ac206fa7d8c8ad1f5f226c4204fad8b2214d42f14fab8c9a2afa7d4c64d17ad3e9e2c585729f4b14947d1c48d09e13e8605382b501c13e7e335869e9f3b19b414a4f9b87863e6639a87330c053e5e7b6821d090307ac011447b8902159c23d4669882a1534312843a8ccf19a433385b29f2b16540e94f938b2a07527c8c87b1f1f22ec4304f8d8b86151c0fc886311561ef27c5c5bd03f23e262eb8f878f763e1645d887a9f071214252485b8f02216a7c0c39d02fe074a7bfc5630e953df6222848d0a4613c227ac44509e93dee222852909e13de61f18bce9eef1cc4368830a8d4719ac14c46a18d4617c43504f758f8a231c3d64f7383ce1cac1048f718e963dbe3e68883119d0ef60f083a683af19bc2d941cd83ae15ac0e643bb877a16c41dd4f6d834a07a410e4f6b847e194413f4f698d2e042a7b3c6190ca53d961c383fe9ec70b5c28c80c5024d3d860ed8f589ebf07b410b4f5d85ce0d4a7adc58907061c6a7acc3cf1e9d3d5e35686a91e4d3d5604881ce9ea715dc2db85d89ea3085c0f481829e9f066c1034f4d8b72145c2524f4b8a42160c2ee4f498b0617527a3c0a5015216ca7a2c5fd0bd201141234f4382a20c227a0c21f0469352e7a0802f0052352a7a0cda3004a359279fc03f01c5) (ReplayFast.packedGroup 6 0x170c851477f8b0e1dfa448c1e722c922360f391a2911316dc82c48878b0243d2441c5c9212121de1ec8f72846b185411a48758b9240b2439c22b201521c61158ffc8ff708943fd4611843e1842437c58f1f0120ae1f08f788497088412542f1844a0bc2177c22505dd0bce11282f285db0894176424d84420932145c2230515108620784208847103c2114425881e1092119c21f046508e610f8238846f087c11b4231843e08c240cc82b1031201641588048b4b220c2d24837910620da3cfc8830f3d1f0644187c09087220c421476f91461dba3d3c8a30f4d211e45a8846891722d4245482f916a20ba3e9c8b50fa5213e44d884e8fe3226c3f8479d91361e722b2c8ab0ac9212e45588a8900322ac4004839917620e20a5c8bb0295211645d884a8fff22ec3ff47ef91761fba363c8c70d8d20d646388449023231c408481d903a20d23bdc8770ef51e2643b87888f5322443d445e591661792221c8b308851db6459876c8f2b22cc3ca46c791421b1a2f2c8870bc921b644685e4908f22242f245a590ea1692422c8710b4920e643985a48acb21b42b2483790de1592245c84509151e8e423848a888720dc221477b9072110a0a5c7a3029500163bd80048ee71dcc002476f8ede00128aac6fd0e56079c8aa424f8c5e088412750b78b1a173c85b51f9833e085a7adc7011eb546be2ca91aea16308b48584fe5806a3f927f7c2291fdd400e1159002a03b08ac80e4841845621027e0c6271f813f2e1168fcaa3ef18f47cf4f9d84563e727bbc22d1eed1a8e11586a2848f089c1234433882a10ca21cc415087109561148254852308ac14844978832125a21ac4150869477e0528f3e886f105421b444f882e113a14cc22b05310a4e1158292852f08ac14b429584560a52185c22d06150c36116830c861308b41844305845a0c12183c22d060d3d0e1168f42a28f16448ef43eb87d6451a8fac19d039d111e2238572a3e708148f8c5a109b547be222852b08fd3d262c181c1218e3d228f6c48d099d47ae884871aa3d30fc484a51e7888a15ca8f2c32106463a9a8f1c1d103aa05dc88751e187d606ac1b750678dce419a8efc5cd0a5e178a8eec5c92159476e0ed8f6ea3b32304428c88310a1419e2e49066a3af219c460505da0ba212a833c73f02da419a8eac41b0daa153a8e9c0f901fa008a8a5c5890b92452a8cac5c9232947460cf90eaa39f15bc23f51cd8e4e411a8b2c19122c9472e0e090110e39472624691c78b9a149426451c58dfa1c8c2e486e111721cfa8e1c8a70e2d47061c8817f224d46fe0c88206a37b170c0b190aca377146c35f51b982ae154a8dbc15703a140c681883fc907f22ac41f51b590460ffa8d9c885215a1f0e41587c2a363170c0b181b9215242b28d7c19f0126073a8d6c71d114a231646388c50e9546ae81c871ca3531cac1eb87030e95469e2de872b03c20f64849d0930aba156c7b850f18e560f5c87851a5818a364a8d1c5810e560f6484950bb888a14ac85d51a18e021c7241dc8531075467e06d8022a33b03140fe519b82c2170c372904ca333058c8265197887e119289dc5c7227541262e19048a32b05b48245193863607ea8c8c7fd0eef001443b8776a2d30fb48b4518f8b7a076c867518d83e23f1e1158fc6a31706440de518983e2461e24885b2a30b055c0fd518387b63d3a8c0c1570a9145fe2ca8093028a050c05180e9008600fc23c917d8ade073a8bdc7bb0f311ece7d787b290cf220c43347a190561e828bcc0650215214e46388529fa300e407041c384563f420dcc1c30aba06e28bbd085112545d62d1859b03f545ce3d88822a2e315ec0b686e50b8615228b7c0c50a02049a8b6c829080945ae87c90891ec9226644d8898a2d30bd48af4fc98e163f2485e50ff8afa43fa8b3c19f042a07540e880f902ea443a8b2c7270dfa45528b1c191218945860b181faa2bf0e4481748b98e360db61b688b8a2bb0f2c0c883ff206641a28add06d104145662e481612122455e85481bc9f931cc41f681ed1f92451a8aac3d91ee144d62c49134a2a716242e481630dbe45462a4914fa2221c6a8a6c7232285452e0b19120a29306040bc8022a28f06ac8a2c1ed0439450e3709046a2831934232513f83c2424289ec56f0ada0dba89dc0c503f144e624685b286b30d1c1ac8344a07716047a986e5207544de2e08860a26b06f4808871aa26705b42e186e520910db645d88a686d70dac2b8836ca2631f0444188c090c31c8c37e857b0dbe2182897c5c302c60644826512d8e4e44ae370873ea253437c38b4f719ee2081a893c1a3224b163c0e851238b5216ac1df51218dbe152288fc5c90b121b7c851511da062100288dc58f217142562d59094a2330fb4841511781263e4a430c54910c2219c45d8883114e232446091158e2e1d24889c6a70e7544467c788a6a21f021c03d8022a21b1bf482a50478b0216ec823480986a60e9c40488139176204a403c8c7100d442e453871aa2134214452486b918e21ac2b250b58e0a1c243015035879e40d485a51078b4641ea414c82b10514416466885991362162881cf4d0b4207f2880c071038143fe0b181bc9edf0f6c7b750fd818a365287dc39b03993d76380837d1eb943e62c090f78b7a176287ac7010e560f5c3a590870bb13f267e483c0a1e70f241ff50f185ce)) (q (ReplayFast.packedGroup 6 0x584864537582c24dd2829c72307b2414c906539b87be0bd489148c5918a21e2832cf9122e1062e3dd9064830f062c00581869f17145c0628f8aa7331b7c38d53978c7209529cac6df0e7d4e4e0048098a72341b439f4f759eea460a9c7c161071243229c6c81d00094e2e02080e0a71302b40115387810a008a3d1c88b0f454e163be806d00094e0e3399210a4eb0f9493a537b82c64dea9c0cf5310f63e3c8a5537f8cf612a29bec5e51059463617a873126a21c2c1dd918d0ebd3fa63328fe8a6f70e0c8265379a3ba4dde7c390d0a6eb0dec0de53738daa4dc64258f5aa6df029c14a5279a4f221e261fc5170a3a30fa9b6c4190b654b1637092c4a6d7189c3765203a4064da681c8f52a6cf10fc07884dea6cb151420d84caa6c722143d08128a6c316dc2eb535f8dbe49629aec0710c9a49a29adc66f01660a52841c56b0ad20f7c84153599196441a9abc62326ab010412353538c9e1944301535185ea4d3e39883bea22b1c8c37e9114a59f03c496784dca69b1684254534b81e208129a4c87d0f6221e44038195037a07040ab806b06820a14172824906a91f6e40e87da8d2f1a6434b8602a68f07ac0818214a68b19342c286fd090a10fc34a84d9262a215a8c1c1db23054d0e3468e78a6831a543919085259a1d3407683c704354cfe0ed8206a67b11847d88716a677113c2b9521d8336487299cc8b70e7548e62a2923909553e0e2df8f832472151299bc4a9266b214446753338a8a4cc68888716a62b212c41f85650e3a11940c6837726294cbe41b88aea5ab4b54102532da2de1aac254532b8c323d9c994c5f30ddd4c9e035924090330e9c40c88c2a64b12442685323a60a4c867c385d8a63f1b2c377531d8146038298dc37d0e354c66425871aa62f1cc43af531580d60752989c1a303a94c4622284eea61f02040d081cea61b21ec912c7bb20da4892985c5cf2172154436a841b23f94c262cf84a8a60f212c41f91fca55319ec95484a2a60b076c0fd5303918222042ed5301890a20d297fc5690ae2073a97ec57103a14bee21f91a2a46b16dc2bb850f083a48d297cc0ff00454bde21c8621099d4bd60318254a5e71c4c73652f18202050a32ac65510694bbe3e285d6a5db02440e652eb8ce21342974c09103a94b9e26f811b0d7d4b9618086d2a5c7159c2b781d2a5c31c0c9145241907e212c92052df891a13da96ec6291fc140ee380903a9f6b0cf47da8346a5b715c40ea52d990b221fa96bc19f03a94b562b084daa5a7106c23e52d187aa079c7a752cf8b420812966d08510a64b2e39186950e92157c26f52c980ba09fa940c0c5250143fe0ca838321fd4b1e1f88216a58b0e2438d52c388361292960c859119a1d3a830c41d0b7e41842a352bf808610da95ed1d70e754aee26c91050e914ae67c08286a56f064407881bb256b1ec492d52b38ac63d22958c43f01e2496c957c83f08c94ab641f8462a55712a4954c59f0e754a9e0d5870b07e20dba92bc5870daa155c20d846724ae118a952c56103814a8e2d684d0a54300f404c529f816e134294ec70b07e21d7a94dc55f0e354a662549297909e1efa90ec1e724394a5602c8098a5271c8c943c6fd250d47ce07891f2a5230264947c0130305460636a9180a51b1c8c3a4528b871206f4944c5630e354a1e34a8748a50b190c23e52838992010c21c52818b8e1eec42281f90b42129293fc03f01c149f68b886e5229d49ee047842b08f149e67e29085220f441c8c15277919241b490652718b1249c293ac1ed05ea0fac939c3bf07761cd4801527187124712937c85909b949b6391926b8dfa1d22934d24720224682933c03b0131499600c8182a4c700e426552618c323d9c92fc5f30dd949760568fc6a4b71f2442b91f2a4b3491c8088f5a90b7216c46052578ac21c4c0e052558ac2118a929c6710d794946395924f8dfa1d2a926c6d5237113ae33384eb092d46861c191a0a497111427852498922132a923c19507060702922c43f09b5490e01e8434a4831b7c894c64d225148fe30f8688916b06b445a523d8322076c102523b8b7a17640ed88791f8a081291cc84f10c948de4038f5ca0d716dc372906aa46b151c7c7887b0bad48ce26c86bb2463216c44e505d88c24174251522f887e4502916c1a5004548ae37e92298e461d2a913c21503da0fd2912d1750e7d488e33d86bca44322f439f521f8c4a10da885d1110a891bde24684ee8de31bdc2f586f0a09b15f436f85c10a9241347c785632215487639583d51ee1486e380857d0dbe17047ad88a5114e21ac7c784550a8948662db86df20d741ac2eb5217834a055290ac63d04a9484e333869ea4231ddc436520f8c3610da906c5c9213d3f5e1288fd6a41707c48a45209a27a11e28fed1fd0e2d481e42591e323f6106c36a8556a40b1db43d252038dbe3d6a900c0490c52091a8ffd0390bb947f62af8460a3f7193438f51e3907e212c32684610abe1c728d1c48509b14596197825d06e143d63dd8882a1b70bd41b550d98a9e154c0c08436a147011c21b50918d2a136282cc61b0865409e2228476a017055c85c4ffd8daa1cea7c0c03b007a15427bcc1ad00be15ca7b9c6d5118f055c2aa48bb808a155245ac1a7004522ce27f867b0946136442988489157163c8f148a983564362451c1ab21b522862e490269137) (q (ReplayFast.packedGroup 6 0x5186654884b228e439c653540b8dfa1a442e58a671f5a14b4655858b2526516c46594691096439a99bc399073e38742e586910b161d8499b940b0e020ddca30946b28d2439c4529085252651b4865852d19a551b6536852514dd51ae8a3853514d951a653590cb1995502e380837715fa29cc0ca85891f5a14b4668940b19ae519e21f932ea8c319ec1cc8e1d0b96162c34893370e0217241cf83770e46516ca30852d0a52286453581950b12193438e88a7115e41b43da873b28c749340de54618e460e6470e85cb266e1c042e4839f06ee2bdc53785891f5a3334326871d2186229aa2dc7230cf6162c2e5869109f2121494988c9108a41b425191d50e754cd6242869509524cd43a4533787320e7c70e8761080e1a44a2d93371ce20f5c62c53378b9213e45778cbd0b124d7465a91470a5232dc65c80c50cf6121499b9292a8b70e4c1cc839f1c3a1d84203946128b551662c585cb28ae1b347a19458a7631c049d8545ba8c6509c0f6945b24e749cc10c54618ec20e64a309462a8cb187c3775463977a076c5de8f6f18b1518670e858b0b96102c203839f07320e4ca1390d303da06a4a2d83bb077e08ac146945f263e179c2f6823f0c4a186412a80230aa200ec140545f8b16172ca2ac54f28aa154aa2dc58b0b96516aa2ec39918ad46e68dc81bca8b74004a2b54598dde18942a854578aa6153c0a89455808e060aa29c5a90b560f02a28c6230d121a342fc8f450b9e12e43778556a89f1c8ca26c71b22121d22a25d01904a9049606285130249512629e853b288f163481054458fb608daa18c5f10ca54ffe01f80430aa1474ea1391d309014f4609e80890903509c10d8219035212029b4c08900fa008a8ccc04127a1387670e93ff073250c41bb936919b20e4c65785c10dbe06548cc8b7aa86b028c085537f8a324dfaa18d43526d238741cc839306ee1b7ca18904d02c62dba436c02720da21142dd867b0a2a1dec2518423105a179439287408ef71214243886b10da014c3bd5443895212ac243937d084550d61cc9434a883143c2dd85831e92115c4355369873238749ff839f07260ddc57d8af915da4f5c38086df26d21c6a871c5d50a2a14842848af315ea438c50c543f873e0e6456c50e3a1c62bdaa1ec1ed043150ee2b5856f08f950e67ad9437a0724342a1ace1d18a903fe22680ff09e150ce04a8478a8634da47ad542d97b213f45ed53fb8c163d047ff824ca077189423e4e1da7f60e7c9ff93d7285a40ec70e542f81da086a81dc6e50b6e059c2a48f8f114e21a43c1928a9c3b4feca16839f1c3a0e4c1bb903b15411bce2fc86f2a85b38745b4542ba3523042a14c7010fe5509e0f481a5042d415e2db9056a42f1f6c2104f5d83d2485a406c3d503363d740f3880d207e0832a12c3e10431508e0d290d2a81b1c6c1b68744a7f738749ff839f155e38749ff93fb07322ebc0b386e5281950860c8939c9c3b4feca09837707260e641cf93fb27fe102c57393d70dca170c8b8816d22a23e3c38088a710f62c2c38f85d70de21ae470e53afa2e205b417393aea83f21ec868515782c216f48ab913ea83b13f4a0dc48509b9506636a9134a4fb15ec93e5417832a06445e8541382c23832a07c6d1061148b60d4922ca1231444242843f21214ffe1cf839306ee4ffca07941315ce1b942e1816d282d43c68788813119246a2a0bc57b0ec24f048a854158af616145965413873e2a74a07d3ff0726503c1bb876116d2059c9d994118e021bf45c6540fa7fe4fec1cc81610de21b84716532fa65e1c72a06c6f11c59453e36f914ea817193466854098b8606548cc540783b646faa02c84b0e39500e33d8740a80319ec3938740a7ff0e643788c550ec20e7c1cc839306ee4ffc5b78aed19621bf48a953ff8af61d84205839f07320ddc38093ff0b821b7c391871b114a229c842906d0e921cec3558e56a7ff2bf48a98b7ca29f453c2a24f5d83363d729fec4970b6548e62df841d24714fee1cf8399030d4fe637091cc9ebb0f547ae53f78b761fca9fac5a511814fce08d8ddea14f066c8538f4ea56f10fc95b50638b821b7c8318548a7e304442968106a7df1cbc3af53afa75e0c923eac7d50f214fb63408740a7d70b1442082ce8fe71b843f953e98dc21b7c66c53e3a7c64fac9f48ebea7d70a741548db2a7d30a8c6dc53e39d3e4f8c74d53e7853a0aac76753e5854a3b8a9f1c29f1b4106be0a681aea7c301149efc627048d4f769ee8bbf07b2316a9eec3d707b62f029edc09508f54f5e2c093d6a56f01c495b53d98e9e421c2eb53d78af6162459d53d58c6e18d42b953d38b6e1522462c8c50bad4f4631182c3048d4f3e0c8819519620fa45e853cd8dfa1c0454053cb832a06f29e4c57b0dca16fc8a853c7883a151a8f5c6e10e971c8c8f5874aa78b1bf43808d06a7871c6c81c85d6a7831bf43808b0ca77f1bf43808d08a77b162442587b10e3a158c0de53bb877e3e741dd4f83883a3e0a9dcc2bd03854ede2ce859b1ee14ed616d82ce901f203c46853b38af61b7c2e09150a763065489a53af90ce200a9d6c56b042d4eae88491a88fe722e489647e98fd21fca9d4c70123d646a29d3c1e11bab17240fe4d4d9af2353408e8dd4a74b14842ed53a38b7a160499053058b7a4c129d0c5bd21f23e1c982539f812e0e5c0d18f92a73b) (ReplayFast.packedGroup 6 0x28c07149a5a1a6163465a81e11baa0474436c40b1c9904963bf945d21a221ec42287bb0b7a3efc70e839907260ddc5e8852124aa32a4062886d0a8216f4868887b10fa26944d492551952269c0ab88850f42212c95985ab2502329c03881251e9203b40c68214a503434443e87b11096160c2c685550daa1c7c38d91cd0c86158c65181c121a601aca1d49a7818a1eec4d39280a4ab434443e87b1107e212c2de85830b9e4954959815716ae06e42b180710e36329c36a90b6a4ab160c20d8427194e01c492a8f48a567160c2a885570b1a1b54653871b00e24aca4d3c7b116ae07e49de81b9031e064c0ef860900de01c44d351ef814e038a881c0c50b7a1b542aa886d8836440a303c6070c5e21b2863c5830a3a01c42ee90c7248d478e1cc84111459269e9c6842288af160c86885d90bba28b42dc851d16ea40845b944318452089c140441188221d1c170877f28ba160c70e839907260ddc218818d0ac60654a0b93cf042e086c4d589a716de16ac2d8810101fa474c8688709011221f4425871b0e3a1b543218281287e110e0228556886310c4208839307323efc22183e90efe51742c18e1d06ee1c044d589a716de474c86890c910fa055c4258457194e193438f86d50a36478c903841b0c5b16ac9d6855488af02242c6842b0aa215542d586d5042e1c7c321943a88871c045e844318efe51742c18fbf1c3a0e641bb862d08622d0c2de943921a2432443c887b10fa055c422884b0f621c74923806b1f5216349d886430daa173c2218bd90aaa106ca208bd723de2f6ca1684850cf6128a221c58d1f5110c6316841105c21dfca2e8e1d073e0e641c983e9284e110c2b5856f0ae206a421884572036518c04494370502095438485e7263e154c023854ea86f0114024855088af15ac2b78571086206a420883e90efe38741cc85a90b56173c3af82190202115c9e8897323a54f462fa85fb0d3d115e1c9870905c20224a1f8457287614da218c41107d21dfca2e85831c3a0ddc32184310b5216ac2da875f043218cc080869f0bd217f42fd865323a649ec27c91aba356175a218c41107d2509c3bf945d1c3a0e7c1cc901b28c64f4430c84310a9d4f4670e800f07d20b841cc9437008e00fc2a793d10dde4c7c08085f30bf21a7c3af54378aa61544377842b0be6194a80dc5ef001a18040c186ef0aa5110e20883e90c5a0b843bf945d0b0638741cf839906ee085c2d594510c8609ec2219463125250dc38e444387d2086c080901b06ee51a40ab8442a8df18cc32985e90d3d51a61f482170b6216ac2ab85510ad216347e1875ea8a30e4c20883e9042e16c410d80fd0e1204042d785ab05c21dfca2e8e1d073e0e644b99463011250fc22b82810262011411e85510b1a14dca2884d0a8c7509c8e98183082a24b42ab86d528711c2612a87090c7a1d7aa1fc2e11c3a022480dc42f008610ac29b81448c5b1044170877f28ba160c7df8e1d07320e4c1bb89ab134e2f445b783e921a243248e9887d02ae001c044884b0e361c7436a86432036085c2d585b10aa6155c2b480490c59406e003856b0ae215542a980490b5218b614092150ebd10461cc83930822312222bc089050201040a244118efe51742c1839906ee50fc22b8411248e1ec480d4457832a110e8648b5a8823044c5ad80270e0206542c1837721a221e443e908510961c742b284110c5a014c22b80730f0a4a4c221543f873231629dbc19b0e0216041ed93b724f349e42ec501b90fa43445ad4fbf87260e64624840b080e1dfca2e85811c3a0e641bb8701033650fc8ff8e4d28d23efc2c690210b76176443c887b10fa201c422884b0f624ec4a368f5b23422d5c0e086d50c92191435c86b502ae009c2aa841b2036128c20986d70ef5406e0cd946d25a232dc5ba912303b60b94102901b06a93efe380946923fe066c2c08541137226dc2dd85d910f221ec43e884b0f623d6c8d08b5703821b5436e86d70c8a055c035886d1f7e2dcc2e781db0aae0814076811b14d6050c25d813ca763212c3d89462a3ff160428d91ff21c940862c690b720421b540ab93b0a8db08841128354a8d719f433d8c2aa8d316043e48fc5109621e438e86b90bb94cde99b87c88f671624326807103821ecc2335337887e15928dcc43f01e2496a5abc58903791dfe1cc8761266e2df470e869106ee0e641cf876107261dfc8dc85290a4a14b452a8b5715ea332ca05c58926b92d5e33d85c50e463874348837707320e7c2e5858b0ec24cdc1c9877f237214a429284f92816229c422906d0e761b542a7855308363f3c02384ab086e02dc0638621276a2d5aa05c70321ce2dca8dcc58b0b9651a48dc91472816232c42587b128da51ac57b546d8b16172ca0588cb0f62212ca2d8af528d70654a31c58928c63d6aa2dc5c528b551a638190e7114a4214a0554618b3e1362a05d29318a546e6381858b0b962bcc66681950b121a54949944f11961b543d891b88eff2bb465886fd0efe32ac949946911961714a30477f8b12162c2e5869109f214b42948a67194e01c432690e70efe22b40ab8faf0aa2106c23353379c3a172c3b0869109f20e7c1cc839306ee4cdc5768cb10b921bf4391940b28d232ac29285291952329c33d80710c9a439c3bf88a7115a22bc0ab906d1f5e1ed492b873aa8d31bf4949945b1196)))) (q (q (ReplayFast.packedGroup 6 0x526e190949aa7cb0a749f2527b8b1a49ea9a8c3ed26a146862c491a0a48f1624923448b8826122a83fc72320fd06be02d81aea8f3029ca3c54158b125052a8dc0ad0521420e1c69082a58f06ac9634235843e08d2367c6cf0bf217cc34f86d10ebd54660cf90d2a98f162ca6353e186764f82a8bc72b079a493aa8ac2e507560a241655513872a068c7545511870240daa87c57b2a0d537634a94610e994c8e0b69322a1271c8c1e99092902f0e9c40b8813207e2324a6e550d8f9a0822a66c2f504860904a66550b8e4e079c41a44eb8b6602bc27551198e164462a84c1a3012e21ba459c4850b8a22caa5dd4bb068d36fe28b84ab1b7e1fa2a83d1330b46419aa82c1ed0429540e0cf81d5211a443a991c5b70aee4c8aa80c6e10dbe270a831c57720c553fe33d867d12d953f61cd840ca9f72324836873aa66b13fc99a54f9919241b481651c7882a10648e354f7878e1032a7ac58b0b96153aa74c4190bf6105c2fa852d29d153ce20a84190b9a14cc26454f1882a105c2c88535286553be2988db6a9db10542ff85ed0b1e15442a7817f0ddd53ae8eb873ca9bf1b7ca6441c5838a15ca79bc09729bd3cd679a8ee90d563cdaa74c69d09dd539e34e84f6a9cb193448754e38d2a268aa70c70106fa50fe2dc943ea9bf105420b859508f9518ea318ecaa9bb079c7bfc3d91efd536e1d985b2a9b351f416354d7882e535638594d49b7f213c43f4db7882a105c049859508f136c66db8dbf054236c2a6ac1a30ae5534e0d58372a9a308ec16d828690e3029c43854cf87162d5aa66c36b04a2094c7f88f99077d532e11d833e892b03ec24a84f0a993170495e8548a447146491154c78b961542a62c0070305226e2be889a8e8b0b54a62473d8e7a166c3a254c58cfa1af2a5fd4bf183d48662c09218a987434484391a8a983176c3e28208a97f03c452453ab8b124eac8d054bd868e187ca5dc33d0d9a1bb221dc0430c4210ea9dcc32f077d3eee05393b8844308847dd54b984c20dcaa5bc0a7052152d636282f28f4f1e9c3f554b383ce46faa58c7890fb152be32b828aa39706448e554ad8d2a2d9aa55c329077d22365a08b6d111a2d7a3a1c611201e1fea32dc65b0cba4fd43a1521d8e064872066c7d5019918c60288630a953044c08654a78226038a02ac0550c6152961c881d48c6318c412654a38d06180aa50c0550c5e0932a4fc0ad0d4552760ed85bd03f14d862c085dc8fd315dc9b042d98fd20b62a4dc31d1d6506be0e281aea93301a403184f0a92f199415b9002a183197c31e90c0a92b00bc7a047e98fd20a2a77bc59321953aa62c981d09d4b3aa418e83131d493aa675483171ded524e28a94929a5f13fc2828d2ea927142428d8d2ca923197c34352398af248e2a47c57f0a06175aa46c14f0156008aa45c57f0bb952260318708a90f318c8d48c70a90b06ac1f2821aa90716143269306a903163c043817d039d422e2de908aa8ff15fc28d88c49dc736e474f82af1dc551f61498299014e0b3a23ac03d0c3611d421b468b8cca188c15d868aa8f73a4c72a86b51d1d51e615c804101d124e63268938a14f0e0c853544d8dfa5132a3bc299058951d62288652a8e7003400d80e0a8e33b34757829d1dc151a600c8308a8c73ab41518dc2a5eb0d1c0a8830c9b67518c97a8db3054a368297ac2a725e9518e6e38eb105463b3aa2ec00900320612a28c00700260612a1fc5810a2a4f0aa16c9cb139a42d25acca4f16b2031461e4a0783e616ca00ac015002e42d24fec9fd0a0a281aa0bc7a111094f3e9e780cb01862a12402c6e510094f3e51880c717214e3606580c314f14bd61578e9aa567045c0909281a5de0812939c3d5177949567a3927ea3c73e1c0fe503da07a1762402d17102da21a44028326a2af19ac1495103811a438e04080229c73399c1888e38a18f160c8ab4803864a423c4014fbf803206227a4cf4727fe03826eacdd507060df456c4dd595b60e24624492b8af644ca493c1010d3d1e9601f81888eff171c06581fe840318f497a41f783ee167410046078c6a1c3a22bc1ed24e5104623b827b08f1049687185d680c30e641cf806115b101b626e85990bad01866ea8415024a1dfca2e85831f7e38742a0839907260ddc2088b43125224ac4938a2d16de431c380819508ae2dcc43c887b10fa1634810842b100e212c3d893b116ea3d6c8d09247037a16ac037806d0dae181c1aa835702920f1c0b994270432085c3d280610eda026c0114dd5824a1dfca2e85831c3a0e641c983771baa044c5b790c7032a115c5b9887d0b1a212c3d88f5b1ee606f26eac12523c526a62dc85d6934b0fa48e9412588220e640928a54820704140818022824b1dfca2e858306ee434443e87b1024a06540e080712192055c43d87bb1f7e38741cc94390daa37544d485550ad626926ead4390b06434443e87b1032a070403890c902ae21ec42287bb17ae1634810910317b126a63bf945d024a50e436a8377032a43240ab858321a221f43d881c11c3a0e644d4856b2172375406180c5023a30ac16d8e4c9bab1dfca2e812528721b5470e8377032a43240ab89a90ad6154c2d590b90822101c10c8d8f134f010c4d349a986ee0e6470e877f28ba04942c190d110fa1ec40ca81c100e250e436a90c902ae21ec3dd89a50aa616ac2038216934f) (ReplayFast.packedGroup 6 0x58fe2c593ff243d58f637e8f3aac771e3c3c35639909620fc38f91d508c158de1c78e6aa56b01c4078843f256a407aaafd55f108d58d635784d8ac67215442e906d0f9e44ac2d18204ac631934ab7562f887e3ec282cce8320b23a1ab16c1570daa40127bdc0ed1ef558ae3d98d272c53106c808c6d529e9349e2c480710c9a070480887189a1714b4348416f8b8a1cf445e884b0e3e05bc24293390c9a342a0b7c64d1a4d015e02b81e303ca1dcc3d4816eabc71c041c0871aab2b185c32947f7871e08ec16e95e286a71714aca42f390460e2c42587b1101646847ad94cf203e0d4c1ab86c502920bca3eec22100a21f72179c2f30fee0882b13c3ff218a20842d190c2ac4b0f3c63356238b8a55a2b10c7010b12207c411880710961ec41a98f5b063606f2b0fc64d0a221afa125c24b0f094f6e29593daac3b17bc30086eeac370514273813ca653179c99456198716457240cc819213d585e2f685ff0ddd58562ff86ecac270954225863d09ed57162f395c4ac2317d42ff870f2a9d17de2f785f70ca5583e2f685f50ca558369ea86529fdf09f47f78286ac171b7c66d54e78bea105c2fd841929cd58262f785f70452089c329827ea2a315ec8a85607856e1a32b02d0711a09580e1b9836b0e0e0c2a96ec04925b958060ab95a0abff025414255fd808a4be2afdc23b068d4bd697a833eabf3028c08355f78bd217ac39b55f582a20c2a042d2c9010a0a1aaf9ccbb19ba487465755f19f9e53d2af7d4f52bdb1b2437785e70e1d57ae907932b29e957a69078fcf2591487e2c59005243e531a789c4731f0210da76dcf131db61ad478755e781660a62af2c4491fe9578e03e825104f95786113822b058912ae1ed8c66894f129c2cc84aa9a1341c468455dfa10a493aaeed5dd07b20f5468455dd9a460f6c67455db850e09f431c8f66abb30eb416355d785ca0eaaaeac40d07c61d8aae9c23b2769574620683e70ec51cd633186210b661cd4343520f88e2483aae7c151077d57362bd912084971f8412546638c42198c34355cb8cc21d7aae4c6650d0d571e30b86532b8b17c434355c38cca0a62ae0c5690ad60dbaadfc5e90bf21bbaaded5ad28c956ee36587370bd24c7aa7dc72329f535766ae8e6c9c2317a42fc86ec9abb38440db8d5cab730afc346547d86d60dcc0d3830a9e2351f41634ed79dae3c343578f10aaf709fcabd8286a8fb17a4a3e55b7ab5a568aadac19126954ce6393950b267153eea7d922aab670b0434655b18d9a561aad7c61f0c42155aad6c5eb0bf21a1aad5c37d0fe556a6370958ca5f3188c12351358e020e0c0cd913481cb029c07240fb81f64be2ad3c28d0781569633882caa3d71bf48f55371a6e222f2ad1c61f0dd94d663e49358ab430e0c380884b10163d6c1a986d505ca0d02acfc1c108be39aaacec4451fe94b269648286ab37017404c55999f0a427aacbc6df0dc232b2acac72727d9134e2b484d2ab27534411d92c9a5920262ac8c3990819563e2f38254ab1b16042ec887d10961ec4945558b82020862ac4c44509294c6e380931aab0f189c37755858c3e560ea4893ef0d0d56063988fb7078155fe0389256aafb187ca6c557b80ba0952379c5e90de555e6113833caaef190c23f55758b12070438e806b0c860a12ab9c243068d55c67c081ceaadf1b84423956d86da1c62ab5c6df2a7555a61ff90c51042168c836912aaacf0ff48ad873caacb1714a009563a2b61002837c5910a5241baab0c6d5068d557e8ad84049e670f3c0c8838b24b23d6c45288b11f8a20a47994f3b87a643142d190749e67082c08d84029c633cec71885431e654c263a0859b8b364c22aaec30b06e94e1e2c88529088a11dc23f803d270d211e37086798cf61cf233ac6790cea211a818c3cd2062545aaadcfc5210a08242d1924eaab316241c5871ca39716248e5555783ce55561e5950caaa71b04428889ca577121421f92baaaa31b8436f8cc49d9f3c5476783a51dfd553e20b8572886317bc2fb8653086155362dc85d4aa97034c06c8022a3eb163c0bb91f4a21715ec885554985f6551e0ce8154a5fb15a497e5545845a08a41b855439dba3b9c2a18e1aa2fb159c8be554188fe11e4a9fc61b1fc154f62ca8097039d25064648813074d24be4a08945004501e6498892f004501de0bf9534800301dc0008078a94b068ca5247198e32156c38f50618a221934830553b8b7e15ec326841d2217442c38f553983460244a9bc39703a9537e2bd94deaa6b0e749764953868e0cf4366830c929f253c4a98022aa6729d453d94010e4e079c24293f4aa63025ca97c39d039941561e69054a49714ac92552bb8dfa1cac34a92ba85a70b4c1fe530789fe121433d864d260d1c163858705061154b633d864d0a2254ae242843f2465415637e85bf0dbe4152a94c5910a52178a983c5850b8a1b7c20e9307109a128aa93c21b043215ac2d585e2aa4b171436f841d213e548e8eb8544aa43159c2f14fb18aa6531c36a841b0e3e3ec4230542d8a5a178c2b3856b09e216bc10a53c78b7e4f1a9e7c70b285949e62de927896b34f3c5ac544f8dfa513aa8fc5c5280146762e3919ca6eb06549ba52598b124962872c57f21c949a62c49268a0d7160483550618af241828fdc57f23f553461cc94d09a5f1424697551d834a0852119c60b0465)) (q (ReplayFast.packedGroup 6 0x176443c887b1f8a204483696c106a7079c1e587272a1641a4968909f06a60e9c1d484870912065c36b82f10ff20a2ab60d6b52abe59fe8b18b70aabf17140ed94050e4e557cb2ec5810bb221e443d87bb20da12740fe555f96ee5ad462b5405a2c65ad4625449d8b8a20d424e874096ef3cec34885350a5a5ad48b185c5280a2dc45bb969d16e550162e291631e761a4429a852d0b165ad4a88967f079639c43ae8e7b280a0e2caaf8cab194e19eca0095650d5e1614b31555f8932557c73b867b2b8e39e2a02c3cb2a22076c348853509f214b42c5965d2d464574862955f104615742b19404acff126465a867b0c9a39e4ae38e76a013154480485529ecb59fc7b256b589321b8473e95bd2d2719ec73c529b893a07f28b1d62d2536458c5ad564f908a41b4b1296290e79458e94d8f3b0dc6076c2e286910b1613e48b186d5200a53d40ab841b03f61efc3e1884f1186590633d96258b8a1d042cf84a2a2c71a442c5951103b617148b1838b2c4a5904b278a670cf6031439e9661a26207f2b27c1db0b8a19ec39e88c10f8207f40fd80c502ae5a1450c5641aa22126429c9641194e593c533564187da1c2c98b84e31f4e068c56c562589f2171429685352c4a32ac653867b0b0a1934b31873cac4b0fb4385955f262e1a4c33d873d0d76588e44c88bea2c71a4427c951103b6171424c91632c4a588c294867b2d5e1cf453788c1090a1f0442884a303f6106cb205623ac4614e2b12d6af14cd588e27c83ed0e164c5c2718fa7031a068c6278a552c562b628b1c69109f254440ed85c50a5a14d4b2e96232c4a458ab2eccab194e4c6621f864d263158961e386910a6a14b427c81db0b8a1c2c98b86932c4606442c496250e32229445388af11623f143dd87b5105208140fe901f2cc21012b12c5c50cf6193439e940d2d263332b11c6910a6a162caaf8719114e41b433c555f8c9a54e4579529ba53658b298cc5850b96162cb1c96b4a5370fe4b52929aa5a7215c26c529bac464a6cb129319070e3cec34892d32abe55bc16b864d145e14d45c152d39e761a4427c858b2632597429a85292d820e1cb5e93190b8a19ec423955f2ade0b5c45b88c10c86286c53d885310a2121404b91a3094610f4969565dacba5b061c3955f0d5e55bab2ec691070e5b04296965d05ae295ab60c69109f21b841c396bb0b8a229c42a87190cf6193467a91a30ab2157ca06529b870e3cec1f6870b262e1b8c348929b03b65af4b5d8821080a5b0429684e31f4e068cb61c2d7142d5b061f6870b262e162c2e2884711821f040fd8157200a5afe9949631ab7e1a7a94dc3ed0e164c5c34983872d7e101494d963116c54a6e34884f90a6a14a4b60939f090a1b841c3884705ae22dc45e8a1110a6212c26c858925355b0616b8a34ad7f2084b5dd06d108d588e37083872c465aec1ff56bd83b606442c49158ad77208cb39c55d2ce55ae67ef8572ad6f128423056b59f621ef48c256af8b8e5abab16c3f90ec93d960ed858b070e3d9486288211046158c3dd884b0e3658b40fd56b38c9a161442596390abe439ab57c0c503fa58f63dd88212ce93cee79d86f118aa587e3708e7c9e771bc4394c6df1cf91b8e1fc876a8c57171c06282d703fa587c44c87be82d3171c0ed83870dfa0f4c79d963d1eca41d436d86e3032e066440f882110461ca484287bb10961d3c0fd81fd0e3a18ac0b496aead231444b4856b18c9a3a42b57c0bd242146562bd86e523294a6606292992339533e85594cead5b2d6cb55c16315b154f60ab953cad531bc473e5319870e4c628cac1db23295a9e1c0838707162bb2b52c5d30ed55a8e1e583fead430f2c7b2569f87960f3c651569d8cf616143269698ad370b5c7285699acc65002b4bc37721895a5620e968cad27157c45b885323455a462df841d0c9a47f2afdc39d2bf55a3e11d82cead1b15ec2df8544acef22c441483fea5c759dc2d944478e1a111a072c2b901c940ee2ca8097073a08ec97194bb068e3ed481d568b8e160fb498b51fd8b0a47f2b44c1a3072e074ab2fc0ed2cbd5a1e380940ca6330f3c0cd96229e770f4c37e8f3b07fe157498c8822ad0b068c04b83971f295a0e1cb92eca7db17149f6568181e22b92999c38703ce0f2c999967f8aba4312999c3cb03ce0e1c7b290c52ce6208a3c8c57b26651dc63b88790acfb12645888b170c9a144482c567b8cfe36528fec54510ca3e3c7d788a723f91e063c0871aacf30f2c84f915b07fd59de39895810782125e3378496aceb0b5c2024f7b83ce0f2c84f88b71f8a542c2418f7b04114ce633d84850b8a4ce2aafc3872abd59ce4259288aacb0f2cab2564f85ae144c33d864d0d82593c44a5307962e4c1c58a56718c9a19ec2e294012a4a598c59b5059883a4162b37c64d1d1959b621f905cacd722f442588b71f8a59a638b856320d1548ea91873caccf1b7ca7d5665912a1b02b31c43f090a144445b88c1117e214c42888431132136c25491970d82598607680b700d6597e168813cacbb557c624565b8c9a4682b2cd21b26bd0d6e1ad8572acaf1b84b2ac6df18a9594e4118404aca3162c8024ffb882e3feab27d06d0e79591e17a9646ac9b144c095564b8ce21cf2b05c6e12c154aae422906d255559261c483831949591e1c78340ac8b229c8735643871e3f5ab20c157298d) (q (ReplayFast.packedGroup 6 0x401437596c1ab065a4ab5ec58125114ad60ed92b4ad6b055cb2fc5c12b99542e0ed81fd040a101405b965e864b0c94b16505f8dbe170421f85852a161c641bb81d103aa055c03595cd20be1192a85c5c10b0a229c4568f8f1f5e57348cb815700d6073a9b2c5c1213e22dc460950b10ce120c9b2562f8c9a58bab3fc4270b1a3fec03f8478acab0db439e53678b82427a1a9c0dd02890c96b2a832506a64d9c3939657208e315a1a9d3672c321c9c1a983252caa31442e78c5715b2411c2c78b5b0daa154cb3bc15727414d9e9b38325189540d61c09034acab0c94b3b965506a60c949b3967718a2451cb3f569b8e4e558c39f55218b9a1494a9086f6acff312c6278c550e4e161432685c12cd61cfab3bc69106a60c949b3965d18a214cc2928c4b14aa314c0f3950d85ae03c4a86565d8796312ab29c1db040e07ecb19c18d236d55a62c79538a30f3fc48c35367864a4d9c624951116b5557e29285e2aa7b14d43485367a6ce0fb473853c38b26178a9b3c6e3079e0c9462493c30daa0f1c398832506a61c2c9b3837718a217344b989772cae1a442c594f521723f5c02384ad1fe216ca9b3c3c70e164c5c34993c30daa0c941a9965718a21a442c585cb216e13e42998525189e5acc52a8c5310ae4d9aa02c42d29e94f0e1e7832518924f0c1e3832506a61c2c628940506ee0e2c56c864d0b263bdc0d181d514aa0dcc13082672d3550161928b5b06a60c949e18c5103b617243268719114e22c43dd906d105207f439e8405016e1adc16882d714aa14cc0a28e6b04f63a1a2ccc8a5114e214c83684d90b3e166439f53c3864a4f0c8a38c4ea7870c941a98c50a6870b5c0788405103e208c7e2884b10020812956d2ad10f94cce0518144a5a70f3cb3b95e2a56b17240fd529b8b3e166489552898b761762918c5bb24610c9619286e2a46316049e1516d8d7e48c426f4f6581e2161438083cf03364cdc1054a2d83224ad2192c38706a61b849998a2d079e0c947b28c6f228e39f473293291ece39dc326839719c13ec68b688b09ecb0c94370933306a63d9463791472511344e0b3904c8f0717348a387830d22162c27c85330a4a3ec416b8405103e20844118fc510a641b442596b30e7a1c644008d130d4e4b3a7d8c58b143a2a0c54385892316193421f81571f614a265c78e7d0c9a4ca47b38e769ecb0c943709333070e0d4cb5e8b131cfa451c9948f6716222e7e3268e7694bf20a443443258dc20c94b54448995ca14145704325864a28b41e783c706a6122452f8b9f228e4e7c5c24b9f8d2213e42e5858b070e2e7c5c191f3145d2e7e2c586910e16068c81993171f4e18ec2278f792a6d297e24485cb0b160c9451683c70dc20e1c1a9878314be54a48a38ae30b12462c0ab94c7200a189499495bf0dde1b245cec69f262d297e3488a5f15391e0e3d787b10f0641b441188b10e7a101435a871894bf064451683cf0dc20e1c52f8b831a4e28ba52fc19109f228b41e383870e164c5c3498b650a4a28ac16b962b080a2e7c40f8fc510a64b3a244c489145b1b841c383ff1046212c40095690b3a4312400c55d2511122634885350a5a14cc27c832506a60f1c1e78b850b96162c1c3870b262e1a4c5ce8ba709125acc21f859925a512261c38b9d174e5acc21f8857117a297c26c43258dc20d4cb5485c903b60e1c7b283870dc2076cb5e95110b920c9434883c7091228b4400852f0a524a6c67e80f105ae101440f88211f8a1eec10281fb031a54f294dc5c9070e1c2c0d18ff508d645f40ab963d03f520060ed9511070e1b84b5e85c9064a0f1c2448a2d0d2213e42e5858b100214948198cf323e75acc8b1c2d72ca540ce38581a3262e138c2b948018b9254440ed86e1070e20048b1855d0b0a33d416b80f1080a40cc1025163aa221b841c382d7080a207c4118fc510a6212cb59871b19ea158c2af91f294bf167c8954a2d8d221724370838716ee28b42978a5e96ef149452f4a2d8d2213e42c58801100729dc98c8a7a90031c2c0d193170ae618ec2278f7900d245f41ba815705ca200a244c3c7070e1b840ed96bd2a221724192869109f2172c2c5848910024c5c3858b05228e0b5c58184052d66208a400c69109f217241c396bd0d2628b4400855d0ab216145bb8b33228e2caa5bbc0f12c66137a400c4f90b96162c1c396bd0dc220042978b3305ae101440f88231f8a214c4259289259d28b62928ae290030e1cb5e86e105ae101440f88231f8a214c42596b30e362cac2b192ce89131a4427c8a21228e149450f931914450c9634884f90b9614cc7d6852d090e12241f68324891333cc98c8cfc864b1a4429685cb1f5a14cc2c5870b03464c5c2b994810c76487c227815700d207ec1ba87bd05ca2004192448796524c645994353ac5a5ad42e2848709122dec2c085d910f221ec7e2881120da0d4cb5a967f0913121c2e296b503b65014393965d18ad121e24396b522c612245168b7105ae5592244d1631e761a4427c85c5090e5ad424c81db2a2212241e58e710ff25a8c2008b7705ae299a5bbc38b06ee1d6c2c5869116ee068c0ea91271f4e00ec0ab846b2bd607ec73b87c30e26230c9064b7785ae28623fcc1db0b8a207c410950b0f764a6cb274489893229a4062867b05ae363c9a18e7905823932243cb772d6a1714aaf8b7b0b02) (ReplayFast.packedGroup 6 0x80c5bb85e30ace2894246952109e21d547d985b3020e004c0f94a25944a1b7c9848a1696ef50542e481db0a4a289436f9309143a287c906864d2cd5289658b8b3726722892244c89d2a22451c3a194150b9a14cc2448b0915fe1b7c9b28b77241912268a3889d0a660c941018495091239d224ad0cb0ad615a42b385330b9a1234a9084950eba1d542d981f305ee45b61c7836e96ef02dc46087c1274d22763a18325113a2dda86cd1730809227644e838b03b6064488f85c914c20b5c202881f1042208c7e287bb0f6208140fe8115203d22760ed911f2a22432c44e8c6496ef54443a185cd228e0c945bb90d90bc622745848a1b16061b7c28f864d1d154366a88852515b61c2c1f682f5262e2cb41bb90d8a18b030c0fe4b77aa222ddc1924e8b9d1649847434b77a1962b6c44ec56b0f070e3c88c474396ee1d0c34891470a6606441c584f911391d0e5bb838b22ba16240c886910a4a14cc27c858b228e0c940ed85c90e8643140ab83c7200a531c36a8415085e4c1c8b68782a60f54440ed81910716200cb15934319e945b638582f5262e0eecb4c91f7035a0dd25bbc6910a4a14cc27c914716ee45b45558a11154603c416b9556a2db2aac5538a1101e210fc16b864d1eca45b455086932d152dde34885250a66451c192951116ee0ddc9839318a6730b5c0789554a633172434884f90b16285c98486d50e2a1c4ca7a90050836055c95a87bd0f7620fc41082d708020f2c5888b15087e1182984c2d715ba0f2cb4d53078a4a456c56d52fb8e2e2294453885320da136c2cf873ea2b71c2c1f682f5262e43661b591f70775127e0f88ff1229210bc7c0849e96ef54440ed869109f2451c29285c9165a5b12243c4872c59127633e873c890f12742438b64893b121c24e8b770cf606441c585c52c4e34661e78b5c9a231c04af190e70dbe2e825bbc38b064a2cb61c78e64950b4ffc071489f894658a439d489d945658ac5b147f988563e049ff849fa86e012a24eca9d090f076c243849d093e447c64847cd8f9a081a24fcae3093b12741c581db093e285c3fac67b0b92031428c81fd0c571efc3e1884f11864c2224fc49d0716121c24f862b0a6a2b743ccc5c903b61e62315c5c903b618ac296967d0f330f2cab2940105a222dc4608fc50f8208240fe80ed016e0502315d4150c5659c45958b2d0dbe4ce224fc67b093a0e2c24385c92a22076c3cc8b090dbe1cf446087c110ce07f4b46841d093e2c0c29a8e748f330e2c1bb8325223215ac3cc852d0bc616ac9a8479987da0bd41b591190ad61c2c98b873123ee0f142d58fad0bc613e4a95449d890e12740ed911f0f325abc530479983b6064486283c7223e4574a8883250cf61e6463987f51f5a16ac9a88c648feb1fd42968e750a2232223fac7f50a2213fc69947f598ca1c2c98b86930d7619346444799832217244498895113a227c7e287bb0f6a1e623d9c4fb25f51e66414901f00d6542a39cc1710fea0bc224ec1db093a5abc50b449d890e172433d849d0e722c5c36f953b0af61cf4a068b11116e230446185631f8a1f0441480952a151ce6b51915b280118ae9838b10893b121ca888325093a3eb42d5935115b51276573956b15c1121e24e848707162b8a243c49d0b96162c348951103b60c9424381910b1245748628743078e055c80286d50dd61ba431587392a521e6454293431a311e662e5858b0b121d0c0ab85510d2254440c8915d03b643141e38325200a1bac374862b0e7211a421595290daa1e6453c934319f91e662e5858b0aa210543858fa7035a5a6239cc5cb0b16154420d841509f214e490f800d0d2e1ce454287b31a211ce629c84f9262e2ddc38587b319e518ae27c852d0a6a172c2c58c8f2c5e3212243c69109f2172c2c585c903b6121c51082d7080a208441187bb2d664ad459481572a52401459986d52685121e27c852d0a6a121a24ec69109f2172ca888739093a0e2c31595290f3219ecb2788212b051e6627c83c707960fec56e867b2c9e1e6444a86bd0d264c5c3858b07143603c47b1462b893a0e2c39c869109f2544431590d926321fe4ac1d6c308014c6650e82d72cc94366b648e708c570e2ca8881db078e0f2c1fd96650c564c5c3859583160518ae3498a170c562b8224ec69109f2162c2e48325093a0f1c86c85890e86055c80286d50dd64c64b60569985ea4d441dd822b1fe1436639c951103b60c9473296af071e286a39cd5110e720e2cb638e712d921a4429a852d09f217240ed867b2c9e1f1c41082070802157486c8add15c22b943579698ad930fb456d56c78e720e2c34885350a5a13e4a8883c707960fecb32952b15b5599658895838cf61934b279664aa571c2c98b869321b32b84572867b0c9a54aa39cc6910a6a13e42c585c92a220c9424e83c7079643642c4874302ae401436a873926331be433d940c8e73055c732858b200a0cb439c4743a31642a495a47398b96162c18790052c7e1bac19b8d8f2b0638dc72d8e0d01961d0c73c449d8b92076c86283ff103e208441187bb20da593c42581fd10021ce424e50d983b654442e4869109f214b429a96c5064a0f1c1e590d9162a4c6458850d98d2214d429690d91cc95b16583931916054366385931705ea172c2c596c5067206049a883bb21b207c411591f70bda22d41ba56c58b16))))) (q (q (q (ReplayFast.packedGroup 6 0xdb484f48378d26548240bc0c5083a3e32401c1ef2a911fee97b84ca849f08cc7ff824e8f7f024416e81d5050e09f40d093968f3302343bcc17b03991c7e32187188e2b14cc34846118b8e032c0fe449583ce205a244c5c1064b1b7c84f41658af61b7c824415b8292056a079c42d0aad00d601a86e280af055c9de403581ea059402b80f30b2606c4192830f091200d424a8b7f0dbe170484f9679116e23041bb8fc510ce41a4b1995cc892b1b7c2e08593294a068c2cc81572b9a218c45e909f092a2e448a385cd1dee2e3c2f18a310c9a147c292905f172512562e086df2b9a218c45e909f00d641849cf8b8e8913059402b80f30b260c943088495091217342f185250e2a079c1e59035170e54345174715891203cc2c985cd0bc614948a3832500ae0594308849516fe2e4c5188f65171d122619280f302ca184438a832501e60594308848903ce0f2c81a8b890b26172c0bf94c70aa6189478981cf039a0634b4b448982ca015c5ca832501e6164c2e5817f0911125677b84950e2b1a4438f4495892a40d403b8b94892b3bdc03b84950b8a33fa308d1c116d1059602b85c903b603cc2c9832502ca451c2e68ef70bc613e429286110af61b7c82481570b321de42bd86df03b641240ab951114ea3384672864d087e03c49a1905f06ee06340e6932724b518462c985cd0bc6149427c8ef7228e54440ed86110f3205fc85c86d50e291e6653e8ce72672340a38ac5930b9a178c29284f91dee451c2e495110e2a1de61e5909f2cf222dc46083771f8a1f04b29471594ea339c6708ce5298e1614326843f01e2106c97d94830ac6496a308c5c9238252942cc806b02ae4ad43dc87bd0f7e1eec3e18fc5107e1e7441088c30c220f2cb51909f20d2100438a87130ac20b5c2328a908c232a2468f82d7208505962e4951103b603cc2c9832502ca15ec36f904902ae1664a9a86110fea54cc53a8f7b2a4a29da308cce314f20f2c84f82d72ac50bb60ab953482cb54440ed80f3064a0bb4308877902ca1a423bcccff0fea29f20b2c5c90b2606c418785cb02fe531c2a986250daa1ba478991f5039a0c341bb967902c918462e49511092a1a44673879919fd125629a852d00ee339c67f8cf72d3a340a176c0f30b260c948e0859902ae4ad43e188c32a72076c64885c928021fd4544405781e606c4192830f092a0bb401a8b5d22d22db201ac6df0b8215ec3808381079e066caf1914f2766229420780351f8a201c4358f59041651b402b42ed892a1b7c2bd854101e6164c19283f903b6544482481570b320bb48a385cd1dee178c27c85250eca1cc43bc839d0c211de61ce81d1039a06740d0823b011a52ec2f685ef230e008a308c1d1039a063403586df0af6184433e873d116e22f47e29241040a29dc0788cf48c2315ec5268c33186e49048dc42ed864a03cc24a81db2a220bb22fbc41b22150bb62a086df0bee164c2bd904902ae16640ae82ed039a54d43088e79012e19ec679864d04763ed473b461181ce18449c687438cfa3652308ca4d0fea30d22fbd5b71cf90bb61d18e7d061e56dc19683371cb638dc73c82ed0f6e1f4433e86108b330e448224495892a2da424a8598893f3ebc3df4495864a03cc2c983f90d22172c0bf84950a5e1d94a7694c70e6210bc25d84ad0b6617dc0f781f102fe154c36a91c1073a07440d0849f00f224dc1c0858525a517de0f781f10d2205fca6384b90976164c2e585530a5e149429991c10746080ca8885c90e861de40e881a1093e04244e885f713ae19340788dda8ef30c3c80083371cb6383473c8d8f1c6e052417682af201e18423a1c1d90d2205fca6384bb0a5e149429984f92382172c2c9880311c20ddc24f81a103a11c7e5c48ba907020f3c0cd85c50cf6589a2ccc0f3064a544464f916918c91256079832502fe1a442e585930913531c2a98625090f3c4ca97441f851a0f0a0b2d5111cb6356470687fb0292009c0adc7790ff903d63a3962c81e7121c1fc8765228e1d0ca0a859909121254192838b22ba227436f85c10322451c0798a2518d903ce1c5904d02b6059436f85c122ba064427c8525145a193469391fd0e3e23944748a87083e229c457884b087e41b441b925b0dfe1bec07a80f324221c94339873a945b451c636489d8716451c68a8a8926ba147c5bb8ce6892b1664244874315ce451ca0a85c10dbe451c56e909f261222dc45e8a1f1f8a212c32696688913166424491470e86505424a838b22ba06442999147172a170436f8a25171d12562cc8489092a2a8c81a8aa0892b12242cc8533228e0c941018aa7092a2aac2828e748b3312248a38743282a0c9454e889d0b3228b436f8191146a28bcb2c8a32946b06441c58d271e662e0a516cba1146e4d745c4459983220e2c2e691470e160fb43c193170ad61a4c2f184f90a4a28b436f8b630c9a349c38f8a35087e1662516cba1146e28b45d6489d864a06441c591470a66432c2b58783113a170436f8a2525a62e0a512c38b0c9a442c38f88af0f6a407c22d8e8a913b06441c58ba1171219341e78d1124d22294458806b1f8a20a4105840301da0b440a144898e86451c192820303b6544444e84890716457488f8ce71a2a2894544851f16ef28b4b1b85251a3d28968a38d150a661254b1b85051a3d122644e87430912451c2e481db0b9a) (ReplayFast.packedGroup 6 0x142c8f885db078e21e43af8fc510a61a4c96751f18a16176c8f88878a7234e4441046f58c4e1bd26d0c2ad1b4155ae373849c8c3b1874ab2c045048d555e2a6955681e74f7c0798246a9bb106420a84d0a37f1c8c3a0474f8e9e157ca6e47ad8f5a1ec47e2887d237d558e1cc9572a37f41dc2ce91beaaaf48fc26851f190a63f14078820b041215848f85541812e5502844d0890bb93e561ce8f94aaab06340e955498a565622072c04101c955062ca943b03a554ee2dd912caa6b124405a55338e1642e4216856b209e42fa9b5d36b0679345eb428d16aa5f14842ee552b8c9a1aeaa92c4d1099a123429e55239e5e3b441508ee6aa1b0bfcaa3550b845a55e2a52c48d09e5523e372931aa8db3e143a048318f5220c2824c3cb2091519e39394438cfa1d027cac0971f294b5628580f110a63f142d1859f25a950662178550a803580443e53998dc2312a903d447200e42da8dcd447216e055ca0c40578b0219348dc851b10fa015c903535988362392967d3590a164b3a9aec0f126b94d9633d84a7081e510a894c0712251494e3499252a6bb4b3c9acc56109bd1b0633e82d50d814d0e3219348a227444c38b53398dbe1c5a988c48d0a464c42998c50b0b72175c43c8fc510a64c9a997cf990b654c9e24292ad81e24b52036c7cb1f8a216443c806ca2231b948b891110e31140e28192ad291d17de2de85f70bad4c863269466a6333a1c26786332b294c262de932129394c1e99885488f330e743cc50e183424382832d0651ea54b0634a92c123454bee2b79541008e11e296dc56925b54bde0b18548a33706448cd52d3a16a1d7a8cdc38923354b0e006801f03054ad637e9296a5530e0c9d8935881d33d1c0744353812a0b741a95297a12210fc2b28856a4d3154c2ab858d1f9d49863d8918a9fc318847f05233854a391a905c38b15b5472eaa5813ca35b146c8d651bb8e02439a8dcc51b0bb9348e2b384f09a13348c6848cdca2cb0a148b2827ca35b21e4a4551878c9a46ea8bec6fd23594576a888ce0900705d44014e8b873a3a2a8add19518ad453e09e81450a560442890c19b079e082a885c39d1cc9433e2ca817d0ff141868c28552a0bf0bfc0c4504f845a08a41ba5049879e316a822c6d52ca1410e1fd8e4ca00b03b47be4f658d2e1d7a3e4c22d04560eea1a9c53106a51e4603581570399114e2bd87170f222294457886b1102114c2eb416f82de1f2477b876a9b63055c8ee4cbfa51217de43d87bb260905be01a8c7b0ed61f240b786df0bee5a4465f45f78dbe164c2e28535012619ec6d8917d2aee17da6d8c57b0dbe3d922fbd17d039a11e41bb85f6997f05bc2bd86df1b621f242e28035197e19eca9a8f6582ae53ac8904e8b84761efa0b7c03502de31fa6d8c76b0f9234962c9953899db10fc27d846299873ebc8cb4b1da3ae45c20b7c76b02de00d434885350a5a2c7458f8d251a5219342c2843f00ee33046d88cef03361c041be932e963b1dac3488535006a2c742c28c78963b00d40b7876b15be1a4427c85350a5a2c746d88077197e19ec3268ced02fa57ac6614ced8b1640149958cc2997f17146768cbf0cf61c041be940c9b63162ca9c4cc39d2256f47464b1d8b8a162c36a86e1200a53d420d8b1d02fe32fc6d88cc2963b171458e8b211b6319ec2c2864d090a59b2686c1572d0533c6310861f0a9d21760ab93048fef1b8498d47c982de3a2a340c03f0309127e42e87cf040905be01a8f651b6205bc0ed911f2196162c63f416f9b62076c88f803502de31fc1c4838306ee36c40ed8f65006a1a443b284f90a6a14b424f87c90d021fdc67889f313e233048228cee99e319341c4838306ee33c4b248cc307da1c2c242843f262e1a4c9194cf19a1a456c6784d0d890a10fc91986932d1631723fbccbf22b633b2340cc190d0231ea3e4c6710cf619f44f989f1198233bc60c823b05ba4d443fb82cf01b23fc224fcf650d2214b429a84f91b62162401a849f0f92193463e867b0d2213e42e48485087e598c82e841b29ea1b549068c6a8f931a4429a8c78893f16246928d0d1a52193421f849f241a23043e0884323ba06dc232416f9b623d9401a816f18fe36c47b280350eca1a4429a84f90b96162c0ed85890322410c63c864d2d661f2444b8205040e1aec36080ed078e1a4c16893170df21c748e588af00d61ed409e81bd02ae58fa821c67b18f505be63f85890d22162c2e584f90a6a14b4635904302ae154c36a920d117a5acc692867b02dd411617a93510fee08ec905833c893f162c36a8713200a53d40ab841b23ba127c2305043a3ba42a48c550358c421a22807c23b05ba0b3a7ffc67d1cf13ece2c483830e024cba249c49309dd1a0606586811f473d6430892970b353d662e48f589ef7124424681109ecb00d4b528c809eb31a043088f33a2621d0275ec5271f453a2e01a8ade9bb71b542aa4db1806a2d82693c485258534463808c5c99ff0f545164cf9a6ee4e9a61bc5f10d112a2654488ae9753232c5c3c84b0e2d2dde338841b2a452a46915904f2cbd2a2644096bc950f17f43444a7d8c9a1c62526c6711b620a9c1568ebc946f1b7c8e64a358a62109c2654a33918222042ea4a2d8b76433a512c38d2ba1275e3268cf893a30b7c20649378af64e62474c6df2d2123962e292a8913b15ec2e086df2bc6)) (q (ReplayFast.packedGroup 6 0x16401d948cace3132c26890c12cdb1d7c3b1566b8bfe003c185818925fa0dbaab8c58f02fa55c2b34d10509bd58ae0cf908d042a050c0f4910e9f1317140628f89274d20be0278025022a01ca3efc6090442108441787deac4f04746ac4ee3a29259426d0cee31b414b8e1f781ed0e624b8aaf3c55d0ac21192874c709291206a410e41b58b0e15840da8464a1bb163c87447f98b1a1fe260ec7470eca437456595e7183a2ecaaf3c7472c561d9452496272bce306ab13c691228e14a4b1355e78c9a01c4a058c1507ca0e4c2068d59297f09e473b4c1d8e4658042e5962b0d22292427c94bf2a52579c2928c1b0d263074935867b119a2264a9554bf84061d1c350810d297d59961ef94ccac93308c0b2cc1502ca2ecab1ccf011d660c447855087a6c2421ca8b555b8b82556aae6c58907161c6aa16c5c90f7641b48ee942d213d51063dc88b723ba4834a16c157208950267c2920ca7ef13bc279844d020d4e3e04e80ce9dc74e3c77182a91b8d4e3e15782ab1b7136867588da11dc54d1680c933aa65b1c0c1ab53018cda0a4a960c19f1f254ab64298fc52559409e2919026a57716e428b85daa52f16e4980511da23a545a913c14f0305459e0cf9227200541be04b906ea1730fe40b7505980c20e82829c70b0ebd1d46080942d0b4e16ac278856f042913861ca91168417082c10485610ac616842d184e1220a1d4224fc4850a0203c42e380c503b6081424f87c70f9621143ce932ca007067c10d4c1f85764be25abc5f304a91f361e7819b03b61f324b2cc1d200630944b285cb18422d5c5aa91371832058c86e8aca92cb400c6128c1d1f5a306c288864d20a62b2c82c8c1f0a5a259282cc5850a221bf495d843f252e305c960818d03220f1c7af8bb2a0a73eb460d8593268a178c2968c1ea00730742e2867b20063084348858b0b9613e429685350ec2307c60d8c192ace10fc24285850c9a2b2c82e838b083658e4a7a88bd0daa1cf2801cc1d0dbe5a4460d8fad0ec216ac5aa8c1902de559c5d98acb258e0e2ca048c1496af1b7c2bd803520aa2ecc60b90792b9a30524b2cc1b183a1a4482c8c2092c3459c0f495028ef70fe460e8a490d1a0b8c33d82d71ca519d6332900288a716049fb416582ca304c5aa87012d7a21ec7c7845315960e0c8a58c210cea16348ff8c1a8ceb2d54b5e887b1f1e304c2298acb2296308443e87b103360e0c5ab815728721b7436b86d5248e212c8d087c5182e4edc61283e3108a21e440385bd0b021c044b08965276242e42aa9123183a106c17283550c5e0884a2087df0ef619d428a84a288a72d54b5e887d10960e6c2298c210b1e05fc82986d5068e42e42aa95311f9d414e0bf85810e021c5c3269531183505962c090532d7a1b848a1887d0e46212c612931b02c9414e5aa8cbf83224e3a3e2d2d10f8a5af20b2c1651829114e2e186df20a630540cd87012c92306c65f8c230c9a114a829c6df0af606c41ca81a302ca309437e872320a6419c60b8c1307be0bd48419663aca60daab2cc15726d74dac1a0565383aa09842064cbfaca630540d18cbeaca7476c3b08c24ac931b7cb248c232c9f1d8486e8c24ac9315ec83290571826055ca984cbf836205946128c1b197e43746114cbf8362059461285850b7a469c60b85d910f63e3c0d88165184a0e543919143182647048418c212d6a07420b2cb55159632fca898c2302ca304c1ca9065224e308265fc16518262b2c0ab8761184616049fc8c172a3232fc5d9416587ce2b2c1ca902f05ea305c5aa81e12c92055c0bf816518415926a898c230e4e470461086df208d58de0ab9633836e495a4b1c03517661b7c2bd8963182e41e48e88c15184a5736af1910920fd258e2bd86df0b8200d45d9896712c6427c45b88c1117a4214433884b2a2e597caf18c2502ae305438592c707e20e5c7eb81e903d607340468022aacf306401a8bb3183a171433d956718421b7cae688a720da427c39d8c170e4647446125567983a58cc60a95670daa1b84609817f2ca21daaab3c70118320e0433d85c5006a2ecca1f8c230b961d948e88c1707925034ab3858505ae306c7d68a48ac67307433d868d183247046098387072e3c1aae6c6df0af6578cb488c15273e306a86ec5930dfa4374610869109f257348a385251836307cb17c64d262b4a4c21f93151195573686e8c212c56307433d8b550d1a3074ae68a48a1bb17042c986df226e15ec0ab9513182a43745d99519033e305c0e883772751437637e83db21ba53ec465867b1096307438b91470c9a306ab15c6910e2a14b4b13cc1d28b6307ab00cc21226e058c5aa55e78226548460e868d0cf62d54ae6c0e721f952fea5f8c1f0d2a3772aadc16320550f4e1e9955aa6bb214c7e2935c80db1f2c03688590ab2137aaccc87b20da56262dd9466ab0738741d053d38aee4f4aa86c1ef2a194b9638392e48cc712cc33153c78af24f1aa8ec1e92a3955e633795e6a62b161498a530b8b0a4c2a9d8c38327614d1627f9344a5cf143497354cd844e533232dc6570cb5406e00f901aa48315e4920528b8b124a2a90dc1952435424e2dd9092a0430e0c810535f8af64d7a83ec7c920f940d681a84caaaef16ecacc9288aae716eca3652cf81e2326a7bfc1e7210a3f143958f7e89bb18f480b449f81e2127c26e51f181e2) (q (ReplayFast.packedGroup 6 0x1c2c1b956f385c2024409e56f1887e141c26f56ef995646a465c56ed870243ca3a5c6df0dfa1d2a2a3c1630a8d5bae027819303755ba636f9056a57f43ac1f787310ae24afc10c53eda3b21d02308c6110b464fb2ad4c5c902c256a297bc5c325ed488643185a324415b9e05c876d105a10923fcc1570ff15b9600880e2adc7170c0b181f8a48b141c9225257a4ae055c0dc81bb0e2606d2849c1db21255b8689888749067164c1cd817f10660732b6fd13103fd3e0e2c286df1f055b7604681d28b4b1c9c36f85a511824d9ab3fd2490f711c2611d870882e348140b855dfabbe217a51ad6db0b5e16ac2989447146a3fec0a7922701aa59fc8a456db8b5e16ac298842901b6132a4d3c4bb134d5b6627386a0a113067c84456d7845a08a41b556d583da1cc41f783c0ada7144427f8c869c0f381c701845d1aa9352e0158d4aada3185c34356cf8b9e109c26456cd870e1bf48a8c6e522a15b2e1ce96c9812e3e4ab63c2f507be436c19f96c584ae1032b61c115037559ce370928aac9f14ec85b853cac03055cb285567814a038a9f3c22d04560f1291bcbd7083a2f7251ec1cf04ea074240ac03514790e9e39386e1070e0b9c38083a70b3a44ac3f988b70aba48da1d3c701074e2024b398814815f02bc0854d579b1a04546ab53e5a0922efc1e48bc09ecb42fc7b250e18e1615ca74cc2a71d3130de2f38c369eaf384491f4e4b8dbe2982612c46b00be113a611cc6b17860f5462e4c1d874a0d4462d4c1b8346067c1f94965833a43824b1c3fd18451dee16b840287fb1dec8a38c1b07fa2b2c32689630ec230641c5896518421c5452482e300e20b5c6ab8e4b04f639424b2c3fd15960e2c3bd9147183619342c386df0b821c644538f8f25ee2d524b1c3fd12c62b2a3bdc3fd159625943bd8c190ec2258e6128c1d2c010ff69f28f57182a164cb278c190702178c27c87652ace258c01a9147219630845d98c1b14925acc8e882d71046305c1e483fca7cb17349f24f578b26593c60c93e521963d5a9f2d64f2acd3d5e7ab8c2509ca00d45d94f578346164c1cb81d102ae307489b8c209d7f3afc7ab8f1f0d4e3c8275fcf231e521acc7964eb19d624f9c9f28ebe9d633a7c75882a11d355b060809484a3af1b7c90691d72cbd47960ce830c9deb07ac10a4ea787c20f941864e23a3ca388a18acea7062a0c7c7514ea79d4e0c6477a51e5a3ca3c2a384c2db29a209fc02e8708ab4f008c7f895a6acd3067ca82534d8d2a59a494948518b9203148df88c10f8221449a681fcad6b1a5428687232446224cb57c853210a468c2af8748aabf1734aaf54438b92510a828d0512a3d5a8e1c190e69f0b15a4b3c49a99f0a26a29bcc16126f15a7639583d712830b9c4a091a8877b1c9c1de50438e46410aa60c52529494afe275875ea113164c83ad075200513962c981ab0e160fc48f490032046178c2b984e522f141d6b3c821688a71c0422948198e4e2062839c72705ce2062041c1a101063e4a0dec195070606f2821c37f20e53f9637e838b20e93c061c2858321120ffa70fc88121f1140e2bf843f0a0520ce2e58f81243d037e06b80df004520c627e89a9252e21e23ebc7c90e621c2c1e08fd71fe11ea673890431cc9184ead785570aa613142c692be8643383473e83211cc90c8e73883a51c8d08e607080a5042902fe05f8e151d660c6c75140bf817e387c18c8e2c817f0c8c18b8f00800b0c8c2a1821f0c26103c3eb8239017e00143b9881d0f523f940658172817f02ec05f883102e51f5e2a1840f0fa21f5c3ec876d0f5220cc0b980bd1fc94f2e0a481708d8b1b1417847ed8056530403942378c1608da126c7e50fda0934001828aa64f0dfc9e551018b0e4402848c67b0b921c8c84890c310a949264298fc503b64c9a3a8c52d0ea13fee04985950b9e109ca238531219e11e40bb8ffb01aa4922b4bc1cd1e261a42418c83108493d0e1998f42ad07186437752c180260064085514f8e621d8a745c14f03e5203640680930b2a3874a9c8f93039a06748a780d91d1606228a7c09305be203470e8f930342067496081cd0b2a54e4745914f001206228d5c5b92355203604982df101a552e1138229073e09f2406d53d01260b7c2ca880d00ee0e7ca9c92c12baa552c4afc9e913b6271c838895eaa970b7caea898312fe1f144a554c1a96208d2406c09323ea2034aa581a1073e445a8d5c5812355505e3708701246120361cf880ca503076c2c085bd2501203604982df028a14d427c813d01da3e4c0e692c1031a068c0ab817f2baa5304b4187012d2e505c4068b7106fa5a663709230901b20345ad5697ad1a17de2c085f6ad1b31d48388c56ad07319c5ae967d8b0248eaa60cbbf0e022f345de8bc106fa114aa0bcb7b101a2e5a87dc1db2981410604990faa0734aec4e2d417024d27068209650937f1bf43808cb089db1d1cb3e8b5b09da01842c085c925fa055c2ec89bb9f0e477246ec5810c9a175481c871689db1d1cb3e84ed07d22702276c19f07d2085c2d8875f0b56408ca1387610b1e55c42b984ed1fbe18ec7fd85ef0bfa18044e28929137e1bbc49385810a1242dc46e8f8913752706030819f2046509c39389c12d0654048e649c1946e2702b41d6830046062402c81ccad0702340e6815720c63152b3ecc570ec23162b3cc1d503a2) (ReplayFast.packedGroup 6 0x1a4427c858b08a248ac2c286fd0c9a232c8be884b107e1c5c36a94f52ca2106c023846108ce10fc03592d70fca2b6c0388a568fcb0e0c57285252bd11d361f083e507d20f1c62d8c770e06101c91488cb10961d34636864d21ce16148d0837d0e2e2b7462586df033e0dec639474da28e31bc33d85c529f61b7c639869128b614a4638474b822e351226dc43f083a1214676883b09b5197642784a489e70e0c3a5444ba4561b7c93b437b82fe449216cc4071cc906fe1f4837b05b232841f08c750e56112c1f28c67032a26644ce83c70b120e0c927917d23d623244658c57102641b442587b110163d6c9968b6b0dba1b5c31785c903c21d041d486570efa1f9411081bf02ae101cad042d98ea2044c1f083e507d20f1c1fc86a109e6316c6348c630e561a543a688c908122d7483688130b920784a2183a91dca20e432e80a105b113ce3a8844b06f60fa41e384f3032a0e0c3809153101e326c64f953d191a10fc3268fb2901f0e0c2c48195078e1c8c970927122fa232446586430c9a41b44059443265a101c2048963049209fcaff823b189d13ce5b6870325c2232c42585890706439c3a58b632a7a2da2225c3e908962bac1f08add06f62ba41f28adb235223248368a9d241a547c36f8ae30e2a2b9a1bdc88709e6112c1f083e9078e0dec56e8aeb15b225042258a9d06f7221c27983e107d20dec5ad83e907c213cc443837b16da0fa41f084f3110e0dec1e3880f16bd0dee868837b10fa530c3d8972518950dee0ca8c7718b20dec86348c58ba61d8a443c40709e6112c1f483c7118a2bac4438b6c918b1604279870105c2112c1f083c7118a2a745af819507061cac8d4917d1196190c326880b16c640c41ab48c58b021c042de888715ba1caca3f88c515c213e4284809525e22b92443c19507064344a0090c889e7112c1f28adb07d231a41f08c5b0e560f1c92788cf110243445ae444b910e0e6c22584f313124bb40ab921889e7221c1cd8989191613cc976488793120f841f283e9110e316c63b8c4b0af60df48e28b5e910f26241f283e9078e221c6348c490e562d74aef9170910f26241f483c70af6326462c888718ae321c1bb874a910f262464c8b5b0b860fa44438c58993326241f493af16da26242bd91a92212523a4c4c4071932067c84683e107ca0fa41e3844b131215fca818c65193e31cc381872b118a16f45b45503833e163c9744989a22e26244c588ab191132660cf908d07c20f941f483c719163284633899b133e31d464e88ab16d60e6c4a08c569917101c643c19f0b264ba2279c3e919420f1c0ab8a908897322c225819f222e146c2848c86889713e40cf83e9020208542d781e909e213cc2b384170896540c2fe869c991713e464587510202266c4cf84092c55322e0cf91172da6322c2828c98ada713e40cf911707d21a4477b8ea902ae5b4c64a913719215d06706973f836e3562ac8d3bb052a17e418446cf8d9e0c229cbc27d272e0a1aa30c2551f7142be1709590928307843958940a0630924aff480f8e06203c8d4474f85ae0f443a790ae85e70e0c0ca870107a240c41798402a4d710fc282869528c249aab10c0710c9a147c87388ad115e3ebc3da9620a1375acc42b44958e561252747c64d1d1d203e407909aae7b4084971509b832a0b9c84d529f8ce24a7ab96d72d25753e1e06292bb1f0e07dab9dc17f0aa95cde1ca9312a553594c86d518d87c6463272ec19125511d3e84288530d2a14343a74e399c7239728dfc4ff0cf61c8c8df86952d5e22da9fac723090a5cdc949517faa7a45fa97dd3f52a3d45fe8a385930a6a45fc049840b03aa4bec0e6573982ae475ab9bc839119144761e6911c84171a543e580f10415214633d851910a15cd62bd86df2d0d5cce370940cad6b0e2c826526fa526121434a93352d6a233408b926eae63058c89b56c7871a5b1ab97c191093d59fe0ed93dfacfe44ea9a2d43727bd4ac62c38c3f80e24ac2114c229044e09fa529c88f2689294661f8a530a1e2942814c1db260a40a4103572d9f0e46720ebc1d707893d0e3668f42ae5717cc386830b06dd4a4601d9290a75f1b941be93aeabff0b84aff4db19b62154ab94c3e706e55c9e10288790aba175ab92c58326e95c8e00e802103e64db27a8c58d0a9e154c2158f50a13b0f2484e515983b606448ac571da7ee0432919d2332e3a38dab90c4bb241d5c76b8e8e47054219c414d970d1ce639341368e772e421acc73a5721827212ec073571f8b1e153ab8ece47054248cc71b8e4d04d609b412b8d591cee3904b8dc45d005619fc3ef57198b9e110ab8bc0992e2b0044070571382720b8ab88c14929695c36b868d8eae1f48cc73c4a219c8e0a8c71b40c79442031c0658a10944328840618aa8a5e73a549798e8cae1b39e41538e46ae1739346c7829f1c8d5c2614d868cae0f0a6c0734e4588a202626c5cd8b055a0a9c7224d8b9c920a7c72946db9b1a36541508d8a85e71b6c1795705904620fc3d89621abce440236dc1952c411b1e3cc802285d31c0436d82e90d8d41360b1904cae0705fcb2853b1832a4ec2b80d42d10414b2e2de81e10186478c2ed47cb8f9e23443e5885901e24b2ab7fc61508461f6e3ed8234adfb018c085538580de4e12221c04908855bee367830aadf34b1c2d8929cadef48b42b956f5872a)))) (q (q (ReplayFast.packedGroup 6 0x25762e085410bfe17b403c86ed131e25743b086df131e17ec2fa89bd8d36252434a8e9692bb1b7c39385ff0b260e8c2fd81e123ae48349588157116e544c84292870ec21cdc50296110b9a067cb9149578dbe282a490c4c909961c4606e8688852f172420a84190f7641b40fe929f0e8106ce2de887b0f7644fc83688790b020e8c20a85fb003a26f439391cd146e4e9c8ee86d50e82280405b81570aaa19c42c689f9087e0184b47829712da293438881b310d520c60f087271061247e2de85810bae21ec83687bb082a10643938f89274e24443a080b70b9e4baa484ca3713b123564ab9277146e25722dbc3e923f11696078845d11dd100e36f891285a71b7c5064249882a280a03cc9d3130e263c0078021082e007400b85a511aa2424284824900f20b4c47b859529aa421c4a442d3801e00844c7898713a6169446a8909003a005c284824900f2160420b85dd210e21e443d89491f8a41b438590a5123e06ac7fa892f0b6e0c92124c5810e020e041e4901111ee06542ee8f0110f221f4442892d100e212c3d8882906ae4684923840305a60924321806b05a2248411d8280a0230e043808415082e165404994ef08fa24f432191aa921316040078021003a005c0f090f90b7a21e443d88851f8a1eec41481fb2dda055c9869133237a404448489ab235e3e544a7818d20d140462de81e121f221ec3dd81fb02ae23fc2ca80932d11280e2aa88f38daa473246ac9d30b4a53c44cf4781890a280a2dfc19f222d16964e98987131e105420b92ef26da16942df88f30b221d943c088d3071646f40b191b10f7a4ef403592848f03535c44e88e28b7f16942bd88d505ae16fc88e8919141e1654a6b878113b523562c885a505ae1434a0085bf11aa4ebc2bd89d50f031b7c380838107921e0246ad3af0eca535c48845bf871658f48de45a5928e235428682d70af6003c010801d002e500449e84850b7e404436f93670b4a252445e81d922de212caf192c700f151163218f36a6db4bbc4e98987131e4db44a2894711aa0b5c2869401127a126420a94f5298e17ec2ff85ed19321a1c377867b11ee0ce41c58f06a6db4bbc4e98987131e4db45308a0b05ae1434a0093af140150062c88415082e14bc23b847904f23b7a9d7c5c926ef0784958536d8ed6105499cd4c729ea4cb60ab86d5252d4bee41096eca5df274c97792fb261b16f487c887b0f7642b40ab906d132e10542c685550daa483297dc581128a2354a97887b20da547c2dd909f0daa42dc49e52ef931e16dc28485db10f641b419252e7a6ee46f294bc5c923ba1f0c461909e93a71dacb078987131e10540078021252e274c9738541298e53d40c1833b06720c3c977893911ee0e2c78252efa5de4bc61c58e64a5df078420a94e51d5e3c6c2e480370c2a4ac4a228424a5cf583c2ff85ed0dda4b9c97794e512261b7c74852efad6a265a973c93911ee25141c586df2ada4d9a7d9c1951f65274e64c89d2a5631c9c24292fa93a7105c2c994d52562274c44e89faa563105c2c994d50b0a19344cb8593001e008400e80170e4e1b7c2e091c30df21c0401a954f033e253a94bc5fb0bea1a6c4c792970d2a39ea94bc9ff0c9a583c73b5011aa2e23248368415001e008400e801720aa17148169011125d49de2e794eca49f105c2c794d4a3c7058c8eb51cfa98e4f84a7a51c38e7e41b48e147e58a1a1614326843f0fc945f606191e2862b0c54b1c5173a5de4cfa8b7c1e703c2247a3f3ca050e4e25240f09296819f1c9c2e493a723ba1d04016809f019e1f9ca5751598b125bb48b99326a24b076c855918aa19324dc36f88a720da4d9a863c58f0aa140c60f6936c9f274f44b454d458b025ba2676c00f0042544cb6381889933172ca764c8b8b1e5cea643d70f1c6d27164e285d68f2f03c43cb916e952f16241c49158933b064495849998196030c54b49899fb642ca459cf930b2a473a443c43f083a22ca407d0d102c24c323d1d5ad29b11d360df83e90ec511ae1cf96c888cf1484965444b887e11043d141bf88ce203c3a681bf07ca0fa41e3844b0d2213e4294840708d6221c5328c95193619ec2e2848516da078494c48878d2214a44c4888718c2516c631446b8d2216440cf92d706f611ac23995ef1fe92626571945b15c9221e91588cb0b9616449d8444b8e9a1c9c233880f07ca0fa42258c69193e3254380857b0b821b7c33d94c90e76055c46088bd10ce212c2a289370e2e3d6c20d83770c865504575444b8e9a203c1e3922b119241b444385c108961b7ca7d89418cf62d92443d51f1921119e40784670e9a0fa41e38c8d190a4144928483ba0da547a407c3c70e9a119c1f49147191a203c644844b16c5203e1e3874d08ce0fa48a38c8d24a24214a208b6288cf0fa440784670e9a20ec575819f16da101c8eb81571d5120ee1f283e9101e31a40df940b14c9203e23383c724561bf4884880b8af2193499c47e5a5ce465a233c4670e9a174c1f283e9078e319464f872b23521f944648ae70f76204c836819f16d207842e48941288631543a083a912c60e6c33882891d52055c0ff8409016e0b2a3f2c7032352232c42596a288cf1d340df83e507d2101c2338c6914ca16143f2940b15d51f961f283e918d21c040cf8ea902fe2db462c85c92b55119e3a6872b0812101c0df83e5078e) (q (ReplayFast.packedGroup 6 0x173caab47e788d616344de830f0f96105400784190bf6105c00e84770a765124b2780610b9e575416d80e12aad169603c8203002e0074084898f082a003c04c960f0a7a1f9c6ad8e871bb2169474147e7931e14244fe47cf88d61f9c3e788d187c642ba3b7c1590edd20c61c189da8fcf11ac3e783e30f9626f42b48a028f9f1d8c3e5c98f0bf617fc2fa85ed11aa1bb43e5953d05a61d84b07869b29c617b42fd86871d2651ec16f94fe8f9717fc2f688d5082a1bb4a63815719321b5403c8203131e17ec00e85f5002e04243b0869b0f96236c078850d0fcd1f2e492807903b6263c27c87cf0a5e1f2c47788f50b0a193480886fd170d1f2e2b089ff123a1c462c287108ac303c49a687cb0ac24d2a3e7c4f9124a01e40ed898f11a60644476934b2cfe1f3c4188a0511a249b2476c8f111ea17249fa48d383b6234c9ef891091ab1d844c7807908d6249446a88ed0dbe17ec2fa85ed0d36451c74b88310d0e19ec74a48eda9e21054a7a81db14c2143447689d90ec233b450689130f9656d2476c1db1215235620a94f500f224940ed846b131e235467688ed13b2242e7b78761141923b636f8761131e17ec2fa869b29c63a5a46ac41529ea003c010818511aa243c4ae89fb02c6384a46ac41529ea235447694150c9a141436f8a01122606441698c3f14c10b4e2fd85ed05a523b6b0796b091ab12642fd85ed0d0e583c87748318d2a2812388c507256d13ce7c9846a86bf25fc9db89a280f313cc03c835f149a27a441889ed1266242c388973113cd1c4603c84f306be29344f4883113da24cc48592711362162420a94f50daa1c4403c84f306be242c4a5801d002e0e2c1c189df13f22732418c76113be24cc485838b082a41344f3858b298e53d44de83391cc913ce46a894b20f2252c0f6801d002e13cc4a484f31062252c1af890d139e24d447687010706454ca0589f513de172cb9e876489e720c44c7894b06be13cc2b8856b219653c49e890bd29c6274c4f9952d13dd274e2ff85ed07c2274c37690af2a023a5a4a4c10b284920c6418962c926f531c19c94f49063252c27985710bf617d41f78b9c89e7252c875894b06be58442ba858b1062434c7af890d139e27d44fb83c709e520c6b08858b06be0fe44a4435f9296067c1af883111aa164c83c961091ab29344cf4831929647441afc94b033e293403c85fb0bda27a42c9954f0df240044ef835f279e32641c089e7276624dc0ab88b125fe20a441885ab0eb6085a418c593033e553c2f1875b200659d409988ea86bf01e44f6898f06be173441889e286bf263c03c89ed0d2a17ec2fa869b033e164caa785ff0e1e40044ef84150bc60d7c46a8933298e16644f389b10b8605b4b66435f833e164caa7801d002e085c10a835f021604cc96b48d591aa2784b078e8ea023215c465926a91ab3eb48a388eb23be23546cb5001833e164caa785ff0bea1d844f6870f1932544c4f38157226d29364a58a4d2d493fd61bb91b6949b01e452689829f131c040ca886a8677153c19d85509ee70cbc19885569e03585c702c1830aad29361f090d50ba6280e2fd85f5173a1d8a4e9c1ed21a615ac83c83e1082a17ec010801d137a274c501855128a6448c14a900113a1280e199833913a24eea4e9c4150bf600742aa854f28a6448c14a832b13a126f620a800f0042060cb0b8554928b2764a1c894492df058c82b494992de27dc50689492d6a24724b7c98711fe410c4bf495d8dbe27ea49ecf5b1ee606f248fd0bd0ae243aa484c2f5071a4daa45cc39f25d11c4637e88b910e90b4ea79871105a523de1bf90d9264d235649980c513c520c62e291be8ab713f42dc855b0abe175c96c91a28a0701ac28147e7a9c63812285c6950e061d22235c07913050b4e20a84190a6617342654297a1ea21ea124c1ed284901b62de81db0a1603c4036935d2e4d01e603c8924836716f48b0407991ee16f44c780790b0214242eb887b20da1eec0d9872728ce54ec90686df0e8225bc4e18671274e02dcae941b3931e23dc03c82490b7a160428485d710f641b414b94672a3e25b448882db03650a5e28485cf0b7a16042eb887b20da07843939467052e247c3a088fb11a619c406e94dc8493263c47b85bd0b0214242eb8879210a24bc43d906d04921f9c906927705a5092647b85bd131e01e42c085090bae21e47e284170492126493b88310b2a535448492d111aa067c2354831931e01e447b8509049220c493b85d32c1e14f478f864d146e27ea418d4ef2c1e17d400b839f01220b84206828507ce0952124c98f11ee20c447b85bd131e160428485d710f61eec12448318b0220c451b8a008493163c2de81e103f6055c12449398b2a105420b809708f124be3959286852f434414b887a91ef267c03c898f001e008400e801712ba26f447b858913a624bc3b0841529ea1b542e5858b12921bf494988cb1096178ca2d8717127a14bc49c49f987ca06ac10d90af0215274e4c7895d13a61d8403c49d38e4e078420a93390b92283494993f5119228042e68296937b32644a281e10b921d84506869525264fd446588cd140220fc42c88991dee451c53087e513f523de20a8913267223da4aec079131e257439386df137a23dc90688b7210a4a1c3b0891c937b15042ff85ed0dda1b7c03c898f0bf617d48f187611379) (ReplayFast.packedGroup 6 0x252c08090bb09ee13c44c5869309f2149c4f0857f29162634343887b10fa21fc422906d0f622264a8f86bb0d7a260c0f6966907de590410e88ff1d0211740c683fb0381100e2358987024e267c0368419082e24e44c5851b12ce2634293892109e224944c180ed0796100a4b3c5ed0bf6267c093846b130e24e44c5851b291621fc44c887b20da21e47e2806d0832105c24c951f0cf61a1c4c18e8912ce13dc349899692cf01b407684e722425a2c4bf493980da10644b3446b824e267c036841908d6252c49c89678a56492c6db80ed11fe160c0c8923b124924e64cf898b0a3611ac4a5812700da106420b89390a4e13c449280ed2502100c0c8819b078e23fc4bf839505c2103249cc98b024e17b42fd806d0832105c343893909de13dc09a960f0f1924e6349899f131a553443f88990a3619eca95446b824e01b420c85fb0bfe008420b801d0bea17b400b8101290a1d3427b84f1287a09541868527053252444f0846a824f17d42f681271316194c5cf41278bda01b420c8417003a005c093810709ee26ac7be89671319049e46d899f0a42049c49c4967a92219ec4ef49398bb616f44924127933e24e44c6887b108a236c09382d512ce1dac290800f003a249407180c5131a17ec2f686870cf6574c2cd914312ed24e63b5874d024e0b444cf806d0a46249449c88ff2b5201842064127933e236c290806d082a4d84442887f0f42226449289d901da049c05b80c5131a148c9889253099927660368419082e13dc7be8693244626324cbc06d082a1aec35e952b0c8627649ed898a924301b420c841709e204044a585f50bda17ec4cf84ef0d3a03b420a8921124a16ac2e789970aee541c91d897703364d444bf49e380da105c20c84ef0bea17b4a48898d13c653c43298fbd1315278e4c68925001e007446d80e30a3203146e549e180da149c33d898c93bf1a4c46d899f0a4217b42ff85bb13be21fc44c874512ce10540078021082e1d5435e86bb13b6190ca95898b1e6e278423b858d0dda265c0c28e3093c301b429189e1001e00742e880e30b1a574c4de49e1931a236c00784190b662494ab390fc93bf176c4cf49db930e276616b88da8847117421149d5814604c427396fc80674f946114005806600123efc02b0fbd08d601b823492df15dc4b741bd8b1206f24e9c0372dfd15f60d196f48a8f15f42a3445386fa114a4e7c2a92929109630a842485770aec7f4431b86365c424e6c65f2165271e0358d4a934f04c44d349c38afa4bda4e0c6c92d0526aea73806c892f53a403640b38166125a4c7d1c700d925a62e2936492bb1054a9949578b0a44a24a4c5872b3d25160ca95a0926b0b6cac94919871e45923dfd5390f7d244e2bd930692230fb48194085800e0212487c38f299924362dc8dbe81e7173c079490b8b124b12484c1f12b0123ee2e5963e884b00dc21247498e924414b78488f84aa019c44748f58b7a45ca478c517207123be2e388ef0b42167c799919c91df171c06284a92532213c2d188bf0e8123b606285c50f7641b48ce81f70b46055c4e048df83b64312455c19f2902474a418c03926391f9e39992e4846b185490b82348f970fd43a683f68f2b173ca0c44818456002400e80ad09011e06a8d87808f1b51ec3c686ab0d5e3a323c6ce530d4e39423c0c21903d60a422fbc7950f1916960d596028a771144227446b9d0239847248c1d1c85100e2de90fa86bf0f84080943c8213062401181a1115501e611d839d04f901b603c806d130d01e601a807880db01e4492898f0f96100c036835f03b611acb0b897721f221ec3dd841520ca450c391917502122832235ca0f138e1724391950f0dc2282c8169277116e1e0441a435f86be01b403c892503b63dbc4d1435f88d6100c29d87cb13b601b41af80788a770e6c2fd85ff003a17b41ef939b05ea53b41dd86ed09e70bd4a65829480db11ac1f1806d215e100c49285a521f221f4425887b0f7621e47e285bd0b0201e40ed898f082a17fc010961709e60c2429d8f4f0bee54042c791850aa917de3808e6306961c6a29dd617082a26ac832850913b217dc084c58f118d01b649285a521f221f442588791f8a16f42c0846b0e62100c03c81db0406263c00e8017021201b43f390650a7629843fb924f11c514ee078853a8fcf237c8f8934b0e16066c4d5406da1f221f4425887b20da21e47e285bd0b021cc40ed91690fce01b499891f126964b5437c819b13aa444c93b86df13b11f9e2c0841511c61c043f388dd0e2e511447747e78daa1b7c6458a608b4b1f2c4cf453b861e1b84b0b8dfe88071f2c03c892508d6263c00785ff004217b429d86ed27ae061447689090fce100c0c889570a1243e494080f11c3a1b7c53089d905c21c041c185a526911f9e2fd88ed001e00840c293d70bfe17b43768e1d2c8e0d1c11d86890fce23ec33e8f2e8fcf1f9c4b78831225d23b69eb950111da23c450589c30b7a203a478c96f2336271a476c9191226419448148d584763ed23f3c9451415169629d8e1d0f9611ac2d287cf85c257522d2c53b1c3a003c01081850f9611acaea801d1c3a17ec00785ed04da0b6c0708689052a17fc2f686ed064252ecb8689688a771f2c2358415001e10642fd8417003a1f3c2d2858d137a0c3c3f380612baa0b6c13c80e108f214eca24964f11a7))) (q (ReplayFast.packedGroup 6 0x1894183947d04c2356473b8e371ce611744e94aed8b165152566c7310e5e0c9416d829305c2278c3da872d15da1c2c1c9947d04c2095c1918f772bea0064005823101c2363c6ac8e0d1cca28840db8acc95db1cc4397832505b60a4c3da872d060f0c1c191c3231cb52a6e98e800728692a2655b92d115d9003e010800f082a3c02526c7b10379283e1ea8ada941b4cdc9a54a05800e4a3a501d3f915d128063dd887b2d7a315a4ffc1572bea47741b787bd06ee49824fed56d2419278e3be87b5064a27fc50085a90ec216c42db872d1406278c50289fd133d2816502816d23ad280e3b0872114052816b028c0e9407163c2ba9067193928063da93f913fd262e290898a93ff1df43da89ff03c2172439685a92d7a28dc43d87bb03f6055c4cf8c54935314544d4951e93ff27fc192498b8b92176c4c5887a93ff1d8462b49fd8b92055c4f691dc93f71f048ce49f9ab12547c06749f78aee44ca4fac25306e527be4c5941e936b05b40b08b229367002493249a3ab0e57c23e3ca5306e90c96398877d0f6a07842e483250e5a1cbc2d885a90ea61d5c4f789f7136a26cc4fc899f0b1e262c0ab95f50f8e21ec0fd89a30f8647e44618bd5241a547c96886d519823294a0281a313e927e6aa896a893ef172439685a9225a543c46087c123ba055c4cf8c7e93df1df43da81e10b920c9439089f713f227bc4f681fa93f327dc3be87b5064a1cb42d485c9225a543c46087c1227e4774591815713b127de3ab87530efa1ed40f085c9064a1cb439787310b522bc44da89b3223e33143b5858b13b2262c0ab95f50f5e07ec0de87c3194a230c906951f0daa3304a2a9405034e27d630189f3a0320dd24f7c16122862c924f6c7c3118644b24d1d6bd198d1ed63be85c9064a1cb439887210b521ed465986e10e7e230445e87c110ce212c8b88d0f13462fcc39885b1258e1d5c66f91f91eb62c3a4d1ccb30b922a5c0ed89ed161d1ed63988c4b0efa172439687310b621c842d489a30f6a16dc3b08bfb0dc2076c39f88c10f82219c8b88d2113db46144cf47b59346172439887210dc21cfc46088bd0f6a212c4f68161251527b63b08b1893471c848a1477d93461df24f4c5810dc22a2498d49e78bae21ec836953a93c71cb439883e703460e5481795f503a1268e4d18b5a93bf4fe45c549a393464fe45b5477d8e622d7a126c77d0499276e349952c93471d841928b60931f059c5cd498783ce33fa4c1c5b10b52085ca13856b28a9186e1c481670dca3892270c61b0c32153a200c1a309c10e862c1837f0792422a192c5b107420c943ab91f886f30f244c143258e620de4192840107f20fcc73849838702160484548718d561d022a6c37f21310e86192873106f20fe4b5383a1130e15341e48c4a8a9b0de41928c4888033fe4b4f8bd2864b16c496383248797315c6258a3718a90c96192837916b50c9643885c90a9a0d241bc872107961eec409906d077a0c9439f8401036242b49d3815b829200b40ad86c4880317248368325006a2adc5ee838b213250b45ef43cb8a9a0de441083f9177a05bc1e5840090e31cc41bc8c4a8a9b1cc41bc965d17790f2e16b8a5486f3260c2d88379258e277c39880350dc22d1c4c789db0e5a0f2cafa815713460f1c39785ad0e4216a472d89e11cfa0c8c2e287550a9615343778b4b19e2186426888710f19277e01a85c90e620f2c0ab85b106f24b1c4c7872113be2786370912b118222f43da884b2515277e55d86e1252d0f2e2d88379258e263c70689df02c21cc455a83cb15b9277e2d88379258e00d45a049a38b620de4963898f0e62061c4d186f113bd268e4d19413158a0f2c58b49df8dce38b40b6816713b72a8c1e58a9a93b3162c80449a3972a0f2c5a7498f8e621cb42d4898f2bea267c378961e933f163c804498f86f2068c38583c7072e0dba4c6c5c903c25b7c9064379878e1cc439685b10e4216a4183898d06f242744bb91f9168a1b84823950f252e2fbc5f681570b2640224bbc3f907425a9c7324379931e0de44cf83c70b62085c0cf83f912ed267e39893e4932f4e44b3a498f8e62316a4c6c7312091262e2e487210b521eec83681fb249a1cfa4c3c7571e05260e3ab8e7092ff40d43464977874239924b3c525091a4a0c8f6494b988a1a5462341d38722074a420c3a3108124e62399242924b2d546108acb23c6305a3b8c7712941248632f923e827704ec09b82c88fbf11743ef48ff8cbe1a7a46dc04f023601ca32cc03b08d50a8615082a9055a0a7c74e42a1854236a414e8db485430a841558d9c85c70a6c17146318bce17a434e401d802e007408344e989d216ca118ce232936385418f8e2c80eb00a411894b100e90a2e32c86311fa60a2a428c3b529b51776012811f00e511ae0a88184880755cc2ee43fb83da4d3a1e9c6df2d29049e0368415083217ec2fa85ed024e0f4c1fd898d0a4a263c2e684cb228e262c32987610c9a0b4c34489db058239421fdc67b0bda17ec24c8687024e01b4007801d0bea24944f1852d0a52236c071898b0ca603143268dcc87a7049c24b89a300da105c20c85fb0bea1a742778525131a236c4288924824f01b420c85fb082e17d44cf812708d6261c1fd869d1356268c27780ed020214ac4a5898b07a646b21fdc46b130e049c2f685fb133e01b420c84170806) (q (ReplayFast.packedGroup 6 0x4c8267dc6910a5a1d8438a953d073e33ec33d8d3d1a0234c459a8e638c9a10fc7d94cfbaa7a1c542e5830f1cc2390c3b08e632cde33ea731c39f0ec22bac37096551eb539862e5858b265613843074e538e4641ec86188c8913f1a5439185c50cf61214b578849116e227a728c0b30b6523ee17087151ca2172ca9e8e430d2214b42c593b5058e036447d813701662144af58183081a0a04009814d0726512a728c6910a5a172c2c5953d1f9e50dc4d194c71ab753d42fc86cb1ab5392603597369c87162cade8cf10c1d38e684b85af07ca42540d5875100da432c2998569209e474c06d84cb007a38c61708144936b164c0cf81ce89d3173489c40af80ca16cc27480ae8fb71f6c21240bf845a089c05f498f936a263c5524dbf9b7e3ab2713c6c90e1d388e1cf92ec9bb30e648cc4dcd9fe20f0a6e5c45d0fb936fe765829d1dbd36f671b84199c8e0a747264417882e1064277806c9b773b4c6de82ad1e0d0bee17d8fea803f003400f81852a151b4e7738dc9053e3b42181c6010e0e008c18186d29b6f17cc386955c8397003400f8188838b072c0e24dafadae5b04592c06d23a520c6b568c54847300e4418823885430a845924d9fa68a153a592cb251b3e0abc74c4d9f9b3e0a946d74db598960f5c624400b8032002c0704da980123efa6cec62726a9364e03082869b17179c92f4d5b9366489c9fe4d4b8e022372690c2db081915f61f3857c9a1f07440ce895299ff14849b18f4a99db420c0d192a899bf17349e14b239646232a663c6f1064133161dd940f07810c767328e37063a3832652c6e10a4248c218fcf031d5638e418f831d1e2e401c7134c1b83c220623e5c2cf058a187cae44777810e07323bad05123511dce1be91c48a9305b42a444318b76547c28a930286371c04a1c838323420564923804f0ee61ddc3ba87e3063608841aa43f38c5e4842019cd2500661f2c3b085931a4a024401983f325ae0e741e38ef7086231bc6308c7b074e3142218cd250066164c60d83f301224b5c1ce81cf02ae0ddc1e3867b194a1c9ca6f8cc50d2213e42184cc598fe31541d38c64886314d42ef8431189e31e41d38c5e994b32945af443191d21934ab78c550263547cb5988bc8067331421881311a4a3bdc66f90b917822f1c0198bcf20aa01dc5e544318262331c218839d0ec21ea466fc16f178510c60988d250ec205bc019c03317822f0c5df83a7177904c66638d250122164c2e98127033e47e480188b9039e16ac2d88fad0bc604c421891d3008a1d94a44828127aa56546d082cf12c5331e2c98cc723f2400c2d581350bc5331e2e982dd12c60b846928ef700660b74346867d1e293316692839f05c233063b087cb081932ce8368847189532962e38d2518b6164c048819f25ae073c1bb839d02ae1c0462593c918e654f46368585190b19ecb9944a98a3219ec2544c47800e01841708241272d31168118725873e440c0e646558e4a19543a04c3f870e59d2611c5430e7530760ab95548d774a348bb86ba973b44249364b958b92533a5a3c73107892c961508ea11d820a8c6dd4b238f6225140ab81bc962f172428c80c50cf612a48ce4acd8c9a147c35f4a038b7a46cc7a9471d87023ec438e4a018d521ac4729446b830e11ac19f49ff852a4d6c14981f10b651b6e6c586da93df0a4c484829493db0e74b6e49e38b924892307d4f521465942231c587107e1ec4952846287f70fbc1fd44218c1e00c421049d3815a042a08ec11d1b25266e27385389317182c7a0428b813e0a8c14547dd804a1f724c1c12f28691ed62e791388a1f143c28d8c848a1f143c28b8a5c8efb197cb6844a98b42168c9f684a88e5b07843fa43cb87d2562a192c6eb0aa50c1e2e48589152e0e24a148bee824b19344fe400f801e25cc4f1800f064a1df43da81250ec2266a092d37911f9003e3be800f024a1ed42e489ed227d04961928761001e278c50187b4801f0c1c192876113c61ed43be85c9001e0f2c3968af90b021b7ca0481248e5b0784868887b0f7606cc62a43cb95f6478c66c400f864a1d8462b89e3060e0c941f4877d0f6a07842d883cb001e4eb44f746ef82ae29ac28d963300ad003e2d489e3001e0c941f487b50e5a16c42d68a19134a160410b8983135215aca3286ef0c4a2bd49ff84d0879707842e485a9131614842ba858d0bae21ec43e87bb20da20fc3d881fb213e2b640ab957f189d0c1e4f18ad913a60c1c192877d0f6a07842e487310e4216a43aa876107962f7c2c491e31352411cb5e8bdd17b21b5443d887d216e1eec41f87b117ae07ec281c51b2c6e015a1e5c1e10b9216b439085a903220f2c62b8a01208e27bcb3e81fb03fa1b542b3858d01da055c05b855709ee313c09e841b0a06314a4e9c5a90e5a1df44f189d30b922ef456c83c72056556c8c7815718ae276462a49d393a61c2c39687310b521df43da81e1064a278c1838bbd15b20e4ca3e8127223e162462a8acd13b24ce44d989ff008e22d2566c1e115b2447c62a8589032229542e487210b52280462b81fb03fa467491d904713de055c05b92b318a2355c36a858d0aae10bcacd49d38f6a274c192806113c6375478149d3a4e63122183c757060d1cbe0f085c92cc24832183cacd064a0b6c397923f0e620a4c3da872d08161d4cac38c872b0e1bc437785410c32) (ReplayFast.packedGroup 6 0x308624c8b4f19b2336c57c889117ba0f948a38ccf0dfa58841bb8d2097371c2c1f396fb06dd2d5ea158bec969f2da40b9c5d302e61daa516cd0d2159268e2de93a49287595c73e43cd872a34821d0c1570e4905ce0b985bd074229841e6817303c216f487c887b0f7641b40fe80b70e4e4fe43a086712ba631521d0c173074207842de90f910f61eec0fd88fb82ae388a438ce1f118216f487c88791f8a23eca338c38901f387c460880f073616f416f840d0eba1c9c72688711cf50f3687c887b0f760f34610480f901e43e443c94091f8a4b44acb493fa35231921a1d51506850f360f090c4874316f40b983a1127e0f343858ae726f2434443c887b1f8a41b463f8c55214a2f2c0d583f128ce30848b6872721a221ec83685bd0e8219c4a3387bb03c207f405b90ad110a20a443c881105ca54541d582d1019e10140db942f19fd0f365738c7f193e0f344d1493f82e616f4573937921a21c9c62a887b0f7641b49d3874128ce02dc33895d31841249643c887b10221eec836815a874305cc4928c6507422b9a492cc6515ce434443e87b1109621ec8369379074631548d092470c8601aca68958912490e861d08c7e91f74b445e5417396d205cc63946c7833e408c36348d1a0f22f2a3b3cc55193e45ac1e8c3d118c905ce0b996a4879f424c64f417382e607960f2839507be33b40f28c550ba61bc41ca83df0ec64334190902f008a417a0f2c1e50ece0f3a407cbed13d22f723b3cc650b7a327c1f187670e620e6c4688a6121f221ec3dd88df18421c2442e88d48ecf27a462a41e5aa3207945e543cfaa322f2a0f2d3b718c905ce5b48c7303ca2b9c0b985d3101e06ac1e787830ecd203e63f87ad806a2f2a0f2c1e518e5153643d90f683cb05cc2e981e503da4b1c3b143cf8b7a3154b2b880e83cb05cc57385d31922434443c8fc503ca0f3c2a68c11231a1dbe16d8a248a9b48f4076838d07be0bd41b583bb2736327cb45918d1212446433591f709e608ec16d81a71efa0cf40c2803b2bb50f3e3a388c483cb0794573437f82be1dba0f2cc5503c732fc5e5417391f62b9c5ab8c7318ca05cc5b441c181aa467a0b9d0d1110a20a443e87b1109621e4842817303da06542c181e303ca31fc1bf81c1080a327c39890e923420b440358643050a52ac14041e5878e0fbc2a68d2a83c741fc63f4173832a160c1878c2d127e250c5cd8b4f25120dfc1e787ad10f2462c0e08a2d1f8a009c0f181e5224205cc0279204985b434443c8fc517963d8463f4b5796ae31925d5c1950e020e0caba4ba7a18a168ca214b8789760b3a5abc1b915cd196670e82db04761c247da865904f923ee5b48ae70c973194868887d0f625c9462a41b9870638747324193871659d441187b11096208483687bb0b921c9c4cb86d7215a4e9c3a0815f02b202e433981930dba55642b186ff270a407a0c9c6490c8a48449c28193203d063eb3a88250f3a208c3d882d700e223ec88081b90256118c325818f0326057cb7348a39eea491a39cc5932e6e228c01d951282b707841de85c9241a47749d3919302b505260a4873893471c8c7f248fb80e25c14202489f9e4e3abc1578dc490670b3c1628cf12b911f2e05988508e7752dc6d042a187ca474a09dc73b0b961a4438a858b2a7a0b84030813b06761f2c419860f0bce17a42708d93026e227cb638cf129b2174c34682930542258a44fc2e12af520ce19d86eb1e26576a3e5d53d0b16172c38a813b06760b8439d80610d2253d4aed81370f961a346d083fc86cf0d9c1b48a5286773f3c19d413baa7a172c170873b00c220cc348852d0e2a162c7308b29243e2d5ca9e87150b16172c39d806105c23984594921f1c8620cc348852d026e268c4d99227113e23ec09d80b31fce0a6244fc5cb1c861a4427c87611b4230ac617889f1859268e348953d0e2a162c2e5873b00c20b847308b29243e20cc29689a296af0a1c4d1cfcf1ab6268a419c73b0e2a162ca9e88331cc20b840309539117202446c981a116ad2cae66188ac965350dc95c473b96522eac37e86e10e4654f438a85cb061e398472186910a5a13e43b0858b05c22e1c69e839f174e171444f873b117a212cb59890b16552e9e370872318861624a268695191d2e1e5948bab0dc21a4429684f90e2a162ca9e838906fa2e1c3268ba728b6310ca9c8cf2970f1bf439186bb0d2a2e1c2e2873b117a212c38b8585174f33d4a9c8b2a970f310ca9c8cfc96532eac37e86e10e4654f438a830f1cc21a44296858b0cf633ec594837d19e62e1c67e4b29aa7a1c54348852d17561b8433d82e10ec22e9c32686a70d6a513c2c48b29073e1a8476c4cfb85c254e41c98c430b120e24a2686ab0d4e3b52621c6fd16662ca45c3c5850c9a2e1c8084ba78cf61b843918719114a42149438d2d0b0a47145d34bab8e2a54f43b08cfb1d0219ec6218d310c9a1b8438a830f0ec2162ca9c88fb166a34741c489fd17553a0667d86e12a7a1c542e5830f1cc2390c348852d0ec2162c1709539072634f41c48aea9a7b3b6c76b95bf26521a6a621c67d0cf6310a67dd53d0e2a172c1878e611c861d84348852d0b160b8467d8d3d1d0222e404881a1050e2d5e1428b5713453a0659a8b31161a19ec326837d1e1934f6370830f0b120e2476d95bf26521a6c76b867b1a7a34046988701032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1714937401f803e2da224bcbaf179507d600396e4803f2b9c0ad8c91092e298428c80c50c2207d400f83e11ebe06a42b782490ec219642d686bb0b4e177ca2991a509de0ad480b8fbb0c66393c74486b51d0d1aee0fa801f0c2209243b083e11ebe06a424b815b1922298406285ad20f254a46168c648b5b16b435094351b2d19665308c91018a1aea24bc01f02b607d4308876103da1d442d6849707c23d7c2b7856b049203b483c8c910e9216a42ef93e723a6327c32c808b08f2010c71846598e22340c699867b0e06144432c471189fe1c423a4c01f02b607d430887610ea216b41f08f5f0ad609240768c910bc6327c27c8c970e23506c42c88cd24d91846573861114c2056c0f18c908c232f2c00f81f50c221c4464f91db191231947d68a9727363152388c761003d184600f876103ea056c6488c9f0c2214b45e58c910a22476c33d8e8918ca2cecadb96c68c2318448488c0c8c23161c0c892b5192d16b664f8695192d07d60fa8ae68a171dd463241f5803e16b4308815b1922171c591872303ea2984062872d19ce1bf433d8519266a0e0ca058d1f1a2a14a470e8e6a83eb1c8c0ad8c910b8e1d443888ce71a3e1bf433d850b27ea4cd446581f514991c460ad8c9103c2171c3ba93f51a051aee34680e72cf60ff2308c01f0b5a2c8c3088c728cb3193435d4611803e056c64886110c971cb45304611a12e076464887231eb21d843a886a10c221c44a8f88c10f82220c62a461199221a3433d894b1d2516b657385ad184231ca2d6cb23003f007c5b4436d818a23c200fcae7003e16b43258c9c83c719ec28c88ee803f2b9c1b6801f0b5a32743b1815b1922434443d81b903c60f840f6873107f643a432c41e383c630e22d6c36d20f2007e00f8ae689e716b42d783be803f007c3b141b9a0da1eec308401f86da056c2e88c9d003e06e463241e399221a3433d83831c3a39b200fc1e302b631541f1838d2142463400f828d051e1d2427985ed2c291d261c683df05ea4284385968b231a4464484866b116a13ccb329585067a00fc9da471185be1d121b6cc73193a056c64893d71351056e5ee85cd02b61d848a3836d0e223bdc2c9951914c2178c6088c070a3e149432686fd262a3032388cbdd228e1d843a4883717124f145568bb117425a8c3888b9c906f0db45ee914702b617343b08749106e0f8486982490ad603b486585e314c2149450693c50e462c24699929316ae38746908c409613251459b940b1a0528366178b3c906f4f148a38ac51822301c5f696a3114a212c842901124da20dc606474986da23440ad436d97ba451c0ad85cd0ec20db477b859314c2178c2928a0d17622e845d687110e461bf40788748941b29845848cad03b628340ed91db0ac2340a506c585278a341c69f819b14192c262c99513072a068c1ef973700762064451c18905fe598a1b6cbdd228e056c3b0836d155a2ec45d085890c9a1bf4388926d1196212c48591a10e2e2de45c486d52d8d1c4634986952a422eb21b6cbdd0ec21c44584871117ba1d841b68761228e32b46618a6100e2228c6174cc3a78a064464f81db0e463dc465fc3c7215d1c463888ae6981f172437091c28e23076c5ee914702b617343b08c0f2196178c53085250e2234e42b08d328e232cec53083df071a0bd420690db04ae0cf40ab8711192d303e8418b3a9613303c5844cad9a72476c67b48a391463192617cd07281634e2616d40b1911303e8ed8b3c86db076c1b68f6f16122a5c6564baf83b6327c7b78c6496772a5c62a436d86da2cf22b0c50d0ac1056e0ad8c7295f303b4b79481987360f7c676474587ca0e34206436d952e336a105d4432c461d120dfcd05175e33648788d4105ce17240f08a0b14121c049f4907106fa206460787f3078e067c2db821b0aea3874b3c415b82b62f742e6836d1dee164c3b08a610bc61c9c8a384f90a4a2be41fe81bf1a72510c32688bf11321b020dfcb3b185a03b410581bf200530b6a2188b7210a4b348d48d0296770b5406185932a265cdc0ab806b127f07dc8bd812a8e730e541f296d70e710db65ee815b16d2451c1fe8b3b127e1d843938b3d1a0e34e4a2193c506da5a8a49fcb3b02b62f745b483fd0e5624fc5abc8c920da510a59dcbdd16462da40ad8bdd07fa2cec5308e3918592cee39581e10fc92c8e3b08c9e928b1a543a447e58b92510c89890c482b725145ee85cd1dee164c3b085e3228e13e42928af91c3a1d8464f8a6103620b6c20683c724a2232446588cd119e1eec409906d107e216444c903f037e056c6038c0d0d2a1f920add18302b52be65d88ba1175a1bf4b17420b84162f2a4a2c9450ec22f724a2cc9f1c3a2be4617894516462cea4a2c499169e2be46178945037e348259dcac5243a2c22591c89117da2d5c1eb8b22928b2cec9eb8d0507064eac8d493a907ae190c32688cb0daa34dc70e823b29a22514047846a991f0a24ad24c438ce2574a617cc9f15f20e3469083e5185b2b9c610c89117952f7624c8b4f19392be65ee8af92b06061c6634af989322d3c66c8cad19b62be48d487031196212c8a396a3199d2f760c38c2117ba0b7c06e86f10ec6173471c8533228e05140a080591c3a08c43d58f7b09952f7624c8b4f19b2336c57c8e3911222f72610ca611842061c3788e1d0641082e1ec820b192d) (ReplayFast.packedGroup 6 0x282e33d884520da128cb14867894130b748e549ed8b92306a4f0cf9903ae180a4e1c6d52015265694b8bc0932705f43ca49919fe2008c1468b468a9b4c1481487bb0aba15324b3d2c11ed925862e4895919a9256e95d8f872e5a256c43d81570b46106c8368ddb0e7d256e06292bb2e5a21ec2d088451e99176e80a866689fb13f42ed941c92b3031425487f4929716ac0ec906091e333c47ee48ef91de008a2edd2d90bb523be0bb9546918f19e436a867b118e1d0245dd2011175231eb1291750836231a468d447265a42da466d20d1979232e529874e91473f6c34442158ad608521e7c3cf0bc5136e2bc84fb09b5226e07e819f211a1d44036910f004605ec4da47cd8f9a0cfa443c17b048a0cf2438d1db15b521661578d8e9077049c011483794e229fc8788a8a904b055c2cc4819834201ec0ea4817a46e2f62407c5cd12cd202611d94cb0f9b460419e46f78a4a1bda3dfc5c3113648844e1441f835a22d47f8841e8f5b164ca6b81a30e1655141f890888e57164c39547a78af2205a395c39d0e551e7634294a286eb05ec4f6432b83560fc4385874f06560dd22f2c5e50f091df62e6852523d91de60d587828ecf0404592474f8e160fc4a69464b9c1a39cc2a18e7c89d742f41f78571228912c625884bf0b6510a6009819d26750fce80e8da0832f15040cb43578be60d5a1a1c67106850f461e48a58879f16ac10a43a1a2621cf21bccb151622221c58943578bf21a7a175c1011d790b4e1d580cf854e033a0cbc16d106105a69a38105004502f62e4816113c102be2c983f1212a5be48018fad1fbe535204fc0af003e142c05e859302d2065c1698a61013e2f2c8b380ed193e31941e883810ef61d3c4128c970f3a557c7b18c90813f142c00f80af017a05a41698a61032e06c45e591d118ca027c63942d3832e1d945e591d10065065e0b78a6105ae1f346324169815e02f428580351a4a298416b819711a205a20cbc4e5179505c61c8896082d331cc88e8c9e819317343bb85e2817b142c05780bd193a032487c88791f8a319438083811ec247fc5e58c89033e4744b658766819331941bc8c72817b142c05e80c914c20b5c64e8b4f018a23c4076816907d62f2a0b4d0f90b7a031443d87bb05d631ca064c0bd015e327446890f910f61eec2de8a2d18e502f628580af017a32745a781db21f221ec3dd887f113221f441f884b0b0216f44c88995019231541c393a102d207f40ab8c9f2d0a5a2c644869305a503268b483ce817b06c464e8b4f0b7a43e443c887b110a3f143dd882918e641a417590ad2d4226444ca8197033202f4064817085d707840fe409f870259d441087bb20da1de440f88110b9207841e4872723ba44b49d383bd013e0ea2060c4e722f1027e3a080c1013e52bc3d393ca85a7145432690e52a56157cb5b4193a1d615ac86540af815e2b9a0afc701032a17241c581e10e4e43cc1e491591012207c410882302be0564175880710221eec836884b0f620d5c1d493a7241a1d048d0924700a2027c36e865707e502be285838b05a6007c32584eb14c200d4b3a882110461eec42587b1162e32441d0819318ca4684923864300d61d94530940b03da173439883ef20624f9c64485910a5e11ec23f84290ade11240578f968ef317245d3419389d629840c98c7289d71d941c587790e62319481b8993024e2f2c3a890eb03da0fbc48f943d192e15ac2b791d32196398c64884eb191219ec27f85df01163a243be847e8ef3044c6328c730e0206541c590f30792207c4108823100e1eec42587b106ae4e9c87391a10fba407a325c01f0ed50b4e169801f2d49125e28f9011107e125a1d0cc9114c225644ad9147180e147c0c742d38a160b4c83c87ac85a731cc169864b003e0b4c63f801f074232743a881e10b8e4ac464b43a18ef20e845624779ac322f2a169c2d318e5125e2c48071245d0b4e00f8765092e0b4c2858a6103272b9c4c8899503251dde1f881ab0e1614bcb7c821b1fbe17842b9450b803e31fa169cc91193a142c16985330b9a1c2c86591470ad62f2c1f892c72df2413c8e98c890b5e036c32693188a1732448a38bcb0ea232242828c96892f007c1d0cc7f2c322b9a0f2c55f255d007e00f8b6882b71c1c1b7401f8742007c0f2815a8743142c1d0801f02b6546424b4775a3de0b1a388c1a103a9184699981428a17007c0ad839503460f7c1d088190ec6164ca8997370076228a1d0c761193906fe09391d282b731cc0ad8c91037e298400f86110742056c6488a61003e1c4406285190a16544c0ab81e10b8e19ec315c62b03fd1c463a387628743146406281e1033e171c1d0867b0c5607fc0ab8e1d1d510e860f0972d0a3203140f085c71a82282450585b70cf607a40f5862b074207fa0dfc1bf003e18440ad8c910e22142a3a4c5eb0ca506fe308801f033e06fc2c988b8837f007c308871102b63244218801f1a82282450589a5037e021e043839b0ef11c460cf839507ca5b046d794272dae01b43bb908902f62e6c3b1461198e618445e5815b0e223242395c23b0f7d1c4639585c70cf61d047bf88b68c23056c3088a6118e61cb4648461198e6327c3b0801f02b632443088c9d101e21c2308c5c70802184464e85db107621ea35dc80d22fd19661ca902e8c2314542888d368b5b1bf428c867b0e46)) (q (ReplayFast.packedGroup 6 0x1b8409241ad835a2a0c53583c9074d06b6380858514b21fcc52a406580ca0e04905406580ca0054348953d0e2a13e42e5858b035a0e5c62d8c5f026231821cbc5c90d221c5427c85cb0b162cdc9d887bd109a22f44638c6e835b172c2c581ad15fe2c140988b02835b1c045d08b1310022c42032c015019201942e5858b14ae0f449d891b480cb28745d08a1a802b1f6c00a8d25002a41e4064869107f201941c580bd0e2a54f4296816f15822afc3b28ac313b65a2a05ec0351425019600a90790fb61c54a9e86910a5a0fe40b787652d161a4c1cb83ed0e6201b427c85cb0b16172405e80650f921e0c0f881ad116a4fc47718f8127fe1b5409e82d1080a207c410882310a641b4425873d0e7e57342cf855f09b219ec60440bd8b96390c73080bc872f2b0455f87b3158502f65e5867b1d1a02f47d541d78192153a00ac0c907f2075c1c0838b002a20540b78b9d00ee2ae200ac3770d22162c1fc8015033e59a496b837b02662cf200ac5cb0029075e064869109f2172c2c585c9006a075c1cb83270fb654f4685855917ce2fa45f585852d66193433d843f090a22f482e91d50cf115661cb87db1a1654f406485c903ae0c9c03b8701006a172434884f90b96162c7218e610e3a300c6028bd7164619ec24286e110422154746940d080a1564b1a471d8e0200d42e485852d6619343de8857109a22f438e8e8d118e1aac6048bd9087e2cea3edc0c903ae153e01a8a38864f00d434884f90b96162c2a084991dee451caaf88151482291438085850c9a439c21f88a7115a1ffc7d784610836153c2a886d502ae05fca068a3b0cfa1f6c193474ba1ce121450588a6872f1a44064803503ae162c1cb874b2a7a2efc3808b1715822afc400cb232c891d2e34880c9006a162c1cb85c909f2172c5098a43102a4ec431dc7bd109a22f44634397806a451caaf8533148229145098e631029075e1fc81d723a21d920ebc5cb07f2005600a8ac50ec90056348858b2abe14cc3b2801503ad08968a3955f14a5086610d90230215077e6a68d5702361d2a0ebc73103da41e487583ef043251640d489d30789063e2e5858b059e0b1c0538a8481931a4427c85cb006a063c06481d7238243740bf86d5298e106c0ee953103be50b49068821117a5bb4a418be683bf2f8c1c08b9a83bb067c1ce837a83af03240ee80350b16075c16b81a31c9a4e7c1cb8bc503aa1934a5f41dd831e0fe43b280c90226067c272858b03ba50b441096ed187e31220eec2d71c9a28f40ab90b11cb608940ee8381070e328a0eece4d0b923994202827504ee09a412f88211ab239dc71b8e410f7641b44f180290c16014431781fb22ea44ac3a086d703ba077c4d793828193063c01a80c90c7625341c585c912b259d4b808bf68c77063c06480350d2213e48a38b9b07162ad2064c18f07f21d9406481130b9618eca94880103561c2c1f8821b2046579408548018b9220041c5891105ae2564202970119c5200616b88ed1042200420248eda85a23b4589463b82261a4427c863b03565be41f8899b0435032634884f90b1603248a3863b8c760e2c4889675172a2084a168ce092230e2c2e5858b17b918ee16b863b10030e0456d463b880a2084a168b95162103063b2870b2df24b1c1f8857303d6030410d40bd817a3ea20c7c11307f2063c31d91c10eca1cc44a88b5702fe531c2e58803238200d4348858b132612b42d981f122160e04987894e8c77063c348858b07f21d948e881d703465a2c48894d50c763094a9b41d7806a0b5c34884f9173a101441088ed03ae451c5e341d7973a2e545a78bd6831f00d408983f910021d944a8818f05ea1e0c1f681ad034e1f240eb894d071e4bc20ebc7310b96162caaf8a7f00da3fc44c88b4703ae27fa0c7c3f902261d944a88035031e0e041c58ab892a3172c00a8ac4831f0fe43b280350b96162c0c78ac5129a2f745df494d8b922564560418f87f21d9401a81130d2213e42e5858b0a8212648a3801512ee2f744a68951031e317a5eed3b122c525de5ca8abe900325dc83c880097972f6405e8ac0900300d44004bb18d9a267a5d7cf47150927862e5858b28ae2bb43f3940503de069c4f049f39366259ca62810a8f8f172ca6396510f8e10b49948bae93c3278438689f2975f07c4248932e8f8f172c2c5965113b21e5438386cd116a1f1a0e9c1a303a52e86a1692fa973b0e041c38bd0973759d45ca8821285a2fd25cac5cb0b1647ca5bcd15d17e92d5e2e4895922160e046304b4f8dc20b5c202882310961c643268c5f2a222f12521ca792a22290a59ec381070e299a59dd29b09b12cde2e5858b166d2c8e33d85c916452cde9d888232dd910462138410964b48048e7401587de07b439885cb002a44e44b34b17aa2217242e5858b27621ef445e8bc70cf219ec58b4b238f7641b433c8b178e821b54b0091749613172c2c585052d651ece27f85cb0b16426c3d94801956a2ef405ec38b0dc202f40b085a313c62e54453880080cb172c2d980b3078100562e581ed0e6216cc247849107de4f9c818858b14fe48b4011914500ca3e9c00a8ae78dd65012562c1ed257d2ab6270865294ff06043ca4a71838204fa274c50509bd1136274844d1fe129861f881ab1f5a5be47ef821a949b0bd48f042c9a7fe50dc1644a2da16a42f2506c19f1ea9) (q (ReplayFast.packedGroup 6 0x1dce3b98ada8f5b1b84386477395b243c456e43f580021dcc1fa8be517e630048788bd487eb0fd400091f903b2320c62e8c6b2d3a31323b9c001161e2bc458090f1164d1d2e8a38bbf177a2f142c287728e531724391922b0e1a2324370906d28062f6238ec40708123b4a386c5c922191c261be927c8dc7000464146bf8d7e1d9409d86f10e52007a35fc7650d7e2efc5de8bcf1472543c3b985c9003e16144ac8691178a14bc5e346bf87c207b4a8c824921a6509c2b581a9198a274caaf867995c6078c50b465980022f0a31dc00115bd182638689f489d322d4ace44e38daa1b7c86e809e81ff123429380ff14e1124617a8808891301b408089aa87f305d417b8f5c853b0a6c14e829f1c6e4d5c6c743d381ce173c7a443798b9e4372176c1572bf5075e004849082e31724896400180021b8a0b7c9e9157103d62e185c71921036e318880e81935b2465a40158c9a0322000c0f5006a075c36f86bf0b8615ec000801502e20fe40b780db0b2602bc0d182ed1dee0de424491d71182055c4338599039e1514049881686f3068c5e98bf707225a4488b8bf485db075c35f817107f205bc06d80af1471036e0eb86bf02e20fe40b796b505da2ad438596b50dbe170c2bd81ab07e21d44827806d258e5be48f4821b23a616bc3498fad14c203b42b985e101b60de424488b7118222f4429886710962b841e9880b1666157c27440db81b6132c5bb84ce85db5ad450b416f80021c742718ef702de0bb4380838121922f020b7c59302de316c8eb8157141905be77b8701070205bc864867b18dd138e52b87010702432452c43f982e2075cb5a86bf00020fe41ff91d122d2349451d43ffa0f22ad21fcd6b500020fe48e883ff1dee138c176c6df17d22f4433c88c110ce0bb4b2f44e3870205bc33d8bc687ff5ad41fc91d114710fe650b8ab50dbe15ec0c98adb2bc6229c836867915c505c635f81d700020ffc1fc84e30b2618ec0b88be10c122ff20b8cef7192a164c0eb80010ea201b40b888c110ce597c1e981570b3246bc66841718dbe4d9c46689eb02e118ee2c98a73151a182641291d687f300041fc865907ea18243808381219231da304ca8117e232c44ee9167284e226a1ffc1d70dbe1afc2bd80010c120ffc271c4e303ad0ffe38495e3116220a41c083ff179e0f1c81246098d7e0d24304859320f218ec523460983ae41e4304470995022fc465889dd2cd2200c44d43a18cfa0e8403246bf806a1afa248c4910ff51afeb1681d70f5a0b5c384874b0b861afc4ac8bc68d7f1afc3858709034600042e186df0e962ef41c895450b26535c5e081e10e4e12248eb872f2d361f9445b8157016e0f1c5d9881103a6457c1b982f904a609843ce95148d7f0b5c384874b0dbe170c2bd86bf17c64f94b4d47ad83ae58b4384874b00021eb48b48bbc8f5b0b5c36f857b0d7e2efa3a5c6df002a5aa43a5878387221eb23a5c2d7033e47442c986df0af61afc62d86df0b861c9c8eb8ff5132d1c26b5a8ab52d6a170c384895915c51c26384871d0eee00043a583f103561c2c82796b50dbe170c2bd81e10e4e122439789970fca230405b83771596219c56c81270e9e0dbc2a2825305f2106c3ce84cc8e975ad43848adc8e3b5ad456d889d15b91c260f692c705ae15ec36f86bf2d6a2b6a35fc70107023ec438d4659ad6a4f045868b1b07024322304d6b51591138eb5a8aea8003005404f917110c622f41c391110c9a05b4402860b09c60004304463baa722fc2000c30f0de206c437283871e1638b40e48d77005200043c387d32ad63d02304c30f002a1bc404f85598dca05b40c38e2c89c70e1c00a809f2cea297c8b841d7802a027a064c6950d7e224c060c853210a49aa019cd27298d005601980c90b160fe401a801506ee0e1c06091c10eca1eb4a9c8a3a818300541c58377006a00cc1fc8765156a1c2c348858b0b9606ac96383f12df207ac10d85731fae138c530810a802b00d42e4869109f2162c2e580c103ae14b47d690cb002a0784a1688a70ab2300c9588c048ab31934b5987190f7a1b546d840158d22075c2c590cb0b963eb429680c1006a172427c801517f22fdc5fa8b090c75075e0eb80c18066162c2e583f9035603043b28a6121c1030601981ab0d22162c1fc80c08a9f1404b3f44e5871e5992057c0af09c9108e30484228a8f1c2cb9444fb8a02492226cc3e70cb11286014898a884312842104487866256c2225c5c30a8d101630589ce87db010cb9043d18b0a495a010c0212cd50f262c4893c874f0e6438443978826112a193c3ed0fad077628f8956835b0e6449a416f8b825cd20afc5891f11049627d8f82817b141c4ce40658b92237a019c3f9006602f40b78065024a01dc5ce4125806600541fc80bd02de1a44a9e871509f2172c2c5815f17c604945f3415f80ca00cc00a83f9017a05bc348852d2a7a1c5427c870102be0f241d380770b96390c7308bd91f5243b20afc5c916f22fdc3a58bf8824b04c45f440bd8066005406486910b96162c40a83812a2228fc46b88d90b920f241d3815f147602f486e817f0dd6531c193848680670054032803300ca067c064812506ee0dec59e412580ca077400a80c90b96172409291472a5206b453a8a7926ee29ea0d6ca5907920e9c52a41258b9201940ee8015019206b453a8a7714ce) (ReplayFast.packedGroup 6 0x1614326884310961fdc8cb8e4915010ac657e86e30dc207ec09d83a1144d05c60b88cdd15fa2f840008cc92a32272439c87d3196105c60108ca10dc605c40fdc01f163a55aa0b8c1fb0dc60c0414d85cb0276162c20f8bfd148e1b840b880c30cfa0b544c688bf02ae1fc44cf9651056217ac2fc86cb268a0a2434483d31b65107e64c87390fad0c06371813b0b16172c0fd829b1636289c06186e102e2263445f81570fe219f416a965120120accadf86cd062e48fc77f41fb8dc62baca8c8bce804300844b141178c86470a010c41f0042045c24a844d18ae07ec18088a118950c060c881db02ae058c00f813b0ffe594453486d510ea22dc4608fc5210a1f0491e934b24da46740768cb90d26530465b41fb83b63dbc39185c9036212ac0fd902b0f860f1c46188750e823124b2b83010cf63142255c1db1ede17240d8815702c6007c09d96510daa21d445b88c11f8a1f04a0381fd078e312452a8301018a314224acc59089b008454b8116883f1ca408b420390a20b2a08bc963083e0084101811722b6007a1ecc0b715f1045e20f8203004211342558117072a577440b41178956315c65081170b1e54e40ed849507b21eb224aca8b0b921c8c370873f100223042e787c1233a346a08bd5f30b1e4efcaee8d091cca0df46748f7f092a455443b82db0f720c4c0c68e4d03ee22e408b883689572cfc58c83d90f5a2bea226c41f0042080c22684ab101e0e546508c5703b6298c370880110ea173c46089fb192512ae6508c570956205c40a8e64902f101c738481586fa319a35fc58f0d7d203e1ca82df0ac11afe5d88552889b080c574441f8d7e080e01087650406107c2268f3a8feb23ec43042d985b239c2226c021089a0ff23e3c6fd07991136226951302ae0e542e481db0ffe07ec3e188c310ea0b6c9cc856187be1032226c13b089a295c1ed87ad14a9113634881db23b615843fa8c610a4a318a20fcad90eca2b2c20f844d0ab3007c37885588cf305b42e18860889b04ec50b441f83b624ac00f87ff15ba076c495801f10e20f7c0ed8301022619e2180c5c90b96162c80d89bd13c21b5443a88c10f8207ec0ab89d9288e1e5436586c906021f1c20f844c8407080c62c46bb9dee04ec35d8cd5003e23a466842038eca2bac101880f003e05b43788593102a0e54a899737007606240a888172a72475c546481787be0c54206825706d5205600f88151dee007c0b6965f0af63e3c43188a7117a1fdc4238d00902b2a049e68708901f04ec53242038042076c3d98021101e1a4410185291cc239dc2e489590c9a34c2407c5932abe080e0898203021a4b3c6eb48098c9a4c2a402c0b708363e32400c5c90f5a1b841e3887507fe23040ab908e889b11342b947ff9efe51023d7d6271b1d1d2e34a8c7c892f1234b67402180421d2c24b87af18ad1fee05b8c8e8fb71d344e847bfa52e31d23d7c11b0041125e3df811b17c2172440486fd0e4617242c4858b027628ec24b895917b242dc21394470daa055c4f191c31192190c949902717b5125e09d8a3b0dfa1c8c2e4858903622f5c0388fa92386256424b851f0daa2f645ed96510a4a1eba3dfc11b036217243fd83fd0f7e41e43ed801f02c6218440247bf8ffe007c36f87be8fff451c2e595290276203c0d8881320b21ffc40048138276172cb288aed13662814085951c901f25845394805a3ae32f23fdc7fb212e0764402911f003d201684b81d907ca509c84a90790356046c0d88aed0daa3f2c2e48c5910ea23043e081fb02ae2764383839306dd1fee08d87fb07fa17244028809803e058c4304805836241643ff874d0b96509c57688018daa36d438647ff87c234823fdccb119a226fc1c19153003e04eca058a728fb70f9484a95291f5a06ac811821b021627ccaf2870713b11ece495801e8f5f4a446b8474b80421ca632c862ba4e20004664811b8dc205844f188a70f5e4a2a00ac64d0b0a147c37e8945202210fc00a883f02361192254c64d12250086010896287ff163c0d1899f0aa61c1c366836e87eb1464254862a879b16143268c0e80430fd401087628593163ca76967880430f3416483ff0cb200845de4659800231321ffc7650042544c0ab86e1132900861ca81a307ca1ce464c802085932b641e6863b156a425c0d583e50b5607ac0f4821b07fe1724370902d116e2304842886722e2007c2c589bd0d222bb480d95bf05322b7449782db15ca14940b495291c860b221ffd0970b5606ac1f2821b03d2247448d8b1b02e223044339171003e162c5768fcb05b60e4c2d2836f00c6270459488a8879b0ffc32c83df0799196683c865887eb0fd43948c671942315c8788c748e531ca41fa8ae92a322f32394c3f50d7f000464043f58d7e0fd43d987db179e4f743a587288fb71f5c0cf85932c221f6c62486e10e1a0f1c4bd839f21111f6e3ed8db50b921c8c38692e10daa1b7c464801f0f76204c83696510e82055c3388c4b03c20ea40ff8289016e0b6c16547db8dfa067c384801f0b961a44ab884f921e2067c2e486e10e1a40b41e388b72006509c4c0934102d231c23ebcc690fa731640cf85930e021c24b08801f033e172cab885c90dc21f4c63b81e10e4e05c483988b7078e20d48019427192a2684242816919351f4e2e4837d0e02451c63b87f30b0a32323d9c6bf15d6)))) (q (q (ReplayFast.packedGroup 6 0x164c2e5817f064a1132466c5932625231ea6f8727173102f632680bc9187164c96b46798cf22162458c5e928611d2e3a58c82915b41b442c48a9a4ba50f2274d54909d1094e13e825315592286a75914a911f18e4447489da6521a7a44dc67b1135128e24284a29127106c449489b8b125a1a251d1d90945224e422906d2c49118e231882290ef00045b24875806a00045a048718b8a3242430cadf00e231e242cc5c12729215e0008a9c90ab00045b148298b8253e209cc4c102711f4e3e98828904b20946a44827904e1552211c02b0845065e00581f282cf20c40cb8167153920dead7868890533c7c6b8845d1e311b8ea4986e2904b35a41518d62823f00449c9411d823a35ac6dc811f1dbd207e7578dc505463b3240bca211b1d1b2636495868feb1fd46ac4813800e5c5214ac29b0529043e213810e8573029c15c938a901f01c46ac480194b61ffe0008a2a8feb363c08a8dd681c30a6c070402580a200923f8c5a925451f964c78af08faf32040008b6a8fa71f4c78d845f1add1f4e22c845b1ae51a6e7638eab054a3c52270cde3054a37b2090cf211d5a0abc6e140b381661f2c34d411d823a048218bc5cf09c10a4e14d8292843b3bec75683171c51048e916821c81e738741cc80f2823b048c08e402180420a1a1dac6cb076a12523e3c6c1168100960128072824335240908d708f67048c73a453988a214e23d6ce37055639e23bfc851296d10de2288436820f044c08347738cd60ad615a936e8e8700a406684a0827304e416080e68e7f11c47e74739800601ca394c4e71f3d1c36a568b6c8dc734bc69a85111a751b0651580f116cd1afe3268b488d771994abc869b81d60a6233cc6df2ad918aeabc8fe68ab336146c885431b31132ea7a84b90d2112aea8991e51d51126e2f585f90d111256336873688af382c70987131c1d0fd62e4867b018a0fd20ffc16303c21724a8f88b7118220d43e0886703fe126c22543cd8b260f32226d4c70b16172cb4b43cd833e07421d0c183244e573a180d2331cf10aa61548e3682e339e442c8e36818300e4b8b402180724b2200ac021002a1d8c0d880c102e204ec1804171818206c40b88301830e007c0b18e0c82e30a6c0d88171136649fc592858b0b960a6c71b8d8f055e288473c866519e21a220b8c29b164a162c2e59651201256fc365923f1e9227fc6d940c1800231340d881610182061c70640c183620a6c2e5858b164a18ac09d83010d1a039c6d0840b018206c40b0829b164a1a3409d80e7079a26cc0b88db2860306c40b0862b02760a6c5928691060226cc93f844d05362c942c585cb29ea515c1d0444d83620a6c4d9927f2b7e48fc469935b1b65107e26684cb0b5e228a1e6ce151c560abc6c343a1862a12e42058da08603162ca6384b91c2a38ac3ca82ab055e0a9470d8d871f423862158ccf11145082e1f2840c83f70a6c0fd4171ab7e0a5200ac0150ec503d612b8db2802b05c40108765002a082c15883010742007c07a87f50536039ca35868d089a0a6c07386f114da392c0658dce87430a6c09d80e70d1a0f34536867d0196371a180c2b10b263bdcaaf8723288622dc46090850f8201949438a6e85630ac48ca801e85630e8414d85cb0276039c1e681db0b921c8c33e94431ca622dc46090850f820ac4a948301250e29ea158c723288623043e082b12a26055c3bf87c7151d0f360618d8e8743451c77b81db0b921c8c33e94431ca623043e0806505620c068c2951285631c8c3e38a7684172b6410582b1003e061c37883008563082c14d813b01ce031c20f420b83b61ecc09d91470562287c37e872307990306a2b8314802b0054060820b0742007c378829b0d1a51ac36f8f2e874303041d0420b8182164c2e68ef7228e557c2f184f907421c8ca2188b704164214036819f2a321ce49a096ee874319e400f40c1853604ec59280c101ce1a341d08457147651ac226445785362c9409d80c101ce1a341d086910e4619f4a2188b7210a113437e83cd250e29042948a44889b030c6e343a1853654646d08db308121e02105c20b1475030609d869109f2451c2c9955f0e46510c45b90850182082c9438a4484171c8ca2188bf1132082c36086950c9a3012060c69109f21c8ca2188b7033e4d0464c87392a3242142c9955f290d005600a801f0b86061c14d86f101821a34180890112062adc57a946b0e461bf436f857b0e1a032c47491c3266a0f1c6e78af30c862bdca1380e72a924e1a180c29b0d1a05b4370867d1c65030600f85c3228e156457987230dfa1b7c2bd864d2385005609d801505361a340738ab505362c941d08db307ca41e40d5951b0435005609d858b0182286439191472abe2bcc00a8af6818304ec2c583010dc221d48a3955f116e287c0608a22874351643b983e108ad0c06061829b164a162c09d85cb156a451caaf8813265256fc995923f0d361e346c78c8727fe3e82158c6e12dc201920fdcda127c633c47e64171804205c465086e305620c040fd86bb2c160e8453941fb83f60c062c981db02761a4427c830114e601944b087e50f72557c2cf92ad19ad0c062e5859303b60a6c18086e10b9219f424e88c10f8207fc0ab86bf133e59441cf85f9268a48fc752441f8d1a1d0a180c69109f204ec2c980c31332451caaf86e1093a2a5454c88c1117a) (ReplayFast.packedGroup 6 0x2c0c519912c92bb142458345498b7a007c0c385490de2560c0b686e110c638947178e21117a0d2c84f8afe888f23e403788c507d2003c2de85d303561c2c96391e92df241e4a4296c10382165c49a887112ba16347a884472c61257607686930b7a3f7c2b985750bae21e443d885320da506ca8f8b1490e321c45894935803e15247c887e88b2f14542848b3283835b0403681ab209e0a84a4280fd0b5e41e4a1381c12db63f7c2b98597085e1344b38865f1b6e249a470c87d0f62238247ec06f0cb115262de85d3003e4f5c370854891f301bc56c48e1a6ea3172456d37918d521c62c089e68ff756446624717a602455c94e406f80de5a9233bc1272291056e17c815a868722b443d42fd84820d1a091c3e905b622a208ed267272d01be0378343022623141f48399023a1f240f696d50e620fec3bc898f051e0a341d382fd024e4d4c09196d5051e0fec17e935304760d1c46a86eb1f8628b208ec8c507d20d0c037811d05b60e642de852126c221ec3dd906d08ca19dc4e08c5a8cef08ec290936110f63e3c38581ab2dae0dbc7eb82f705f2182409389c52296027c33b89911392008a33bc6eb03020d1a08ec34300de047446241f784760e642de81f7016e574c33887410e7a26ec8ba41f78b7a07f40fb85a302ae5584823411d8b7a14849b0887b0f7641b4232823b07320b6c43e884b02260fa408e812711fa2b6c56e85810e0207b4b6a873107f6263c147828d074e0bf44d74465a74e1c9c3a080b718850476290936110f641b43dd8879102216f438581ab10e20dbc1728add03c24e9c39387410ff60eaa037c8c50686047423289a310f63e3c1f4893d2296027c33b88a9134621ec7c7914b127a21f43d8884b108a1484089896b1862491ca059439234201bc61d86dd0dae19148108b5912d230f233bd18d182d11961f488a913250e5e49e8aca823b0d0c4d1887d0f6220fc43d906d0f7621e4462852102260fa42de85d308ce1cb439393a723ba48343a080b70172055c36a86710cee19cc1cb81b307320d1c08e8465138230d446885cf12ed1196135973f1cc90476089870b03561d3c304825704b604740ef944909ce56743af853f12ba1fc21cbc5d311f22b542c08a370dae2b5c46885cf15a65494326841b08c20e5c48e4343926a2684868887d0f6220fc425887b1f1e160c46283e9133e0b6c1cc823b0686273c4e088e111c629d4b6a873107f6263c14783a705fa01ac321935314ee146caf384650376157c0ab95610e2d273e1f4823b07320b6c38581ab0ef25b5c1b78fd70c1223ac17b82f92296271404f86eb2ac606048a4899113933e5c05182c4868708ec1cc82db0685271630190bf20a619ac32f82c6938343442c18701287226fe36a899c926b268446283e9215e24d44548a58926b24d452449bb8daa055c1a349afa6a6190c38b86d5068e048e01d8122934323141f490af142d22a648f88a92da9267e1f490ae933b21f442583832686468248ec5c9123925362dd894c93370e2468941678a82059a0cbc0a5032d26660008d1886370c6c0de41098212060a183d5a9060d16e62e58e428b33166468744fd8b7213f2181c5ff0605265e1f28dae88ab172c4ec41b5a1a221f43d8883f109621ec7c788790b06146c32690e7036a11524cac245068e00fc1624993927a2b424c7c3e104760b6c9cb8fef035245124a8c5210a362a0a492c5bd018614844e2486b9cca39c41a78e4088ab058c225886b08aa06ea41cc19f20e91b161878089188d15363938951039908e60cf823924fe0732244c06d0216018cb6b8f8506e50ef68468489221d0e461f28391010e36ba1d4c42f2a4905ce0ed8172833326ec944416b83ba30ca0aec93d147d02860f087270a9a43dcabb887910f624947e28811107205ac0ae933f07520ef405086c5033246420b9c67d131e1cf482d8172932308ac9c48f96931f19f406585151f4506ce0d9817287e70fcc758498da6d20a1a4c5d59921ed06ce0f081b28d8f049c85f43438e4e07842de90d110f221ec40887bb20da47749d3920d0e82055c05b86d506850fe61c8870b07e20fe47eb86c692f742ac0de4413882624724bbcacf2afe30ca497c92f23b925869b8920c9073170441c43798daa1b7c1bc495982ae05fc8eb801e92af068c1f38c448317055c0bf93050316007a49ec5c9127925460ab817f20c6007a1bcc379003d179646e8a8280a717248be96bc804f4684b2d9247037a057c322802700a61794039494f946e007a175c10105d615bc10d494da8da5af24a2c65f20a5077628f8071109620fc3d881dc927b268c43d87bb20da2e9a49dc503036e437c46e43d1ad7a473428e807110fa20fc3d883d083bb0f440ee4935ab324342384c7010e1124be85481bc89471714251492b96ea23a45b9485b908e216ca0d491d8e4e247232ec8650b42197248ec1e110691f962a0800102c61f922d6cb4d0b5a2d4a48dc0712c99159621f858503361c042b2925a9223486c9af446388c659d20f2c0710b0e0e2c28f96752c4219340f2882292074a849314871871e293202fc05f1f491e7e2e08870883f10e420f412b91821e7c09549019f02511c476c09900b7016c02f8fa682474a5409148df8c9a2e0a450c6df114123660008b5e91af27c4000893a8c372df455881870c35234e2c29140889b)) (q (ReplayFast.packedGroup 6 0x23141f4821b0b6e16ac2de812909da06cc00f858f059258749d1894a82532314013819f07d2086c2db85b100de04a4a44886a8253009c0cf837b003e3d4c44287a1118a0fa420682d1043603b42db81eb03d20764037830b0a4204a4035821686a3067c1bd816906050c2e0cf837b02d20c0c4ac88e30e490c0e0cf821b010e1d9a130c72306a108e64f48cea842f009c0cf85bd03aa07342ba8157207904260038013021107e63538eec82d308b42f782270c021bb419f41238be6362c97a406f804e067c1ca83e5212e5b5c84a821b00de0b2400f812320ca54642768c4a824705a4013819f07ca086c84b85b100de4a741ca902309b21824091848909ce15f40318f692a321a8c9cf96d7212a0b2407687450f320fe416882db04ae17b41b686890472107c6d9896c82d3009c03784d9212e16c494e839507ca067c30481232dae425410d82c9003e4e7c2be80630e1616bc81194272a32174c0b4830b1f96392c0fc85ff060605b44ab93d30f4a011c7c7967110f6143c3f441f9aa3213b45344169804e01bc26c90970b624a741ca83e5033e1824091857d2dae54643a283f904c215344754123833e0f9410d90972a320e4480a892680df01bc01383e5212a067c0b49571038101be013819f07ca086c84a9427072a5b5c84b951902461694031806f224e55c40cac127291901be2de8027024601bc1f28395212e076400f8f5310f61eec0ca815703f2103416d80c3182506560cf83e52a320e54a1390232dae0744ae0830b0bfe1c92037c06f14a9048e0138169033e0f943a2817b024505a60379097033e0f94811821b284e0e54b6b8489024e05a2091c39525fa52e40e6406f87ca509c1ca96d72a32067c2df8391077a265cb9581d5039a011417095c1050e1d2418540278002009c037812321a206542c188e0832b009c83c806f024600044564123804e18ea037c8fd004f009cad48216804f085c03788c5001e009c8688195189221f43d883e920b2212c0f690e902462eaa0cad079004f085cad4821700de2314013835f032a41649c0801f07960e0a150d0d11946234415043cb85b60f261f4840c832b2314037800f042e009c1af929d032a0e0c16d83cb0792425c1f585ab03d6489c80391df0d46110c16243eb85b6425c0f48fcb0b5607a480a92690f460c2a1e4c06f004e085c462835f032a0e0c16d83cb0b9e0f2480381512bea060c85b85eb0be6110c01d86531b250f2610b819500de173c462800f253a0f2c2ed83e903561c2c827802707d61a7c3da81e903d63f2c1e443eb8be61a644b3830a8797018495343c98b9e155c20a842f004601847eb4383a1a221ec836893d184e4834a8f86d5185642dc2e790d110fa24f40ee8c2886bf434443e87b1107e21ec836858314d20664906951f25ce29b400f88d10b9e1bba0d2c7c903da0694916828d1989085e10b81ed070601bc1af800f07c2009c1e489a30a4221ec83688f9126a0fec1e587b5108e27a458243cb92ce1b3a1e4c38300de009c50c89e914350e0e83c821686bf23e41c1835f13d22c321c1c8f9042e07b401383eb01da0d7c513906521f2450c370801f10f221ec2d1859f0e42278c429972d02ae2cd42e7944722722cc49228b3886bf453447c4351868643e21a7c9e915fd0d2e20d9482842f2b749fc88f88383419400f41b382da280a013d6a5042e56a403781c1118a0fa482c8217284e003c2e990d110f221f4429884b0f62009c0f6891f21d60d7ca1e93e70d2615ac0c6806d01da26940ca8667036646841c183c908561b8c29b8447129233320d9cca909fa32aa0cad381003d009e03781c1118a0fa410b9427004e0f2c08085ab043615ac868887b1f1e21f48a5801f276251544798ca2804f009c0e0806f118a085c82c8583069e14241f49427060a434443e87b110f63e3c00785d3032a06cc29b914b287206f41c1801f0daa055c72c8e670b1a154c1a885ab21d238fa0d9ce7f1cbe0d2c735419599464ebc6544027918a01bc10b81c120b20fa41758499284e0c14868887b0f76065428480270a6239fc72f8e6b0696328c46881b2804f434443e87b1109621ec8368879022616f415094392cb61b7436b8cb5137226dc01381e10ca90a8624c887d0f6220fc43d87bb1946329c0d991cd23ba173c28141958932434443e884b10f61eec6558cb9032a0e0c0d9965b0e0246e466641c180de231410b83e9001e174c0d5870b258e47a4b7c9079290a5b0482781d90d260704076806d21a20a8443d87bb1106434443d87bb10f2214c2c1834f09fa32dc28481b323ba1fe4223c4fd09be10fc665434f997226a46694217888e23e446283e9042e0d3c48f835f287a1a4c2cb80ed09ee15261be941689ef2c1c42d8b04869f111c47c806f118a0fa4a1383050a920d3c1e581010b5616bc0f5821b0ad615bc2b889bd20365bdc27b93ff1f020b84b0d434f91f2111c10b85bd0b2e21c41a786e129c10d3e2188afe842f111c47c806f118a0fa4a13800f05d6085c0f6891f21d643a42b58667003e061c3789583126a05b43708e2512ba38bc1a78e168ccf173c333889d28a9085e46283e905d601b422388f900de509c182854912d242dca2384270b1a14c4b0e8183007611e451a856f042d25a622388f90b7a25a447c85bd12d61b846a58b1092d7114c47c496995fe) (q (ReplayFast.packedGroup 6 0x32406790f910fa212c4628017157628fc0b98be32042596c5fa4173819256a45e9801707ce0e340da80c92b522f4c87c887d0f6220fc00b85cf0b7a2fd402b90f910f641b43dd80c922ea07dca218bb682b31634a238427216e14c40ab81728293015c98240cf8366160487b88791f8a4b4443d906d0f7620440f08499002e150439393a727f247340cc894d005a1b5c0a4923d02b2033c1d582f10ffa1e4c4c5938e829300b4393887b20da1eec43c881103c2033c0a483aa836b1634a238427216e14c4199913d2865015e28d864d00ae160449d41b38b02005c2e780c9036a43e49fc88d1036647320dac581093247340cc86d502ae06d41728399068106d60f085bd21f221ec3dd81fd20da21e4408872705a625320d9c19910fa2adc5eb883f0f62140a0b9c1bb066601ac9044165aaee270c0cc414b996a2c4407fc29721a103ee0648abb08ce2aca00bc01f20ca05940d981b5003e005c0ed8173029603fc37885770b7a176443d87bb00ca21f442580fb2cae304c628888902ae06f4624819b02da48ec8028c4e837b049c4b983e3072a5a2c38587e72a1a1a6434b879d1fae08fc06f93b4836b007c2bb85bd0296176443d887d109641b443c90850dbe445462c41b3803e15dc2de8017029617640b2887918a64b540d94165837a052e07f80fb029645a41cd801f002e24f439883e3019205946a28157040105b6380880a829705b407f81b5029505ce29085770b7a176443d884502e5052e2de801f0aee005c2ec887b1f1e052c42288791f8a076c29081c118d2066c91d934b01da326c7be8c9502e7031433d859b02e5070600f85770b7a176443e884b18d21c044058c8c836b098400f41738aee16f42ec887b20da031433d890d18463e2a0b6c01f019209845e740ff929e312c00f85770b7a005c2ec887b0f7603fc032887d109621e47e280fb02da05cc51b8c5b1a8a1c040ab880b207631b20b6c0ff01f6007c4a7826118ee06d400f8017129e0b6c0b641b5803e005c1cd81a3129e05b41f3815b09b206d40b682ed1a8906d670886ed1f8255f20b9cc1725a230520b6c5770b7a176443d87bb00ca305a07fc0c9129e2f0207dc01f0aee005c07f8f5302da05cc56c83990b7a007c2bb80171ea605b443d8f8f02961eec03281b501f62bac1f18d20836b007c2bb80171ea605b4565417381fe007c2bb80171ea605b451b8adc82db21f43d8887b0f7621e47e281db02c6064491e96c32dc503fe17780c9177a007c2bb85bd05f9005e00f906501fe005c52a40ff81fe007c991801f002e05b447d8017003e5aac0b6d657111103fe00b81c1037903ee7a9887b1f1e15dc93c81b4802f007c07f8f5310fa212c0b6801701f60824380880b0dbe351452e817302ae40ec524420982da005c00f834314ad080646a83a681ff005c18140fb86863d4c43d887d1f1e1ec407d90ff142d03ee8a58a1a802f005c0b6801f0aee03ec7a988791f8a08040ed80fe840305b400b835f003e03ec7a988791f8a076c1008cbf1e9d080600f8f5310f63e3c0dad14b15b5052e1c682f5061503ee41590ae802f05b400f8577002e076c7a988791f8a03ec07fce23215e055c1e3930907b2082207dc35f003e0c3c1d1857724f225e44be8adb02961bf40da401782da0d7c00f80c90b7a0db44018bbf0e06005c04882e12a95005e043839b0e8e024471182e1215e055c1e380170aee03ec5e28083004655243088bc909f21a549ec40fb8aee146c91a93d9178e1a545e480fb01fd005e00b85f500da0804295946086db007c2bb85bd02da0bf61af85d910fa1ec40648ab521fe0bf21afc01f068715dc2de82f5071a3d4c43d8f8f06171f3409384e485fb03245df416d803e253c17e834302da076c4fb8c4a82db032451f8bd302da1c248358be30a360c2a1a1c34303b627dc9c08aee868703248328bd285fb253c1a182fd031629621a8c79124810d0e4a7801f1ea621ec7c7914b15b90bbe00f894f01924e0455d41bd81922ef2050c3c707ce463c48289070141052e7a9887d0f6221ec7c787bb10f23f140ed857702c625bc0c8923d2dc6112c0de86d903765bac04e882f00621e143db876d05de052a185c40117e9062e0c58e228607032451c42fd81922f0207bc5f701ed085e2c7886f06ea438a0bdc17b05f908062fa85fb0d3a105a0d9c5bd06861762094c5bd12b5032601396a480df1dd416740278252231403780272a3206cc0648201003e085c47389cb0a42152210bc19f0b6e16ac1f4821b073e0b22100c16d0e1241ac2908a74819304a40139519033e03244d6839b06f605a2064c129004e067c46283e9043616dc2d5806f2a32080465196bd0e0221f4425839f05920324405801e8403009c0cf88c507d2086c2db81e90b6201bca8c839b06f6007c10b8303107215a43af8201073621aa181c5ff061a59646a24217804e23141f4839b081a0b442c081b30252067c10d80ed00de546453a892505b630c20d9c129004e067c46283e9043654642de810100da06cc3808303042e1c241be801f115627942849698842f54644d6821686070e6c1a84217833e086c080806d2a320c0c4558cb9003e142490c86df02ae23748d78cb48367009c0cf88c507d2086c080806d025201bca8c89cb19ca0c0c45585091946007c0b6906a8253009c1cf8027033e) (ReplayFast.packedGroup 6 0x1c046428c0a82d7046c030416582ba0e7c574415d873e01841c9837702ba0e7c030839306ee1b842c0942121ee21f4425931b15b50576064816f0b0603242de85d910fa212c0b7939d0ac6242a0add4571fd651520a5ca851065007600e89aa81ff559c47840fb8d661adc77040cf8f92569a05cc2c5059e0a3c3434065944a1d8c16d918c80af015c05c806501924fe45de40578172019402b843101921c9c4a6867d2d7a21ec83687bb0b7a11945dd40b981922f04032c065019e015c9fc8c510862019606781db00ae005c2de80650b1e03ecb5e887b0f7641b40a581b902ba056c28a867b01fe031405c913a82bb5af4b5d887a82b7005c2c789ad1362309c651819b2cfa01840acce23012203b440c81771411052e65b89e919c503ee00b80650b1e033c02b96bd10f641b407d9539025203fe4238a6881f75af443d906d0f76005c2c781db0b7a32dc370914d03fa4c1439e849d1a3a02dc0ab8671187a15f4b4482db04b60b3a032c057019e076c03290f9196621ea067c0570296033c21887c518c1033e0a580cf0736005c0bf858f03b6015c2de80ff2d7a21e443d8fc50f7606e407d815d02b2145c062815a82bb06e43dd81db0b7a293c5ac851702b744ec33d80b9a0da21142cd8ffd0171056653a823b2bf61c044a986d5033a3e542f240fb8736005c0bf858f0b7a41041bd8599031a3f3c99f8c8b078e1b54a7e82df01f5052e06791c1002d02860bf858f03a6068c1cd924f07ce15f40ad825b2a120d1c37580a0819f015c0a580cf02b210c43e28b0482b316f42c1898721a2262c43d84310f7641b42328c34819f052c218805702962b8c39381db0b7a160c67c819121a20664abb923b10f221ec0ab86d5013a204420987bb20da033c3a082e50756088c15394af0fd60dfc07789f882972b7487c887b00ae31bc0dc918f078e05aa0a4c52b088a49ec27440ff80ae31ba05cc15711261552032ccb701fe2c4a02bc0b90296076c0328057002e312c07f8149069e163c87c86e113d221ec43e89e3109620fc0ab8521288e2024670414980ca052405c814b002e173c1f38add072a59dc1ff4149817205240ac914d047105660a581db0172015c0a480ff002e453458d90f90dc214842c7887b10fa278c425883f02ae202468b41498172019462540b9802e05649fc8065002e173c02b814b234e23440a480b911a203242de815d21ae21e47e292d105422a220aec7c5194d02e606480170b9e003cb9188d10e4e076c2de83e720a6313c86b851d0afe21e443d887d2596100c0cc81652aee204420987bb107e055c36a93a70aae02e420d842d072615ac30683e72dae57042a382e50bb618f41d58603044652bc32b86c30fd6222c220864708c105269fc8cd102922bf20a5c0c91782052c0ac80168297019402b80170b9e032446893f917ae0f4455b41499346077443e406580ae005c032858f029643e443e80170b1e05fc2e790dd288e154420d86d50a42520c63640fb9862352c61d40a18736542c1f3870b29aa15f40e98f790c823d94227406580ae028407d814902ba43448c7887b078e1eec032816b8732103416d8c1682bb2bfc29089930b02066c1cc82db29ee23d20a4c017014203ec2e980570b9e289456e858321a2064443d887d24761eec07680f100ca05247be8c7082930b6c0ee8c3a81f7174c06480570226005c2e78abb02ba43445db887d03ba2fd416d9021144a2f8a050c017118a015c2e785bd11a203ec0a4816b03160c3c0b985810f8a02820b9ca0f1ce105ae0b9858321a2261c4c5816b10f905ce0f087c500a62b3a0a4c0170ba60e3451283e70e16052416d8396829339942c1819902ca55dc0ab81b70ad61b546ac837304b60d6207dc01700ae23440a4817301f5062e868887b0f7641b42324173a1f221ec3dd906d03ed03ee06480fb21a233e443e80c310962ed4b2d8bb88293174c02b8113002e234439381e1118a1d1c24c85bd00020d241f38e710a42268c73a887910f614f441a87bb20da13549d386550172122c40d83dc80af16040d990f710fa212c43d87bb02e6015c00b85cf0292062c53487f7229a4c1453a8a8d02ae0e541f383fe8317163c2e7837902fe511c2a88a8312a20d2a0a4c58121ee21f441f884b10f61eec00b858f031605240da8c4b0fee4c1467081570a3620220dad569002d06ce0b98057019228fc064801712aa3fec5fa858f0b7a1754326851b10f621f4425883f2616055c0bf8bd30dc2278a0b9c01700ae05662c7814b8b0205920a4d0b72c3a3fea067c38d0681015e0b981db019e43e443e884b118a005c0d995a900ae29a40a482a1036a596c0a5414983b6003c87c88791f8a48f4076918f078e21f43d8883f10f61eec2e785bd20a605640a4814a82b342dc7be96be80af06cc0b980cf21f221f4425801700ae056453a90212cb62a0a0acd0f910fa1ec441f887b0f76005c2e785bd036a05240ac41b5a1f221e47e2923d01da064443e87b110f61eec2c08017288e14c40ab949d037602dc03582e1027d0566ad48ce100c20b844e0405782e606cc06790f910fa1ec441f887b0f76005c2e785bd00ae05640a48a8282b3005c42e944680af0e348c783c7032243e443e87b10b02005c02b815918d9015e87c887d0f6220fc43d87bb260a005c2e785bd00ad06ce0678adc82e7))))) (q (q (q (ReplayFast.packedGroup 6 0x23c7b5864f00de02e4b6886652b5a038c05285fd28d23e6a05ac06103660b6c3b085d30b26546400e808102d6005405a418d952231620b5c23b10061e649cb80972c12008c14682c7058a037cae395c52af502d603081b30b26020416d87612a32007415080b504524ca4378957b047e08f4243816a81030204388416b9fe23e6c14688ee816b018416d81b3054208a43b09519003a103416c823f047a05ac0c681d503420674011828d016a07340c4860f01be0a9a05ac1b300c20b6c3b09519003a0a84114840d05b208fc11e816b031a07540d0819d00460a347f8856f05ce164c0e29651003e080c14682c3016a56b4ae283091f3502d62e6955f03ae12bc08680b484070b2c06f892b0dce250474a41d585b6018420683c70b263aa40ea815701022a44101418d971a2df45d2837d0dc21934787416b845200741e3914720de025c04196c9116650ec0b58ff1031a13e42ef841b28221b043e58735059602dc5b692291192233c422903f041a16742d084a516c90b9e16d8061081a0f1c3b085710df24bf496d96c902ae02041728203803e1a442e594f50c1e05dc06f84cb095a080a172ca910b822e345be837d22a10b6613f957b050e18fc32081c505910a8603082db0ec2546400e840d0542587499486f12b7e4cac30c8f990b96180c8a395290106433c36687cb1b990a8603082db0ec2546400e85930542089c11e8273039a07540d0819d0046062414682d38d2253d41f6873f054f132c16542a180c2164c15082db054e06849cb81af059308c45ad42a780c2164c16d8ea92d92075401d8081038a18dc22795952abe01ba150c5710c0e5b242f5960c85131c9c0f0823b05b60184ae982c7016e0a2439793a70daa1ee419f88112bad06ce0d98762852f24bc4dd8960836706cc16d8061079106ce14b82db144a06cc1268057052e08ec16d8061054205cc153815718ce0b244978ae885932fec58c81db0b12429a153c33d068e254c17286d5002627b49cb8ce9163201ac92c42a18366093402b8297054225640bf8ce90e020922150c17304760184afd833d0daa0b944f68c74852f06cc126829700c2015c62b80570542046c57442a1aa1e007c89381570dc21efa14bc1b304020a3c1e382d9102a315a147c2db00c21032100c2db0402015a11cc34702a20cfa104c70110fa4dcc4ce41b383660b6c0308561144a06e45b541b38ec62dac5ae8a2b0a42082416d8061051e06cc29085bb05b601842c087010bae21f442581b9153a26fc7ad41b387d2067c2db94fd284e5b2410d90230b5658240d982c90472007c392815720d50a3e515820907d20b6c03081ed0e625464874824510fa212c3d88bab1539082612682091681092600f85c1049109860bf8598849308ec16d8061003e048c36f957b0c86092446a424d85b60802124c157122505ce0b98c74848b14849b0420996d65af443c8fc516ba4b445af420180c257520fbcca107b62f320b7c7311fe20f020b5cb4b0b5a28a20b0c6fd0dbe2ea4915415dabb20cfa036cb19158e41c45854061853605740b58e1d027607dc1bb8393073201841cf806d048a015c0b0801507d217240b782010b1a26f4104416f99d2346c370889a82c305842e48589224a05ba0dec057060e06f2122c16b1c3a04ec3b1815d072601840b58e1d027608e41cc839f04460fa41044239928e24cc229893084130824a1380d903062694b0e80be844706d411193f90369088e4f48b7e80db0574036805702d60d4c14d8e1d027607dc1cf806107320e4c1bb81bd00ae0802104c2df2bc22694a138007047a02249f58a0884031b844b089d713f901b670e85cf02d604ec1cc815d080e1d8c007806d05d6149cb91820880db01b4203816b1c3a04ec3b1820909f20ddc0ae839306a6080414d81f70b12018411c89e7044508e609d85bb16d5088ea148b8a84130e64007816b05be0374af0815d0282051413793b5058a1a0c342949f25a508065cb8b7f171e1c048ff41bb8b86452c36f8727257905ce63383d5179905ae0b5839902e606de3b081a882e705ac0b9839f07262a842c4815d00c20ddc3b08b8d038247aa0b9c16b1c3a101c1cf806107320e4c0ae945902e61d8417381b71df105ce1bb8aa30b121d845cc81b723d505ae0ae829b02e605ac0fb4173873205741bb839300c206ec4ef815d06ee0e4c0dd80611c3a05cc173815d080e509c1828e5a82e706d48388172837706ec5cb41f7873207dc1cf805706ee245448b8afb16320e4c2e4872703c22c2c3708701225a0b9c4fe87f3116e1914324855d100e204417483550756196c12641f787260e7c5578a9f1546114c55041d3848a00242c585cb14fe052a0e0c1b716b906f658c811b197506ee5188b7f16e21c0465241b996be4fe45ad41b796be0f5c5b641b596a22e2c5cb907116f506ce2768b708353174c00a41a589722e1a0ccc1f50171062e078856482cb54a4728415d82ca101c70e869102ba0e7c1cc83930ec2062ca2c83bb0ec213cc2c589bd0276172c16d81ed049216cc86994230e6606a40d2945f2db2274c11e94652a42063a0c5c5cb0b162db45ae8a9d1cba2d020b9c377168a1c0437085bb2d322374a1f84f90a122d245a58b4d0b1a1114208416582ba01841c98b6b13d22d720aec15d073205943b0801482cb05ac0b2416f97de) (ReplayFast.packedGroup 6 0x841fb4067803a0b7c030805b081a04ec03683df04761cac3628067017255ec7b3959502b9016e3b1802180da00843b0876e804301b43b080b301fe043c010805b17de33a42e48727051219c43a088b71f8a05cca59405b80c208ec14b8c748043043c07f806d0ec202cc3b0801d05be0184206875b00422c2c380805a8043007416f8061101a008202dc01d05be018411d85c9049201dc0718b19165e016c39385850c9a17cc03791c2821f007403082df0ec2575207fc761040202ce5b5806d003a0b7c51280b281c708ec00e82df00c2163404a827d111e5342059c0b32d7a01b45ae8581003a0b7c0308209153902ce03680b316d5008611d8077004102ce00e8077003e16ec00e82df144a203403080b31706175428d887d06a24862059c01f0dbe16ec38088dd16c501b603687610ba6007409d801f05be018420683c7016600542bd8b7d0b821b7c0b094fb0c9a19ec5b9835316e902ce03687610ba6005400e813b003e1b9416f8061081a0f1c37880b30c361bf441492288167007409d801f05be018420683c71a4a504400e88fb05c901b63b180b300d9035e2c093f90b761b84b5e8aa32b1a21f44cd838902ae212c00f91fb0e362e3c0a494471726156c5c840b58a3654aa059c01d05be01841f3840c80db01b4126895f00ae02cc496406d849a01b405a8caf2d1a2f7a05ac01d00c2015c5a18b6f16e224a42dd819b03ce1c041ea8987153e20345b985d511ba21e436f8fc5003e08342c7815880db093405981b5016a06f403640b5849a02cc3b1801d05be0184406840d0eba02d4995806118ce0df438e8f090d5e3c1205ac0b300c2319c1be86e11e1502ce02b8222811f007c00b8f5310f22d048428fc516da441c5ae40858a46125a037c6d525e900ee3d8884b2ce50086091805a803b021411d806105b606cc010820b0076162c3b081d3011e2b9c14783df016a0074348914700de582496488b52c19021603082db0042082c0d987610076172c2c5802105b6018400e80e301ae406c14780b313660214745823f047a22d407f8f3f11e20b2c315829881ff451caaf92912c1a052a059c69108aa17cc38380ff047a043c0598529243d043ea6385cb0b16511caaf810f1202052e1b38284810b172c2c5808f010a4a44129828681ff59442e5858b011e021448095da81af038c0d987610076162c01082db00c22334a8981a3010205f40bb939f081a1a44b04802300de08fc12d80d7200e1b241b840d78d22172c2c594f50c1e12e4256955f01ae0b2c05885b3092a17cc383844f038901be0d987610076172c16d808f01ae069416293b529ea0ed435d403b85b6008407f874500de00ea08ec23b05b601841a3823928ba11ac34089952b86574a01dc0ff0476038c01081b305b60184206803b1c225364a5e95b728a2451c93395da80770d1c19f846b06ca0d8c1b0803b123101be0d9876100c203fc11d80e3003e008416d9513081a055c1e3811d04fe01bc548973918ed0476030840d0346164c1b48361067e3844a6c82252b6d01be0d982db00c210341e380212a26055c9cf80ff02ea164c04087990ec200740b4823b01c6007c03780df2ba619c454888c681ff06cc378876101c6007c01085d305b6018420683c707ca03fc00a81870c360c845b88a9f11222d0a07fc6f10ec2007c2e085d3119a544c0d1939f011a055c0c4818d02a21b9c00a831504b60dc437c8a9109522e92071c02105b601842b040b58b160982059c5cb0b161154b2885f90d9656b40598baf0595023e2e5858b011e00240a540218366008416d806119810216a2390b7136656fcadd8e8b05324034a6c405baaf6194caca8f10804306cc05a805b04760b6c03080e30042162c2e581d3035a2ab431a863911da09f2010c23b05b6018407f94d1010a008493394bd2ba503fe11d88d528a20472071c23b05b6164403381d3228e023e2e5818f01fe20ca033c23b05b6018403394d1011e55ec05cc5e71b1611aca5d40678476018416d876111aa51449cb864f0b2211b4047846b030a389c0a6857280b702d403081b305b61d8405c8165047a038c02d86f103a9016e2c58167265257b40b58a0500b6487c1428067044905ae04c946082cf162ca2f965100260534948944b0509038e0d980b50172059411e823f00c20b6c1148761081a0f8400e914702ce038c0f783b32ace517cade82ca82cf007c378818702ce115a071d1470b221a442e5945911e214a43e58f9b05964ca4071801928bd059616d806104fe55ec994863f0c82075c4a140b980c206cc05a80b9002606640b2932b28be07520b2c1b30ec2174c8a381f5002a06cc8a385910c860b6c030840d078e1d840b285ab0766178c16584712b7a53d40b54199816a02e4502801305b601840d9840d078e1d840cc932b28be08c4101801e80df571c037420398b220c45484199a28e19440cc40b983661d842e98015017107566ea96571cdd02e616d806103661d8420683e1003a0f1c05a80b9044e08f41398ff102ca518499586350c6e07540ebd45f2ca205347d341d5803e186c0b38a9082cb08fc113806103660b6c3b0840d07c200748a3864f1f32075437884870b9605941e141d58366451c32182db00c210341e3816b0b960594169416b803e186c2bd816081734e5c05c926726560b2205cc267228e)) (q (ReplayFast.packedGroup 6 0x75e16780b883ab0b1405c41d385361a220e5c2dd0171034e06980b881b3036405c41c5851a02e20dec1fb106602e20dccef5107506d6138826f04b20e6470e829b240239dc6ac85411ce6108c41687e1044239020d9c6d32a86156414f8e190a863b220d6c23b071e0cf20d3c01d0172066673c8e3705563932093c66b01a9037e09380de8207049c081418f824e085a067c127019d063609389908313049c9b44183824e42220b9c127146905be093922c82d7049c4b24169824e26920b3c1271dc50596093890e82c3049c7f8413b824e4d4a071c1271f2d0356093860281231d8c043c2e1010e04ec70e4087881a0f1c09d801f0046007405c8091010e19f44508aea8123103409d801f16da0f1c00e80b9010f19f403bc5c12ccd008e1cf809105c2552c00e8023081a05940b080e3010e059c03b87610eae05a406a8145027a03742988c3728c2018c7dc40d5824e0074170839f0122008c0b2840d02c2552c071808700ee059c3b0875702d2007c4d28e2301aa3a2c25a806127c2007405c86df2a4505a634685d101d203720b3c09107ee230c3b14161873e0b840b04165a96e546c09e4023824e0e7c04882e12a96007405c81650b263bdc692840d010222e434680e30d8a067401186110a5a177c3e5830082cb0e7c3e741619a4a57420aec5ef150d056e093816e80c3007403080b882b30c3c0db414b97fe00045a54149803a321c05c40378c2a00dc22c9217046d04a62e794650aad048ea1e85b3041e3d7a010c021023b0004491402180422612084c22b044e57849f180b8817f0b1c75880b88043007405c822b045a04742fe82270bde008408780bf02123a8c15286891d9d00861158227003a02e49f18eb10bde17f434784c512e61804a328020823b25cc00e80b90c0208ac113822d08123ac420394650629043e115822d07762602084c0bf12e608ac11683bb044e0e94205831e817f25cc1158227045a3b0c74d831108163b12010c0bf258600840e540ff87de41f207ac12704564e22073c65916b5038e00e839f05c2388c04880e701c64e5cac7956481cf049c008810881c70a1430e827c81bb1b6c16580b881af48cc73c8e47053a3932065c2cd1b6602e2064c48f1fb6132205ccb5501722d5406483fd0002592460c40c996aa000460c802712c502e60648962816b19342828f1e80cb0b44032806e816703245ad40a181423ba477786a91de1028605086b30d5a3bca050c1f91dd501be79a86b10d6e3cf2032c6af0d723ce202dc64b003d009e0138017003a2d54013801f0dbe3d4c43d906d0939015e3d6886c804f015c01380b3003a015c02d9275071a06ac1f290af118a151c38b80650d1a039c07a86da80cb016c1c68057118a4a9c05083e5215e007493a80270b9e481c037887d10f641b4ac48aa3146207745c7405b80ae016c01381b880b7015c1f283932dae00747e488c480af00742e9805b01ba016c2e9806500ae035cb5e4085856233c42d889450d11019e8ab930120a5018639d8eb080b700740878b5507260214170810f017202d402d83e70e16003cb6b90530d26019c2ba928910f641b4ac4806116e1019e1f3800f20a6007438580670b9e1a341f9920122ae03fc36d406781c6019c49083f2816b0214170810f017200742e983df019615ac2ba858d2b824a2417f887b10fe41b444c88c52d161a4c091868d02524804243811d28a651e46dd814907122dcca3580b482932a7c4238aa8825300741f9412385fe0f7c30496d705c200742e7812307e64804243811c8247565432f81230d1226ccafe85ed1319048e32f8836823b110c70240cb87be0e4cb6b82e1003a032c3b1800f2d160fcc90080e32246121c2aa88bb0741043e04282e10726158402b40ff9b3a209a071d2011b3d032e34685cf137a126c61b946519e2515ca2a86031f3207bc33283c4810b00742e980cb010a0376032805716a90216065801d16aa0e4c46280cb07ce02e400e805701ba103412b84d30109037600e80b90196015c1c988c507ce021406e8c12810b038c0079053021e021409480fe821f003c1e989bd01c6174c087800f07a6414c2e7890902b63f1c49083a9064d043e528853f234a03fa042d0b7265256fc49080850d3d03fe5dd8c2b152e2b52071ca152b52292a065c0b90ba6032c032805700de035e43d906d2b122d7a065c8c507ce02e4065806f10fe22641c980d701c65b1426940e3803a48041c983e7081a095c2a3836b034e121c45d81830aa9035e1c983e7001e414c34980d70b1a103406e82d101c5035e00780d681c7461c5b940cb918a0f9c2e980570726038c06584d304ae5752065c01d24020e4c2e98057001e0f4caea8e731b1e095c136826b0196390473b87df1ab1038e1c98057118a0f9c00790530ba6035c2ba84d3251221ec83695d51cca098c73b871309390376866854b0639035e00e83d31c6e205c6c7866b055e27bc73c85cf0d1902e646283e70afa163c1ca81a32ca501be2dd806e816700745aa406f848a41dc508406d83ee319a033d45528ae069c1b740619266035a010c5cf2e3d007600e80610fb6008202dc5bb11190086036801d05be018402d813b081a00841ef806f003a0b7c030806680df016c036872b0039019e11d811d1c225364a5e95b728ba0374a3b402180ce007416f8061081a) (q (ReplayFast.packedGroup 6 0x1d840ae9709057a03942c981832abe23fc086808d0e1a28ac16d8dfc811b048c041801d011a199411f840b00321d84b8485cd02b2047c19f8026811b020c07285930246007415e80b32e12557c15587610816102400c88ff02ce1c3c214808102ba02ec12a8283011a20ec2278183021a174c40f9535027607c400a8573035e16620b3c01d0b265c242e681a32ca60dac08f88168277043438686bf0d82360c6f482a31bdd047e3328167051103960918083003a006420580e5023e04ec332823f2d8e074e16480268277205c00e411f8032048c00e8237102d0396091801d010602cc05d8019081604ec141811f01c904ee15e8255002203960e1881681070394091801d00321024205815d05560af40e98083012e4e7c96d82550506094c09d95cb0ec5074e09180e503de0064205801d102e19940e181d3047e002431090b7003e11ac32540e5803a0064072881682330574133823f049256fcb7c867712a503960f7812308160074332949703fa130c2e7827d047e007c1108e770c96055c00f80e508b2351436f8a931b3204646ef4221824607bc0fe84bd1ce907f6091801d046e453c0918665003a0914131853d038602c489c81ef82460596b84801c81d7007440b824501d6070a091c01d003205c2073c75f262e091a063c24504fe1204105812280cf09141158217015a5c740338f5f000e15bc27789d28033031c00e80190601031e063825704d609b4170801d01ce39dc6c78d591c8212643ef80511ce6088425c87e31cea1e2422f85dc81cf188c02081fc81cb39a43898e84818f56e4170801905ba0072022c62d0aad0066170801d04d60064072868b04ae102420580e706d6134cb9b8165008a35740638d94808b01141978fec82cb19f400e40e78032039434582571cf2363c204840b003a19fc435938d1709006600c8761005a0aec15c826d0efa1a840b2401985c2007400c85cf01ce00741368409044a088c0f7422592121d8a0f7c01d0386059673c8e770d4e39ea033cf5f090205ba00cc01d0812089c205822500ce059400c94271ebe12040f6907902de0904160416584d64b6c98b876280cf089400e840904d6102c123827f00324b6cb364019803a102415c826b04ae102c0b281ef042e517400c836b05b100660f78019052617e418680670ec5059600f801d08120ae4122816500a6061c12684d122463f043254165803a089c204824102ca0cbca2e945102c208f20b2c409003a05941218241003e0b9415c826b048a095c15d8229057e3f041dc85b3096e192a15fc409003a0afc16c4229803a09142d584d10872148c08682d8844b007420482b9044602c40048229044a0b94135825708160aec17386a10c62148c100843902ca1fc49dc81cd05b10b9e00c800904d610242058755077e0b9c0e6832f1b510b9e243801f030a0b9c314864a85cf007413584090402059416cc40908160b4443587f505b2286a172c01d057209b420582e50b9e0aec2668629009210e417382251efa0d5c37692f31cea1acc73b42e785763afa172c2450576133a059c0b300390b66ba082d885bf13846fd42ddae0e5c320fed70701c2131c0528290836f091442880e7848a091c07581ee81770af4aca40b3a28e5c22043c665052900e601c803f0399014e0e18009183d00b63b08086804f039c0138c57036e2d6a013c02701662ef2013c01d12ea25c40138b5b1892076c2de90f9033621e443d887d2cfa3f1440387bb20da212c3d892d12886014c8ba81fd14aa02ec016802306362b6207fc73101fd0b6e08987c68317141c0c540f381e6007216cc86d1cc9059e3688166824f08ac093417b873a05ea14ac295003907569f181d485a7542c010429d871e0a720ebcda103ad016624685cd00b10b3e2c2933c859b5a0455a42cb865e08e2164c231062a061c0a8945e82cf0ee424a4105820a059a163c24504464fda154ce4d0552363a162c6e92e050afe056823d042d04fe12285b2824f18cc09340b987de0afa04cc2f50171017e12c813e80b30164481809880b3016402f41e79d6e11746b340cd819a3d020dacfdb0c42079a0bbc177107506b631181d28143188c162406f8eca1d34170801d036a1032032c0a100ca1ad403740b9835a02e214dc29b2e250b1614d8ff282bb0a6c0ae40678536019a042c29b0109037e06f80b8834b069405c40cf819e02e200ec01d01710b0e80780b885830a6c3fd42bf853622a2060c29b01810af614d8c36856f0a6c7e842b1853651ca157c29b1025065e14d819685570a6c24d40f3853603ca153c29b24fd0a9614d877e85430a6c1e9429f910e02e214ec49101710a5eafd80b885230a6c45141c38536070a074c29b01d10a3e14d9254851b0a6c9c54289853627fa005c29b00150a1614d89ee84ff0a6c3c0427d853642ca137c29b296d099e14d892084c70a6c4bf426185362a6a03cc0790171096e14d898884b30a6c33a425385362732126c29b2401092614d8f56848f0a6c980424585364d6a11fc29b247d08f614d93ba84770a6c97c4239853657f211bc29b10e508a614d9156844b0a6c92e422385363f1a10bc29b2a35083e14d93e0841b0a6c809420b85363e72104c29b1e89080e15f80b884030a6c12341fb858202e20fcc2bd017107de15b80b883eb08ec05c41ef85360a420f3c29b0d1d) (ReplayFast.packedGroup 6 0x3eeb7680b881e7043410d40b9801602e463588d9017302e407987ff20f202e4079800123a202ec54e940b16b903ce05d800b14b647440368adf0236502c013877918b902e606b80eb00161f5c1f787c92daa1d440c980b9123e06fc06c8f9f06ae571416180fe81d7002c46c8c6a81af002cb5240cd81ba0754311868680b7430402d40c7831a002408f40bb90aa002c63c40b382c6031a048c43d0ded023e0058c5c810f002c3eb406f80161da2036c00b16c10046116801080c3027c2e1891280b718f44ea87290195015e005880080a70e1c013404580161daa01fc58f27fe05aa01cc1cb050d00b60b79504804700bc066401f8bde17f434380ba803b03ec78f86b51dbd00461a280208017007c0088fbb0072007c00880a70456002c00e8199008251e4146802300b60114016840d052a00fc336866f00a61a040a784b10286085c1f1809080a7173c0bc8851140d00b600e80a7051a008c016833501ae1d8a022c01f0022002c00e819928f20104079801d003e0044053800b0332010420682950bd208040228341075a09ba022c01d003e002c0cc8011014e103414a866f0cda17e4a3c80570b560a9201fc01d010e0a5410481988073004400f800b003a0114008801f0016029c14a82731f7619ac3c64011803e002c00e830102ca004426284c11c9a106471b8e751cb639cc6ec8e65007e35641398038807f39d43d9802b08b600fc7208051069a092c039403f84ba00e635c8e76803f002c00e970b003a002c00b82bb0551005e73c8e4d055a363a00ad2dd228e1eaa008c03902a600540088041045a029441d801d0b6207640b2803f0596131c30984c1098a46646ec80b7003e0abc01680230312014c02d81f3075e005c0478ae916d65b8c3dc8fc5179a06440368206802f007c00e80a10ebe15a42b686f908f2018400b8f5310fa212c037880b154d01be9018b5c80c32ba40308b8b12222e8a030d6e30f7a218c8a5405b82d201ba029c15305ea265c0f940398022007400a862300cd004602d801d002a014c0b284c300720cbc194800b035a0aac15e86610232054c1d78ea7061a07cc5128361002200b425580b325423ee202dc01500720ca4005840c80a700e400a832f003a059401f80530016007400f82bb0365014e2e78f728073059400a801d007e08ecb8c8239049a002c01c8053003900fe10786cd06621bd41268128802b002c00e803f002a07540eb8665047d005600a800b034d015e24785e90b66173c37640459f76066201fc03f02ca0114263805a808b002c00e804503aa015c1dc824680af00fc0758045807e00567dd8014807f007402b800b017e01841db83b903ae029c00e8045007e0a9c106802308d6173c09f406180160182091c0e70b1e020208fc2990d464fba08ccfe3036904363ac96b881cf05f40bb40e5870e0e2455240e1870e0df45c040db813e2da2019c5010065035e0c380a7041a173c01f9227001e04fa058c0b11f6d032636a8296818f03142e387a7278e107432e40c180061fb205dc227045602fa054ceb31da23aec6bb828b1b9100ce2e380c50a9e13ec0ab884900650236335865f017d020e00582e280b7002c154801c807306cc00f403782fe431a00ac149002a187c005801d03aa0574b8482bd00ce00e401b8f6702e6092201bc00b03aa052400a801d2e1213046df8267006d00e6005801d03aa052400a9709098236fc11f8661057a0064133828f0492511c7b38037806e51c200ac00b003a00540a481d5003200e4206805b051e16c43ab80672bee0ec419f80d680cf0064148405b868e035a00ac399002901161a380e48073005401c8407067e002c0ea801d02925c2402283b1075e12d2022c00b0072101c00e8149002a00b41558a2525e900e68578014806f1ab435c8ee4802b00540134019898e5c2200ac00b003a0c3c06b400b85c200dc04180190812102c00e9707055e123400580a70ee609bc15a820b056e4c442f485f1002a57e416392df097e15bc2b685b3076e0dbcb0986530505005613780c7287a12fc033400b802a00dc041801d2e0e123401c8139098e131400584f1294a159c133875505420a3c02d400b81060074b8384c508120abc00580190816028cafc82a701720464022805a8073007400c8c86806f020c00c84090816007400a8039190e007420584090032020c00a826100720234b8382bd0272131c26288ff01521d7c2d8800f04b60c3c24c8e751ce638dc01b8e7681535c1c2b88753096a086c0cb408d855e002cb8382b10776056c01f8c87057a23fc98b85690e0a1e54a5e4039803a5c1c0538773056a3e8415380e70bd2010c2b48795003e52ec379864a802b1d8c0418019081600742e98761015200e40058fff011a164c2c58681297a0052054c01d01525c1c8a385252a421a4406d40a9ab660af47ec95208073102c204801901061d8401c86a1003a5c1c130870d228e173406080a9008600fca6380bb0192031ca1e948503821a6a064c67d1aba38241668a10817752f412481d2815300e400e9707228e03042e6870d055e002c35080e1014a02a433e8f2d05560af40468139098a02ec2c585b301920a0c12481850e6e0954b6380e58462009a01cc0390b2602040468983200600747d08a2b05b60b7a046d5b30b9a13042f140838812102c00e81230106)))) (q (q (ReplayFast.packedGroup 6 0x5d40ce81d083e30c8c1dd80ea83df0e1473241e382de04bc2f141e1827a1a420c0d7091cf1012e9ff81811f0250dc0d6804a83bf00f402389b4810b19f40428e7883b3072c66f41d3817654fc0d74113822639120a2c1130a71042e089810a80af051402b41418282015a0a1c14300ad06660cc80568117022c02b4095812a015a03fc07f00ad024e0498056839714cc02b41c38a5a015a099c13300ad04de09b80568113022402b41c18396015a03ec07d00ad04b6096805681fb03f402b41018202015a07cc0f900ad034e069805681b3036402b407b80f6015a0dfc5c5255506e62288432836f114421c41b588a210d205dc47f017506ce23b80ba835f11e405d41ad885602ea0d3c4730175068e21380ba833314ac05d408b811602ea0cbc4690175025604a80ba8327194405d419188de02ea03fc07f0175062622480ba82bb05740008b8482c7056c0008aaa823b04740b141718e4e07fa0b5c001027505a64239623244500e60d58691241e0a0c01c836104a20862086c0bb1f5a015a02cc10d00b104f605d853500ad04d62e584e30dc2009a094c129107504be29780ba803b007473c411b81ba03d409e411586ba0d6a074c4b91fc1028629480ba8107451c2c583172c1901566d38d7b2942366a020cd5f27e6395a015c595017500960c48e88802f005c01280410ee600ac1298300808339ec6ac8041002e01540418e73004a005c0978dd71cea116c26b80bb09ea017e5b38001023d0156012816b002d00ae0208025002e05ac08d402580be0094015804100aa064408d4055804a066401540259b1e0094510402b82e20096020801700be0094136811a804b13e400b82d1045e0094338811505661fbc44a8d59014236b402880411b8200ac08981351afe03a46e2845d00e61e143f080550d79045600b8d59014204541368041002e046c0418113026a37d46fc8dcb1bd504566ac80a101d205a472081150fba39da0b4c041032500966ac80a1008203a400b8e790236064c0128dc11d723c6c04181130fb900960418113026a05a4210881d0f16065c0128dea832f108440e878b105d05a66e2971b1b5903a613680168143095c00b404180823ffa033c70d000205a2020c0412e12017c38a80448083010431080670f5610e421980090972130c25981c30176518c412845f04c622c440f4067802e020cb8484c31f5a011200ac0150089017e041801680831314b84401988fa02ea00bcfff002e017c31180410032393403385b101d2130473a86b1014239ea02fcfff002e3eec6de4017802e5c2c0cb805f032e06460d1970900de199425e8190834714ccb8441998cca09f20cbc057002e077c12c970a8327356473b845d1ce5061e6b581871dc106460db8284831f075c30f817c827b04f40ef8056831b18bc9fd41899dbe1aac7914183833e060a0c3c45d1db906166ba8f1d08ba3ca20c1d51d03710056348801482fb075cae481d482ef111405d41738c86193483780ba82df164405d416d955200040ac40e590ee053a005c00b01c9038600580e08297002c0a5416b80160a6a0b4c00b0e95059e00588d682cb002caa84163801626120aec00b19dd056e0058b2082b3002c58f415380162c020a7c00b18f505260058c80827f002c56f413b80162f0a09cc00b157904c60058c82819f0bec06740b38a2602ca094c1a1031d047e0058c7c8127024c05d411b8fa6046623d80ba802317bc11386010dda0042086c70b0356479a04bc097017503fe8a380ba81e7002c3b2914700b102e627d8796816b002c3b24059801602d45b080b9016a011405d805901e603ee005809f0af2172439391d70dbe478c42c81570fca22dc46088bd11d21934433884b163e19e42a2816d0b9a0ddc20d8b010e9e4a9c48e877705f2120c26495a3297a097479540f3808a016404f80b90e4e02ec8eb86df10b2055c45e83cd10960ddc53e405981721c9c05a804501760164086800b0b0a193468885cb0b92470c60784e3004d016600580450b1602d40798a5b01fe016405c8c7b0d2213e42e5858b0176547c33d88bd1cf25c24ae395c50b72072c19d957b06ee5aca079c00b01f6016405c80b5017601c407940fb808a162c07d80ff87e206ac07f40fb8016016402285cb0b1602e439380b50176046452d811b03c603ec677411b8016172458f8b0107ea1614326870102ae41148e141198016016405a80bb02362c7c2c281188237002c022869109f21d4402c80b50176161c08c8d2919de1934595965a8233011434884f900b2172c2c580b90b921c9c05d951f0cf6230473c884319e2183c36a864d11a6157c8e140fb8b9207844b0924d12f5016600580b9008a02d438a8a5b01f6046405d851f00b2002c022858b016a02ec08d940b004e31740d5870b071e232a08cc00b0e2a296c2e5858b0b92078405d85850c9a147c02c8b21232e20f43dd906d241a1b5483040598a4a01646b840fb801602d4022871510c2296a079c72d163d02d6000804501f602d40868b5c816b215c05c872701f6000402280bb071602d446f81e50cf228bc5c4858b0b961c543488b8509f204c205ac38b016a002c05d81e5100102d61f881ab01721c9c000804501761d44b7c946f01e6162c2f0864d016a19e45d6410d87e206ac2c980ff81e65be207dc0bb01f6208c42583812375) (q (ReplayFast.packedGroup 6 0x109437f86fb26f9006e00680eb01ae00442c585cd003651d49ea85f3265211540ab814d28aa04d494b401b8c9a03ac00680270dc23cac4fe8fd51dfa0c4c94b401781ae00340d4401181ae00442e5858b001a1724072867b004e211c73c88c111e256f43e0894a802300340138001013e45c443188bd108e053a006c02d001a030c00b806b00220b5428f80e31c9a24fc36a826b02ae07f2008c00d025603fc06b400d81ae004407f8085006e00b4019800d01ae00440b7809703ea01e414386390326012c02f80d5058a018402b801a80c305ec366829e80bf021401b803301ae00440b7808d003605dc249404b802200dc042809701ae05bc050801b805a006c000813b029e017c2a78c1d093d00de008807b005a006c06b8001073a04e40ac807f02b60e3c0a9819b093d00ce02580330036000407280370275012e016801b0022035c0978001006604ec02f94a901e214346fb403381ae004407f80d700220284025803300f600b400d830f00024b7409d813f029e031428c809700ae001c00480431ae2041c6c08da501de01d2025c0d7002205bc025805f01ae01840728011025e00b400d80010a1a07d409d94a901e2379c11a8e0080c3006c000813b01ae00440b78037009702840bb81af04f206ca01bc2d1005a02e402f403380f6035c00085cb006600dc09f4033802201ec016801b01ae00040d1804b027205b434880330142058a025c0110346106c06b82d1005a006c000813b029e0314019805f0a3219ec0b99553094d004603d802d01ae000400885cb00960184168851f027e00dc0bf970308361b543269483109a225c45e8acd11ca4834349814f01d60264047870103160b3c048805e80c3004403d800100c2021400880d72ca21b54a63841b005a147ca4188bd241a03ac42688e50b1607d4000839d10060b4c0a78a7f03aa0714094406182fe04fa008c01b000204ec000809f11d2053c016806102ae004404f81f5010a0e74a5e808a80c3027c36f864d0a3e17240ed965f00c2217c43288690ac6157c7e28faf0f86081484088d281171934016851f0b921b7c8fe841b03b6022c04980d70b9a07d42c2802d03b6000499280cb09a2120c02f92ad0316217c047829d091e0a62049c39d01ae164c05b872f01d6200c04080de8117170c06b864d005a147c2c28525091a4724051841b02ae03248fe4085818e01ee01681b100f6126404280b30002006c09d81db005a035c2e5858b00f60214062849903ba1ef43cd81f52276246c0ab82d1064a531c0de8043086d021606b802d003601ec03f800102765cbc02f407f8142146473a407b81ae000403d802d009602f406b80010a3e39d402f8525029d01ee07f814e80af05bc0bb81d28097006c0b5402d81ae012c0e58001029e035c02584f9027a070c33d85c90036035c000813b00be00b4242843f11d21614326952d0a16417434985cb083600dca6394f5027e055c36a929701d65a2c89a808e8097006c06b80010d22012c09d814f0a16015c095807b021a022c049807f0b5204fcaad8171078e033c07540578096015c00b80d90002035c348850b029e23a40b781d302ee017c27f8e7480f7144473a405780ae04ac0e0404b8036035c34885cd0bc6027c2b381e303b2000409d813f1cea141402f8fa501da48f4825914a8037035c079801b00025a4c0a7402d80be000484881308037006c06b802d027a161432681c3039613e4338804b0002023c0a7805f0b8e121421f905d0836107428585cb006e3ecc09f402d805a035c348809e80ef178c2d3810109e215bc1e7402d803602140bc80d7000200b4a13952701da040407e80f9023a053c02f883b01b2070402b806b09b6022a016c01b02f2070433883c700ee15ec36f801b010a172406b869100960004016814300ae040410980b70876023c0a7813100be43ac380812501d604643938116805b19c41e3807700360214000806b005a050407681010426053c098805f21d6136c0758093037604fa016c01b010a035c34881790002034c06c812d2a3a007c41d802d00fe01ec07580fb016905e6042812b8cfa0602042c0f301ad006e05a801b010a027c09581790e5a03aa0bcc0d70b962b12095c08501c902ce000813f0a1602cc0a740e3802e030c16a849d00d604aa042c08501ae038c0a4801b013d05260d194f481c7035c00086d50036038c075929702ae142c084c1a3298d038e00d80d70096000428581a3016a531c7a183fa818f000409f401b8036000409f804b00024dec04740a381ae17342648805099d021600d804b000204fca05808e8037035c0798001029e031428c85c7033e006c02f848526fe21244279341117e04c4a8f8059a3a203aa00dc11d033e035c2c993470f320e7404081751075003600d800d294e0422025c5c90292000409f85890096142c8f1914b0dbe03ac42f8f8f10c61de484288a7117a4454098404b81ae172c2c5811d035602d4385877900b20fc47d3808500965944a7a832b008e05e4128901901c6031c41d81f50a7602ac05181a311e2032a025c1ab01ae1c2c7d383f10b1601642e5811d0dd60e3cb218609254e14ec36382f700964a7441d81eb2425052606b87830169035e00080d7029107f613a834683e71ebc72641d5817e13140ea4025804a280472a86b71d25074605394a682eb) (ReplayFast.packedGroup 6 0x380c7038d830182017a004c08b000e00ec35782bb03ee190c0568047050221040c28063027a0664088800900dd00d601a8e7480670c64a5a4031806a00c415d8eac806300ec35782bb1c7a199401982bb1c76010401d808b03f20aec01f8e350062362201fc2bb007e04cc6e94041807e1374132808b03ee1d743d48010807f00ec357808b03f20aec0fb8643007e010400381e7008e01548fb84d51ac611744e38da31bca015c04e804f01ed01563218280808f43041404041807e0aec33280351ae211740198eb4807f1994321803f0066046201fc03b0d5e022c0fc82bb0c86001c0cc803f008247dc0238d4f1aca351c6b0803180621dc402b40478c86271c0238d7b1bc2372c6f2404791b61e143c387e10f1e015c02a40418d5e3adc6b38de91b5600c446d963b00ad00fe04582bb03ee0a0402d8e3c8077022c15d81f71d3e022c0fb803b03f2363201dc08b03ee00d476f803b0c16022c0fb8643000e35ac0c38edd0182000201dc60b011600ec01ec09d000100ee04581f7006a37c40998ede806b1ae401a8039011607dc33280331db900e63598e78806b017422c84f90c86106c04a811880671884036402d8e720002015d6930099006605a804d0cf6018416b8e790032009c03c8169070e1b847738f0b03f601fc041827504be02a200cc06103ea00641ce804d0cf639e403d8045006a021403a802b00b202bc020401980660e2c02e804500c20b5c00c8027133639340f7967504d22084411906d0076211c0ab80692ca2531c22a80070d9a087200cc0a107162cb4022809f0c9a05bc1c580190e4e59d4410882320da547c3a080970b6a4ec40434019808a027c326816f0716190c02e82d7006e0bcc03585cb2762208c44b877b0d7a0f1c349810f007a00b400c803f0072011c36a810480d7011404f864d02de190c02e80190dbe036a00ccf5b24b22294453806b108a41b40af843d009a4d6400c40a18cf6013204fc2d700660e2c7268e6504ee39da007c00f086d008600780208133003c0e94097801e0572049c00f031d0246007817c811f003c066401f801e007a045c00f2e11021e007879e810b003c226403f801e00fa041c00f2c0d020600795c480ff003cadc407b801e56b203cc00f2b7901d600795b680e3003cad9406d801e1a1a034c00f19210186007812a80bb1464026405380d24852021c00f008606d421b86252ca1013600780e480970bec075404989e603aa023c4eb01d501061d192f4807f4b8c0754039921203aa00dc16101d500561d186a280271cc4075400f808a004401a80f30055002e0e280ea800f003c022812f002a18840078045025e198c3438661000e177c2d94009923e03aa003c00f008a04bcad6801b03ee07ec09e80a1032e069c0c8800b000e06b43fa94a9002608440f681f1061a045401c4007801e011400d81fb027a02840d380e9000e002408587f48037003c022813d025e0644005801b0c4205f4021843b294e02942e588f0807b266401540138156004c0f481068037002c0d2801a801f003c022401b83ae02fc02181d0802f47dc3c6400f8022002c00781cb002e10dc0dc80430b96162c0e081bc802f188400ace790cf60392007c00b09f2005416b841b002e11d401e8939086e172c2c586210c4a39e42a9867b02ae006c0b681130b0e003c47b804d00ba38dc73b824f1c81006e86e81c9219a009a00bc015028a203c00b8e790cf6059c0b6801b006a052a00dc19f03be4d1c0da94a723ea040c3fa4017901e188421b80070012010c02387f527e226d40194015801612e425d80cb034a149424c8015002e07940194017861e08ac2c9839d01021e640ba80f510761fd40c1809b04f201846fc8d7f1bc608cc01787d5009500560298e6504ee2e7a007c38500e2118a005c629009207d40078027008a005400b84370396004416b8e4d04d609a400580710065002e0058d6c802f005427c804503ea009c007841b025e028409e8017029e047c423867b0945005e16b80171cf219ec0b681ef04d2393200bc2031c99003e022801703ea18a4024801b036e193466f84b9097612b401f911b004e1b840ec85cd016a003c2d980410342020c7484041844e039c0ca80b10fea09ac06e403f8c9a18a499494751ced006e07f801783ea009c024862925ba10dc04b80450b9601b413486e1002e4f0c0f08041134e07ca00bc1f500da09a496e80450b9618a40248437012e005c1138669263e073c01f95bd003501b60fa8629009210dc02280750cd2025c01386e11e1623340364075812e0732011d6bd010d0006000802280170004005406d80020382030c00105b5017e000874280af00047fb404b8002034201bc00116b900ce0008a9c805b00045b6402b80022d02010d70902410036000800c80374c3c0e7819d0235005e015858f036d0046000806c801b0b5c036400180220034378800102ca39f2008c0d7001a00b40089651298e4ca431294750035004606b8011005a19342c58017062e39da00bc01700372e7c0164017805a035c00885cd001a005c007801b2312162c010947527aa4ca40a69455038e048a016c0d701fe004200dc0d7002203ac00d8149265a042200dc0eb0e4e172406b80110b1615042e684990c9a161400d860519e2501418b842d0c4e39e436a8f1b1d5e19cc8e1840f043e))) (q (ReplayFast.packedGroup 4 0x112005c01500161bc200ac013001209c404980d9017e029c13d801f0daa0ddc3218719115e2204453906d06720cb401186190daa04f40b780150dd2021c04c909f0ade062441d801b02a900560938024802709dc004400b83c20112004c003001201840058075000a0112005c00b00060cdc03081c1017e004c09b8281008a070c00b4013808a0cdc001837700160e3c03081c100ca023400f80d901a60cb419c86d5002a010c32689370e32362c04388a720da427c34e869f0026007403e883b0eba012a00ec065050248543ae80492931005604a816f0502014c05d400b8006002c19b80930382022c44f80450072193409e80208017000c004c079265256fc7ff81c1003a01143c681c30d3d001649b80070d21000e00c80108003022c018860b000200f40fc8d8e800300ec3578035001204cc6ee8009011607dc01a803b0062022403e8133000e182c0fc82bb04560054005883b028e35fc6fa84050002024c3e880031bfe1edc0028dd102a200cc6f94015801200d4018860b0266022c0fc8d790002026c00a4009811600d40038009005200b422e8df4805b00d40048d528053022c0fc803b0d5e00c401a8007001200fc305819923ee00a46a18d51005e0004001818c8053182c25080290fb21e24016807300a235f201fc6431aaa) (q (ReplayFast.packedGroup 3 0x4400c800100c200140e087a8800b004400083f11cca0e0401b40038202000c2d781c31a4601da001c1c30202085403b40018056022c00086e10dbe0114013800501b5000600380010c2e09c413b80908003000c00380091e56022c0e08001011e197c77386af1e61001e005887b00460134004800d0a22003c05b86710a2248e4045800729ea036a007c0091e4900360388009001e3b9c795800d0d7204f4792400f8016229c1bb871e801741b4b25400986ee1b5400486430e32229c836801304e2024c05b800f2c96002a007c04d0a3219ec0df400b802600241388fff0126186406c800b28ea003c6c59329126e) (ReplayFast.packedGroup 0 0x88875009a19ec73c8011008a0064001800101021a940338e7a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36226 : (runProg 6 (evenMask 217) (s36226,get4 s36226 0) p36226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h62 h64 h78 h80 h84 h87 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have good : Claims4 f s36226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4628,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5276,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z7152,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3762,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1038 84),Z4848,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1889,(R (R Z5546 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u62 Z2754 62),(R (R Z7373 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z335,Z4070,Z335,Z335⟩,⟨Z1293,Z4992,Z1293,Z1293⟩,⟨Z2053,Z5686,Z2053,Z2053⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7703 u30 30) u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z505,(R (R Z4378 u23 23) u87 87),Z505,Z505⟩,⟨(R u60 Z1420 60),(R Z5128 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6895,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4743,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R Z5425 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z7246,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3833,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1099,(R Z4909 u78 78),Z1099,Z1099⟩,⟨Z1962,(R (R Z5580 u23 23) u87 87),Z1962,Z1962⟩,⟨(R (R Z2837 u87 87) u120 120),Z7430,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z369,(R Z4132 u78 78),Z369,Z369⟩,⟨Z1323,Z5014,Z1323,Z1323⟩,⟨(R u56 Z2069 56),Z5738,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3105,(R (R Z7783 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4418 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1462 u124 124),(R Z5159 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2310 45),(R (R Z6937 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),Z4775,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u43 Z1792 43),Z5475,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z3878,Z258,Z258⟩,⟨Z1137,Z4929,Z1137,Z1137⟩,⟨Z1985,Z5609,Z1985,Z1985⟩,⟨(R (R u56 Z2866 56) u64 64),Z7574,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4166 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1356 u94 94),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2155,Z5856,Z2155,Z2155⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4446,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z5224 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7002 u30 30) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1021 84),(R (R Z4820 u23 23) u87 87),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1858,(R (R Z5524 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4002,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1244 84),(R (R Z4970 u23 23) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2022 u47 47),Z5654,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7655 u30 30) u94 94),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z471,(R (R Z4313 u23 23) u87 87),Z471,Z471⟩,⟨Z1397,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z6779,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u45 Z628 45),Z4520,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1601,Z5246,Z1601,Z1601⟩,⟨(R u128 Z2478 128),Z7068,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4674,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u128 Z1660 128),Z5285,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2525 49),Z7167,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3767,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1042,Z4853,Z1042,Z1042⟩,⟨(R u45 Z1899 45),(R (R Z5553 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7384 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z348,Z4076,Z348,Z348⟩,⟨Z1304,Z4996,Z1304,Z1304⟩,⟨(R u56 Z2057 56),Z5701,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u107 Z3042 107),(R (R Z7738 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4386 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1429 60),(R Z5132 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6917 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z5434,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,(R Z4913 u78 78),Z1107,Z1107⟩,⟨Z1967,Z5590,Z1967,Z1967⟩,⟨(R u56 Z2843 56),Z7449,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4138 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1335,Z5021,Z1335,Z1335⟩,⟨Z2080,Z5761,Z2080,Z2080⟩,⟨(R u45 Z3119 45),(R (R Z7788 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4423,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1490 u30 30),(R Z5166 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),Z6942,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R (R Z4799 u23 23) u87 87),Z936,Z936⟩,⟨(R u107 Z1819 107),(R (R Z5509 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7328 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z265,Z3882,Z265,Z265⟩,⟨Z1144,Z4936,Z1144,Z1144⟩,⟨Z1990,Z5616,Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R (R Z7598 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4188 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R Z5064 u78 78),Z1360,Z1360⟩,⟨(R Z2178 u41 41),(R (R Z6722 u30 30) u94 94),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z605,Z4468,Z605,Z605⟩,⟨Z1573,(R (R Z5228 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7007 u30 30) u94 94),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1026 84),Z4827,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1864,(R (R Z5531 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4007,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1258,(R (R Z4974 u23 23) u87 87),Z1258,Z1258⟩,⟨Z2035,Z5658,Z2035,Z2035⟩,⟨Z2982,Z7673,Z2982,Z2982⟩⟩,⟨⟨Z476,Z4320,Z476,Z476⟩,⟨Z1404,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1404,Z1404⟩,⟨(R u107 Z2229 107),(R (R Z6809 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u109 Z657 109),Z4536,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,Z5250,Z1608,Z1608⟩,⟨(R u113 Z2507 113),Z7079,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z764,(R Z4733 u78 78),Z764,Z764⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5302,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7184 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3823,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1089 u87 87),Z4870,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1925 109),(R (R Z5560 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7390 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z352 u87 87),Z4092,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1309,Z5003,Z1309,Z1309⟩,⟨(R u56 Z2061 56),Z5717,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 Z3056 60),Z7763,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4397 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1442,(R Z5140 u78 78),Z1442,Z1442⟩,⟨(R u107 Z2273 107),(R (R Z6925 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z904 u20 20),(R Z4757 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1777,Z5443,Z1777,Z1777⟩,⟨(R u49 Z2588 49),Z7279,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1119 u30 30),(R Z4920 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1973,Z5597,Z1973,Z1973⟩,⟨(R u56 Z2850 56),(R (R Z7457 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z383,(R Z4144 u78 78),Z383,Z383⟩,⟨Z1342,Z5028,Z1342,Z1342⟩,⟨Z2088,Z5795,Z2088,Z2088⟩,⟨(R u109 Z3147 109),(R (R Z7794 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨Z1505,(R Z5182 u78 78),Z1505,Z1505⟩,⟨(R u109 Z2327 109),Z6961,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z970 84),Z4804,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,(R (R Z5513 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u84 Z2670 84),(R (R Z7338 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z272,Z3886,Z272,Z272⟩,⟨Z1201,Z4955,Z1201,Z1201⟩,⟨Z1994,Z5624,Z1994,Z1994⟩,⟨(R u113 Z2937 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4207,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5068 u78 78),Z1371,Z1371⟩,⟨(R Z2203 u105 105),Z6734,(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z614 u80 80),Z4478,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1579,Z5235,Z1579,Z1579⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7044 u30 30) u94 94),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3488⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨(R u84 Z1030 84),Z4833,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1875,(R (R Z5535 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2734,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z309,Z4020,Z309,Z309⟩,⟨Z1278,Z4981,Z1278,Z1278⟩,⟨(R Z2044 u111 111),Z5665,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7679,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z483,(R (R Z4369 u23 23) u87 87),Z483,Z483⟩,⟨Z1410,(R Z5116 u78 78),Z1410,Z1410⟩,⟨(R u107 Z2240 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3322⟩,⟨⟨(R u109 Z664 109),Z4558,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1617,Z5257,Z1617,Z1617⟩,⟨(R u113 Z2511 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4738,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5421 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨(R Z1094 u87 87),Z4888,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1943,(R (R Z5567 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2830,Z7411,Z2830,Z2830⟩⟩,⟨⟨Z357,Z4104,Z357,Z357⟩,⟨Z1316,Z5007,Z1316,Z1316⟩,⟨(R u56 Z2065 56),Z5725,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7776 u30 30) u94 94),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4401 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u84 Z1450 84),(R Z5147 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2299 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R (R Z4770 u23 23) u87 87),Z908,Z908⟩,⟨Z1781,Z5448,Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨Z1981,Z5601,Z1981,Z1981⟩,⟨(R u56 Z2859 56),(R (R Z7532 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z395,(R Z4156 u78 78),Z395,Z395⟩,⟨Z1349,Z5041,Z1349,Z1349⟩,⟨(R Z2098 u120 120),Z5806,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u62 Z3163 62),Z7837,(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4435,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1510,Z5213,Z1510,Z1510⟩,⟨(R u45 Z2331 45),(R (R Z6973 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1017 84),(R (R Z4815 u23 23) u87 87),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1849,(R (R Z5520 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2694 49),(R (R Z7343 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z285,Z3983,Z285,Z285⟩,⟨(R (R Z1222 u20 20) u23 23),(R (R Z4966 u23 23) u87 87),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R Z2017 u47 47),Z5638,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u60 Z2949 60),Z7649,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z460,Z4229,Z460,Z460⟩,⟨Z1388,(R Z5091 u78 78),Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3242 128)⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨Z1588,Z5239,Z1588,Z1588⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7062 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3758,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1034 84),Z4841,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1885,(R (R Z5542 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u56 Z2746 56),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z328,Z4061,Z328,Z328⟩,⟨Z1284,Z4985,Z1284,Z1284⟩,⟨Z2049,Z5675,Z2049,Z2049⟩,⟨Z2999,(R (R Z7697 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z495,(R (R Z4373 u23 23) u87 87),Z495,Z495⟩,⟨Z1414,(R Z5121 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2244 43),(R (R Z6885 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3326⟩,⟨⟨(R Z693 u16 16),Z4592,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1625,Z5261,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,Z4632,Z724,Z724⟩,⟨(R (R Z1650 u16 16) u64 64),Z5277,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z7155,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,Z3763,Z176,Z176⟩,⟨(R u84 Z1039 84),Z4850,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1890,(R (R Z5550 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2770,(R (R Z7377 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z341,Z4072,Z341,Z341⟩,⟨Z1296,Z4993,Z1296,Z1296⟩,⟨Z2054,Z5687,Z2054,Z2054⟩,⟨(R u43 Z3018 43),(R (R Z7733 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4380 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1423 60),(R Z5129 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2249 43),Z6898,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4744,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z5426 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z7248 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,(R Z4910 u78 78),Z1101,Z1101⟩,⟨Z1964,Z5587,Z1964,Z1964⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7435 u30 30) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z372,(R (R (R Z4134 u23 23) u78 78) u87 87),Z372,Z372⟩,⟨Z1327,Z5015,Z1327,Z1327⟩,⟨Z2076,Z5746,Z2076,Z2076⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7784 u30 30) u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4420 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R Z5160 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z6939,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z924 84),Z4776,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1807,Z5487,Z1807,Z1807⟩,⟨Z2628,(R (R Z7316 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨Z1140,Z4930,Z1140,Z1140⟩,⟨Z1986,Z5610,Z1986,Z1986⟩,⟨Z2893,(R (R Z7579 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z404 u80 80),(R Z4167 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1357,(R Z5060 u78 78),Z1357,Z1357⟩,⟨Z2175,Z6713,Z2175,Z2175⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨(R Z591 u16 16),Z4448,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5225 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),(R (R Z7003 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1022 84),(R (R Z4821 u23 23) u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1859,(R (R Z5525 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4004,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4971 u23 23) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2028,Z5655,Z2028,Z2028⟩,⟨(R u60 Z2961 60),(R (R Z7656 u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z472,(R (R Z4314 u23 23) u87 87),Z472,Z472⟩,⟨Z1398,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2224 43),(R (R Z6784 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u45 Z631 45),Z4524,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1602,Z5247,Z1602,Z1602⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7073 u30 30) u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z749 u16 16) u47 47),Z4676,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u128 Z1669 128),Z5287,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2526 49),(R (R Z7178 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3769,Z180,Z180⟩,⟨(R Z1065 u23 23),Z4854,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1913,(R (R Z5554 u23 23) u87 87),Z1913,Z1913⟩,⟨(R Z2783 u120 120),(R (R Z7386 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4080,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1305,Z4997,Z1305,Z1305⟩,⟨Z2058,Z5708,Z2058,Z2058⟩,⟨(R u107 Z3044 107),(R (R Z7739 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4388 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1432 60),(R Z5133 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2269 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z5435,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R (R Z7261 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1108,(R Z4914 u78 78),Z1108,Z1108⟩,⟨Z1969,Z5591,Z1969,Z1969⟩,⟨(R u56 Z2844 56),(R (R Z7453 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4139 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1336,Z5022,Z1336,Z1336⟩,⟨Z2082,Z5778,Z2082,Z2082⟩,⟨(R u45 Z3121 45),(R (R Z7789 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z557 107),Z4424,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1491 u30 30),(R Z5171 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),Z6943,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3418⟩⟩,⟨⟨⟨Z87,Z3672,Z87,Z87⟩,⟨(R (R Z957 u20 20) u23 23),Z4800,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1827 107),(R (R Z5510 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2640 56),(R (R Z7333 u16 16) u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨(R Z1145 u94 94),(R (R Z4952 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1991,Z5617,Z1991,Z1991⟩,⟨(R u113 Z2924 113),(R (R Z7599 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z429 u41 41),(R (R Z4200 u23 23) u87 87),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1361,(R Z5065 u78 78),Z1361,Z1361⟩,⟨Z2197,Z6724,Z2197,Z2197⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z606,Z4470,Z606,Z606⟩,⟨Z1575,(R (R Z5229 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u109 Z2356 109),Z7023,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u84 Z1027 84),Z4829,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1870,(R (R Z5532 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4008,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1267,(R (R Z4978 u23 23) u87 87),Z1267,Z1267⟩,⟨Z2038,Z5662,Z2038,Z2038⟩,⟨Z2992,Z7674,Z2992,Z2992⟩⟩,⟨⟨Z477,Z4325,Z477,Z477⟩,⟨Z1407,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R (R Z6820 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u109 Z659 109),Z4550,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1610,Z5251,Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,Z4734,Z767,Z767⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5418 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7186 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3826,Z185,Z185⟩,⟨(R Z1090 u87 87),Z4871,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z5561 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2787,(R (R Z7392 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨Z1310,Z5004,Z1310,Z1310⟩,⟨Z2062,Z5718,Z2062,Z2062⟩,⟨(R u60 Z3067 60),Z7764,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4398 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u84 Z1444 84),(R Z5141 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2275 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u20 20),(R Z4759 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1778,Z5445,Z1778,Z1778⟩,⟨(R u113 Z2602 113),Z7288,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1121 u30 30),Z4922,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1975,Z5598,Z1975,Z1975⟩,⟨(R u56 Z2852 56),(R (R Z7459 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z386,(R Z4148 u78 78),Z386,Z386⟩,⟨Z1343,Z5029,Z1343,Z1343⟩,⟨Z2090,Z5796,Z2090,Z2090⟩,⟨(R u109 Z3150 109),Z7819,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z568,Z4430,Z568,Z568⟩,⟨Z1506,(R (R Z5208 u23 23) u87 87),Z1506,Z1506⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z6962 u30 30) u94 94),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z971 84),Z4805,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,(R (R Z5514 u23 23) u87 87),Z1838,Z1838⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7339 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z276,Z3976,Z276,Z276⟩,⟨(R u56 Z1216 56),Z4957,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1995,Z5625,Z1995,Z1995⟩,⟨(R Z2942 u105 105),(R (R Z7643 u30 30) u94 94),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u65 Z449 65),Z4208,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,(R Z5072 u78 78),Z1383,Z1383⟩,⟨(R Z2204 u105 105),(R (R Z6739 u30 30) u94 94),(R Z2204 u105 105),(R Z2204 u105 105)⟩,(R u128 Z3238 128)⟩,⟨⟨Z615,Z4480,Z615,Z615⟩,⟨Z1582,Z5236,Z1582,Z1582⟩,⟨Z2435,(R (R Z7053 u16 16) u80 80),Z2435,Z2435⟩,Z3489⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3735,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1031 84),Z4837,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1876,(R (R Z5536 u23 23) u87 87),Z1876,Z1876⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z315,Z4032,Z315,Z315⟩,⟨Z1279,Z4982,Z1279,Z1279⟩,⟨(R Z2046 u111 111),Z5672,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2996 u124 124),Z7682,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z484,(R (R Z4370 u23 23) u87 87),Z484,Z484⟩,⟨Z1411,(R Z5118 u78 78),Z1411,Z1411⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z6851 u30 30) u94 94),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3323⟩,⟨⟨(R Z665 u78 78),Z4560,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1619 u87 87),Z5258,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2512 113),(R (R Z7119 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3608,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z4739,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1731,(R (R Z5422 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R (R Z7229 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1095,(R Z4904 u78 78),Z1095,Z1095⟩,⟨Z1950,(R (R Z5571 u23 23) u87 87),Z1950,Z1950⟩,⟨(R Z2834 u120 120),(R (R Z7414 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z359,Z4118,Z359,Z359⟩,⟨Z1317,Z5011,Z1317,Z1317⟩,⟨(R u56 Z2066 56),Z5727,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7777 u30 30) u94 94),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4402 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1451,(R Z5151 u78 78),Z1451,Z1451⟩,⟨(R u45 Z2300 45),Z6932,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z4771,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1782,Z5455,Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,Z3875,Z255,Z255⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨Z1982,Z5603,Z1982,Z1982⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7537 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z398,(R Z4158 u78 78),Z398,Z398⟩,⟨Z1353,Z5042,Z1353,Z1353⟩,⟨(R Z2099 u120 120),Z5818,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7838,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4438,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1513 u94 94),Z5214,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6978,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1018 84),(R (R Z4816 u23 23) u87 87),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1850,(R (R Z5521 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2699 49),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z286,(R (R Z3996 u23 23) u87 87),Z286,Z286⟩,⟨(R u84 Z1238 84),(R (R Z4967 u23 23) u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2018 u47 47),Z5642,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u60 Z2950 60),Z7650,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z463,Z4231,Z463,Z463⟩,⟨Z1389,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1389,Z1389⟩,⟨(R u43 Z2213 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u45 Z622 45),Z4496,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1591,Z5240,Z1591,Z1591⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7063 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3496⟩⟩,⟨⟨⟨Z172,Z3759,Z172,Z172⟩,⟨(R u84 Z1035 84),Z4842,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1886,(R (R Z5543 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z330,Z4064,Z330,Z330⟩,⟨Z1286,Z4986,Z1286,Z1286⟩,⟨Z2050,Z5679,Z2050,Z2050⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7699 u30 30) u94 94),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z499,(R (R Z4374 u23 23) u87 87),Z499,Z499⟩,⟨Z1416,(R Z5122 u78 78),Z1416,Z1416⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6886,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3327⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4600,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1630,Z5263,Z1630,Z1630⟩,⟨(R u113 Z2516 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4648,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5278,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2522,Z7160,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z177 84),Z3764,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1040 84),Z4851,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u45 Z1892 45),(R (R Z5551 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2779,(R (R Z7381 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z344,Z4073,Z344,Z344⟩,⟨Z1301,Z4994,Z1301,Z1301⟩,⟨(R u56 Z2055 56),Z5693,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3037 107),(R (R Z7736 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4382 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1425,(R Z5130 u78 78),Z1425,Z1425⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6901 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z5430 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z7255,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1102,(R Z4911 u78 78),Z1102,Z1102⟩,⟨Z1965,Z5588,Z1965,Z1965⟩,⟨(R Z2839 u87 87),Z7440,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1330 u30 30),Z5016,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2077,Z5753,Z2077,Z2077⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7785 u30 30) u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4421,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R Z5164 u78 78),Z1477,Z1477⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z6940,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4777,Z926,Z926⟩,⟨(R u107 Z1815 107),Z5488,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7320 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,⟨(R Z1142 u94 94),Z4931,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1988,Z5611,Z1988,Z1988⟩,⟨(R u49 Z2902 49),(R (R Z7588 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4168 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1358 u94 94),(R Z5061 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2176 u41 41),(R (R Z6715 u16 16) u80 80),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z593,Z4450,Z593,Z593⟩,⟨Z1518,(R (R Z5226 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7004 u30 30) u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1023 84),(R (R Z4825 u23 23) u87 87),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1862,(R (R Z5526 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z4005,Z296,Z296⟩,⟨Z1254,(R (R Z4972 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2029,Z5656,Z2029,Z2029⟩,⟨(R u60 Z2962 60),(R (R Z7657 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z474,(R (R Z4315 u23 23) u87 87),Z474,Z474⟩,⟨Z1399,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1399,Z1399⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z6786,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u45 Z633 45),Z4526,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1604,Z5248,Z1604,Z1604⟩,⟨(R u49 Z2505 49),Z7075,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z750 u47 47),Z4692,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5292,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3773,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,Z4858,Z1076,Z1076⟩,⟨(R u109 Z1918 109),(R (R Z5558 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7388 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z350 u87 87),Z4084,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1306,Z5001,Z1306,Z1306⟩,⟨(R u56 Z2059 56),Z5709,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3045 107),Z7759,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z512,(R (R Z4392 u23 23) u87 87),Z512,Z512⟩,⟨Z1440,(R Z5137 u78 78),Z1440,Z1440⟩,⟨(R u107 Z2270 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4755 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5436,Z1774,Z1774⟩,⟨(R u49 Z2578 49),(R (R Z7263 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z4915 u78 78),Z1111,Z1111⟩,⟨Z1970,Z5592,Z1970,Z1970⟩,⟨(R u56 Z2846 56),(R (R Z7455 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z380,(R Z4140 u78 78),Z380,Z380⟩,⟨Z1337,Z5023,Z1337,Z1337⟩,⟨Z2084,Z5789,Z2084,Z2084⟩,⟨(R u109 Z3143 109),(R (R Z7791 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4426,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,(R Z5172 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2325 109),(R (R Z6950 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨(R (R Z959 u20 20) u23 23),Z4801,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z1828 107),(R (R Z5511 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨(R Z1146 u94 94),Z4953,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1992,Z5618,Z1992,Z1992⟩,⟨(R u113 Z2928 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4205,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R Z5066 u78 78),Z1362,Z1362⟩,⟨Z2201,(R (R Z6732 u16 16) u80 80),Z2201,Z2201⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z612 u80 80),Z4472,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1576,(R (R Z5230 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u109 Z2357 109),Z7027,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,⟨(R u84 Z1028 84),Z4830,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1873,(R (R Z5533 u23 23) u87 87),Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,⟨Z1275,Z4979,Z1275,Z1275⟩,⟨Z2041,Z5663,Z2041,Z2041⟩,⟨(R (R Z2993 u124 124) u126 126),Z7675,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z478,Z4340,Z478,Z478⟩,⟨Z1408,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1408,Z1408⟩,⟨(R u107 Z2238 107),(R (R Z6839 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3317⟩,⟨⟨(R u109 Z660 109),Z4552,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1611,Z5252,Z1611,Z1611⟩,⟨(R u113 Z2509 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4736,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5419 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3827,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1091 u87 87),Z4875,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z5565 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2795 56),(R (R Z7393 u16 16) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z354,Z4101,Z354,Z354⟩,⟨Z1311,Z5005,Z1311,Z1311⟩,⟨(R u56 Z2063 56),Z5719,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 Z3068 60),(R (R Z7772 u30 30) u94 94),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4399 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,(R Z5142 u78 78),Z1445,Z1445⟩,⟨(R u107 Z2277 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),(R Z4761 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1779,Z5446,Z1779,Z1779⟩,⟨(R u113 Z2603 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1124,(R (R Z4923 u23 23) u87 87),Z1124,Z1124⟩,⟨Z1979,Z5599,Z1979,Z1979⟩,⟨(R u56 Z2853 56),Z7468,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z389,(R Z4152 u78 78),Z389,Z389⟩,⟨Z1347,Z5035,Z1347,Z1347⟩,⟨Z2093,Z5797,Z2093,Z2093⟩,⟨(R u109 Z3151 109),Z7833,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z573,Z4432,Z573,Z573⟩,⟨Z1507,Z5210,Z1507,Z1507⟩,⟨Z2329,Z6967,Z2329,Z2329⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u87 87),(R (R Z4813 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1841,(R (R Z5515 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2687 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z277,(R Z3980 u78 78),Z277,Z277⟩,⟨(R u56 Z1217 56),Z4958,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1996,Z5631,Z1996,Z1996⟩,⟨Z2946,Z7647,Z2946,Z2946⟩⟩,⟨⟨(R Z455 u105 105),Z4210,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1384,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1384,Z1384⟩,⟨(R Z2205 u105 105),Z6745,(R Z2205 u105 105),(R Z2205 u105 105)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z616 u80 80),Z4484,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1584,Z5237,Z1584,Z1584⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7056 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3739,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1032 84),Z4838,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1879,(R (R Z5537 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u56 Z2737 56),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z318,Z4048,Z318,Z318⟩,⟨Z1281,Z4983,Z1281,Z1281⟩,⟨(R Z2047 u111 111),Z5673,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2997 u126 126),(R (R Z7688 u30 30) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z488,(R (R Z4371 u23 23) u87 87),Z488,Z488⟩,⟨Z1412,(R Z5119 u78 78),Z1412,Z1412⟩,⟨Z2242,(R (R Z6853 u30 30) u94 94),Z2242,Z2242⟩,Z3324⟩,⟨⟨Z676,Z4568,Z676,Z676⟩,⟨(R Z1620 u87 87),Z5259,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2513 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z776 u111 111),Z4740,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1742,(R (R Z5423 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z7236,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1096,Z1096⟩,⟨Z1953,(R (R Z5572 u23 23) u87 87),Z1953,Z1953⟩,⟨(R (R Z2835 u87 87) u120 120),Z7419,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z365,Z4120,Z365,Z365⟩,⟨Z1321,Z5012,Z1321,Z1321⟩,⟨Z2067,Z5731,Z2067,Z2067⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7779 u30 30) u94 94),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4403 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1453 84),(R Z5157 u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2301 45),Z6933,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z921 84),Z4772,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1784,Z5456,Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z3876,Z256,Z256⟩,⟨Z1131,Z4927,Z1131,Z1131⟩,⟨Z1983,Z5607,Z1983,Z1983⟩,⟨(R (R u56 Z2864 56) u64 64),Z7568,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4160 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1354 u94 94),Z5046,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2100 u120 120),Z5822,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),Z7843,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4440,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1514 u94 94),(R (R Z5222 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z6992 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),(R (R Z4817 u23 23) u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1853,(R (R Z5522 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2700 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z289,Z3998,Z289,Z289⟩,⟨(R u84 Z1239 84),(R (R Z4968 u23 23) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2020 u47 47),Z5646,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7653 u30 30) u94 94),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z466,Z4232,Z466,Z466⟩,⟨Z1390,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u45 Z625 45),Z4510,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1597 u23 23),Z5241,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7065 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3760,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1036 84),Z4843,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1887,(R (R Z5544 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z331,(R (R Z4066 u23 23) u87 87),Z331,Z331⟩,⟨Z1287,Z4990,Z1287,Z1287⟩,⟨Z2051,Z5680,Z2051,Z2051⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7700 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z500,(R (R Z4375 u23 23) u87 87),Z500,Z500⟩,⟨(R u60 Z1417 60),(R Z5126 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2246 43),Z6887,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3328⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4604,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5267,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4656,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u128 Z1658 128),Z5279,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2524 49),Z7164,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3765,Z178,Z178⟩,⟨(R u84 Z1041 84),Z4852,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u45 Z1898 45),(R (R Z5552 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7383 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z347 u87 87),Z4075,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1302,Z4995,Z1302,Z1302⟩,⟨Z2056,Z5697,Z2056,Z2056⟩,⟨(R u107 Z3041 107),(R (R Z7737 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4384 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1426 60),(R Z5131 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2251 43),(R (R Z6908 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4750,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z5432,Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,(R Z4912 u78 78),Z1105,Z1105⟩,⟨Z1966,Z5589,Z1966,Z1966⟩,⟨(R u56 Z2841 56),(R (R Z7444 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4137 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1333 u30 30),Z5020,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2079,Z5754,Z2079,Z2079⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7787 u30 30) u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4422,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1489 u30 30),(R Z5165 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),Z6941,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z4783,Z934,Z934⟩,⟨(R u107 Z1818 107),Z5498,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u60 Z2636 60),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨(R Z1143 u94 94),Z4932,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1989,Z5612,Z1989,Z1989⟩,⟨(R Z2916 u41 41),(R (R Z7597 u30 30) u94 94),(R Z2916 u41 41),(R Z2916 u41 41)⟩⟩,⟨⟨Z406,(R Z4172 u78 78),Z406,Z406⟩,⟨(R Z1359 u94 94),(R Z5062 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2177 u41 41),Z6716,(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z3211⟩,⟨⟨Z594,Z4452,Z594,Z594⟩,⟨Z1572,(R (R Z5227 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R (R Z7005 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1025 84),Z4826,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1863,(R (R Z5527 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2718 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4006,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1255,(R (R Z4973 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2032,Z5657,Z2032,Z2032⟩,⟨(R u62 Z2965 62),(R (R Z7658 u30 30) u94 94),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z475,(R (R Z4316 u23 23) u87 87),Z475,Z475⟩,⟨Z1403,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1403,Z1403⟩,⟨(R u107 Z2228 107),Z6790,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R u45 Z634 45),Z4532,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1605,Z5249,Z1605,Z1605⟩,⟨(R u113 Z2506 113),Z7076,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z761,Z4708,Z761,Z761⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7183 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3774,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,Z4868,Z1077,Z1077⟩,⟨(R u109 Z1924 109),(R (R Z5559 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2785 u126 126),(R (R Z7389 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),Z4088,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1307,Z5002,Z1307,Z1307⟩,⟨Z2060,Z5711,Z2060,Z2060⟩,⟨(R Z3047 u124 124),Z7761,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4396 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u84 Z1441 84),(R Z5139 u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2272 107),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R Z4756 u78 78),Z883,Z883⟩,⟨Z1775,Z5442,Z1775,Z1775⟩,⟨(R u49 Z2579 49),Z7270,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z4916 u78 78),Z1114,Z1114⟩,⟨Z1972,Z5593,Z1972,Z1972⟩,⟨(R u56 Z2847 56),(R (R Z7456 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z382,(R Z4142 u78 78),Z382,Z382⟩,⟨Z1341,Z5024,Z1341,Z1341⟩,⟨Z2086,Z5791,Z2086,Z2086⟩,⟨(R u109 Z3145 109),(R (R Z7792 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z559,Z4427,Z559,Z559⟩,⟨Z1504,(R Z5178 u78 78),Z1504,Z1504⟩,⟨(R u109 Z2326 109),Z6959,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),Z4802,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,(R (R Z5512 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u84 Z2664 84),(R (R Z7337 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R Z1147 u94 94),Z4954,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1993,Z5619,Z1993,Z1993⟩,⟨(R u113 Z2934 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R Z5067 u78 78),Z1365,Z1365⟩,⟨(R Z2202 u105 105),Z6733,(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z613 u80 80),Z4476,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1578,(R (R Z5234 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z7032,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3467⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,⟨(R u84 Z1029 84),Z4831,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1874,(R (R Z5534 u23 23) u87 87),Z1874,Z1874⟩,⟨(R u113 Z2726 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z305,Z4016,Z305,Z305⟩,⟨Z1276,Z4980,Z1276,Z1276⟩,⟨(R Z2043 u111 111),Z5664,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7678,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z480,Z4348,Z480,Z480⟩,⟨Z1409,(R Z5115 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2239 107),(R (R Z6849 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3321⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1614,Z5253,Z1614,Z1614⟩,⟨(R u113 Z2510 113),Z7104,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4737 u23 23) u87 87),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5420 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z7213,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3828,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1093,Z4882,Z1093,Z1093⟩,⟨Z1939,(R (R Z5566 u23 23) u87 87),Z1939,Z1939⟩,⟨Z2827,(R (R Z7395 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z356,Z4103,Z356,Z356⟩,⟨Z1315,Z5006,Z1315,Z1315⟩,⟨Z2064,Z5724,Z2064,Z2064⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7774 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4400 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u84 Z1447 84),(R Z5143 u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2294 u124 124),(R (R Z6929 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),(R Z4762 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1780,Z5447,Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1125,Z4924,Z1125,Z1125⟩,⟨Z1980,Z5600,Z1980,Z1980⟩,⟨(R u56 Z2856 56),Z7471,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z392,(R Z4154 u78 78),Z392,Z392⟩,⟨Z1348,Z5036,Z1348,Z1348⟩,⟨(R Z2096 u120 120),Z5802,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z3153 u126 126),Z7834,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z579,Z4433,Z579,Z579⟩,⟨Z1509,Z5211,Z1509,Z1509⟩,⟨(R u45 Z2330 45),Z6972,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1016 84),(R (R Z4814 u23 23) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1847,(R (R Z5516 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u49 Z2688 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z283,Z3981,Z283,Z283⟩,⟨(R u56 Z1221 56),Z4960,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2006,Z5637,Z2006,Z2006⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7648,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z459,Z4224,Z459,Z459⟩,⟨Z1385,(R Z5089 u78 78),Z1385,Z1385⟩,⟨(R Z2206 u105 105),(R (R Z6767 u16 16) u80 80),(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z617 u80 80),Z4486,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1585,Z5238,Z1585,Z1585⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3493⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3756,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1033 84),Z4840,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1884,(R (R Z5541 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4052 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1283,Z4984,Z1283,Z1283⟩,⟨(R Z2048 u111 111),Z5674,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7693,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z489,(R (R Z4372 u23 23) u87 87),Z489,Z489⟩,⟨Z1413,(R Z5120 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R (R Z6854 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3325⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4588,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1624 u87 87),Z5260,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2514 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,(R (R Z5424 u23 23) u87 87),Z1745,Z1745⟩,⟨(R u113 Z2553 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R Z4908 u78 78),Z1098,Z1098⟩,⟨Z1956,(R (R Z5576 u23 23) u87 87),Z1956,Z1956⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7425 u30 30) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z366,(R Z4124 u78 78),Z366,Z366⟩,⟨Z1322,Z5013,Z1322,Z1322⟩,⟨(R u56 Z2068 56),Z5732,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7782 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4404 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u84 Z1456 84),(R Z5158 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2309 45),Z6934,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),Z4773,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u43 Z1789 43),Z5473,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z257,Z3877,Z257,Z257⟩,⟨Z1134,Z4928,Z1134,Z1134⟩,⟨Z1984,Z5608,Z1984,Z1984⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7569 u30 30) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z402,(R Z4165 u78 78),Z402,Z402⟩,⟨(R Z1355 u94 94),Z5050,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2101 u120 120),Z5842,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨Z589,Z4442,Z589,Z589⟩,⟨(R Z1515 u94 94),(R (R Z5223 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2334 45),Z6997,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1020 84),(R (R Z4818 u23 23) u87 87),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1856,(R (R Z5523 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z4000,Z292,Z292⟩,⟨Z1241,(R (R Z4969 u23 23) u87 87),Z1241,Z1241⟩,⟨(R Z2021 u47 47),Z5653,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7654 u30 30) u94 94),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z470,Z4236,Z470,Z470⟩,⟨Z1393,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1393,Z1393⟩,⟨(R u43 Z2222 43),(R (R Z6777 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u45 Z627 45),Z4516,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1599,Z5242,Z1599,Z1599⟩,⟨(R u128 Z2475 128),(R (R Z7066 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3500⟩⟩,⟨⟨⟨Z174,Z3761,Z174,Z174⟩,⟨(R u84 Z1037 84),Z4844,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1888,(R (R Z5545 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u56 Z2750 56),(R (R Z7371 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z333,(R (R Z4068 u23 23) u87 87),Z333,Z333⟩,⟨Z1292,Z4991,Z1292,Z1292⟩,⟨(R u56 Z2052 56),Z5681,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7701 u30 30) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z501,(R (R Z4376 u23 23) u87 87),Z501,Z501⟩,⟨Z1419,(R Z5127 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2247 43),(R (R Z6892 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3335⟩,⟨⟨(R Z696 u30 30),Z4620,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5269,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36226 ok36226)
