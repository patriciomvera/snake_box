import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 140749300006960) (lf 57349)) (node (lf 1342130966160039970) (lf 100065222721590) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1062970472298815690) (lf 112163072344128) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441600868452) (lf 7010402333927667777544) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 92919001325703) (lf 3539325) (lf 8781695118660283990078) (lf 92919001325703)) (node (lf 16308986035) (lf 864785696656195608) (lf 16308986035) (lf 16308986035)) (node (lf 974919) (lf 7822284278442500816950) (lf 974919) (lf 974919)) (node (lf 139104933028053) (lf 8781695088973470040072) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46730922074131) (lf 12483657891) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526425) (lf 105564391079966) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 1135019269169315904) (lf 16980386013) (lf 16980386013)) (node (lf 141304224768237) (lf 140753058463756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1581201) (lf 83572547633176) (lf 1581201) (lf 1581201)) (node (lf 125907840344261) (lf 13691584558) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 950360687853895722) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 7674701308757696561188) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3490145) (lf 8781695110963702595632) (lf 1335435)) (node (lf 130304007577765) (lf 1008911879311720512) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532684431) (lf 1117015864433901664) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856929839) (lf 8781388844198808289288) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1006739467) (lf 13087752336) (lf 1153052362329145452) (lf 1006739467)) (node (lf 134152365310100) (lf 1134990677302951960) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510288981) (lf 954863184077553718) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 1044925280483049484) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 13087752238) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 138550008840222) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 927851481917931592) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140754267586798) (lf 792711603769704462) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1315106069256880132) (lf 9664053278) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490512007) (lf 116560716169300) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 950360688390766642) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 7231916401692590342182) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 8781505964177399201848) (lf 11074084997)) (node (lf 34637770743847) (lf 954876380364570702) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573321) (lf 116560715481134) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 6789194527430081380360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43432789794827) (lf 138549405024380) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505339063) (lf 1116994972370796568) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272217) (lf 954873084648259656) (lf 15101272217) (lf 15101272217)) (node (lf 141303956300009) (lf 1044931877552914444) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10330573028832560988180) (lf 13087752304) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565935583414) (lf 136351925075998) (lf 105565935583414) (lf 105565935583414)) (node (lf 106994141370981130044981282) (lf 950360685572194312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 1153025967741452302) (lf 3227907) (lf 3227907))) (node (node (lf 127005875298439) (lf 13691584656) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 138552156684412) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 129756532932668) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162419) (lf 8560081977201117233194) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 1062963868517138492) (lf 11208351879)) (node (lf 106114751766697) (lf 900803493189894168) (lf 106114751766697) (lf 106114751766697)) (node (lf 1990867) (lf 123158993305646) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 936823494652952584) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 13087146014) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 8265069170114444247064) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1135023666813173844) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 127550328635404) (lf 2072827) (lf 2072827))) (node (node (lf 2080595979) (lf 954873085252239432) (lf 2080595979) (lf 2080595979)) (node (lf 17248559289) (lf 136347495825438) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 950363984509779982) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 1153025968144105492) (lf 3244301) (lf 3244301))) (node (node (lf 97318121808009) (lf 136350985748600) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893214411) (lf 864791195556511798) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 765686706262343688) (lf 16040960235) (lf 16040960235)) (node (lf 3326269) (lf 1153049059365027882) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 1153025970023153712) (lf 548871)) (node (lf 102815948431499) (lf 109963646206024) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806735) (lf 105564659908672) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 8781289765007005958152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110510650499205) (lf 10939924510) (lf 1153035866970128452) (lf 110510650499205)) (node (lf 12416606357) (lf 1008900884732313624) (lf 12416606357) (lf 12416606357)) (node (lf 1777875) (lf 918844287360761910) (lf 1777875) (lf 1777875)) (node (lf 139104664461525) (lf 738668406630367244) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243039678253408260) (lf 105564660326464) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16711622809) (lf 11275206686) (lf 16711622809) (lf 16711622809)) (node (lf 1810645) (lf 9150512907644345892928) (lf 1810645) (lf 1810645)) (node (lf 9445872513900345131228) (lf 6125057700878335901710) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123158188458128) (lf 102264783110168) (lf 123158188458128) (lf 123158188458128)) (node (lf 117111747289221) (lf 138549740404782) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1062965521945559082) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 8781532974780047196196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3228003) (lf 1153051258790969392) (lf 1089541)) (node (lf 129753983303844) (lf 112163608985672) (lf 129753983303844) (lf 129753983303844)) (node (lf 1071971074416623758) (lf 1135043457082949752) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13503521126143666995246) (lf 7674593206973476683784) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11476787339) (lf 109964250185800) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 7600878297068635340824) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 1116992771199991862) (lf 6510288969) (lf 6510288969)) (node (lf 2023655) (lf 855775192826560524) (lf 2023655) (lf 2023655))) (node (node (lf 3691241495) (lf 112163273752630) (lf 3691241495) (lf 3691241495)) (node (lf 173731159212093) (lf 138546786975774) (lf 173731159212093) (lf 173731159212093)) (node (lf 17248821457) (lf 123158993436768) (lf 17248821457) (lf 17248821457)) (node (lf 137455464202430) (lf 8781442890692871716878) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 15369314469) (lf 109960827043870) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 138550948724860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1098994319501459506) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 828753594928267302) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 8707800052675719594040) (lf 13221798021)) (node (lf 61027123585067) (lf 116557897138260) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085556881) (lf 138550948364334) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 8560081958509419560968) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961448981879698046982) (lf 107213927677976) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015642841239) (lf 7600923333064909127704) (lf 105015642841239) (lf 105015642841239)) (node (lf 9150593986187708924056) (lf 1135017069743407176) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641238745) (lf 97860561813516) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84122774184073) (lf 138550948364355) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356228145) (lf 105560632983582) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 116009885581324) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8781695092272004923406) (lf 3293443) (lf 3293443))) (node (node (lf 8486322021408760414342) (lf 136350717313144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 136350717116528) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425576) (lf 950373883335802942) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309875) (lf 882798990016872490) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 1071984262045827132) (lf 7305658333200028598407)) (node (lf 97318323159184) (lf 94569275523096) (lf 97318323159184) (lf 97318323159184)) (node (lf 64327135043605) (lf 123152819290158) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 7231979435594699227144) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11879456905) (lf 12483624995) (lf 11879456905) (lf 11879456905)) (node (lf 66524816023577) (lf 8265096191712208519192) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 136351925076080) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 882809985133166604) (lf 2056435) (lf 2056435))) (node (node (lf 12550627475) (lf 123158994116704) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 12483657896) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 936830091924209684) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 1153035863748902932) (lf 3162383) (lf 3162383))) (node (node (lf 128104447385737) (lf 109960827043886) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 1116992774689718326) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 855758700151930888) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 7010591507102250238000) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8781532981377116962864) (lf 1138821)) (node (lf 837764100167843978) (lf 123157785739360) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929432590) (lf 113263389278286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 7674512142180183867400) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 110512261243017) (lf 13087637648) (lf 8781695128555888640080) (lf 110512261243017)) (node (lf 16443138197) (lf 864774695634190360) (lf 16443138197) (lf 16443138197)) (node (lf 1728711) (lf 954875283403079734) (lf 1728711) (lf 1728711)) (node (lf 9298276040563618513108) (lf 936826793187459084) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268876933) (lf 13691617443) (lf 10268876933) (lf 10268876933)) (node (lf 105015911276699) (lf 100067101294622) (lf 105015911276699) (lf 105015911276699)) (node (lf 794719) (lf 1008911877164236864) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 7674584203072756809742) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 927825095786348568) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 927841590071377974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 950360688256548912) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 1153035864822644772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 1153025970157371442) (lf 4630585349)) (node (lf 26941189349391) (lf 1117002668415320136) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434569) (lf 927841584031383598) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407344877774) (lf 765686707470549000) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 909820593553129611) (lf 116557896908835) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93696104730989123407855654) (lf 9297978751853001097240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 927847088837476416) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393833) (lf 93462515236876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 105565599064128) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 954863182198259742) (lf 35738356211759) (lf 35738356211759)) (node (lf 942181) (lf 1008922872280514644) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 7010591488410552565774) (lf 17249018081) (lf 17249018081))) (node (node (lf 30239724199943) (lf 136349106503710) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 954868685393788992) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1044951124375568440) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260715) (lf 1153025969352065062) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1153049060304551992) (lf 2617319431)) (node (lf 61026049777679) (lf 1117015862554853472) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229322158224) (lf 1116998268757737518) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986913395) (lf 1153018270757289992) (lf 7986913395) (lf 7986913395))) (node (node (lf 113809185431687) (lf 864780748853870616) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015642742935) (lf 7600959361861928157208) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 136353133576312) (lf 1007709) (lf 1007709)) (node (lf 141303956054201) (lf 936849882931986444) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416393365) (lf 112163071483968) (lf 12416393365) (lf 12416393365)) (node (lf 1441187619047669808) (lf 109958679560222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 14160461836) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 7674593213570546450452) (lf 3547567) (lf 3547567))) (node (node (lf 92919941079177) (lf 12483657872) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 12483657774) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 140753058463827) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178809) (lf 7231979454286396899370) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188963496369373188) (lf 3473785) (lf 140753326932028) (lf 1188963496369373188)) (node (lf 1378131176212152338) (lf 864783497632940056) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 134704470204565) (lf 112162669772854) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724918087124272316500) (lf 1153025967338799112) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936845489248256136) (lf 105564391104576) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639145) (lf 1008889886931681304) (lf 12416639145) (lf 12416639145)) (node (lf 2056347) (lf 7600959383852160712768) (lf 2056347) (lf 2056347)) (node (lf 16846250171) (lf 936856480001851404) (lf 16846250171) (lf 16846250171))) (node (node (lf 14765211796) (lf 138552156905596) (lf 14765211796) (lf 14765211796)) (node (lf 1663171) (lf 123156846411872) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 950352991003951142) (lf 7852564517) (lf 7852564517)) (node (lf 3326223) (lf 7674638258362913259556) (lf 3326223) (lf 3326223))) (node (node (lf 6789194545579406164104) (lf 136349106503726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 13691732140) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1071931485486940168) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 8707691961886615994416) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 8781587024572645507120) (lf 1204359)) (node (lf 1053944578863022218) (lf 900825488254632000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858267791) (lf 136353133461624) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298226494919463764140) (lf 7010501413119470108680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7379454317793297612932) (lf 107214598701110) (lf 1153052360450097232) (lf 7379454317793297612932)) (node (lf 16443023509) (lf 954846689523777560) (lf 16443023509) (lf 16443023509)) (node (lf 1630359) (lf 7822347328837284118582) (lf 1630359) (lf 1630359)) (node (lf 7986798647) (lf 792723697592205324) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220741) (lf 136350985551907) (lf 1220741) (lf 1220741)) (node (lf 102816351084699) (lf 13691617310) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 1008918480139583560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249001663) (lf 747675607495917582) (lf 17249001663) (lf 17249001663))) (node (node (lf 1466531) (lf 1116976280136253464) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 105565599891520) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 1044951123838697520) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 7010528451209908797478) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 1062950674377441336) (lf 2483200005)) (node (lf 61026184060967) (lf 123158993698912) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513271052884099144) (lf 1135007169977434158) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129856913489) (lf 8560054936911655288840) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17985282058) (lf 9664593987) (lf 17985282058) (lf 17985282058)) (node (lf 105015777091763) (lf 927843788020891672) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 1116998273187381312) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 828759092217905164) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13745439023113) (lf 13691805882) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 13691731998) (lf 106115691405495) (lf 106115691405495)) (node (lf 843843) (lf 1135043453861691504) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 1062927584633257998) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912192639614982) (lf 100066833596470) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 1135012670488936512) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 140751649833016) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211569) (lf 1153052357631524902) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 1044942872669356092) (lf 10134560903)) (node (lf 167130062790702) (lf 1135043455203901560) (lf 167130062790702) (lf 167130062790702)) (node (lf 680003) (lf 1008916274136809518) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 7674674271766769500168) (lf 16443662515) (lf 16443662515))) (node (node (lf 113259362508934) (lf 11544059934) (lf 113259362508934) (lf 113259362508934)) (node (lf 9076653869361651925142) (lf 1008918476918358040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 1117005969768775758) (lf 614427) (lf 614427)) (node (lf 9187586568371679461560) (lf 140749836845068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139161) (lf 105564055928896) (lf 14564139161) (lf 14564139161)) (node (lf 12953575601) (lf 136353133035550) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 950350790370050062) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1153018271562596372) (lf 3293449) (lf 3293449))) (node (node (lf 101716168335497) (lf 113261241565262) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 123156845821998) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 140753864646772) (lf 7449960491) (lf 7449960491)) (node (lf 3195197) (lf 7674728333653995716650) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1188989885655097350) (lf 3391869) (lf 8560172060188781084734) (lf 1188989885655097350)) (node (lf 12550856883) (lf 92369178198040) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1116994974384062518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 8707800026287440527368) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422773267) (lf 116561320149076) (lf 3422773267) (lf 3422773267)) (node (lf 101717107875993) (lf 11544100894) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 954875284074168384) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 1044949469739221004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777367054) (lf 123156241973344) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940559313576148996) (lf 100066832859182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 950367284655325222) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 936838887815741476) (lf 3277077) (lf 3277077))) (node (node (lf 8560118009301034123400) (lf 900819990696493110) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629957) (lf 12483657840) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930661) (lf 6124958618387998687240) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260741) (lf 936845484885508144) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 7231979457584931782704) (lf 90117)) (node (lf 10994736874783047434250) (lf 1116992772810670134) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097464516) (lf 927847087897952320) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 7231763262812585050120) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 110511187370119) (lf 3383707) (lf 1153049060707205182) (lf 110511187370119)) (node (lf 133603213598867) (lf 112161730002968) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 864791191529979958) (lf 581655) (lf 581655)) (node (lf 16980582645) (lf 1153049057083326472) (lf 16980582645) (lf 16980582645))) (node (node (lf 46730922074117) (lf 12483657795) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711688377) (lf 109962437656606) (lf 16711688377) (lf 16711688377)) (node (lf 1843421) (lf 7822347334334842257472) (lf 1843421) (lf 1843421)) (node (lf 139105067245805) (lf 1071986461069115404) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1843345) (lf 94568201715736) (lf 1843345) (lf 1843345)) (node (lf 112713432342661) (lf 113260972589102) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 116009885728810) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 8560145024297365651492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3514795) (lf 9003056039848619868208) (lf 1597579)) (node (lf 96768634470564) (lf 105562780860480) (lf 96768634470564) (lf 96768634470564)) (node (lf 1071971074416656582) (lf 1135030262943416416) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856897103) (lf 1153011673687425032) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2885787659) (lf 105562780491840) (lf 2885787659) (lf 2885787659)) (node (lf 134152767963284) (lf 837769596450029592) (lf 134152767963284) (lf 134152767963284)) (node (lf 5973385289) (lf 9150539923744552026166) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 1062939679260966924) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080579607) (lf 13691805742) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998013082) (lf 12482625566) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305041) (lf 1008922878454530132) (lf 15101305041) (lf 15101305041)) (node (lf 140754267586750) (lf 7231916388498450808846) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 11611218085) (lf 100065222246430) (lf 11611218085) (lf 11611218085)) (node (lf 15503843527) (lf 123157785935968) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 950367285460631602) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 7674638259462424887334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3260781) (lf 1153025970560024632) (lf 13221568645)) (node (lf 25841409253391) (lf 113259362254926) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858284177) (lf 123157785346094) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 7010555456314998652936) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 25840603750407) (lf 138548129792067) (lf 25840603750407) (lf 25840603750407)) (node (lf 101717107859607) (lf 1135009370880311320) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1008916280176803912) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 1062946276330831884) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330573028832560988168) (lf 136351925076035) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 138550948364318) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 116007604027400) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 8781532962685419290638) (lf 3252619) (lf 3252619))) (node (node (lf 819747502366670982) (lf 113260973129806) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035271) (lf 1008919577503727694) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 130856044576828) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195187) (lf 1153018273038991402) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 1071971067906097212) (lf 13355835527)) (node (lf 97318390276241) (lf 112160386826264) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728659) (lf 13691125806) (lf 1728659) (lf 1728659)) (node (lf 68727597867123) (lf 1044909887320457224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11879456911) (lf 136352529055774) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558553) (lf 927825093638864920) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 123157785477216) (lf 2056413) (lf 2056413)) (node (lf 16980599027) (lf 129749620326412) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269907) (lf 109964249923656) (lf 1269907) (lf 1269907)) (node (lf 17248559281) (lf 138546787516446) (lf 17248559281) (lf 17248559281)) (node (lf 7852597349) (lf 1062965520066510862) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 8560226080294565445652) (lf 3260685) (lf 3260685))) (node (node (lf 128104984289445) (lf 138550009004156) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772262603) (lf 112162401255478) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 792708304429219848) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 7010564485504485965872) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 7674728336952530599984) (lf 155659)) (node (lf 129205167038635) (lf 13691732112) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 1116998272247857216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 1152999579059339272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92919001325701) (lf 9664225310) (lf 1153049061109858372) (lf 92919001325701)) (node (lf 16443187379) (lf 1135001674298916888) (lf 16443187379) (lf 16443187379)) (node (lf 1777863) (lf 7600959378354602573878) (lf 1777863) (lf 1777863)) (node (lf 16980549861) (lf 747675606019325964) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 105564659540032) (lf 10268876947) (lf 10268876947)) (node (lf 136901614182553) (lf 136350717116446) (lf 136901614182553) (lf 136901614182553)) (node (lf 16980353229) (lf 954868681635692608) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606975724) (lf 6493992582353198022670) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 303139) (lf 864774701003046936) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 102266796572726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1071972721200316458) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 1153029267752779812) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3260771) (lf 1153052358302613552) (lf 872488965)) (node (lf 129754184655012) (lf 927851484065415240) (lf 129754184655012) (lf 129754184655012)) (node (lf 1071970524325265550) (lf 102266795638830) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 110620845065368920025317422) (lf 1153012773199069192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624270987) (lf 13691543696) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930791) (lf 7822239225953552613400) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 9298276005921082507318) (lf 8120967257) (lf 8120967257)) (node (lf 2023607) (lf 882796790993436684) (lf 2023607) (lf 2023607))) (node (node (lf 10268893331) (lf 927841584031383587) (lf 10268893331) (lf 10268893331)) (node (lf 21207416893) (lf 102266795638814) (lf 21207416893) (lf 21207416893)) (node (lf 1153045214430691536) (lf 1117015866581385312) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 17249050873) (lf 1153018271159943182) (lf 17249050873) (lf 17249050873))) (node (node (lf 11611185285) (lf 13691387934) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 900825489865244736) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 116010825252920) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 1062940778772791334) (lf 3162411) (lf 3162411)))) (node (node (node (lf 882795696851320965) (lf 3285391) (lf 9002947957855609290808) (lf 882795696851320965)) (node (lf 61026049810447) (lf 1117009265485086804) (lf 61026049810447) (lf 61026049810447)) (node (lf 1008921229322191048) (lf 112163071459374) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488242360368) (lf 8707655911099364409352) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961593097067773902854) (lf 83565971005464) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135802505322675) (lf 7822284261949826400280) (lf 135802505322675) (lf 135802505322675)) (node (lf 778333) (lf 116561924276308) (lf 778333) (lf 778333)) (node (lf 136905641238713) (lf 855781789896425484) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893321) (lf 900825489529700416) (lf 10268893321) (lf 10268893321)) (node (lf 35738222010417) (lf 112163608395806) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 116010288283660) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1153049057485979662) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981061849222) (lf 138549740568700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 138549740404848) (lf 119310502109321) (lf 119310502109321)) (node (lf 1049465172316979368) (lf 1044951125180874820) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359031) (lf 1044928579018129450) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3408249) (lf 140753058463804) (lf 1122313)) (node (lf 105564995944592) (lf 92369177657368) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632900) (lf 1135030259721961518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306045013) (lf 7674701293364533772296) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14026940553) (lf 12483625123) (lf 14026940553) (lf 14026940553)) (node (lf 1405158271937331224) (lf 954846691403137048) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728667) (lf 138550948364400) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 936853181466918924) (lf 2056427) (lf 2056427))) (node (node (lf 12550627467) (lf 13691125827) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 105564660367424) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 950352990869733412) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 7231871364596804927524) (lf 3211535) (lf 3211535))) (node (node (lf 101716705222793) (lf 13691387950) (lf 101716705222793) (lf 101716705222793)) (node (lf 8634004080183119200394) (lf 1135007173199233078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 882780298318807048) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 7231952435987167510576) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1153029268558086192) (lf 1204357)) (node (lf 1053944578930204834) (lf 12483428464) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644899552838074382) (lf 116561924161620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 6125057697579801018376) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6198790635083801870468) (lf 9664225326) (lf 1153049061915164752) (lf 6198790635083801870468)) (node (lf 12416491669) (lf 900803493190025240) (lf 12416491669) (lf 12416491669)) (node (lf 2023635) (lf 112162400763958) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 1071934784021839884) (lf 2023543) (lf 2023543))) (node (node (lf 1253525) (lf 123156845821987) (lf 1253525) (lf 1253525)) (node (lf 138001528610995) (lf 12483657758) (lf 138001528610995) (lf 138001528610995)) (node (lf 778319) (lf 1116998268758130752) (lf 778319) (lf 778319)) (node (lf 1153060609204256988) (lf 8707601871202370748430) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1351843) (lf 954846693550620696) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 954863187835650102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 116010288382000) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 1153049058962374692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 882806686598266936) (lf 1409392645)) (node (lf 61026184060971) (lf 1135017066924834888) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192783) (lf 954863182198259758) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 7010528434717234380808) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 147335430619140) (lf 116557896908867) (lf 147335430619140) (lf 147335430619140)) (node (lf 93696104730989123407855638) (lf 864793393237590040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 954868686601748544) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393785) (lf 1062942977795899404) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159239) (lf 107215270133824) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 100063074762782) (lf 35738356211743) (lf 35738356211743)) (node (lf 827427) (lf 9150593983432754987092) (lf 827427) (lf 827427)) (node (lf 17249018049) (lf 1153022669206519822) (lf 17249018049) (lf 17249018049))) (node (node (lf 10846928735012479320070) (lf 138548129792030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1008911880922333248) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 1062965522885083192) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309867) (lf 1153029267886997542) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 1062953972912341052) (lf 4764803079)) (node (lf 61027123585039) (lf 1135030261064368224) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229187940496) (lf 1135012667535654958) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852679219) (lf 7010564463514253410312) (lf 7852679219) (lf 7852679219))) (node (node (lf 79174434898054) (lf 878307490654584856) (lf 79174434898054) (lf 79174434898054)) (node (lf 135802505322663) (lf 8265042148516679974936) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 138552156831868) (lf 761883) (lf 761883)) (node (lf 9445854497302812360920) (lf 1044936275599491084) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563877013) (lf 112163273834560) (lf 14563877013) (lf 14563877013)) (node (lf 1441187618913452080) (lf 116561923440670) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 116012436029452) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 7231916391796985692180) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 105564660170816) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 105564659515438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 1071986467847127148) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 7674701312056231444522) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 140753461166140) (lf 9740205143286557491204)) (node (lf 1378164161762451490) (lf 112161461567512) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 9003002018649834406084) (lf 954865387798429750) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 7674728314962298044424) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 107215269986368) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 9150593950447406153752) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867216195738) (lf 7822320312737077985344) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2072701) (lf 1071964470836232204) (lf 2072701) (lf 2072701))) (node (node (lf 10551960965571011592206) (lf 116555749425219) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 11544100976) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 950356289538883622) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 8781442902787499622436) (lf 3178773) (lf 3178773))) (node (node (lf 8560118009301034123428) (lf 138548129792046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 113262181318734) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 1098953083653816328) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 1153022671488221232) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 9002947953457562779696) (lf 1335431)) (node (lf 97318390292645) (lf 112163072114752) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 1008922876307046484) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413527748780) (lf 7231862342004387381256) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7379454317793767399558) (lf 12483428387) (lf 8781713156148537688168) (lf 7379454317793767399558)) (node (lf 101167016476820) (lf 1008889885857529880) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023575) (lf 927841586313281590) (lf 2023575) (lf 2023575)) (node (lf 13798705064518622167094) (lf 90163980304396) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 14295408773) (lf 136350985551939) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 116559775957022) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 112163608723528) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248936127) (lf 7010510423617259749390) (lf 17248936127) (lf 17248936127))) (node (node (lf 160531180961796) (lf 1134990678645768216) (lf 160531180961796) (lf 160531180961796)) (node (lf 6912860231) (lf 109963646402632) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 1062965522348212272) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 1153014974235623462) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 1071957873766400056) (lf 4630683653)) (node (lf 34637904994319) (lf 13691388016) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858317001) (lf 105565599039534) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 9002776794681489833992) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 147335430619140) (lf 13087408240) (lf 147335430619140) (lf 147335430619140)) (node (lf 101717107957927) (lf 954865385785163800) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 1135012671696896064) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 96761050169356) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31337759285257) (lf 113262785413198) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575611) (lf 116560715481118) (lf 12953575611) (lf 12953575611)) (node (lf 942187) (lf 116010825539640) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 140747018305550) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952352403462) (lf 12483625104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 1117002670025932872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 116011630624828) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 792726996932493354) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3228021) (lf 1062957271447273532) (lf 11208302727)) (node (lf 1369155863667154990) (lf 92369177526296) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 942163) (lf 1117002666804314158) (lf 942163) (lf 942163)) (node (lf 16846348531) (lf 1153022668803866632) (lf 16846348531) (lf 16846348531))) (node (node (lf 113259295359110) (lf 13087752222) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 1117004867975446552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007643) (lf 1008922877246570580) (lf 1007643) (lf 1007643)) (node (lf 9445854497302006923448) (lf 104457765879820) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822186296669536392) (lf 1135012667535654947) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744817) (lf 138552156323870) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 950352989393338382) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 936830091722719252) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160359) (lf 116559776448596) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 11543642158) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255266859) (lf 639585914816921608) (lf 8255266859) (lf 8255266859)) (node (lf 3244349) (lf 8560172049193664806954) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1188989885655097348) (lf 3416479) (lf 8781532989073698357310) (lf 1188989885655097348)) (node (lf 12282388627) (lf 1116985076766146584) (lf 12282388627) (lf 12282388627)) (node (lf 729159) (lf 1135009372893577270) (lf 729159) (lf 729159)) (node (lf 16712114419) (lf 8781587002582412951560) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013707411) (lf 123158389915744) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 11274666014) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 1008918479602712640) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 1071971067906097164) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1253521) (lf 1117015865977405536) (lf 1253521) (lf 1253521)) (node (lf 97926681115941660810297348) (lf 12483625006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1062965521677123622) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 1062939679261163556) (lf 3293461) (lf 3293461))) (node (node (lf 8560118009301034107016) (lf 112162401026102) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898132676) (lf 136351925502072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788193594314408036) (lf 6272532570977943535624) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 1044931877553012784) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 7674701315354766327856) (lf 90119)) (node (lf 1342130965958639626) (lf 1135007171320184886) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1062970472298815684) (lf 954868685662224448) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127639725) (lf 7674485120582419595272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110512261111943) (lf 10939924547) (lf 1153055657777070142) (lf 110512261111943)) (node (lf 8929061901273685835922) (lf 927836091439497240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974871) (lf 9150449851752004452406) (lf 974871) (lf 974871)) (node (lf 16712114405) (lf 8781713103371979554824) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243006692703223812) (lf 13087752364) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416524441) (lf 13691584542) (lf 12416524441) (lf 12416524441)) (node (lf 14832804045) (lf 8265069192104676802624) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 140753461166092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843393) (lf 83572547764248) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 123156577386542) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 950367284923760682) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 1153025969217847332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1153049059767681072) (lf 1597587)) (node (lf 1062946280693907620) (lf 1116998270368809024) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936862535504150670) (lf 136350985551984) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856897071) (lf 6494001586253917896712) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2885804043) (lf 107215269789760) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 9298113876334496874550) (lf 8120901717) (lf 8120901717)) (node (lf 2023667) (lf 1071946878649925644) (lf 2023667) (lf 2023667))) (node (node (lf 3691192343) (lf 102266795638819) (lf 3691192343) (lf 3691192343)) (node (lf 1126002723126591642) (lf 109955994992670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272273) (lf 116561923670100) (lf 15101272273) (lf 15101272273)) (node (lf 140754267521214) (lf 7674638246268285353998) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 95119098552453) (lf 12483428382) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 12483625072) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1062965522482430002) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 1153018272770555942) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 1153029269094957112) (lf 11074183301)) (node (lf 61026049810471) (lf 1135020365459718222) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085556937) (lf 12483166254) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 7231916385199915925512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789794823) (lf 107212584501272) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802102669479) (lf 7379562404179991855128) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 109963645943880) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283609) (lf 1071953475719790604) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330573028832560971784) (lf 136352529596536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356260921) (lf 900825483422728222) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 950373879711924232) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 1153029266276384782) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981128999074) (lf 123156577779808) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035269) (lf 116559507750996) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 134154579509308) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227955) (lf 7010564482205951082538) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3277175) (lf 140751447654460) (lf 11208417415)) (node (lf 106114751766673) (lf 1008889885857398808) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 138552156323886) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 1062924286098374664) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14026940559) (lf 11544101027) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023607) (lf 9150512885654113337368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 1117015865373425760) (lf 1810587) (lf 1810587)) (node (lf 16980599019) (lf 130849266171916) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 1135017070347386952) (lf 1269899) (lf 1269899)) (node (lf 1153027620231119024) (lf 11544100910) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 140751649488910) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 8781587009179482718228) (lf 3293453) (lf 3293453))) (node (node (lf 101716168319113) (lf 12483428398) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 954863188104085558) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 828737101985054728) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 7231925414389403238448) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 8560172052492199690288) (lf 77978150488493595035746308)) (node (lf 129204227498123) (lf 113262181089358) (lf 129204227498123) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 1135012670757371968) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 6272559592575707807752) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110512261111941) (lf 13087408158) (lf 1153052359644790852) (lf 110512261111941)) (node (lf 12013838485) (lf 819738698689396760) (lf 12013838485) (lf 12013838485)) (node (lf 2023641) (lf 8265042165009354391606) (lf 2023641) (lf 2023641)) (node (lf 16980549845) (lf 792711602964119564) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220755) (lf 107215270019136) (lf 1220755) (lf 1220755)) (node (lf 9150449853405433495704) (lf 138549740404766) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1810637) (lf 9150539929242110165056) (lf 1810637) (lf 1810637)) (node (lf 1153060609606975708) (lf 7010501416418004992014) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 319523) (lf 900803498022076440) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 864791195288076342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1098994318964588586) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 8707800041680603316260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 140749434224690) (lf 1409359877)) (node (lf 26941189349415) (lf 1008916277358231624) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 900819985864507438) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 6494019600652427411464) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 13691387971) (lf 11476885643) (lf 11476885643)) (node (lf 65425170178103) (lf 819738702581776408) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510288921) (lf 900825491073204288) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 1062940778772611084) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 105565599039523) (lf 10268893319) (lf 10268893319)) (node (lf 173731159212093) (lf 900819985864507422) (lf 173731159212093) (lf 173731159212093)) (node (lf 843877) (lf 1135030265090900064) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 7010564466812788293646) (lf 17249050849) (lf 17249050849))) (node (node (lf 15369347237) (lf 116557896908830) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 112163072311360) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 950367285863284792) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 140748628918310) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1153035866164822072) (lf 1105927)) (node (lf 34637770711055) (lf 1135023663994601556) (lf 34637770711055) (lf 34637770711055)) (node (lf 941365585509941392) (lf 954868679756480558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312604388730732592) (lf 8781442887394336833544) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961593105863866925062) (lf 102265521373208) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 100617327796375) (lf 9298023787849274884120) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 123158994042976) (lf 761939) (lf 761939)) (node (lf 141303956185305) (lf 101159096745996) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416393367) (lf 900827140743299136) (lf 12416393367) (lf 12416393367)) (node (lf 1441187619047702584) (lf 927851479636181022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 116010422517772) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 8781713106670514438158) (lf 3326211) (lf 3326211))) (node (node (lf 97318121824421) (lf 11543904302) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 1135043456814514296) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 1098994320709419076) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424567) (lf 1062942977796046890) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209159) (lf 3424633) (lf 1071986461069115452) (lf 40133852209159)) (node (lf 105564995911824) (lf 819747501359153176) (lf 105564995911824) (lf 105564995911824)) (node (lf 102762089264516544363790356) (lf 864793395250855990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 8560145008904202862600) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114910844559497) (lf 12483625027) (lf 114910844559497) (lf 114910844559497)) (node (lf 1405189058732695606) (lf 9150539907251877609496) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056395) (lf 1135043458022473848) (lf 2056395) (lf 2056395)) (node (lf 2056379) (lf 1044939574134423564) (lf 2056379) (lf 2056379))) (node (node (lf 1269909) (lf 13691805808) (lf 1269909) (lf 1269909)) (node (lf 1614019) (lf 13691617448) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 950356289404665892) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 7674593222366639472676) (lf 3244303) (lf 3244303))) (node (node (lf 128105521225897) (lf 116557896908846) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912724082885) (lf 105565599924288) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 936823494652559368) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 7674674293757002055728) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 8560226095687728234544) (lf 1597573)) (node (lf 1053936882281627786) (lf 136351925272696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967755) (lf 123158993928288) (lf 131405666967755) (lf 131405666967755)) (node (lf 1067481769849749676) (lf 6493992579054663139336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7379382255801213173892) (lf 13087408174) (lf 8781713142954398154832) (lf 7379382255801213173892)) (node (lf 16443187365) (lf 112160386957336) (lf 16443187365) (lf 16443187365)) (node (lf 1728663) (lf 1117004869988712502) (lf 1728663) (lf 1728663)) (node (lf 8121147447) (lf 140747420631052) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 123156845822019) (lf 14295441557) (lf 14295441557)) (node (lf 105015911211163) (lf 105564659515422) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 1135012667536048192) (lf 778271) (lf 778271)) (node (lf 17249034479) (lf 8781388847497343172622) (lf 17249034479) (lf 17249034479))) (node (node (lf 1368227) (lf 1008889889079164952) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1008906383364194358) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 950367285326413872) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 8781713118765142343716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 936849882932019256) (lf 2483134469)) (node (lf 34637904994343) (lf 113263389048910) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 100063074762798) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 7231889363602151653384) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 147335430619140) (lf 123154966773827) (lf 147335430619140) (lf 147335430619140)) (node (lf 93696104703966975552176150) (lf 900822190256619544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272277) (lf 1008911882130292800) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 1098971775351734284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 819738705199775878) (lf 109963646361672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356146207) (lf 105565599039518) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 1117015860944175200) (lf 876647) (lf 876647)) (node (lf 141304224751841) (lf 882783596854083598) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10847144912193109418018) (lf 11544101008) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 105564391473216) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044872) (lf 1071972722139840568) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326251) (lf 1153035864956862502) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3359091) (lf 140750239547452) (lf 2617368583)) (node (lf 1450033) (lf 136349106503792) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 112163608395822) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 7674647250169005228040) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 927820697673220230) (lf 11274838046) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7010591510958326464662) (lf 9150485864056349065240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1008919578711687246) (lf 680011) (lf 680011)) (node (lf 9445854497302812360888) (lf 1062950674377408524) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416393353) (lf 954868685058244672) (lf 12416393353) (lf 12416393353)) (node (lf 106115691389105) (lf 123158993305630) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 127557509644300) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 7674638249566820237332) (lf 3211529) (lf 3211529))) (node (node (lf 97318121824393) (lf 109962706681928) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 13691617326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1099008065611399276) (lf 7449976939) (lf 7449976939)) (node (lf 3277113) (lf 8560145027595900534826) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188989884648439812) (lf 3187075) (lf 140753863868476) (lf 1188989884648439812)) (node (lf 11289920813158002606098) (lf 927833892416241688) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8117540287063797563540) (lf 1008908583326974006) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936103172250566740) (lf 8781532959386884407304) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 13691584579) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 1116976278525575192) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 8265042170506912530496) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 1098986069003108364) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10551960982613777399830) (lf 116561319690324) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042054213) (lf 136350985945208) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 950360687585460262) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 1153018272636338212) (lf 3195157) (lf 3195157))) (node (node (lf 8560081976655523119240) (lf 102266796376118) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 116560716202068) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 140746615259144) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 855780690384879664) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1153035865627951152) (lf 1597575)) (node (lf 130304007577771) (lf 927847086018904128) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813078204559) (lf 116559776186452) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 7674584199774221926408) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399556) (lf 12483584144) (lf 1153052362060709992) (lf 7379454317793767399556)) (node (lf 134152768077988) (lf 83570400280600) (lf 134152768077988) (lf 134152768077988)) (node (lf 1108004269683425430) (lf 9150512902146787754038) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712130803) (lf 882795691481792524) (lf 16712130803) (lf 16712130803))) (node (node (lf 1745045) (lf 100059182383139) (lf 1745045) (lf 1745045)) (node (lf 855786745484361882) (lf 123156845821982) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457348696) (lf 1117004871196672072) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846348479) (lf 1153012773601722382) (lf 16846348479) (lf 16846348479))) (node (node (lf 160535408844834) (lf 11275468830) (lf 160535408844834) (lf 160535408844834)) (node (lf 13893181639) (lf 13691732136) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 1098994319367241776) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 792724797909237798) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 140749836877880) (lf 4630814725)) (node (lf 61027123601455) (lf 136353133232248) (lf 61027123601455) (lf 61027123601455)) (node (lf 123709085573325) (lf 109963645616174) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 1153014972222357512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 17985282052) (lf 136349106503747) (lf 17985282052) (lf 17985282052)) (node (lf 105015777091751) (lf 1008908581313708056) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 112163609329736) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 882802288551657484) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10330428896601853558792) (lf 123157785895008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575607) (lf 123157785346078) (lf 12953575607) (lf 12953575607)) (node (lf 876611) (lf 950352988990685192) (lf 876611) (lf 876611)) (node (lf 3195139) (lf 7231979438893234110478) (lf 3195139) (lf 3195139))) (node (node (lf 100616656707719) (lf 105564391735360) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 123158993895520) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 116012436029500) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309873) (lf 7231916403891613597738) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 140750642249788) (lf 13355786375)) (node (lf 167133284016174) (lf 94568200781848) (lf 167133284016174) (lf 167133284016174)) (node (lf 1745107) (lf 113263388508206) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 855758700152324104) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 109964249595934) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 1135019266484961304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 116560715710548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854496202495295672) (lf 107756703416332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 1135012667535679552) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 116555749425182) (lf 12953526449) (lf 12953526449)) (node (lf 8929278100447367282850) (lf 950357387439915022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 1062930883168141332) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402121) (lf 123156846215264) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 138550008840238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7181262891) (lf 666607512983797768) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 8560226092389193351210) (lf 3277117) (lf 3277117)))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 1153029269497610302) (lf 92918464454791)) (node (lf 16308953267) (lf 819749700382408728) (lf 16308953267) (lf 16308953267)) (node (lf 974937) (lf 918839889314185270) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 9002947931467330224136) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 11543273518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 100066832859166) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305045) (lf 112163071852608) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050138345532) (lf 1098992666072973324) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1581209) (lf 136352529055856) (lf 1581209) (lf 1581209)) (node (lf 11953940565910645915652) (lf 105564391079982) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 950356289807319082) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 140748494700580) (lf 3326229) (lf 3326229))) (node (node (lf 1400875) (lf 954863186225037366) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 138550948757628) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1639371844329750628) (lf 6493893499862860808200) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342661) (lf 1062946276330930224) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 8560145030894435418160) (lf 155655)) (node (lf 10994736874783047434250) (lf 105565599694912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 1008911881190768704) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 8707502788712033533960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 92918464454789) (lf 83572547936280) (lf 8781587035567761784900) (lf 92918464454789)) (node (lf 12416606373) (lf 954857689203769368) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038938879508502) (lf 9298023804341949300790) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114389) (lf 1153052355618258952) (lf 16712114389) (lf 16712114389))) (node (node (lf 1243039678052057092) (lf 105564659515427) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622825) (lf 123156577386526) (lf 16711622825) (lf 16711622825)) (node (lf 16980353237) (lf 927847083871420480) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653533) (lf 1153002877996924942) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953264273) (lf 819738704729260056) (lf 12953264273) (lf 12953264273)) (node (lf 125908377247941) (lf 11275206702) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1044951123436044330) (lf 15369543845) (lf 15369543845)) (node (lf 3522841) (lf 7674728330355460833316) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 8781713125362212110384) (lf 7158066364012550996100)) (node (lf 129754184655018) (lf 1135012668878323776) (lf 129754184655018) (lf 129754184655018)) (node (lf 1071971074416656526) (lf 138550008840304) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856700463) (lf 7010510420318724866056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403045515) (lf 109960827043907) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930803) (lf 918834389742698520) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385241) (lf 1008906379606097974) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 91263491948556) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563219) (lf 102266795745334) (lf 2080563219) (lf 2080563219)) (node (lf 21206925373) (lf 13690585118) (lf 21206925373) (lf 21206925373)) (node (lf 17248821465) (lf 1135023668021133396) (lf 17248821465) (lf 17248821465)) (node (lf 140753999085758) (lf 8560081961807954444302) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 11342749829) (lf 105562780467230) (lf 11342749829) (lf 11342749829)) (node (lf 15503777927) (lf 136351925469304) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1071972721737187378) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 801731997163995174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 8560226100085774745656) (lf 13221666949)) (node (lf 34637770743823) (lf 1008922874427998292) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724066449) (lf 136351925076014) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488510992464) (lf 7674638242969750470664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43433863667727) (lf 94568939978776) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841255) (lf 918839887300919320) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 1117002671233892424) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283577) (lf 140749299908620) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893333) (lf 138550948364323) (lf 10268893333) (lf 10268893333)) (node (lf 35738356260913) (lf 112163071459358) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 116009617113100) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 1153035863346249742) (lf 3285391) (lf 3285391))) (node (node (lf 1035920284480454790) (lf 11275468912) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 123156577517664) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 17181597756) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277107) (lf 7010591503803715354666) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3342711) (lf 1062977062656868412) (lf 13356032135)) (node (lf 105564995944616) (lf 83570400149528) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327672045637) (lf 1008919572671741998) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 140746615652360) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114910844559503) (lf 107214598897718) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279136281) (lf 9298086838244058185752) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 1135030263882940512) (lf 1728715) (lf 1728715)) (node (lf 16980598971) (lf 17180360716) (lf 16980598971) (lf 16980598971))) (node (node (lf 1532059) (lf 113263389466702) (lf 1532059) (lf 1532059)) (node (lf 565315) (lf 100067102228534) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 950352989795991572) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 9002947938064399990804) (lf 3326221) (lf 3326221))) (node (node (lf 128105521160357) (lf 105562780467246) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772278987) (lf 1008906383632629814) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 74770817318920) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 7674647272159237783600) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 8707746005082144538672) (lf 1106053)) (node (lf 129205167022219) (lf 116560715972692) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929465358) (lf 1117002670294368328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 6493920521460625080328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 110512261177481) (lf 11544060048) (lf 8707908152260916215888) (lf 110512261177481)) (node (lf 16443138213) (lf 102264782307352) (lf 16443138213) (lf 16443138213)) (node (lf 1777815) (lf 9298059833138968330294) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 828740400519954444) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408787) (lf 13691617315) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 11543101470) (lf 105015911276715) (lf 105015911276715)) (node (lf 2072797) (lf 9298113881832055013440) (lf 2072797) (lf 2072797)) (node (lf 1153060609606910172) (lf 7231862345302922264590) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 352291) (lf 112160387760152) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 112162401222710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 950357389721616432) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 8781587017975575740452) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 8781505960878864318514) (lf 2483101701)) (node (lf 34637904994347) (lf 109960827371592) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750412361) (lf 112162400288814) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 6789167505832317108232) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 113259361976387) (lf 13624500363) (lf 13624500363)) (node (lf 93694038668630720082395158) (lf 9150404799263056248856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901705) (lf 112163072458816) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 140748628738060) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 105565599850560) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 112162400288798) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 136353133035632) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 828740400788733966) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412490009117514285188) (lf 9664593950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 927847087629516864) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860044900) (lf 950373882933149752) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 8781505954281794551846) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 8707908139066776682552) (lf 1006706695)) (node (lf 61027123585063) (lf 123154966904928) (lf 61027123585063) (lf 61027123585063)) (node (lf 1008921229322190992) (lf 105560632983598) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1990771) (lf 9002803816279254106120) (lf 1990771) (lf 1990771))) (node (node (lf 113809185431691) (lf 107214867202072) (lf 113809185431691) (lf 113809185431691)) (node (lf 135801968418983) (lf 918844285347495960) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 13691732080) (lf 761931) (lf 761931)) (node (lf 141303956185273) (lf 855785088431357964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268876937) (lf 112163071459363) (lf 10268876937) (lf 10268876937)) (node (lf 1441187619047702576) (lf 1008916274136809502) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 116010825220108) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1153052356020912142) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335525) (lf 100067102031926) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668971721) (lf 100067101294638) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129196200) (lf 1062977069569114216) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3506487) (lf 140748897353770) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 1099008059235991612) (lf 40133852209157)) (node (lf 1466419) (lf 102265856917528) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 900822192269885494) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936103172250681444) (lf 8781505937789120135176) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14027202705) (lf 13087752360) (lf 14027202705) (lf 14027202705)) (node (lf 12953526455) (lf 9298113859841822457880) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 918844288031850560) (lf 1663131) (lf 1663131)) (node (lf 16846315707) (lf 140750239547404) (lf 16846315707) (lf 16846315707))) (node (node (lf 1810581) (lf 136353133650040) (lf 1810581) (lf 1810581)) (node (lf 1630403) (lf 116559776645204) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 950373881590972452) (lf 7852564549) (lf 7852564549)) (node (lf 3293455) (lf 7231916400593078714404) (lf 3293455) (lf 3293455))) (node (node (lf 128104984289417) (lf 9664593966) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323595) (lf 109963646435400) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 1062924286097981448) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 8560118009296671146032) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8707800048277673082928) (lf 1138823)) (node (lf 8633913990596238000266) (lf 138550948528252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300559) (lf 13691617392) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930401964) (lf 738665109706276872) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7379454313395251101828) (lf 100065222352950) (lf 1153051260938453072) (lf 7379454313395251101828)) (node (lf 16443187349) (lf 927825091356901400) (lf 16443187349) (lf 16443187349)) (node (lf 2023623) (lf 1135019268498227254) (lf 2023623) (lf 2023623)) (node (lf 7986896951) (lf 747687700647411724) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876933) (lf 11543642179) (lf 10268876933) (lf 10268876933)) (node (lf 138001528610987) (lf 109962706092062) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843297) (lf 954875284611039304) (lf 1843297) (lf 1843297)) (node (lf 17249034431) (lf 1153011674090078222) (lf 17249034431) (lf 17249034431))) (node (node (lf 1400995) (lf 83572548304920) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 1116992774421282870) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 950373882396278832) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 765703200144965670) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 1044936275599523896) (lf 4630618117)) (node (lf 26941189316623) (lf 116561923932244) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791076936) (lf 1116992771199516718) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 62129856946225) (lf 7674611221371986198536) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 147335430619140) (lf 123158389719136) (lf 147335430619140) (lf 147335430619140)) (node (lf 93696104730989123407757334) (lf 112162669527064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 105565599432768) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 140748897206284) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253401) (lf 109964250529864) (lf 1253401) (lf 1253401)) (node (lf 34638307647519) (lf 109963645616158) (lf 34638307647519) (lf 34638307647519)) (node (lf 942183) (lf 1135030259722092640) (lf 942183) (lf 942183)) (node (lf 1157563659344150720) (lf 1044913185855340558) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 10847144907794593103878) (lf 11275468846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1116998271979421760) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 1098994319904112696) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178801) (lf 1153049059096592422) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 936856480001851452) (lf 9597689991)) (node (lf 62126769446959) (lf 138548129792112) (lf 62126769446959) (lf 62126769446959)) (node (lf 696403) (lf 927851479636181038) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 7010591485112017682440) (lf 16577896691) (lf 16577896691))) (node (node (lf 113259362508938) (lf 13087604766) (lf 113259362508938) (lf 113259362508938)) (node (lf 9076653869361651925158) (lf 954875281389813784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 113262180827214) (lf 679963) (lf 679963)) (node (lf 9445854497302812229816) (lf 1071957873766367244) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563877001) (lf 954870336271843392) (lf 14563877001) (lf 14563877001)) (node (lf 12953575609) (lf 13691125790) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 134154579509260) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 8560081965106489327636) (lf 3227913) (lf 3227913))) (node (node (lf 128104984289447) (lf 13691617424) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 116559775957038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 140753327775852) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 1153025969620500522) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 7674728344649111994430) (lf 9740205143286557491204)) (node (lf 1378164161560985618) (lf 1008898685709058072) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406036) (lf 102266796113974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028083) (lf 8560226073697495678984) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422740499) (lf 13691805864) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719529) (lf 1134990677303492632) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 9298059838636526469184) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 140750642249740) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777399822) (lf 1135023667417153620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734143692805) (lf 138550009200764) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443580645) (lf 116009617293350) (lf 16443580645) (lf 16443580645)) (node (lf 3227925) (lf 7674674287159932289060) (lf 3227925) (lf 3227925))) (node (node (lf 8560118005452542083208) (lf 864791193677463606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960662733) (lf 123157785968736) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930667) (lf 6051171642093026263048) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227973) (lf 882802288551755824) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 8707908134668730171440) (lf 1204363)) (node (lf 130303739125925) (lf 954868683783176256) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 123156845953120) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929871) (lf 8707601867903835865096) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1138699) (lf 12483428419) (lf 1153055660595642472) (lf 1138699)) (node (lf 134152768077972) (lf 1116976278525034520) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777753) (lf 9298086854736732602422) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 936838887815544844) (lf 2040055) (lf 2040055))) (node (node (lf 14295408773) (lf 12482797614) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 11543642142) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348688) (lf 8265069196502723313736) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16846282943) (lf 765690006005432334) (lf 16846282943) (lf 16846282943))) (node (node (lf 1315106069256880132) (lf 11543904286) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503794375) (lf 113262181285966) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 140751649767472) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 7010555472807673069606) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 7674701319752812838968) (lf 10000343173)) (node (lf 61026184060943) (lf 138552156487804) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858316945) (lf 13691732014) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 6567833598545164107784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 136352529252472) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 102264782848024) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 927851486883987528) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 936845484885409804) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10330573011789929414664) (lf 123158390063200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325111) (lf 12483166238) (lf 12819325111) (lf 12819325111)) (node (lf 942147) (lf 950356287525617672) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 7674701296663068655630) (lf 3219847) (lf 3219847))) (node (node (lf 127005875314855) (lf 109962438246472) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 136353133428856) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899593) (lf 127557509644348) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326257) (lf 7674638261661448142890) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10134610055) (lf 3309941) (lf 1044949469739221052) (lf 10134610055)) (node (lf 167133284139057) (lf 102264782176280) (lf 167133284139057) (lf 167133284139057)) (node (lf 1728707) (lf 116561923440686) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 882780298319200264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97316511015049) (lf 13691805726) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 7822347312344609701912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1117009268303659092) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 114354578489356) (lf 2056315) (lf 2056315))) (node (node (lf 2080595987) (lf 1135014321366990912) (lf 2080595987) (lf 2080595987)) (node (lf 141300197695665) (lf 123152819290142) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 116008006680590) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 140747420958740) (lf 3195149) (lf 3195149))) (node (node (lf 101716705222821) (lf 11543904368) (lf 101716705222821) (lf 101716705222821)) (node (lf 1663051) (lf 102266796605494) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 738665108095467528) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309885) (lf 1153035865225297962) (lf 3309885) (lf 3309885)))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 8560226103384309628990) (lf 110510650499207)) (node (lf 12550824083) (lf 102266125352984) (lf 12550824083) (lf 12550824083)) (node (lf 729111) (lf 7600923349557583544374) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 1153035862943596552) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 12483657763) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 12483624990) (lf 12953526441) (lf 12953526441)) (node (lf 15101305037) (lf 1117004870659801152) (lf 15101305037) (lf 15101305037)) (node (lf 14020088509751603462204) (lf 140751447654412) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1843353) (lf 138551552344176) (lf 1843353) (lf 1843353)) (node (lf 117111747322053) (lf 109962437656622) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 950357389318963242) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 7231979450987862016036) (lf 3375385) (lf 3375385))) (node (node (lf 1342097980609806346) (lf 1008906381753581622) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1062963875027697860) (lf 900825490133680192) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1639378441399517284) (lf 639585917903945736) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424585) (lf 1071953475719888944) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p30465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44747088ded00661fcc083512d9cfe449638d8e7aa21b11942348e73106f0db4024858707211dd688790fb223a3844419873f0ebe1dd43ec883696170c3c85d48379cc237b419680331cb20b8c08287f3801602d23eace29031a4474708910f21f6396488681e31cee158c35a858f0fe611942348e7306da01242c38391075616cc41888370e761d1c3d087d507ba01548968e048fe738a488681e31cee163c88790fb1cb21ad42b191251caa198488e8e11032635143f98e7306da01242c38b0b0b5e16cc1d58391071e141423b848b091a12e425a912f05da1f4c39f88590cea1bcc73f83630e6d44be730836d1c5239dc2c78e590d6a158c330818d068639fc1a287371cd61bcc38b871b0cea1c4473d85a710ae0fc4304873b084609f43d08c9d0c4e06d2585c18d106220cc39d873f0f421dd41ee8001000e041a3f9d11d1c2200ec1b98367221a078c73b858f221e43ec72c86b50ac606343f9873b0f4206d41ee80551c0a44b43e9873f0fea21641bd8b0b0ce944b672c82ed0686447a585d10f0de62c2c73c86f51cc12c2e2c086130bc2179c58547f386ce158c3f9510da23a384488789111ce60d9c2b7803b08d2443473b912d0f421cec3f9c7f306f944b60c683dd00aa38140718268a2571d2c3bd4319a23a37b42c08e730ade443c0c983191cfd443688e8e11221e244473984690cc24434609cd4507fe304c2848478a21b443c4888e73223a15ec8928e55032606bc6f68e7f002215bc18cc3191c6e028c886512990ea1eaa18cc5e70c26085c383831902e144960c6911d1c22443c87d8e5901ea194c15482750f821cec3f98857224a244473983670ade00ec234867106f6449e35786b50756173c73b5125a21e43ec72c82a9031a194c88e8e1101ea09d43e1873f0f461f0439d87d103c639dc35a83dd05da01541a18e05223f038c135511da21e43ec72c8193008a447473c8581035e07340f1828d053238a473b8e551cfa06342c782a90ac6194c88f86f30c2617842f38e7b1c6e09140da827322471e8c43b87c2a2430644003804d04ea0a940e4511f8ca6064488790fb223e396288ec045221e43ec72c828d0532398472a8e7d0dea06443298569223a244488fc1cd03c638a473b82a90d6a19bc42b873b0f421f041ee800704e9447673e8e550bea443c87d8e5903260ffc88e81af039a078c7148e7705521ad45f18c190d460b6c24786d8a23b443c0d48b6ca237071c202c01704290ffe20284e107fd44468678170a21f088473c8e611bda086c71b80a30bae44448878e10a23317fc05d9117908a1d9640b8764a22b12dc889c50908ed443e01980a3031e443a888c5d7031e0a4c14682991cb2395473e85690dea194c10287ab0f5e1cec3a187d710ae1f14194866f05ca09ca887c205220f441c3d5510d806e0d9c146828f1c2239f423480bb06fa442e3b0910990c61fda883c73b21f943ee0ef89111ce643ec01480451c220a1c14a8e551cfa064407a865308d244160838bd50ee5440e05180baa1f7077c4888e73032606bc1498287052a157c2c08e111caa39f47308e7901ea11a40c886530dea19cc42b8bd58e761f0413b4911832601242c381ae921f028c6f6420f97aa244412282511c6e381410780a90421083e2f68e7b0bce39e42e98bd5041e38a487d824f1c8e39ac1878e55121e0cfc5f1490f921e0aa472c8b6d03be07b470e8e770ada18cc2fe819d22032104608c8630f31083e2f685f117aa30441078e7b0bce39e42a5891100c2072c0e391011cd608f472381d71cee18cc60b510180c20af419c8e611cb23004069834b01c6391a608ce05084e30440638b18a1ff17c40578216a1fb1d7405d48298e8620a42a050fb9c52244412a8bd51cea08dc11c90f99c0a39ec054861b8bda085230bc6170a8a186a87bc18f00aa090c0db40d991061e2206bc0d7002e0362536c2e505d229b287aca35147610c451450f380a2163c0db50f197962f243348bc4a1df171c0f18575045143b60d58119054543ae05784f2a1d319642bb8690a1cf439c8748e3304623802874c23b045e37ea873ce431bfa091c71650e58912029c871c0ab09e5438605485e70431437e1a8886d10de1fa2438c5270a4a1c8427684228ba31744581480190e221444004e759c52391c1168e3696172c2c1228e7b076639d2585ce37076638d22e8cb0b0b5a2c222e7c5d10a86173a86ec43d07c210921e0c3c90782127286dc5ed0c6136566ca849ca1b30c3c14285530431435e2a98212a09f17bc10a4ff19fe21914321904e9fe33fbc31f8ff0a1ab1bc4377855c87bb163c0dc43d787ba122c1eb50d386da11c42c183928bd317ac2f484f2a1a313140ad50cf82c6059401350cd903616de43d880a8b6b16dc29685b4a19721ec40d471d893a1c7427950c98e3614aa863c39d07c210ec21250c5873a10a2861c39d08821092860c6ed0e4942fe22284ff0a5542f63738710a17717b410c50b98f12220c3bf4807842208540b385ef0be213ca18fc7f510ee201a18ec31f09e20c7285bc5770b8d182630186090ab91816302860b0ab942d61b3843506f142ce25982e70d7542c619990aaa15f18e431a9066a15b144425084f70a3942ae0948174a15339ec73c86371c8d429e0c78249040142960c5819ea147428c01a802f1bd5428e74e802b1c35) (ReplayFast.packedGroup 6 0x8523a5c5ef09e51c4e42c8877106518061b3856f08d20df2299c3f907e213ca014c74b1cfa14cc72c87130c020114708874b1cfa01247398469005214cc72c82871caa064407a910490bf21d43e04857868e0c9a3c3c1430ea31d443c346018e9639f42998e590c021c4e32986c08c0314cc72c86010d830a1c72a46018c0238440c8826f01ea2f54360470b8ce6041c895885e8d831d2c73e8e610d8239e437a85690c02384441f88570ce611a4739858722b11b063008e110a6639643a58e7d032616040d7821f050e38dc8a38e55031e194c07a8277221a1f1443187ae8c0314cc1498e588a7f1c2c27187128a671d2c73e81931a8a37b430085810a7e14bc29885330ac615bc73b8e731222087c71b91470146080c3d587af0e761d0c3ae87c5182638441468e5504e639fc15282a90d8238a2609cded01461dee01980b28a7f35143a58e7d0ef6011470880491ce611a429f86f30c02011402481ab16de185c28284788d83166c0e485c900ca019c36686c109391dee6f68601229e087c71b818f228e39841078e4706961dea3fbce7f0bb2449229fc6011bda083c7238e61069614fc3fb914f043e0a3471b8e11014600cc19687dd0e8e1d8c05d439386da0e4a3fbc20f1c8e39841a5874b1cfa00a402480451ce638441b38469065a1f6c3a187f710b60dec89386748a7f0b843a58e550a7e453c022829e8a7f0644300820f1c8e39841a5821f1c6e451c29f484380ce1272300c20f1c8e39841a5874b1cfa39e437a8c13035a15a419687db0fba1d0c3a3885b108617fc300853b22a545661b6874b1cfa398473c86f50ad2083c72381931a8a17fc30085d30c8242a473b85950aba172434e91578dd2197a8aac5950b95454e337864121521abc73b91518b2a17223fcc7f910962172609c74b1cfa24448a78e73008a38442348c128a7f443429f8328a29f083c7238193035e15ec2c08e771cf219045b9474b8e9639828a6c73f0f72096a8a5c061038d45263af914390ee1ee2827ce7b1c0a02a485d474ba292413c6f6820f0b0a087c8a18e4703260a6414a828f1c22396472a80330696064407a83270fae1f643ed873b0e7e1d0c3e088330eee1d2c13b8105054a0aa4298853705ce38a42d781c50b3639da827d1490b0a083c7238193035e0a6414a828f1c22396472a834b03220c9c3eb873b209e1f0471482a90e9545268a38e37031e083c7238e61221a1eac14a873b1cb21f5c1a58326a28f38dc1078e471cea08c48a380611c09451e71b820f1c8e064c73a8233038e168473d48478e9e211a8a2c8750f41450e73c8e470c8242a473b8e7f2283165436185c88f4b1d0c3d2482f8a821d3c417513f8e3639fa89ec6112277178c89cc5e509e544de3d088750f6d44c62ae80270382157401386ad223b04cc16e510f8f6e0972886cded21f7028c0ff46718f460c6643b87ac841f443c107911b1c6e073418c8e6b032619c40d7800f038e168473d85d903860b1c72a8ded01460a94898911d1c221d2c3e287430f5e081218cc20f22620c62338c20f039a150c0c981c5054a447470885851cfa443c10781cd122215ec1eb910d21f6396473b86b50abe44c418c8e6b058e19c288dc1cd0326413c0d785430a8a446a898c1cd221e064c0c781911c6e395482781af0a8615140e282790425413e0078011038e152c10a4319a21e083c0e681930632004400b81af0a86071a338ce550ca61d2c33887c110ea215a18cd11d1c22443c10781cd122239cc8278e7d08d2064c18c82a5182616040d7800f03850c6688e8e11221e083c0e689111ce6413c73e846922620c6460951358b361722898ce111cfa11a401d8e5501ea1d2c3e0873b0ee6041a827d11d1c22443c87d8e59051e395473080f5054e0d1413887c10e76243e3eb83268fab179c10a420f841e39823a5c0f504e10f7612091311c6d083e887820f121e38dc3a58e7d209e38a488790fb1cb2083c73582ab0e9639f42c2818d223a38440c98011015206bc70281e3051e015473b8e5507ba03d43ea51338e8e1f1a827c1930422413c1478167064144c6127824d21f1447e10a85ed1cf5243e88790fb1cb2083c73583451c52063412087f38ef637b23ead12304e11dee051832703fe14fe89487d6841f1d2c73e877b1cf2083c71b85d71c52063488e8e11221e43ec72c828f1caa03d415482710f8a1d0c3d7890f0409083e3a58e7d0ef61614714818d223a384488790fb1cb2064c10781af03c60a3c73b8e5501ea0aa43ea809f015238146f6805500660f743d1873f0e7a1f0c006853f04e91f567088e5501ea163c0c68d45042a08442aa85f10bda0c5473d82710f861cfc3d181b507ba09440268e05004e03f424c842301b5083e0c98011009208541ff85ed041e39ea3bdce290e9639f473f8585031a443c87d8e5906b61c1430985d30bc2179c73d8e370b22091488f8e05014a015410187ad0e7e1e8c0dd82a9051e39523a5ce29221e43ec72c87d5055639ac3a58e7703c639fc1ad82668eeb44a43ae474ba21e43ec72c82ab1cd639840c6858f0e961bcc37a8e791cfe16041ad86130ba617842f38e7b1c6e091488f8e05014a43dc3d1873f0f5a080a3a5d10f21f6396435a8563223a38442c787750b660eac886867510be1d2c3bd885b0e861d843f9512f86da01242c3838e8fe7)) (q (ReplayFast.packedGroup 6 0xb3c39450f98332164488f50d9854a002470e803503160b1c71485910372217600280b28c9f002470e818b043a39e42b68ded006a39840d0879510ea1e848a9879b109621743cc88631082066407d82911cfa1bd48ac915d1cd6457c714864f054a09f486c82192176155473d80270b2201340dc50d9801238740c5821d1cf215b46f6803503421e6443188410f2a21d43d0820d21f214d42ff464f81f606646a2828521b2193c32e80af015a19bc27986af1cfe143c281835b0e6d457e0cc82c7050a43642a680170395457637a80091c3a062c2b6803503b639640d0879910c61f6c1a2832ca2b7062c12781b4a2b3002470e856d002217fc2e98218a2a7002470e818b0ada00d40ed8e5903421e6443187db061e39ac1a28326a29f02a410a51278a1e1c325eac21d17a921663d087ab03750df61b3837c83b7002470e912703b639e40048e1d051639f42b8818b03421e6443187db10b239828a6d1290f29076e0ed8199001238740c582890516384473e80390ae206843cc88630ec237b48a7914c8ff7205c3fd514f813e028c71b821d0fa91fde3fb8204a29b002470e9147806a02ca895d1450f29449e01c82891c21447e0048e1d03161e843d581b50376093c71b90bb1cf506ee120820103fe14d400281baa20b165c2ae50f98332002470e818b0432007c05482851c0a0a9402a81b886ab0d541364e558f32218c3ed832a90c30e8401345fb86ce11a41bd41db9c8e17ec43082bb0332002470e8e550386072c0ed85a11cee39ec2b3863b21f238dc1878e611cd608f488250f9801238740c582330bb239d610087af10c61e640ce4e55801238740308e051cc243e43ca879910ea218c3d587db1caa38dc11880a517b521862fd82bb1c8e06640048e1d0316218473a910d043238dc88f854d0cb2072c73e80610ae23814052819d0f2a21d43d58bdaa23f39d40cc82bb221a086471b8861050a00640e181cb21f2076c2c485a10f2a39dc73d88750c7617644248628a21b06642a585530396006414250a79cf639ac2ec90a6a20b43e41a3914d0f2d39d615d8b0b83322c2a430c19910c22c2e00b801f03961534142486183322c2c0e5801900c20a14702855304622182585c54b0b42086473d82331c6d17ee72381991c5217ec11b8e75047208d47028e7b1cd602a458545fb8bf621d43ca90f98012387439c828b1cf9434e0048e1d006a37b239cc18b0ae206722fdce290332002470e818b05120a2c7088e611cfa434c2fd8e731c6d17ee0048e1d0316398401c819b0f32218c420857121f217b42f387390bf543e60048e1d031600e40cd879910c61d846f690d71c0a02a410c45fb9cf239ec85485d50bf5435e05080b2a1a7002470e818b1c8e384401c819b0f32218c3ed8e291ce6395471b4e738f561e8410081ff0a6a00140db4e55861e215c7354c138f32218c3ed832697b7062c0ff4861843238da41ac4b709391fce004873f1c391f863ca80091c3a1d3e01a873f8316066a36ec03504b7062c2b381a0841f019c0e44029808e434a004c029034639840048e3704b6175c73c85810ba614ec29780290e7e074c73b81cf1cb2083c723834b0c2639fc3798705065239f43f086b50cde1d3c43046d58daa123436e425b84b6398239dc8631069096e1078e47001238dc12d822f0fe639aa12dc0290352083c723873f039e39641a581d31cee002471b818f04021eac39d87b70fae096c194863b0c821bcc73d8e790bc2184a3f9c0091c6e083c723823322591f0e0b58169004d1d0e03081ca8e7f1fcc1438e550f861ebc3a187c50e7e1fca3e1c009041e39d43e14bcf831e1e843d581b7000a080a3afc8770ebd1fce730820f1cb2002473a87f2906744b473547f3841e391c1a580091c6e063c3f947c3801238dc0c7910c8f831ebc3d290f68e731bd473c43398e720032004c20f1c8e002472c83390696398219cc7c1041e391c0c987c31cd620cc7148bcf002e02a40788e05139a274c11f8e7b0bda1684109833903952f3e3e18e6b106638a43e0820f1c8e064c8828211042a17b473d8c0917b60ce411f8e731c0920ce3e18e6b0f82002472c819310660aa472a830f04221f0c73580091cb220cc1548e55061e0a943e08193003e435c14248338f82083c7238833015203c47028237139920ce3e18e6b0f82083c7238193042208542f68e7b04722f4c19c8bce8f871f040048e59041e391c0c987c30e761e844198e29031a08d415581b50366164402a90f8906720cc0548c1290671f041078e47032644144198bdaa20b00a40e98e770f82083c72381930c821f5473c4e7380c208542a581ca98271f041078e4701e2381411d89cc906708f488f47c38f6e1f0c1078e47015238143e3c23b04b11f0e3eb87b7041e391c3e187c70bda39ec854823d04b51f1e3e088328f8700a40d487c10bce184c37983291cc11f060d180288e7b1e8443a87b704b11b0639e800c8013002436047478b02184a004c0090e7f00a40e78e29031a0a541498e7d1c22194c07a8276801300a40e78e29041e391c0c98009046e08e47028e7b015217b40d182148013002414a8e7c801300a40e78e290f861cfc3d1818d03ce39dc2c781b700aa381405480090f8e1d1c41587c10e761f5c0c985630ca615042e98215043e39845eace7910b31bd419548338326) (ReplayFast.packedGroup 6 0xd4273ec6ed16d139e60c089b49cef09e418e4e758a1e1c3a739c2790641396644188189c532dbc3408b768f03129c22b87809c232dc4702c1831369304e5ea8b7297b712b428e4bd584ae2d925e7c39d07b521ee3f986fa90f321ec43c485988ae1284237880ba19a42b23c0c46f0282202c43d878090931bb434f873306761c8a419c5950e411fde37d851d0fe7432c43c47e182f626d23c8c8230f211eae410882310e51e861a687998f12220c3f247858d0e12e436b419f807a067a3a1c4b70a1211d2314c50506fe11d22ffc2e90966050a2d1c3e9218510861188f3e86b701d418dc7a110ea1d4a188c5a50b461272167c6ed0d561c8a107c1950b4a083a124c87310461e120edc5750b9106ee2bc83c10b99066e2ba861481e700240ed82cf1c520c4c3ca88750f561e8472c8e1d031603cc71b819b037639aa0cdc2cf01e638a4189879510ea38dc188912c81e7092470282cf1c52066c189879510ea21240798e47033202a48708219217642a42e98e7b047216443144249859e38a4189879510ea1e840048e1d01e6391c0c582370f5a015471b81b70492164441942cf83360c4c3ca88750f5603cc0ed8199001238740c582cf1cd60b1c8868b0b063608647028e37040644b218dc061063607ec0e142cf83b639640798e47069209241678e368493076c72c80f31c8e0d241ad824887bb450c3cb435b833603cc7238199047a08ec827419b83b639640798e47033639ac1a48e6118260c4a194c2ab0b22456a18dc59b0e850b3e117824986261e5c43b87b904b1066e0048e1d01e6391c0c5830f1c6e0c4c3ca88750f5644fc73d82330bb20802079c0091c3a37b401a8249031603cc1878e370336028c3ca88750f561fda079c3130f2a21d43d080f31c6e0b3c73f40f3849203cc0cc80091c3a062c1088213003e02a42a985ed050a457c7028e7b054a38a4128805503650b3e124835b06261e5443a87ab00123874079818b04d6038c7028203224902b605684f284930b3c12442cd89861272124ce6b01e6076c72c82491cc20d145b542499cd603cc0cc80091c3a062c1668e37049238a41ee87e11ce509260eb80091c3a39dc2b382cd1c6e0ca407982791cd606640048e1d03160c6c0e585a11cf617641248e74863739ac0ed8e5900c238141238bd3068a3982166c3291cd603cc0ed8e5903320c6c730834504f22f841558e2917a6101473d872904a6168c16644058b4217b420281ca865339ac07981db1cb239841a282cf17d90bae2f38212859f0d8c73f42cd8e8638120d0c5750b36075c2e440f3801238741678e37043a39e42b6818b1cc237b401a81a10f32218c0798e7d0fb62f52079c659001238740c581db1cb239841678e37043a39e42b68ded006a06843cd884b0ef20b3409b819905d60d14735830f0522384486c810501e60a12175ce61059e38dc10e8e791bda002470e818b0ada00d460981a0859f0b3c71483130f2a21d41888e7b05d639fa188c5d9179d0bae0ed8e59059e38a438d87f2859f398417582cd026e0c4c3ca879710ea21dc3d587d3059e06640048e1d0316429c0e280610b420c42175c0091c3a062c13183130f2a21d43d582eb0b424584188ce7b1c0a080e2ec824b014a080a175c2cd026e3984189879710ee1f4c167879510ea1eac0cc81cb00c238141758e6b0622092c8964311814a00245ed8e1c85d702941238858859f076c72c82a5058e0bac1a28e6a859b06642ff8e37062238a48698061214e098413182cd22c2072a166c2cd062238a40ed8e59058e39ac730834504f230ea166c199062238a4869806121f217fc71b81db1cb2351473083130f2e1e6443b88630fa61f6c853826104c645840e582a5058e0b341678e6b068a092417683291cf61abc73f86f30c621cdc21085270939458603083130f2a21d43d585a11cf617640048e1d0316081404f80d2a14f0c4c3ca88750f5606640e381c30b420b1c853514d8b36075c8a550d38bfe38dc70290d3048e092c41950d38bfe38dc05288588627002470e818b062521660048e1d031607fc3d587e190ea1f846f643118bfe38dc0ed8e59001238743f983111c0a1eb602a824303161eb40db852d0a6a06748a691528f5b062c3d087a310ea21dc3ca87ad033a14bc8a947f3801238740c58e6b0556216443a87950627434c0cd4311862217fc71b912d001238740c585d9048a16445e781b510ea1e8c3ca88770f5a080c00187f286230d646a282a51cfe0c44071834101ae062418987190a06149c27980ab083a034c8aec05f093921c6245848d10e11f7642587dc86230c441a051598dc21c3287cd0f91bd9454e052824304052f3e1228591179d447e1ad826c83770aac0dd50f98ba617fc71b80091c3a062c01a80a30fe61e5443a87ab0409193e26185c50db117fe0ed8199001238740c5821d1cc239e46f6856d006a06843cc879b10c6212c420877922a6193c70890f921b20a1400f80f30546086485d81070a8a174c73d84650bfe17f437986330d2239fc3618e76a1f3002470e818b0ada00d40d0879910c61d840cc855321f2086286ccded001238740c5821d1cf215b401a81a10f32218c3b090d921f3027c05d50d9854a37b40048e1d0316087473c856d006a06843ca88750f421e6443187610332086485d85ef1cf6436473590f91c52))) (q (q (ReplayFast.packedGroup 6 0x11be22b846e88d7115c235451f8a22147a0b9c51502e505e628a81788827144c20944118a261042205c5130815103e289840e8e9b208c3a6474190c61d023bbc8630eed1d5e43187568d8321dc36047f590ee1fd23ecc8770fb11e5e43b8796901f21bc407481590de21b232ac8830ca9177e44185de8fc71f8c40a48278fc6213240bc7e310751ff63f187fc9013205c404476f902e1dba3acc8170eb11a6e425869a8ef3212c3bc481390ea204a19cc87506711da643a87688d37219434d481590ce1a6a32ac8550ca9177e41e85de8a8320ac2a04813904e1502408c82d0a81137640a84dc890f204c243480f901e121a3a6c811090d00363a6800c8e8b1d1400647418e8200328dec58f037306340dc45198a2214628ddc12902eb14540ba51b9895a146e288851a88e712dc2828472a1671a5485950b18a2a42c23a1c45d0e85180601d86008407063c101514f832e453a8a5c195229543860cb90e0a36f168486d50bb832e42ea1c5c36d07150e461b683908cbf118432f40fd88c603f20d7c193035d07260ca81c8839706540e54211832e08420e3c195038d07160ca81c4838706540e1447988ba11e223ac45d08e90fae1b883ea871b0db41c6438f86da0e3a1d4c36f075108660cb82188427065c1094217832e085a10ac197042938760048e1c850b06641424b718dc22dc28c3c33d230d26d635289b4a29b06548a650ff832e43fa88dc21b223542fe25e90be88ef12e423b51b5859e2fb223bc50908ba047423b51b3873e12728d8ce7f235f111c60051a581fe46940a051ad82e6136420651ab873a110c1ed44778d0e11da3c3c4ad0f0e42b28d4c3e108011e1e3c38824a34f143c34186e10e561c328d2c1231629468e2848661023a11da8d0c125056d20ce3548832a2ff142422e811d22fd467e1ce849ca33b15ec2e5451d8a2214728cdc4ff087a0fea8ccc515024605d2372c0ff21b11b8e37286e30ab9465e27887108fff21bc3ff47838f0621bc3f4834c8f8b218c3e250cb8d461a0c865420f841e127273ec647081617d473e51958d560d028c9c6950d792d9e25d8b6688db115c236517b8a2a45ea8c8c4850d79463e2f08c128f131e2444188690d79214625c88508337066c29f518d83260a728c5c69f0dad45d639582cea2e310d42198c0117fe431c60150d38f9a0ada855c7c90e93003440b87488f2714543c94b678d1a2d9a30dc1970c3539e62ba855c9cb3048c0a04e0588ae03fc2374bd396ea2f4a5edc0c717a52dd628a83372155200e44188028fab1b9c341870c828b065c3ea413d828a11fc09e4b738f961f925b4d1570fd1214622e8b6888e71174239462988ba18a2427c851109d2dc63958b6b8d3e1c8a5b4c68117b52d9e22e850721a51e8628a87a085af12cc16b409d9c0a02725b2d1750d75027673c809c823f047c72c4af98932125c16c42bb87c213ca04ec09d16d10a8615182bb054102765b3809d14d31bb40b38e7287bf0f7c279409d96e22dac1978af9013a2d923f0c45d0a1245c204ec09d16ea12ac28887e114d20ba4091882106a2095c5b942d78282092435d42d585aa126c16b518982461e028c3c6ab230b1cbc8b7518389c61394190518188ae19a4237517f8d1a11da8bec3e108a50b3e19f82cea2f705d43cc8350a2f3106c06b51778c661bda8bac5b710d51fde28884ab09f21fda5b3ce7916cd445622e91148f97220c3e5517390d61aea406c883101a121a609c6a50d5215725b3ce0516ce2dc43f08a69024a02745ba84ab0a222dac1728af9066620846098350a2b3143c8ac511388ba444a8b8c115097611da3f8c4bd0a551fbe3f887ee900b2144402516f8dc21c8a8b6c68d0a0e1c328b5c4af22d316b435e4519895210d428c516788c213ca8b2c59b0b95458e24083bc97b7141c23b479397b6048c41281750fe21e4a8b0c86f01fe1e0c0a047cd90de1f328afc14122b720748abc86f0f05413e350869d0ab93966087802697ab143c5ea47a18f4205d25eac6e70e1920863f287ed1106208c3c4882102ea134c28e485b90c6216a04ec09d16d621245b44b779cb21e225b7c41b0c612db637586e90ab926d6230915691cb11742828476813b1a7c4da817b14d202743988b71095a2be40918bd50e562ddc27c8b6f103a21bc3c18b690dda2dcc41088230fda413c39488e502ce44fc5b648e581fe23940a0514382ce44fe2868170a1b3117423b447386fe11ca5b7c511215a14745b7849f095a117428490d8a25b143421f83e107f939f61ef8402813b26d434f8bd5013a1b5c1708e7d0e4638145b8912d224e2dda896c51116e60cbc27c8b6504ae05ec1a88a690fda12b441188210a3944964118820a1f3143c38450d994d2434e08a8476a1970bd436b419b8a1617840cd50c3894e050204ec69f098e29a425c8b6f097e02745b850b9a172050204ed0ad1042208c3f6809d16d2413c5b9409d9cfa1c8a04dc09b001e0272854c2e306a138a62ca8e118aea172a5eac9b517aa05ec5344bd59c222f5427b84f91c512f5625685110a3a208441187ed16e639e45b5869f1cfa2da482787291cf22dac73e8b7316d2413c4728bd502ce0c8413c8b6706622d92853c67b0d0a1572472c8e505c62d9c13c8321063a05ac30d4bd596e639e45b58bd506a1413e197833f16ce2d941718f3f84ae) (ReplayFast.packedGroup 6 0x433c30984630dc213ca6b4c08f098617148d54c0d88da16dc40d851c981714348884c058e4210542794bed88da16dc40d851a97c304743484bdb895a1482426c6271099194626185c50ca20f6213dc27b01f92f4e3138410962b129c33484fb08de1e042db848522e52a0634a84a708ae19a427d90b310d221ac40685b7075a11aa485c51b219a11ba483c5a10395220e2f4863090df21bc23c48658dc21c92079c0f300120a72358c72d23710ec639682ce87330ec44064313837a4472060d1530d6d01b6540806d181612cc0c18b15180e048c18980e501d603bc0608c050a122f4c40e881f0ffe455c4278399027e03fc60486b10d1a45fc23c84b706e62ffc2d683be8d63301c60684f91816302439b91b11c1639446fa8bff014200cc05985ad0ec21d9443291090f7a0df412c823f0c8d0e66540806d1816060c603831317a6206406c80c1180a142407780e5162a048c1cc82e102760474358868d22fe11e425b8171054613c4897873f87ea1c42358c90b120e1cdc7ac8f071d2a013c01580a10e7e02ca1ccca8100da302c0c18c07018230141cc86b090ef20545ed912106e6198423c43998a1212cc08e8bd30d1a45fc1cc881c8d632a040368c0b09662c540918183180e303427c851d103a455c0a0802d10320364060831301de039404e890b120e1ac45f082f10e6e3fcc7998ed921ae013c050873f8ec21d943a087bd02be096411d81748d6312cc27c851d103a455c60291a5102a142422e90b30cc2468c1ccc479096e0dcc5ff8bdb18110e5619c877281830c4c07780eb15022c540918183180e01b460584b309ee146c40c881d01b2200c8ab80c1150201b460584b30306301c27b851b103616dc40c845706262c540918515072a04ec236846f0d6620341d691af17fd0e56540806d181612cc0c18c0709ee146c40e9157102a2c54091814101fe0e645f083950e6e46d21ccc0ff065a30341cac50f02e2059c5f6432d8cd242ca189c09d121224341898509072a0cb408e887711050cb61ca831315022c5409185150306301c0368c0b09660274358813b05ce04745e98819065a1a3439b8f68865b04746b4850918163d9c86c86b30d6a12dc4068f631ed22ffc02983990e6e1bcc7ad82a3065a074c3ed8f510f4a06e2358c39506262a040c18c0700da302c259811d17a61ac4346873720991ac640e87ff0a1243648258479096e0dcc5ff873f09021ac41dd439595022c540918183180e01b460584b305c243ec1ca8140a1f72a0460584b322ae43ea8dcc6ab22dd46b63d58520a2a712041dd51218b5a1afa87dc81d0a4143be40c85209d731b9c1904bdb8ffe20542d683bb09021af21cac31301fe0e545ff82e11502060c603806d181612cc04e82f117c21a5439f8bd38966148239fc81d102a1cfc35e486d8dc21c8239fc5ad18110e5625b862918010c4e5408b15024614540c18c0700da302c259809d180a0c4c22b84f700d6146c40c881b103a16dc40a915710da2f4c236846f02820dcc01886690d660b9c4068be1072a014c1d6807517fe1d541eb83d50f2e1f64246848f0e7e0cb47bc8f5b051a074c16d4bd380d6301427b8a81096604ec0168bd30cc211ac1b98bdb17fe0edc35f4bdb87ae16a435f4bd3980a412c3349035065a1f7c3b280bd1da121b6540806d181612cc0c18c07180a13dc28d881d22ae205440c80d908ae0c4c58a81230a2a0274170814105e22f8434a880d00a621b41d886bc90db2a04485890710ce05845e9469b84f20b52328c4970db10dd6023838e855b0fbc279406d9502060c58a8c07024612b443680eb01de11dc602806d09ee46e440c881d01b2200c8ab80c1827e04040818c011216241c223843f17fe300c1cb883d018a031c06083390eba1edc05a82591bc501b66028c01150213dc8dc881f109e20748ab881b0b6e206440180d908ae12b409185150d5e242c483850d088e10fc5ff8c03181201b40378397107a203406380c117b611b4237814106e60dd41db8651109a188c30f85410d36204415687491cfb057c8cc4bdb813a2a0448589070276040419c83070eba1edc05a82591d7121b6436847706272a040c18c07095a2c54091809d180a13dc8dc881d22ae04fc07f810306263002441c0f300120a6a189c909121a1434189887780fa021c8884313862637b443ac79d0eca02f2436c183180e2c5423b8a81095a301427b91b91032206c06c88030b6e21b4600486fa25e0a8a436ca8110da2ffc037806d024621bc2368373075a44b46018bdb107921be5408123013a242c483813b02020c1c76880bd0ec21d040b080a102e521b60358a810246027448589070756130c2e291ab07b60f5c601839506e620f423680c1018a219e016810100ea1b043aa4865885a0efc3ff881d0a36301c2248c0090c704cc42cc05d093913f627e852a90ab04c4013484d8a2639f2425d0ef0b9d20f628991ac90431444410483b832a4482403c197100d20b627b8858833f15cc0cf42eb832e0baa415c18d22a50df62b5837c880b065c2024823831e43ea0bbc51502ed06ce0c681b28a4314442904275832209d2139c19104e509de0c8827684e3064413841b7831a06da0dac18d036907fe0c781fe840b063c1024201831e0802103c18f040d0de61b3837886f70d9c1bd419d83160672206c5130819)) (q (ReplayFast.packedGroup 6 0x114c21252758aaa008c937c21904451a96480918f0aaa008c30782150c1e1a92926c4ab249a1482482c84f103d1a96480918f230a00943529187120a4804142524da49a207a482c901231e0c744824901920249cc130926ea4e7065c0c98222a4e30eac2e34901832e066418e8900a4df065c0cc831d11d549b601f8098a4d70a8c07d8284a4d3029c06952678dc239d2932c14f0125498e00d801d182549860b684f2a4bf0bfc1308364a4bb088414a836492171284485525b887a14aa92cc33713c940c681882a91f61495e2f68212a39b16848e6525589561472267c40f099e146a929c7250e4e1aa45b644d589aa203a928c54f0aaa18c2927c5450c6146b6016919902f2135c0b0815f009e203c083836907291b9640a91570dc945a62558435235a45a215ac18d03220ad2926c84f0c91492e3bc8106a49312cc0a046e5896642cc3728140a48f0c440e5524587d2009a314c4b70c5142ae8558276a48705940b19241810e01f4013523f895a147291ec5b12477205c3cf51bb891e12641ec48c7918e46ea91cc3a501a2109291bc567214a44ac0db5235957e10cc55b8ab9225a2622919c50b2463183c387522f8b6201d441cc759107148b620d844ea3cf479c35e4b658cd22d92915c06b07a92d965b2846aa45313ec3c052278d2a464a912c6eb0e51488e6088760a31313dc8c443cf89560f3a85cc12321724662574c04707250f3e25284b315d10f0e1e783c3093948862cc85970939487e27b846e9a672bb42568d32a43b10ec1fe521b824a050290cc4b3102a455c35e84850281485e0088214a42b029411881fea42709841155211841615728c9c4a50cd213ec8c9431986321ee2907c333025220841a64743888e03c21c2c167111d046e1c2811b0e85483642385fca417455c40e90aca41319a435d52058152009a3a3c5e70e8d4806902850f0e5e1b84387857d02ce0cec8608323230a17840cb8493182647f61b884f2865b0cb43d590aca3e70dcc1fe408d811a47cc03651f789ee146a8f9c18113bd231e5bb90ac811b01b40c2806d011a47ca371c5bb0dc5023604688c700d947b61db864c811b02348f9806c91931b6c39187270d0a0ef62ca8b6c811b01b446491fd00da47b403691f7011a0604856881b103a16dc40a87ff22ae13dc4f189d50cd210d4237912102760ef28fcc5950aee15728f8c2a3034e302a464c06d23e2060442489d0811b01b404688c923e647f426191f123da461c856881d102a481433090b323f147d62f880af0429232603691f300da47d4046806d23fa01b4247848d11920cf416c920100d9232603691ed00da060426190ad103a20544f191f9065a47c2046c08d119201b2903c5bd0b861572464d1f3118f481c46388c9231e0cec53f5207a40e47b49029187215a207440a9208a31f4814370872f0a1e1c3c2be9185231e1c92904d1f90d0642cc8f852078cc248163979158a4070a2c190518b8afa43a62f0855c811b01b404691ec9ce71ccc8c5408d80da02340c089e295f30044605489184f2223e37683208df7442c1bc46df82ba05c22fcc50d09e5023603691f723ea47f403691f3215a207440a881b07561bec8f8866912120cb41b991f9013a1aac19e808d0e461b7c2fc408d8d5601b419e831309f616dc8f8866908de03fc1b19203011a2be4874829b03a60b52046c3ab011e02344478891219e17e44e886df1ce52be60fd83d9051e2be2901c29f240309e48ffc18113a147ee28684028df747ec03645f990f216dc27d846b08de1bec37b803b064e17e43ed910906f147ee04e85c50d3e47ea8fec181130547ee39986daa3f306044e751f7a3ee2a1c2568c1aa3ef129c2508a88a3eb0bfc04e51f3830227728f8c18113c147be85287fd0f3d47b60c089daa3d718bc316855ca3d315fc1c743a9875212728f3c74d10e547961b98402a3c71cc48c551e187ca100a8efc6ed0e51477624b83daa3b70e7421140c18a0a239423a866106e603028ecc8150ffe03028ebc081025a46e234ec69d0cbd47562778400a3a7160c1c851d18a1a44b41f091cf872215fc20051cd80c2072a8e5d1530e2147262fa864ca38f1cac37091c58d3e1c828e1c48b0932056a8e0c5c10ab946fe1f0842aa373131c185815aa36b161c1c949d3900a207a036c06d02f6274a8d8c39d089d300660090d0a35f178430a51ab865e0c4a8d2c4ed0e21468e2ca8630a3272d942374c018986126424d83d918021b628b9c50f22e304740b8515389da100a88ec1bf0d5a169a87dc057012943363768722980b059c3768c04a09b1c8c390832f0c3a05e4207904b900a1e3a702c6611c093fce25b811d0c513da624286ba9ecf125c36d4f6387c615727adc6a704fa197a27ec4b522fd09ee25a84fc8493301c1248f06826304c413d4f598152186a7a8cc07049242ca1dfc5f90ded01b603689d2877b12b42d683bf077a120c240813f08d21ada799c37307fd1b9633086e48bd317a420f83ea9e0f0b9c8c94ed9873a109274ac4b722fd30063308c0098130f941fe4c07824a0b9c0a14c0380860e32600c37308d52156099885480db060c0364bff82ba03fc0b8490d8cc21c42484c4f70cd242b4866846a80db301c0368c0922e210cc601842d18020f8421a8bff073a108c06780d112122434286912d08020e0c1c085e1004e) (ReplayFast.packedGroup 6 0x42cc98b85ff05660adc32980f527854f26879805106b54f1e12b8c42a77f4efc5c253c597b2095c60f53c384ee448c87953c189c64dd29dfc257178d4cee151857d26754ed69da8026a77b059c9ddc50f02e14ee62778170a76f059c8b8c50922e11a26344860b0e214ed642a81bd00fa03441d28068a76742ec9d093b182ca13ca9d7c26304454eb63309114a717150c9c553aba442171a9d4c05701a546d602491b484cb0d5c13253a783460a8a935d26b05394e962848170a747142408e886e8387070c0e2806506214e860578218a73f179c10b539d80fa06f40f8539b83f6481c9ca472f8e5e1c3a9ccc72f26f94e5e246848f05b54e560fd81f10b3642da9c9c4a523014e460b386ed06454e3e376832321b2201a9c6c5e70c214e2e2a58610a713179c10c5387891a123c16c42d782460b5a9c2c05701254e0e11086168b2707cc9ab81fa8597151c2c942c985960b2424e53558a120a549aa45478a8e154c308538184120c8a9bfc1bf03f14d5688a93548b2715f4348407b85660adc13b859300f54df6370870ea6f714242795379874a03442778424a6ef142423c537589e205c29b9c33713d94d8e353855b26c504c60b18130a6e30a3c81651b187b246c41eb536f81fe4db60b38170a6d729a465b5369873a4c4a9b3c1d526cb016c04b5363873a467c9898854a6c3109c215839d08a54d7e0c08a4ea1b31bb4875832290df21bc86c535d88a6108a9adc2e71cb121be25b886ea6b347ac8ef535780b6072a9aad12f08f14d4e0c9829aa6a339649a7d15b247d4d362fa890ca697095c4f95349801e00440694b7396e60aca9a3d0710a52418223ac503096a11d28b7c72d22dd4d1617881a303e14bae1b7845f09391afe0ed857525d503f613f812b01f91ae60cc819505b515061d0806880f744cc2a0407980f2000403d447d8d7211f435f534385460a6c32c82849db3110c76c534194d22ac298dc6612583140c25a811d21b13fc60ca92c09fdb3fc47f64f5189663d42124c4b3049117a627085e8a24312a489053198bce4c6a932c2ff263145062bb91409e0f00fc932490b89ee242a699c3cf1a652426250890891230cfc4484c0789663c1a32ac4b3180d116e22d86549193160c464525b8b2a076a8f1c4ff24b508460548210981314346044a69867e29a20cfc4bf23c5062e0c5819e86fb00dc1be4bed894213dc5f6533f850226d2922c429084e0e9492245198a3210d440f884f0c9920d622e8834881710bc1cb840aa67b117428484f30bd302ac2f4533b85460a6c32c8690a6730db42848475823a11d299bc45f06de131c34f849ca6670db41b7854f0a9212dc99953358a1a4242447c1670676223a352c5090d49466e1b6837123354cce1e983d5011e1722998c36d0d4942461b683710805423e84790150c6e4242997c44707f94cb60f081aea6570db41b784c507b10c5618a84f2a6531b9c387531d8d564c72993c50f06e2117c992c1670dce13ca7fbcff71e6a08c47e446a589761a92991c50908e94c8625c8474a63f131c22f836f0d464c76097849ca637087430a5319834609840fd531785d2492298ac1a305394c4e06783e90849470692f86110bc61c82464c47107211bfe2dd91c08df312fc398869f1192478a268c6f909a21bfa988c9d9018e2732987c4d109b61e4a986cbb7176219a45dc530b801e004406d5309851a0c82983c199032e0c92982c65f0ab917ce2f9855ca1e70634879530380b6024a980c82106a14bfe07180d6a5fb166c0e252fb8ca609da97cc03525cd4bde3ab87aea5e315ec97852f58f464bce3af80b6a5e307a402081aea5df01d4976c7590f394bae2a58614a5d300d405092e7a58a4292972c03721ad07262cd81c8a5c7175c10352e18b42071296fc06103854b762ea85fca5b7016c0e352d980b6070a96bc05b25ab166c0e352d3809e01d2968c04f00e14b3e608874ea59b1b0c34852cb8756112a964d12b254d4b1e05092c5a57e1e72961c11303114b060e3801d0ab94afe3b280b2a57b070416d52bb851e0b6a95cc05125414ade0ea92b580b64ace2d081c6a56301440dc52af877216c2956c5d9040d4aae31d858b0b614aa60028074a54f015412892a0a54b016c01352a38f4a06da950c591036d4a7e303855ca4ff015493f529d815242ea94dc29302e14a6614c8170a3ef12848fb529796ee05e218cc0a504620c6412c52958b42452a949c0a90563018406d42af856212141575291806e0de488580b4a51f00bc852528d80ce0184212528b8bce08748a751018ada4a1c88085fca47b162c91e528981464a1291ec567247a4a1a5b7c5e10b422dba943c03521494a162ec823304ba0c6618c8206a5030154940528384ba452405b52818b1e49fe11b825d226e06da93ec52d0a6a17f293dc07524f31ff43ad5277814608b41035275872e10bc206526d8c4e10cc207525f8bc218420a4c059029249b292ec3cd0af2010c1c851d98aea15f4369518f895214828c2c4af0b5a4762824c22b0425411e0218579079a0e3a7f6d0491fda19048234e758bce160410f8614920303ac1fe42658e5e1b8473a850f02fa0992352c11508e9099635286e10e5e1c34480918f230a1aa424b848d16e248040c2872506da00541b885550046152400e861524ba497c0ed927504ca024c31880d307b2)))) (q (q (q (ReplayFast.packedGroup 6 0x13bc0b18373050a100421685211032206c40e80d90b6e2054a1481751ed20b8414d81a317264ffe27b846aa7e3118c2308284a7af0f84a07842aa747094c28b818923e627d29b9c81927fe207293ad1230956501c40d85b709f22a8c9b6945701fe4e4c5555213812243428f9c113228547963349452a32f42c463d5185895645dc3bf915701b2207428e90ad09a6343c6528b75284d45de09193171cb20b9c6435115a7e226427f9c69505ce0cb432a8337235a48224dfc4ed09c610024c6c4ab0b5a511421a881d283e21da359c50d0d651cbe286860f232e44fa359c4ef080519ae286866b09e244fa335c36d0e22182430781bf122111ce307913f0a1a03fc8f28bec881f125c03443fb8a1a03fc8f9846c85ef19ac22b81230956145472c813f17da1acc018880d075a014c93d837885970d8c392872309261aa415d90da84a7094c0be818105ee0b2c4cb83fb130e263c34a84ab280e207440a8167081e1adc2d6898d08e63fcc4c944738956501c40d85b709f245da207c66908e6264a165c2f704a606041fd872f1476060412982f707f61cbc2559407103a205440d85b709f20cec1c29201081e42cc4dc8181276e1abc4fe918101fe26fc14782cb2426273a4dfc2ff0546068c4e7440f8302094c17b83fb0e5e12aca03881d10321f2c19d838504de1984334840f0a12060425593a3023a0b8417f9421222a26fa397c4ab280e207440a833b070a09bc39790b3103616dc27c816708e627f48bbd181107b03fc89f472f8956501c40c87cb0cd2103c239c50d28ad103e09189fd0d2a0b9c9b982b287f729a412942f784a60cec1c2826f2402060452b8a69140a28fc0c0817d13360b9c34a812309560fec40c87cb05660cdc4f9425382fa06044c4818104a60bdc50543fba15a1484a228a4d085a10cc5198a4507c2516217bc50d0302285c370872f0c1e2742129c2530302282a129c4ab280e207c427881d102a060450983fb017e4f5c50683e1218e28242d68435180e27d4355833d05ee4c3c4f282530476192a1fdc50d0956501c40d88791032036427c8123030205cc0bc84db065e103c50683e113ca0cdc4fa86ab05ee282421d9459141e19a448486f706e60fea17bc50d0956501c40e881b10f213e421a89bb05ee0c4c23986f7230a17d48f2447385ee227445086610cd25184507440f8956501c40c80d902e6136c26c881d102a206c43c880309f210cc41e9275081e120450491770cc219a42398a0e82630434098546389061042a30c11d23e145de8bb86b6a8bf0f8421d91daa8930f84287860f0e1e14fc200843b09e213b4a248170a2cf157486a9166a8bb134c28d545b8d560cf439354598a1a0dfc1fe44cf8f1e03644028819099d515e08e936ca8a71434a2954558a1e449c330945388d611bc1b980ff28a34ee41fe484d88622132a27c5ad0a3151362bf8392a897059c983470990664e7485b8708a893100c464c0471191511e19a8bd0a88b10d429054438e5a449aa20d0b91cb2134c9a7513784ba44dc0d9543f8bea14628c8c819103a036440a919102e94746a1b8a6a8c133d6c3048710821710fc8e840fd821603f29ffc0d90f9620549ff543d82520ccc0bc5429866650a2a1dc7ed1042449409490ad155550561999414a87306640cb831c992329a46485427a162509c3c65437866a3cfa400c3bb100245aa1fdc5f507f550d62fa806d2867068c131822aa86312cc173869523cd50be5ba8c3aa85b31f45ba8c4a99af50b421a842f19ad50b665f8433198950ae609849c97a70e5c5e953518a1a13bc867838907f94576031915c8f2713e43c9454180fe1502904c4f926a105a6252920881fb05a407e51cfa39e0ff29a0d34115852f2e199812922f52e265e5825717111c4e6758257189119ce33987130b61448e2559407104a1fbc40e881510321f2c06c869505ca0ccc094940910e642c415b86bd06a205e4331815f00aa163c11b8277224606daa14c3351855509e0918695066617faa12cc730c525084637542387c210fc2005421886a21daa0fc0ff243150761048324a83702fc0bb54198ae64292a0bc06101a5505619a8a8c930b261412b8996a82712aca03541189f64e4aa07c49109e550361bf84b710c201fc1ea540b895e16b41cb845723cd502634a812905661f3c8928791281121ce9e1886910e603648929409a162134c28e540789f21472a02c7e9102a11f2a01c15d28030cd412b917a9ed311fc7b453ff8d2a0b941998129056e1af41a8928102f1483e25582e5241d2e4e1728b92a7fb095c4f653a7860a4e9a9fdd0d909e546ce35691b2805300a45ea4dd98e6e37629fcc6ab067e477a9fbc57f07154fd609782f902b54fce345867d0ab94d369a686b6a7e3031c4c253ef8f4a1d8254ec0c715394fb625e84410a55437e86f86baa1b31bb486c832327d717c41f553e994ea068c54253e781b242c29f2c183132d4f8e30e91de88eb0dcc23a53d982ce4f629f0c33513dd4f7e2d68c06a7bb0d445b4931690c30dbc43053d9823a4f629edc2f106254f662818170a7af031c4f253d58ebe1d529a5d34b14ad4f4e1788340a7a30cd44f253cf866a31129e6d1eb0e4143ae3558720900f43ac40353cb8d2a0b948c953c38d2a0b9435d539d8aea171a3e6c2f10346098c9ce45ff85d220548ab87cd180e) (ReplayFast.packedGroup 6 0x1ad41b98711246a4722189c50d02e205741c38479215a2064412831301b21fbc17082f1090a50dc5bd447995763374620812305d25002189c6090a1a05c40ae881906260364467847912410c4e286817102ba206406c8387104a1fbc1c4831316f60cd42a0d19914dd0c4e27b881b0b6e206406c850d02e213bc0ae84ab062646640bb8a8f018e2ae421f92390802515438291f0862714340b8815d10320364242881d102a12ac197833506262a3c8f882e90a8219848908c3c890b2afc6228479866a46621c4cabb19ba31041749436870f14340b88165026212ac74a917f0d1a1cbc23c83870712122c24787111eb60db4301866b05461ae42428911276a036466b90ee8cd70b8453f8bf9131a2fba242c36d0a1a05c40b2815d02620a8c35c866b1222433c8989243065e506c0344175824e1b840298a690182143412984ab0a2e06240898b670efa283c27b90ad1032207406c8815227e05740bb8175017e121450989e504ae031c50690c7141216b49a6944e8efb014c53493d101811ade22f91fc8b1b4cec114412780a621cc0bd8a69142e12aca03881d102a206c2db881901b213e4357805310e605ec2c682f3022604dc12985170e6e29a435588d3227e05742788723065e05d42428127141e19a448493930d6e0dcc01d81050aca1acc3be933b0ffa068c1bc85ad1749234e029887302f629a44e8487384a6145c02980c1031229a4152887301fe0474468934119063382468c4ab09f2501c40d881d0b6e455c8c09317157521ce53482a50a1a21cc675934102460ba40b8815d28023122439c6af0a2e1cdc255940711a220943f7881901b229a4286817102ba13bc439879302ee2afc46788cd151e50dc06382e1157229bc21f9239034610049a8933a91a31aac286832f26ea1c8a439c15d17fa1e4c53f458d825e1aac17986b90226143422e84bb0d4a4cc42c64863a15a2932407c2f305351fce2d686468e7f100c1ff83e108a11af604093f48d531acc0b8467394d2281a2c6c15b0712218c60540c18182044c0bd850d04a61632304c19926a516369b68a0685ef020c86840c180a604c412984ab0a2e062435e80c105ee42b4290944512aa255c679842d0866340c89683e1073a48e49898383004d0bde40e9157103616dc40c825300a6145c0c486bd018212ac2c683ab0b5a10d45348cb3156613dc5cc860901fe0bdc237460985e224bc499881f109e206406c850d0d5e05c40ae84f12486466419786ab0e520c4c30e911123e2192c0d382552729163640e9157103616dc40c825300a6145c0c486bd018212ac2c68a69196632b4499892f156632ec27b844728a6150407f83fb05ee0f842198cb08a83206c2db84f7088e514c330812310320364286817102ba13bc2788165233205cc1fe8609065e02fc1c186a90e52444442a85a10a81163640d850d099a03fc9b68cb3195a111c2c644cd89f2206c2db84ab230219ca060c4ab023a18a406094070a42511467b842d086625344a5917326a24de467840c1903a1ffc40a881901b20474314850d28ae12ac6568933125e2acc2d684352842048c06082e1173212343f98cbb0d1a45cc23c84f10e7e13323f9cb99024610d42d6881f109e206406c86af0a2e1bcc27c94350e6e513c323861d0e4e30ec197823f02f11e261f084268d7b094c9b580528ce729a4659458d89ee16dc25591e4899b05749a891ab02e911ce307871080a711cc02983af875e0b942558129066620841a8920f22461a54a1b84cd0a3a148426986450f1242c2266c6950252206440e80d90f9620540bc82b70d7a0cac02a858f25461f6a1d7c4ab10e60b9419994090ca604a441091230d2a14549b9851d215a148426984cd21621e3440a880f0d7a0ebc2b1858d0ce5014e129805302f647cc503405388e61a54094850d04a612ac28b85150312014c07f811d056a29c456588d111a6115c27b90ad1032206c40685b7230211bc2368ab3159a19841b9933f217a44b43018ac9072e2b14223808f240e0f5a15ac4ab05ce3964a209157066e20748568c4c80a714349b68cb70fe62acc286869509560b9c8b48053215a14844ab895519e610b42198d0302e244b41f0839d2626058c1c19239004d014e34a82e722d214349b681290956145440c881d01b21f2c8ab82b50caa39644988cb308ae2034029886702c250ba3f9c62915660b9c4c68cac88e30ffc2008471234911ce9d1817b0a1a094c255890b0fe603fc0b6811d18fe507c9059425103620742db9157262e2ac4555860f08e613dc2168f3308d91fce48593a302f61434255936d227e05743f98a7d172631dca1288191036207448680d90b6e205427b919724ea19a417494532242111c6374a7d8a1a12ac23286290e5e31dc4869407288a323a486c90d10391cbe346872e92174e8c0bd8253121603fc08e8c7f241629f4a12c4ab0a3a42b42698aab02460ba4a008c3294fb31fc40e915714fa4c5e0919316a83f12ac93a82e92411503e8c28ab0a4172ab46508c838246482c98b4c7f8956320c5528c8109ee42b440c881b103a16dc8ab846f08da0bdc1b98433225a31fa486c4ab15460ba4a12490b8a1a4db45ef47f384a614349b68c6c8dfb13e4a0387f30df911ce307850d08e6242c276890c9ed31acc89f4b938a1a12ac307872f227e1acc330867d02ba)) (q (ReplayFast.packedGroup 6 0x16dc8ab846d243e396409f83730cc20b84035912d1212099c0bc890d0ca2327c2028c388fc729a46518ca50ccb1a0c328c72b17a911e6286936d01fe252c256812314d213e4a0392091032206c40e8825103e0b8406c85b722ae1fbc427813f00d611e422b846d243e0d9c1b9856f00621984332912d1212099c3c9817909b205840af804f121a1f8c618892b1722095c0068651069e1ff464586f5216a47b23f1c8030a2a101448e8b79001a194461683970816203431187e2921b326c0638c3484cf1a7c99f850d02ce0d0c37686b7260e29a49b6832f066a0e1419191df16f20a342f6892d04cd242661b8ca9121a327223cc50d26da0464a2b8c33194211e40bc8405017e242464c494d8af6074c8b2494b895a0b8c1999440921b0cd4202490987c23b64085484da82a2bb454f8ae5155e42b40638129252d12160638484899b1dfc8ab80d9103a2432206c50d26da04640b386ed260e515c35b912d07c218b4085862f0702459a1fdc9d308190b2e1fd82ca880b10cc0638627099e05e21fdc1810a1a29a49b680ff07f613345528a91094213dc8568129066e206440d80d90b6e05e423680c706e644b456443fb8a1a4db408c810d01fe059c376930728ae29a40c086b700a6048c2568405109a0cbca2082e107f60c9403682090416009c4848bb109ee42b440c881b01b216dc0bc846d12620dcc8964909a62a068c03e867b12590fee256850d26da0cbc0c0945702460c3c1468863044608a407782630c1e242440c881b01b216dc8cc817909a62ec41fd83e112632df40638bae90c70604036484d8a1a059c37686b7260e4db407f8053030229a4a2b84050d3e12b40918119070a0c8c5b891df05020a441468289121217b440c881b103a207c40185b722ae213c09f806b10c6099c496884d01de087420083ff07c2436c2a185950722130c36c484d8d3e1adc115860d0aba47ac2ca86d90912130c5d88b7d175e14cc5d584f708da0eb41db884c925b1bfc13181fa84cf17b428686b7100e453c24486d90dfe16541338631087e03c2431c5ed095a060468a8d0b176a13e423686ff03f60dcc07782631812186a202c4ad024631446868c85066e13dc8568819103603642db817908da031c1b9912d1a110b2e28b81891092014c4cc851703120cec1c2828114d2059c3768323260e2124900850d0d6e014c09184ad059605c4a2b80ff051a0a24431881d22ae04fc03584050456181c3068c130aba477c2ca92651391101625680ff10c620748ab813f00d6059c37683230a1a201c24991df080a07c44e44791a24a1e44486d23f09a64662472c4b911c9242e2569208921342b4a038d0e91a701bc081813e90c7501c43148118cca19b4408451fa15a148428f84ad09f22bba466c01d00460dbc069842490e7048c0bc4603895a501a189c0910c05094e08c817080a706c40298253062621cc0bd88cd1d2a2adc6678ccb05d242b441287ef286e30fa468d045076e4142466c50f119a12ac55b8cbd199e0ba42d6944528822ffc8c848cd866a30fa439c31300a6282a3fbc30524250c4e0d887cd00a64edc12983af14d20c4c07f920b284a20748ab9317154d0ad6221936884a7094c15a8053195d0ad60d882b50f9b044c9de4603898a46ec0ad42b584a6014c18980ff023a29a456382b518f90c4e9de81b18fee180c18981b101fe014c089811d0f9a20748ab931715851fde12983130c0632ea3e6d0ad1a4d180e12981b10626180c07f8113023a0ebc534940e8c0703fc089811d159a29a48c243138362180c18980ff022604744684603836205bc18980ff0956501c40e9157262e044c5349274862713e425581b101fe501c40d85b72302094c18984cd822604745654313895603fca03881d22ae094c9ad84f9095603fc40d85b7230204742668c80836306c4189805319a5121619a817883630c4c0d88053075e29a464b438983460a6a189c31303620e240bd80530d5e121430188cf119a29bc1788a7f0f9a068c131822b04464cec2f385090432004488846038956501c41287ef05d2180a3becbd1286e2fe2335c2f103f5180e61f9437199d12162559407104a1fbc8918aa318560ba4a1b8c76862712aca0388250fde06c4891838902f6014c534831288f30cd49db8c3286272a9c61782e9286e324a0d8c38902f6014c12984ab0626206440e80d90f9620548ab8479159a314c65d812312b625745348c8722ee1a5417390b30caa0cdc15982b716ea00b432980f50362058485544798956094c02983131032036440e838902f611e43018ab3103a206406c848502464c3c8cc8179187624b4498815d02c2057c06193a51966133433481030fee1d243ef83268c07094c029838902f612ac189881d1032036423c84850d561abc19793c10a2e1cdc39144858c062acc8ab84ab0a2a048c636892d0d2a195419684848c0731b419b8c3a88f305ec029825314d211e2242d1ad26b511e68ab84ab0a2a253c6258c7d158e04a47f9438980a6094c51f8a1b071229a45054389a24627ea1c3c2e506660d42189d4071a0105d6174898c824f0f9405840c18c1e08a2029c1270dc2014c53486ab01821434255817502f60c4c07f811d070e147485684d308f10e1e255881b103a209440f85b722ae1fbc427931707122afc54784f7243e095ca1b846d0cc2) (ReplayFast.packedGroup 6 0x2124036833305c62084613943717b90e660928695180e0e6432a484382f6278a1d4c8430751328e0ee92d6894713ec2514537806214da650c01d004a04d49754c9f8d3e130c23f86da8947128c2374c9d866e173264dc44708010ef634f8b75077a1c8a64cd311133d324e7ce8f2104863eea647c2bd25c1209e8ad8aae8ee315d430940a7814e0e9406b4077827600b403b462b8c6a164420480cd0c56209c3b84c87831e02940278338954b03d45524c8580a246f2641c1d722c93206020932c98ff010c8f44c77805614da2ffc6950bfd06c637981b08dcb04943724c539cf60edc8434115822a12ec0ad4c519b22363c1548d7296d3364c37a8d9c827b2da409e48e58d0e2392626c4c70612056a624d17d08552cce045815a93a748842e546e38a1e059c89c89d28a7f1a0c29f912716ee1b8c36a43df87be4132500cb331401311608e9112987320540b44b339666060c6534b3398ee2ccc0628c92986f17ac1f54c358606130c34f8e730db61a1433d847f279930ce261919e9863142c30791ca985f130c1ed4c2d9d623acc37a8eb4925706640ca82d48a6f159449542758016001415482750a6e06e2558c5910bb20914558482ba28a44a487b8535105530ae7a48f43076e3822605ce87213a0edc8464c019fb20edc71b4bd98062428a402c5750c211e3e8398fcf048a3eb226ac50d27ad104e3c788050f1a14541cb80c709aa104a5c8d0ff0bce02b410b4a4d8e2e13ca525c5d70f811dd63ba82069493095c4f84a47a8522cac1988b2294830ccc5c54a37876e4a4250fc56d25cd283e2b8928e93fb04bc1a049cd939a2f62258c4b1155d27360c189cc8783165c91083c1072212e42e742cd8b96172435182cc93db27b4857905f0c6641824f6d06320d218fc83649dba0ea1ad483549ada3de0de24c9c0270f864e02459c50b0c1e42f2458c55d0b92435433d82810d391d360ac814d0939199e89590a48cc715b494345df935a198c52585df143e014c5c84663941e177c4248a1e8bbf177c1a18a47031117de18381a30dfe07ca2efca0f1492276c52689ed149626b445888b302fe4ff44c9807b14d227f203dc12309660ba428a83330d2a0e1c5e590df0fca1fa43f684d709b2136c0af85ff0cce198c06c87cb0e9a01ec0bc82b70c4217dc12185de93db1a7c39890cd059e0cbc4f689fd149226b425f817f13260b8ca1b87e501b2173452091e3146d276e4ed8a36975f019c0e34bab8616193a523ca0f135a05fc52380c5146d1cd625f873521952e4e25484350c9a214c89294449723061452349db8a1e1b845c88a4b0e5648c44ed4b9193b61b84287860f0e1e1cb4523805313592de609b818896ef1a142ba86d48f831f044154b758d3e1c9a5b3c59b229517ce22f846109ce13a42f945fb8ade17ea3fcc579072119d61da83788bf711a42fd87f90ce92c2e31a840908712bbe09784c523652bb62eb820495d70f3408d4ae7a5924292572c59124fd2b8e215844c95bf087c9784acd8c6e4b72565c63525b92b262b790a508d2492c3cd4aa780622a9c03a4ac5814a080c066876f0f652a961548aa48f531ea43da8ab1836e00141034aaf85c6486a2e6c0c7023f04a40bc411b8af21732087c447023618a41bf8c09021e503408f4aad81ea0412554caa92362114a555ce67076e4172554c4c3097e114a553d2ed03152a968a2885f256214dc13a4aa1a4f20de254fca9f204a18e480e4a9f8c7a18ec8494a9d809e2a660158074952f15842c783b90c7e16c2549c1eb02aa024a548c0a904312a3637693fa8d7712cc17486ba950b12fc281852a874b108c21383a501a52a0600b81c694fb015411b81b68133016c0e8809887530c441d44a758dc2510a4e9c50f265125761988f3e92b71aac3944955859e1aac10c85ef0e41252e376872092570edc1bc491d861e42ea486c5e7229d242609982d890ef04bc351887688e7143423948cb86822dc243bc2fd0d71133e0a6814b028e300223fc5bf0b722db223dc17902ee11fca2e44118f1e133c402847b0821006e00d802101a517a627785e8909b12849ff45f18be24e82163c2c7061e2c2c88682188dcb0b9c37247e3895e21da328c1251501188e1bf811b0c5212dc60480ff021e2184915813e8c3f122c7b3451f8152505a062d1f3018911e6089936c881b075c136440ba2be1482202c6a10db50dde37f81fa869f16e436d42cba2b604fa133c6ed0d6e10041fe857f22cd031628b82cb06860624029840d0a1a29a49b680ff28ae099c0629415109a0d3c094866515ee2bbc5738aa1094210121a7caab09ee11e2062c267081a29a4286936d01fe515c37984f9282a213423c81290a3e1284856943b1032206c06c85b702f211b490f8651018a0b8418391d0818b1984856881901b242c40af816109b204a40bc881f109e200c34f80c5152e095c1a786f514ea4fa4542864f053a098c5688223086a0c3c9f18648818b19842508129080a031446583771526193c535437786ce0ddc20587490c46187c4084651953a2b8a28fca9915d6147c56f440d8a1a4db408c9457081a517c085451f818e10cc0bc8b770a3d11e65558aad151a128485688191036200c2db846d06e644b45548405018e10cc313946284cf1434534936d01fe515c09184ad129611e43f184f7215a206440d881d01b2))) (q (q (ReplayFast.packedGroup 6 0x212c27384ed07c20fa4875913d01a61cb48e3805f0312054c799484b8aea0d040b6816f02260624438884b092213a47a4484b89e63cc438b91e2900b02a42f88955074a14a496145bd878604540b6816f06b2038c13681e304d64bfc37686b7289616f411483250aea0a442e184e707c20fa41f3841d100a034c6098bd50e5a017c78d849c8b871bb40b6816f09e6124c24884791296108c29481888b7b1bb41e1811502da05bc1ac80e304da09ac9a492ff043a02a406980630b8616f44198f6708ba139c3fc884b08453d9e02f92ff06b2038c910871d1e37054c0c445c381c602a4069805f00c60d64135820b061e0874376944b25fe04540b7816d0d6e0f0c13685c309ce1c740c48153285607b478d471d80be018c438871c8b871bb435b842309e6459c24985790b86252c425c4030a52114a1e1c11502da05bc1ac80e325fe107c38f84f309123d9c961411586b2038c13681ed03de4bfc08a848909be125424884e709d2056c0c483c31f3a0d021e1c35901c60454244826d03da07bc24a815b0312139c248849309be4bfc7b384230a52252a08acfaf022a0d64071826d03da07bc0c491c303c609ac97f85c10b8a475c8dc926901a627f489f80a90156114c9de822924be108a08ac35901c63ebc0c4826d03c607b40f7826b022a170c868849b13fa017c8a180d301524ef41148737238104561ac80e304da07b40f1829b022a0d64071826b1f5e0c3c7f980e306b2450c229818904da07b40f791c325fe108c270936c822b0d64071826d03da07bc7d7818923864bfc425811509c214349ae41159096038c9a4835904da07b47d7818903de27f408a87f902e213bc05383c30e7e114a425c35901c609ac2ca929d10953ebe1ac80e304da07b4135914d26924bfc281802101a6017c7d7848d097e12f47ec834105b621c448e8ff38b2a212a7ecc50326d93ebe07193490a060084069805f00c60d6497f849d232a059c38ec49d0e321c7420b852a8043005c010802322213e767a48f67a2f243227a4c4230a5243aa799c6ab263a467c9108063273a034c05482289e6313cc370913c87870d64071826b09e249a4053816700c6017c1a086ab21d60f0c24e85290d9a114c30787369e5b0eac8f44f1b8aee4c5276cc315253913fe27f850124bd19c62ec82450ce1342e2ec8245014619c695c8671040d0c5618b83148c57015412880a10c551a9e3539104958b47ac8e34923887a0db41b88d0a912b22540e5836d225a248a452c8a51176095c44a45fb83960dc41b780ef084900ee01d85fa8497092c5624ac9948e30ea01cc0391591129627d84a4927700f449d4eb580564b42654c0a9275119d62b58674952703a4549410f9952043a57cc02315f11d1e10f8746984f1a7c61347718bc21dc25ecc06b17b102660208098919b0dc446645e989ce17a2057c0af27d53ace8cd81ca9c6f0ddc9cd4dd1925644c2693c4e121b1343e2f693b296cb11849b147e3886a1f8a238c50708e112962528b6491a7129c4694d0d895a510257cc02115f1233646681ca8e5f04743974ca1895251124d6c4ad1cb125b608e935492cb40c4821496183ba4b6a49fc50d0a120e4a49dc5731359130626084c70e6d24de2b690a491df08c405292e291b7451c9118662919f304444cc56d251d114620084510706100a296d0a50a5a29f2100c2330bb208022e6c1a3060a07c2185c0c7066a05da0e5c1cb0616233c4b3830b83960c2c49f41cb8b9a014c0e5488d8d2a049440645f992ca25822e6c8db0bf2237a0e5c5cd030622342e681831132072c4524899830a17320e5c5cd03960c2e0c188a08397238c2e681cb0e620b3a0e5c5cd0396060c44c41cb8b9a072c0c18894839700742a781cb0046036c199834311c6173425f893b0ab200940638937050a0d047968f1b05523cc4477830b0d3e328249bc9670b9b1734499c93f119f17e44b445cd919e238c46f8923127625b421989390c4e4944063869f27f2477c494832f08221732490c3312151233e2fc88a1030217e449985f902f6233c654893719ae463c40c89210246236a490c0d91276236c242892092f7141499048e392f6238a685c4ff07f925ee4b788bf128a060c062897a8bf31bb41b8845f02ce17e2684c9750cd225fa4b2c66912c9340e262931c99ef04749bb4cf38a0a4cc24abc66912ad32f625a933899530db41b8850d265d329e7d782a92081329604885c5265532663998b7492cf1bb428181670d6d24ee49d86ed02ce1adc2868966985313a424e462b8baa18aa613c4bf0e621b4a611c21b19012ff62eb927697d70a543694bdd824a0b9c924915b24a92c860c68591105d1cd6171895c8e1325744e64249830a2a2c39a824910850eb6340870c849305fc0c189df1642273c357806d0a2a1404094869505ca1cb437089d7130642fc259870913aa16b48b582491ba221a4435943101b216dc27e9127075a42c42ef866109a611aa2ffc5ff0fd12c868d389e09517060c4cf47098dc21c2239ac18310861cb437090eb230e0ec439a806d04d6277c3968517139a140412b8a8b17de12f42959179088232647954a8b8dc21abc1d585ad204a20cc9ce90b721f11cd61d8873517f5278e0c1817f1305210e4218beb14d22ff2421c9e303062c84611884300a630a2421cb2110862a2c256812517fa) (ReplayFast.packedGroup 6 0x5c46c38d711b020b4c6b58493092a122414c828d1b1a1b646bf82db0d6a0aa45f441878a460d0c1698d6b09d613a429281a3083a0a341928563030e27422b1c45d011914966a48d3d005606e4291834305a635ac2498489013a089c2928d81083a0a641468d8d1afe158c6c385838db21ad40c089c88ac70b4c6b581ad0326158c35784191b16160c6b8859b05a635ac0c984191b1606e46be85630d5e194c230845f08ba15742e986070b9646d41d58d8506ce15bc2c687530fa201d4176804d054a07222c6c19110be20ec40980750eb21ef412c862504bd160e0dc8d7d0b064514220458380a20b4c6b587530fa201c4176813b0552160c6b34563837235f492d91351b1635c422082390e7906ae0d581a70139148e0dc8d7d1b060b4c6b584eb09d210741468293064a36041a5806d03462e62049c4eb09ce117c231809286b30aa45c6431381ba4e12049c05b004e024c06e80b083730b4c6b581b903460b4c6b581b9044236246c184e909ce137c1898d8d0e221bd44e580ef08022f02189c2d31ad613ac26f929883730b4c6b584eb09be4a6429182d31ad613a422e849109be12246c6841d06b207340ef81e31ae236046c385630d6a06e48da883707b60fd46c183131b1106e66c3858f1a7a01441698d6b1b0a0edc2d98831228a06e41548583851a35fa1acc2d31ad601146c68d3d0922124c2448911052606bc6c28d810af6361c36c83d90d6a0d62293c17b0bbd148e20e82d31ad6148c02b81e101be3c1a291c5251b020b4c6b581e109d2124c26f8489083a0a646c6852319024bc42c08d870db2360c3888d890d6a1bd45e6452385a635ac20e82991b1a1494020819309d613a4273845f08ba118c26f82210162360c3888d89004e1bd402d85231ae236041698d6b09ce124c24a84df08060a3416d8d7f0552325a292c2d31ad60a4c20e4523a36a20dc1e3840086bb0d7413644f58b1e29f2260c043289905562b3858f0b61026e0aa809a897702dc885860085f3011c17c444184724ae220cc595083110e63678736883b13ac26f81708833118422f857521d10f0e2f0863086b30edc5dd431f83aa4b5a169c2d30f3a1d946a4803501790be6273845d09be0be2189c7110dea210a17cd1cf07190b4e3a78d4883ef1224279417786f20c7c21c41578812054e95381158f4e1dbc066402180424bfc0ab81150e36517a08ad2ff02ae008408a80e306b2054c0c484410a4e1c6c2c64153a5fe055c1ce815300420454071934906b205fc26281f7082e09b40bb809107b21c6441a8c29072651342c18bab0e221cda0fbc41f223d05de24a89fd02ce29320abc17702ad029e21180a7083905de0a9802101c64d2497f835907c207dc0bb81890e321c5c135873708e6183c20084030832160c46483912286117425d89fd093905de97f83e102a610f401080e30e36029c0bb41f780421cc41ac815301c6062426381f7068227f417e8f3283ef0d6407192ff07c2008438d85c32285055e1ac80e302a6055c1a0816712aa05de97f80210e2e107438d80e30a52108c27383c282af054c01080e3022a0d6497f871b0e2e0b4c0c4812f04d609b422982f902ee044c0d18f3102ae07da169c02106b21c5c38d8153022a038c9a492ff0a5205fc135826d02ee43ec17881a303ed05de0718061282e49a4055841d0845054e010811501c60d6419780bf09ea140c286850f02de14240c4815304d609b4355873709824fd40f082f9067e1b6465482290cc217d450885df215a206440d80d910f228fc37b84db02ee26920a9c35901c6140c0c485090a1a13d42708021022a4d2497f80bf0e321c6c0a991db14720b4c28e90ad0952345a169c81901b226ac4fd943d1435054e0b7850f0a1a140c26f80e3083209b43a684530e6e0c4c3278583127d008607192ff06b200848bc841702a60d04376894b0936124c169926909e6148c0c4850d02de114c3fb826c85a70d640a980e3004245e41a0894b0926126c24686ed25fe105c02b82d30312059c279816f02b6038c0c4830504d90b4e1ac815301c600848bc83411296124c97f852302ce1c72168c45d26f5054e071802122f243ac1ac80e304da4bfc010841901c645e41608115223a054c0c981a916d90b0600e802301a5054e97f8021083204544388153058207dc16882d31851054e438811501c60084271934906b214940c482f902a63c6c0fb48718042038c9a4835925fe015c438815701c64bfc1ac93490042015c438814f025e2a4c2718f3090e30624220809485830afc1608c288b1b476c5e783e92751107e2628091179d0e9628691ce8043038c9a4835925fe107c0c481130b1a138c276871f00420e922c6c58d060a0d522c6c8cd10e2512c0b381131ece09ac136914303460a6c187858c9ecf1c84246849b092e3cc427084228b1b0a8c317862d267a4fcc853858c90e3044c1a0919513fa212c179862f0c5a4a7435c826b04da068c151829b04fa15742be8228883f045497f835901c6140c135826d0a56068c2448871083e1c7c87284f32752505c0b393d303ed3d261da8a28883b124420e84f29e67044c798d34902b600849d44f1b8042505a4aac4790311212e8758340900b0f842dec50d08010f0e38e83e901a504561ac80e304da078c13592ff022a05bc0b683c30b7a0d0440282290aea)) (q (ReplayFast.packedGroup 6 0x4172119d073176e3cea084c13b02110216828818320a202141199001030a26f44e3826b84ae26da119c18504d904d6897905c810b41440c280852002428c8288135059e140c9f680d71e7620d40bf8985097a059c6e386ed09e602bc6938fcf064a0cbc119826b0d3e1714613828b0db509ae524904513f504d685182cf143642340429001214641440bf850302ce371c4c286ed09e609ac197838d14920ba41a687e501b20fa409a887320c50fa680081671b8e201c7e7823313990e3628190d0826b140c0b381a304a60e32042d0a320a2061416790a320a20214281813527da035c41a8f3a826b423485190510a06059c6e386ed09e60fa41358135219509ae3768414826b008479d800f0de209aa042c17f0a06059c6e3834304d61bb42798725097a4fb469380d71b123cec7e78325010a371c0d1827f1efa04d43d692471f5902163768dc709e6349c6c48fcf002e021461b83eb1cce41cc89d820320e2068c3d788cf1ef91c962818dc702ce1bb4279908d21b2105639290cd082a123429550d980423cec846834304d6436400786f183460e369ec8f7d071a41740c5879d0eca1bc477350d98a06059c6e386ed09e60fa486550d1950a1a7c60250cb82ce1adca258253004e04348884823a252208a85ad28b1e75414685a9001147206048288cfaa193106c86d50bda77e2eca85aca39182a098c5de50afa28a443a855d2811f59279e11c8fac8bdf17bc5484835934e279c0638a1c846708b41188233106942a62f385f1015b02b410c50a39416060c66646678ace199a846d0f5089a4192843c1d71f591d2e2f8874a9fe743547f950639342095c4d750519a52095c6305045824a0ba42ff834c906b41cc41a8f3a9acf359c3ce50418d2a0b9486f5031a80a0d4a7f9d21106453f665248a249a4f13bc6934b658ab22d925c6cd81248910e62b08b8c86bf0d7c21c4fd781ce48b2377c02f04b5084e3778212906315dc41848718e6221c27d8c0dd195119d6018867495f3005c57c4f3181ce45e21ccc4b307310f062a183c086ef3cc41bb453f860e14fa61ac7331869349e2738d2696cb110c5b2488d89662232378c0a1228d1b8e37886e299230dbc1b88c9091070aec4414faf857e274a27fc7310d3e12fc8ec84fe9f3b1a8c17a86d88f0b1a8c17a87849f2f181c9374e059c0a0a727b3c20b0412157401386ad25793d8e5d782da9e672f4c1ff840107023d8a702ce0505352ebe24e8311175d3cc60ca819303e130a63e1812f04f203f416d802725b608242d28c2906493c6e09988550f8650720f9c1bf03e52f4e306929e94ab19f499f4a4994922952599d055069240f208bc117166521ee2188bd28aa721eca03454d8a9a154a57dc25715f539e65b691c49c6f47ac06b4cd7906613a49104cd599ae338c66b8cc319ae10c466a45538aa618c2634c33118d10b762cf85a1093a1b4416e4d878772361a3c1c2e30f062aba6e7c2e512b9155e111820b1c6d15462a885570c61363634f91d92381362e27684ef064134962ca86da9a47138c27683fc99f3142c307939897a7031c5e947ab8f564f0a665c57b0b0a1b62648c42b0395317e34f872895af2d4c56b8cf896a706042ef4ad796a6332c6488d8b1a46317c19a8d250bbe36343f6879115ad363639a8ad782f62b5a6c5c1830bbd3626057831484eb0b1416183a8836b08b48a2912910be06d413a8535040d361e028858f245d361627084e50161360e97e8d831f863e9412090089b07360c7d8822f1f35360e11682351fad1dbe3b787bc9b030dbc1b88423039535fe90b81ae9afb08dc7cb4d71892a124c16c45c98af617226b5c1670645359e3ac8eb498db31b416a469b8d364fe413c8c6d8b422422564c31125b524260e281c70d56242217bc12d05ed084e140865e82d708548fa821302d613ca523ca47159231b419b8b3496670c145994bb780ae106c07080d4971b18cc96e4a7b8ad600dc1bc40d581520352536cb8d14e229b453d4b8d9ace2e341738bb69acf0b8c5368b969ab316041108c8107ea356218dc07106364ae26add2f30ea9356611088371222078c1ed4d49816e1d84608825a9a7b4f5454c4d338bb209141034d1780564f22647c4b9072117ae2f5840097d3065c48e9304979f12e424e4bcd8a0a46a25ddc57b03c6172a5d5c05f01a52bce2bd81e30b912a4e26183d493fb074c94a43cf9a660f3c25084a715e525560c98587106e46cc2ae48dba4b227d2009c013012d21c634f84bf033e15dc36d4835a39a3eb2418c46108ba4b32409c23f04b91ff611c823f1ab11fde8a4825c8fa3373c6ea86b51b651cf605088da8e33065c230845f0e311c76273845d09be46d441b83c508011c662f38e788a7301540c69145067214e453e464f839e323a2e1d3ef09e916ce230845f23f11636415875c8b0711742488489289a4fdc02183da8ae315842fe45638ae2429229ec46108be462a292c1d125b506d615481b48a4714f410342d384664ab20dcc2330bb2441c10341878ffa1d9c05e409385a635ac27584df253613ac26f817105a635ac0c981b90a4a027411385630832362c29282d31ad6061c02085230326044c0c083130126356c6b88251136d158e6c0852505a635ac29184930912361c20e82990b063632292c1870a460b4c6b584eb09be068c17f81d103d2) (ReplayFast.packedGroup 6 0x4a749db88368377064c2c3836d0bda16542ae804903a64bf454088550d4e08645d781bb0d92084a03bd06520e240048398acb088210e429885691f5a41ac83a859b03a60a5414c828f0b9640f47af902d075620ec03b45398bae179483586410ae1046e08d90731b8e032483586410ac214dc93e825d04be41742d783ed07e614e47d68a7d046a3cec76c90548a7314e479d8eb504760ba482a864f207914e694e82cf239903263b4802b0b2a432479d804f014225b47d68237036614e40388259019204940af82e306661e824b6c5950af646dc0e990c70b95046e5668441087215ac2b48fad20d6417483a859b03a601241e2811b0d0e474a108c315042123be8008b3306ca01b241cce670c2b3df40178ee7089f02f4967876080771bcc0f18bbb15e606bc48883ab0d5e1a0c022905d20ea00ec7af42c5805e4b1437741558ad64a42084c79704b501ce3ab807281cf00c42b292d310724aaa065c2c50939021677380cb0756021482e844f0afe039c26083c7208e4194835815502123f3c0518615200219149429073119e09743dd87b70e7644a4103852f0a6a16c2467c231045a3cec7d681d1252905567be808520ba039c823906b0ace3b9c01a80cb078e419422784c10a12010c2bf836d0756233c80086450dba48f43ce879f20e61d9440b85e121ae02cc0aa85b11e76027c0518fad0b12015c2f48fcf032a42ec8679166919f159c77380350de24b9a084c5e7043e3a5430c40e79cce3b9c042905d02123b9c733802b01960eac0738f7d0e9e3b9a44cc02b1047435c9ea92d28ff72a7441c85b0889f021482e836d01960eac838844f07960f1c021904720ca41ac31f88230326161c8da893f147601fc3fd4823a0d641c4832863f1dce3df44118fad113208ac60b48999b8e1cf479d80df03aa452c96f9385025e0c42411c1552476198a227ce671dce032c042905d20e2113c084c10923691fee08e9110821300ac05e87610eee11944b6811d207a04247af444f9cce00ac1d58f7d1132039e3ce87650eb24aa405940858196113c1d580e7010a3b9c37d907120023b9c3adc0370bc602f429785650eba41ac8948adf0bca3f3a37dc3ab030d0216073844f010a41c435fc5810c2b0884640408581ce113c06583ab1dce185483283d120d629ec3fd88450ad6021428b9291087202848398fd71e75185653d87fb108a15ac9488acb014602848398fcf1e76086c7ac45e3806e1bec05e444f9dce032c1d5844f2002399c0c390710bc600dc35f861520d61594411876121ae02cc79d8005014601d47e7875b043e3d6440b92ab20e5208e39d8757255601d4969907300a23cec5b78fac8c2b3b9c065844f20020eac73385e3030e41c401b86148d7f0eac0c39071006e0dcc1eb8615817a1d843ae910922520de429785e51cea3f3a2f2c0a324ee081c7d682310b36074c8a58f3a830f00dc0c345e39dce00dc7be818b154e1e7400292be889f399c77380370196021428b8dc701ce208c1108581235e1afc9c186150a1e178c2f280ef22761c34227816502da0a5414793611ebe505c81e902d1f5a04ec552877315591afe11086f106e60eac1eb929103c615bc9c186bf0d0641d2411cee7006e032c1d59071030f061c53d40e781960eac49d8f7c81973b9c06580e720ba44bc8238f7d20d6185e01a88750db9045605084f500aa0452225c0e1012d106e4f3825c86fb3f3c05182d286eb3df42b980372149039e1ba8ee70196039c80080850a2e0df473a8fcf0836419407584528837028c01b80bd100e1d748359129026a0b4c839437d9dce00dc7be887503150dd61ba90651dce41c42b580e7200200dc06580850a2e114c07080bd1e761d843b38c11108e2b34839837d026a41ac32092811f5a10560e892b4826b165409a437da14a3df21bacee720e215ac0739001006e032c32187ad017a41cc3b0910914f60ecc8358595182e08ac09ac1e92339032e7738e670056105409a90650196417489780e51e764b1c1ba40cb9dce039c8008e67026a032c8389065082a00ac04285170896101c1be8e751f9e028c059875d22521da4169907308363cec027823101990df67738e6700563df42b990a50f3a1d9486b80e51e75032e1b390650056021428b856b017a1d843ae876722121d5c8948769108e0df456691f720e6206406c844b080e106c79d804f014223bc06580cd1f9e08dc11d8fad20aa0b1c81681911d6a0ce407c9198826b105473380e702690dd63a78f7c826b06048008dc7026a208c82e912f27ee15fc2848375278205c40b390a9044645b430b4823876a33bc62a82571a3504d680090710c86305c09a8d1a882b1054042413584560ed409a480787661daa3d6c0bd222e2b2a073c0e7010a145c40387ad20c9201e07684528f5b03a41f5476b8aca4a4233ac561146d039e77386750de2039c8358e67005602d43b08c11221231dc82e912f0dde3df2378c0a3014242d47e740e79cce00ac04285170aea4c646418fcf1f5a028c02886f120ca114c22580e7080e3cec1218725819a1dac3af90d68de3399c2ba8c831f5a4c647e780a30056021405a875d07d620ac0718f3a8ceb399c7738085082a19d407790648ceb41c401580bd0ec23044884867520ba44bc3318f7c882b145c229906507d728ec21a8a2887d3208c3ae438d878e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3df405d814901aa3df483581451dce027c0eec0351a9102ee7be80d520e601dc05d8fcf0bb207743c78ee70de21dd40dd41dd80ee41cc8a68f3b04061ecc3b281dc817701dc06a8f7d20e602149458f3b040e0c7c7d6805504a23b9c378803501761d843ae8769042241741fa906508120332108cc112831081e06a8f7d029201dc9458f3b20e6399c0178ee721ae1d843d2809d254e421a0a4c0d520e601dc10e8ee71f9e1bc42ec81bb0ec21d746089129040e080c3c78f3b229a1b74835411b8a1a0aea06ad07320e201dc06a906b087220fc894811b0422399c10b8fad02923f3c69980a31dcd05260f08148842f01040f08dc72236016c7e782031e76037c8a59385012e4b6409784c50621084608d9073010a10e442287651082442439d883f228a01dc6e3853720ba085c7d68a9721e64a9c832878f049e3cec1f683f30436084482a421780ee446c7e78ee703cb028c01580ba8237046c83941dd9dce06ee01a9102823710e44208c111efa1b7477340d5a0e241cc03b80d50af6078c773811b1cce308c7e780a325ae3eb40dd8d32823701dc77390730056046c0f181498436027206ad07120e601dc7be8ee7006a035408dcfcf014602ec3ae912904064b8c79d914d0f1d03567be807720e203547338ee7006a046c79d80a1143d046e06f8ca881ab3df42b690731dce046c06a8fac823701dc9478795228a4ae4953824f1e76008482a40d59efa01dc8a6873d1e7501de800814920ca0794835864503ba046c06a80771dce085c7e788cf01461fdc05c42178b02010410f8f59035e3cec0e890aa83cb077408d80d500ee40040f48e291dce0eac1e6875b20b907767be82331efa400403b811b03ca3eb40ee8fcf1dce00d405e87610eba304489490a50a5e49da0eec11b01aa01dc80080851dce00d405e876118221e940ee8f3b03ca14b47d641e58b2a25820eec1971b8e015c94e86ed031641741b680430f8614ca08dd00120e6046c7e78ee7014606ec169411b829241cc08d81dd01aa160403b804103264194800863d1b0202146e3821f0e8e06bc285853f03ca309481e89db0e060a649de8b9083bb035403b900115be3f3c2ec8ee70bca028c0ddc37d0f65046e7be82331efa0524832900120e618f408d8f3b03762b947d6411b8292419480090730c7a046c7d682391dce00d43fb80bc8237046c03b41dba5ea4a9a0a4c0d5029201dc0428ee707ea417401b900103b641cc12f906b03ba3f3c05180bb0ec21e9420a8fad09ea3cec070917883bb01dc0a481db20e6097c83580d50b0201040428ee707ea417401b9001043e2edc0d78f3b03a2435c2e18fac83b703540a4858100ee01040428ee707ea417401b83f707de40046e381b91f9e179c56f821f20d606bc31d81d103ca3eb44778239062a085c04f92828373028c0dc414981aa021477383f520ba00dc03b83750f3a1d9486b80bb1e76028c7d88fce823707745b340d580ee400404290710236052483586410ac20de48328ee7071a41cc20a8fad0b1e4a040ed8f3b1f9e015c06e880501a90e362b084390f5a2114001837d8eca02e21bcd071029241ac2b090010c82046c03b837920e610547d6858f03b63f3c5db92811e750de68388077023605247738379200241ac3208439108a211c3b287bf083601040e8837d1e76028405c437980ee1bec1c641498236064c03b80850af64bc40f482270292165412f85ed07fe0db492e8aeb0aba19e447284b9209e0a4c36b4149823601dc0f4857b008202146e3907306f20ffc92e83cd0b96173c1e0814911c90de683890010c6e01dc08d81e90af601041e883791f5a16441be927f1e750df602b844a86f30f448b2425f87a204d208dcf7d023608ce83586171dcd076e2eb822d241a1ea208dd0712002046c83286431efa15b403b80851dce08ac1ff803524ba02f43d685050ece41cc200884707ca17f42eb861b1f9d046e83890011efa3b9c115803502363eb40dd906b0c821b74880879d0baa175c3b290731f9e02ec04f861a823700d4800856d00ee24dc3ca879d0f3e44a43b2884717fa046a0ddcca300ed046e86b8acd04663f3a064cd5b153901de03b88391cce400404280c920ca3b9c01580bd0ec21d743b2873b0eae44a43de811b037641ac1dc86450b6a097c54c889900f20ba40288f3b207a3eb40e792948377021441c80772002399c0648ee7005602f43b087a50eba44a408d81bb1f9e179429a81db1f5a014411681b683b716542f089fd03a638a48638630837701dc04288392002399c0648ee70056419405e875d2252046c3b4821f1eb21d1c79d80f112da1bcc02780a11f5a092411b89dd113210bc066411b9dce4004839837d20e6419410f890d1e7603c43c4840913b1032604283f520ba3b9c01880bd0ec21d743b287a522121d5c89487bd0a6e41ac08d8fad00a2110483980c91f9e17941168535036d046e77383f520ba064c2cd81d31c22076c1d5843b06f2072c297856f0bca41d47e785e7214d01de41c8e67200202148388ee7005602f43b0875d0ece1d943e2873b0f4a44243ab9129108e1ef429c8fcf023641941ff86430b0e49f403b81bb20d6158495741bb9dce00ac04280bd0ece211c3ae87610e761e9488487570eca1ef489485391f9e046c832864324fa371c0dd8fad00a229f403a8f3b0756) (ReplayFast.packedGroup 6 0x8621a7c5bb08090c862c985c10cd90c0e6c583fc850743543e1802706420a0c7f943018d42130c1a7428b89ee2b5a132c26505150bfe0298a5285df014c4d2428b86060bbc0c0828b142a060417f89b9030a0bfc2728301079e014c17f82e1135e04743ad881d282626ca3adc509102a1f8c85993ad16050c0618089810602014c4ca43cf83020f3a3a3cb150bbd0f3e1e782ff09cb06144e243cf85160f3c0c08a14879f0c0417f828b05c2060428b83cf13ea1a5450b9407103a20540b48ba086c313bc27283fc85170d5c1b0828b0dce059c901436185160d845ea428b830a0a2a39ec3f5045511be253846e8517060414582ff13891c360be899485170bbc1454703a69e26b2145c28b030226cc42480530e050a2e181870d03020d5c1b082e1111e4334145848d0d263114501941300a6207461c8b308e1b060417f870d02ce0b844e4812500a6504c40e9157249203fc89f8b04865b0cb42ef470d83020c044cc801f80a6260200bc023002e004400f86fa8e07060452c46fba872264a336c2230456082c30842cb895a048c165923e8027006400943bf8cda0efa378c68505451b260cc918c8d8318cc80c419b8dc21cac8e3870d03361b522d8c2e70b611ae601590d6839307440e44557a4e6155a353c1971ecd1a6e2f68be88cf30db44aa45ff824a17fa16ec6a105b9029e05384268ceb35648da466384261bfc36c464f99da014c5a1462b88ee177a2a9c4f90aa5186e19f869a8c2b19ec7ad408b8a1a220a025c08b009517f6636945a8bcb1a8c09782fd05b50e9686e93490749175e35c92a5037509663de82588a27144ca0545b18d2a46822d7d4370f3212122b8d31b0bbd15b601783b90a734bbc3774423843e2442055c0d7282e02ac211437986f214e2161c2530749032e16180ca8ad32ddc73c456181420b122a2c71f040d14e682f8e61076e415a29ac50d28a114c62f381971826252c870452f8a1e4c92296c22d21e514160e9857b00cf019c97e42cd83a60f44020936480cf166c96a80670599025e020805b03922bbc04b440f8936103a25cc6e12465112e01090528877016442c41ed83da324a217c62b1e5d106e0288a98882f12e4261883687f3138c8a943f389ca4752166c06505990f062869422838f168497081c7002e0b3c85d438d8af645521bec0d722f246a21bcc37920b20ee472f437987660ed4731437588ba2f3a1aec5ed23450bae0508674856b17b486d82b5043109a68978bcd106d02b60578d890159097e89584f484672fac36d42178af645420a2c5870289084657c91430431081e18a8d0e83db07b478f822d1e3107b61188d7c83b70edc96941c980824c0a0ddc85505b5068605081a0817b012420140b98ebe000e05c8003017905ae24984e90e41051602484770721039e0548baa8177105c18a8a90816b1e9403b40a5933a271402989c8810b44a4558407784724a82039c3ab071d00ee1db80e6801f01dc00780a5017608842c085e10c2600ec83586bf1cce021477386f10056076c7d6805100e60fd483283b9016a4f5403a407380ee003c05280bb04421afc2c085e10c2600ec039906a8077165401d40bb9efa029400780770c2a399c0b5906501763f3c773803503761d8460890a50316159c82e906b03de0f3471440bb814a003c03b80851b8e08740a280bb1dce027c28583f90ee24174403906a82d702940078077010a371c1fa83f720ba3b9c05d8fcf0376488c0c540bb8bc2087417586ed02d502960e4808500ee003c83880bb20d615840528e67256e07840208fad0b1e07b483283ff0c7e161c6118fcf0bae1f042fe8f3b1082037c02b873b012e0eac2d841eda56e3eb40f080ed03da3cec1038a4b1f9d081e10d826883db03b48bc40a5a0e202ec8358ee70ac200ac0528fad03da419431f8d8683db02ec83580a51f5a163c0428077001e41c4773802b0392371c0f68f3b014219d405a905d0ec20fb41f987a521e643dc1268fcf20aa086c18a925683db01dc798800e814b01dc0079071017641ac773802b039215840e6929525c2446c79d8fcf014a435c2eb867511321d9c82e83ab0772211c41b90650bfa1e142d680ef139107260e48f7c83b701ac2d081cd038e2444026905d155614dc018927a8177021403b800f01763eb4773859503923df42bd81e3177607b47e781db1cce097c1e683fe83b7014401581db0ec2440a0f6c21b0bda35fa0edc3ab0eae2a620e4cee720e200d443a866281ab07b41ae40bb801e165403b80851b8e075c97081c7002e019c03282cd0a8a15ec31882cf07c24a3485d843f045209a2007c07720e6035405d86bf1cce003c7d68ee70de200ac0d08f3b25161e3c97a92b8834300ac0ed400f801e41ac03b80d501761afc11081cd122201ce773905d15561bc43b5400f80ee035405d86bf1cce1604110907303c63b9c0d789110de200ac022905d1ebe081c7e7800f1f5a1e3c02880730f464ae2039c18f06ce1fd4360860101ea4dc483a400f8176035403b82210b02078c0d780451ebe003c35f8e671dce00ac378914d0342320c0e48f3b05ea0eac027903d016a04ec0398760840f02ec06a8077044216040f181af00223b9c35f8e67010a4a2c3a3939f1e76142c3ea85cf075622620a4c04f019902ee7be80bb20d6159c0a48fcf1dce06ec91192868293)) (q (ReplayFast.packedGroup 6 0xedc8074025804a140c0e587310d3e2a1422f8c05114105f61d98e6c8297072c1b683710a1a4872012c01f031205f498f8559004a052c99382850335052e466817f035e0cec1b686a503960dc41b78023003a10b499b814b155216a406981910856187445d864b10a64494114433b82260c241b686a5263e009489f914302ba4d0c0d188fb11e6235c47388f91482231a0d7c5550a9206bc2868613212106be2aa85490c320cec0d788cc867715540118215028106be2a48015035e32942294227844e003215bc92303950abe34188b28453177c8fb88b683370c240898683053d0646452801f803e00320a0c229001b00340c88a7f001a06440a08a5d018a2a0a0c8c14102f6267c4e880c513ad027625587ab282502363428ccb054501b6284809c801b0034534808c801b00348ff806c813b1b8439583ac801b02740a08b1300a62fec0c8808d095a0bec00680d9103242b4a03852710861a040cd400d93a205043c8887f10a64c3c09184ad104213348cc817909a605840af877d054a2fe45e882570282014c5fd91a7108611dc2938bf9077e12b428e881d0ffe2064091890311fe12140618bf31ad22fbc21a88d30e821d140068749108244cc13882af0c421894408882f105a1bdc22d813b0872458a157c64917e217d41e04191a88e2c4a046c1910282145c0468b78836f209c856419183222f7c0a08191162203145f14191811a01b40a084ad0a220494171833b215a1e1c40c881d104a03643e591570fde2abc1a18333216250f41a88161031a06dc080418d831a064415741b7922e1cd447e4101809e040401687cb08ae049408187490eda1f240db823707ce0ada0dbc7a7009e1f2c0668427101a0adc1cd81b6884f1f243d386970d3209dc0db82ae86872c7c0a0808d00da0cec85688250fde1cd4587433b8a4e0cec58c8527011a01b41718125028212b41998053099a34340a1802d0686210ca038793103205840af80d9020e50f43b9804f08ee246448d833887cf0abc34b827686870504046806d05c60ccc68680ff00a60cec4288c1886771424046806d028212b419d8aaf01fe18a40b8815d02ce2c4c02990b1066603643c98819108621446078ca118490cee0a0877f22ae036440e851d09a642c40a088d9163e043c6508b16811b47fc1a18137011a142422e816706764e3a1d1c1a90de10926213842907ce125c1d190a70cc505060a0817f0306260c0a082490bfe1adc2d5806d0a060ba458a80ff26da1c240a045ff8282060c2ff873113c117fe2ff8a8b028117fe2ff81410e16195428a8183028209244e789e113ae1adc3348f51217e19444ea45ff8e1619542d5806d0282060c38489cd139e17fc12b89de8bff01b417186ed150a10b40c1869f097e2f2c26c85ff23c6275a385c141059e1c260c189d08cab278c0a045ff82464c4482689d88b5706140a0c5ab028227722d5c17b13b9133e2e284ce82832c74431814114d22fda0a0c5ab02822fda2d5c6f317ce0ccc54482e3122624548d38c21183e1c2434a833305c6048c3f287e901b21f2c40a9157216250f415993df180e42cc98b86550bfe05840af80c30ca616ac01688670e1505065348be70686210c0368a8905c62fdc0a0874b1841050658e806d151205045fb4709a78a0d420a0c4770a4e129c5348be705c6048c60a850d26da03fc0a091570fd21c2460f474b982a14349b693b701fe2c542934663860e198a35bc52703064edc4e845278bbe149c0c18c1a8a4f2c6c2938b5300d9149e3a58be5183a1adc1718527150d1ade3a58be517ae177c199895d0fda1e4435b474b94d22fd235bc17b150d1a2612a86b70e19141e28386888e672a7c815909d0c8a4262360c6c1202a407c31a90208d831b0431f8639204d1b0636090168e1b423c31e864321351ade31d864521291aa65a3805319fd1a861f184008d1f01ac304c0ff059509fe0d1828104fe490449645fd9f2e08aa1f5cae1018e2a6a1b2c6cd13a5007e0c0801e867b0db489681ca8583110c999426587d628e2130c5bb26fd094e3508d24803f007c8d3801f19f226ac129801f19f206149008ccc84a7014c00f92011429006e00d82c11c6d007e0c2801f04ca0cf430488490e6632645b5836509c613c413085fd1416094c23b873304ca44fc1488e730daa130c3fc8e290e7d182600f8a69142a007c304866d94d228422e8c66909f614342db88790ba1182600f82ef94d20bba2e8d41108d61bdc07f83730bea1aa200fc185003d040e08181010e810cb60b19342803f007c196884914210cb600f832d109227d2196c32d003e212450b44e5a7824712196c01f1092269423b85df065a049427c873310920d0c91f88a1113a227c44d89e511b620643c984cd01b2057c0b08179193a030c5068c351412234c3a087db064e003a196c84902fa262200fc01f065a285408e82650c12142422e8167111e1bb419d93912286094c140827f0d6e082c4378a8d0df61a3c9319358803f0cb400f811d0cd9007e00f80531345007e196801f00a626cc2558509280e207440a91570dca301c32a84b70b5201ac93285d0865b0cb4528832d13fe0cb4529832d09ca0b9c34a85df232603fc336ca3922862842272c70d065b0cb44d8832d142a10160628a3c865b014c4d98053065a007e0be801e865b0cb44d143cf8e96) (ReplayFast.packedGroup 6 0x1b6a1f5c3eb14c91d9e07d80268eb73b4c3198ed68e1b125424884630e19123e245848f00d11d3625688270c051d2e30e85f524991d1639584b88cb31cc48e2413d827a0d4228dc6c90a3518a63648628877f13ec1df45f9a092066a0f9c5bb03e50e8e31e9288822b08dc08a4249832e0922179c307074506660cc8659073506fe17985f8812f06fc04b473da582177a397c01f14491c360348026802743140098b8c834b0694115411982320434013470b85360ffa384c1ef01be09b229dd12910be09c4139800b0a76081237fc05106b6110237dc4ab0649190e69f84f284931654124435386a6134431f864320610d4e43e8881102a1fbc23e864506a51be613c880e8de31d543af86b88dcf1b9c31e864321411b9e84b8637213107ce17d81f282ef0ecc01b856502ed1b067c483b71c411a5e22b894a897710e43944421a0260ecc80e42bf9fa6108434b42b985720afc4da8cd70bed0fde01b84ba855b0fdc15646b78cae0ea2353c0e503111a963a6818886870d0c8ef469b8b7218820e3c71b038d1a669ea841a8d2f40147d182411f7d193632689050a41146e24484610a351a2636086890c821c321bac5c706e91a061b985fb901621322e5ca670b962bdc4cb93e5002e06c457a8abf018a29e41838263064329a432581a327160c822e5d1a715ea265c18bc18300a6005a16cc6a305ea0b6413c83170c2a172c2fd42d984f20b6473b82090a4d00369d7800c855f0abc00645078a0e0032310c621001917f62fe800c85070a0c006432186420032331c73d0019186630c800c897312e40064655a74e00322fdc5fb001917e62fc800c8bef17dc00645cb8b9600322abc55700191946919800c8b9b1734006464ba8660032307cc310019153e2a7800c8c1b1cbc006460ba68a0032303d0ed00190eb61d6800c88e7181c0064221844200320d2c1a50019087e10f800c8437086c006421d843a0032105c20b00190836106800c8347068c006422b845600321c4c60d00190b96305800c835b06b4006422384460032131c26300190826104800c85af11cc006429b8c1e0032144c1990326044c184829a84ff0e240064017a6be2d7c00b827f19c6194450086951a220b941448661002e143c9b680ff05ae192a144c0170dc200342398d2884ff469c69a40178c96194469b8ce3002e0a245e3800d1402049432a81a3060e09fc18793af149d0a2667181670ca2280469b86551a6a34a489f93b701fe489c698427f85360a7407f811d0cc248a46984017801a338c37681670ca2195409b8979070a4e4400b820b178e0a24183827f03110a2650086630e6e410c6948289227d198e6348d108cab34441718a010ca329a4671464b95e205ec52744d3a6da03fc85c84d30f010306060800c8a37146c314c5c70db118962458499092e3d8a042d145010909262f6839a802b0054124427f802a09fa310c0151e650a0e00a82828c33005437d4613802a198a2ebc0150bad15a600a85688a6300542984605802a494a0ddc015037517fe00a8e788bf7005435345f9802a30a22fbc01517a5172e00a8f1a8aaf00542ab45c7802a413a2d5c0150d35157600a8ac48ab300549204555802a327a1dec015077914fe00a853e8a9f00542fb4549802a22c223fc01508fd0dde00a83768a8700549214527802a215228dc0150dfd133600a86f8895700543e144a3802a481a22fc01523d5116e00a90a688af00546094439802a2db2213c0151ba10f9e00a91108783005486743ad802a18121cdc0150ab9009e00a802686e30eac2e5436f802a125402f87c321c6009a188c31105b50db616a81bf18d90d0e860869f0e6d0cf626386d8867716841e142c1876e345a15bc2351a2d075e0eb8066850b28ec51a84331471089617d826c842b1bb4a2541cba4e600320cdc225001905d6373944a8297150c92740bb918e20640b080d9012b0404a1e4025802a065c9024023895a048c19982e3099a050a00ec81527bd0056012819b003e254c00a801d0336052c05d836d0d4a142465e896900a6231446e817511c1007605d80230582072a00ac0bb06da1a9405d8cbd0336007c05d80230e6e4ce405d802306da00542a78549003a12dc04a82650b8e114c84990891cfe0edc454419b81760db40e5912d003e33cc65e81888297008c47140bb829602ec2a480250aaa0adc308414b81763acc05d8967127102ee00f814b0176254a0a5c8950336008c00f80250e6e02ec499814b036223842559407104a1fbc6e78939059e24a20cdc0bb004a25c20a5c0bb004625ba05dd3350bea072c1b6801506e244b4286814b239e10b405d82150ab2008c2a480250d22153c2e3801f0e6e427c499833b0956146c40d85b7033625fc4ba896309464dbc4a0419b8b5a22a205dc42d0a92153c01185c7003e009439b89330676072c1b6855508be066c10a84ab050a17e4835908b1e0200dc28d8519103e213c3f9861d037232447f080bb21060d1c4ab895e8677009427b84f912ed0a1601285ad0bf1066e01280231a1225f2012c19b264e009419e8969067a237c0118053128908a6a24800c842b008c45f41af865e1c8c3558a468337060c012d3271141008e01280230bf6008c071802480471524012833d0aaa008c8d386108047008c012833d286623da011c5550046085411341919c96))) (q (q (ReplayFast.packedGroup 6 0x1a541b3845906d21a342ef86bb10d221ac44685b7099611aa0aac8b50762227a07cc185116903de0e6826c816313ac27380b10e19024e04981fd01ed024e07c86f301ee012422e91b50326124c24a84890346007c0c38423012605541e6820105320a3436c822f07a20b6c2f9422f89d6118c02d8027024e053c1894155834603dc0c38423012611748da819308c217dc1fa815509d6124424483db0832166c89f8493092a0a3416d86b4830f03dc00f80f90de611748da858709ce124c26f84890e3a1004222820105321b6439b822f030e003a100c20101ed055607b801f08ba46d4273849109be122433a8154845f118422e86911bb1061e37a8dd681f303e407b845d0532061a100c45d030d03e607b80f903fb11748da84eb052644fa07cc0f701f211741468187a36a13ac89f40f988ba03dc8da84eb09d203e412a82d7030e0fd410f832503fa08041178db11b5e1914675422f830e03e412a81fd0402007c0d1849309121b645368113053d080610f809308ba03dc8da819308c217dc239925d0832128c2cd86b483fb117407b91b5030e087c0c984610bee0fd427482d7003e03e402484eb08c61244249849509120b6c0e0859b004e0f6c09380dd038f4d2c5134187838e117407b91b509d20b5c00f845d01ee46d4273849309be122438e84010db211140c341c788ba03dc8da84e905ae007c07c84e70926137c244871d1936100436c84450e6e003c1a58a2681f303dc07c845d236a13ac27482d7038e366c10f832503462ea20e3c45d236a13a416b84eb0922124c244867504361c7419286d90fa233b20c3c7371b7103e60d1801f09be17d407b845d236a139c07c8155993609b207cc01f09d2137c388845d01ee46d427384930912367c38e84010db2111439b40f78ed6107414c81a302aa03dc0e380f916d22f0207cc1a3003e1dac5d681fd07561074149829901ee071c07c834b1b76061c3ba41fd8756107414981a301ee071c07c801f07562ee41a58dbb030e354207ccdad030e353a07bc155083a0a3414c82930756064c274846108aa137c3798711075a087c2c48093031e07f46d58d911b5a36dc69d8da11a9e0d9c2b78653014600dc19587db0fae1f14884885b105244a429d827706f619bc2ee85db03fe03dc07c84670d2a1374117822d21a507f6274841d051a0a6426f8711032611841d681a3052607f4249849505b6007c10085b90be5080600f849309121b642f941fd89d2107414c84df0e22087c0c98461075a011424884890b361dfa0e3c15503fa024c10f8d9b083a0a4c6d98dc106960a646ea8493092a0a341ac82db1ae2068c00f845d038e374c986815503fa024c10f8d9b083a0a4c6d98dc106960a341ac8493092a0b6c0d1801f0532122436c8b671ac608fc5be41fd8926125420e8293051a0d6416d82a502aa06b40d18299008a1dac0c981fd07460c646db8db31b42194c3b98273083244cc6da87b104010e8e6ce8d8f1b36194c1398d4b2266028c3d882050ba6184218cc41d051a07f4249849505260d6416d81a3053201141d581930922122418c8dc10efe07f4249849505b613ac27384630832166c8a580b10bae1e1218cc493054a007c0c9845d09120d2c1d18da91b4a0c6436c930c8633124c24a82db0832166c6d3914b0bb20c621d1c34b0a76243a1acc3590746024a1acc1550346007c20e828d0526087c6e08d9b1b6636941a583d906b235ea1ecc49109124bf496c83d88ee7124424483d907a61dcc3c043a383261dac20e804505260a6414681a302aa0e8c0fe849109124bf43bf4319863235723c2cdbb1aa2350c6e18d5f006e028c16992f725a51dfe1ec83d30ee61e121d1c01f092612241d186d907a217ce0898a6c87a3124c24486d909d213ac0fe832508ba36dc5d08ba90cd22e9a1d1c1fd044e007c20c86b507a20e8c6a78d911b5a36dc6d08d751b6a028c1b3856f0ca6176459087b505a50e8e1d1877f09d213ac0fe83250be51dfe27484eb03fa0c941a58cae8747364c6a88dc3074636f235ac77f0d6a35446bb8d431a16370a3bfcd4f1aea35046858db48d6b007c27484eb03fa0c945cc834b0be731445c54155835a068c00f841d051a0a6414983ab032613ac2748493092a137c10d822101260c9438886b50be60b6c0aa8db31b4a35ec1548b8a8be71244244859b0be64adc13680ef07a905563bf8dbb02aa35423bfc493092a0b6c3bf87890dea1e640aa8d4d0f1e351a3cccda31af21e3e1548c7a8f1337340aa8d568eff353c0aa8dac8d6b107414c84e909be088438884eb051a086c192809303460a4c3b583ab0f121ad43bf4789892212241e983d901da10743c2c1a30f03016c78346b58926122436c87810f0a05546ab8d4f1aaa1dd435a8cec8f0b124c24a82db09121b646e68dad1b4635e46e586f505521ad465547818926122436c8dc51b5636fc35a8bbe8eff10741498db3051a36946bd82a90926125416d8299092212241ec86d90fa207845cb477d86962e623bacd510dea355a3b9c4eb09ce118c03f80e10ee302c40134155814605523b5c76b088a111c0c984eb09ce11842488493092a137c244801f08060a6c2fb913f0346044c1498299051a1dcc1ec86d903921dc23b9c493092a166c2dc877185b61cdc5368db88edb028c1fb476b89ce137c1fe41e383c6) (ReplayFast.packedGroup 6 0x419c20a8e65009e3b8c0788227236e110c21f912f20b60edc3788a98826b04d477180eb1cca00ac0c08f3904560adc37892d30756068c1c64135856e16540cd818101e208ac113813503d215ec2f68549056906662bb819888571c6c838431b84ba3ff215bd067056e39947fe81811e7213d48a287b7046e03ac830864504b90ade7fe81811e7213d43d182838ebe09a635c8ee2830303940c041a580a208e418d4181a0e24184134905b01ba39941da83ff0306038c11380a904563ff40cd818118c2318c62a84330c7a0f5c62e906d0af62e04068929d0b2a1c6c0d2828283034184771826920b6037473283b507fe06040718227015208ac7fe819b09ba18f4215825720da419c5d6929d056e165438d857b034a133226ed06120b639941da8dc11a360f5c28280030d323eaa134c0dd1cca3b8c01580e3044e08ac7fe819b009209a41d584dd20da1bfc7d58061004a161c024893f021a0f9a26ec2690756038c11585870092089c054819b253a0adc068871b0c5e0a0a15bc0e3044e3b8c06e8e651ffa436c38d91b70b2a414c7d582b720cd09a6071822704563b8c06e8e6520c23ff413484dd20da436c38d91b70b2a414c7d59067046a0ee468b44dd81c6089c11582691dc6037473290611ffa13749498faa89bb18f401580b4899b034414144cb8b2a1cdc85b8715040d02d611c928304ba001405a87ba897f049412b892106622dca13ac2750385056e096843b02b50cf6184833c895f05ec2e544a58ae64be2251c82b0eba1ae2249c5332899121e13181fa88d7117c8db446785ea116c13e829c88b31d9435c444d891a4772109c213073505f60be844d1cd511560be8009089b41dc1db907e82fb05f473483b920f105f61da817c885f3ff4833863b20d910ae31f86451ff9102e10c90bb24490f7e256840a84a705ec129435b80620edc028835b19090f661ec863f0c723e521eccf8d0c663e3a1e8c5ad095e20021dec02b03710eb656c8adb00a6298a1d3c0a107ed0e8e22b872880e300ac038437b8d560b6a1b5c0370ad64462190c3212696060c5948c6b0e260314632432184ae2d8c12b934b0306005c5c4825500a634e41838713018a0c821b4cfeb1fde0edc72043678dce40a4815863520390b7e29382de86b3194414d83f885930e9c1644355865e256c523434f844642a41154315800a2a9a180cfd11c660edc7ea419b8326065c0cd42b98bc2115a129ca2502fe288402989a6844b1cb49be42078a1e1c420f1c6a919f5077e81a8ecd207640e42178fa8833f115c39040e7898630bc24b861f052e1b4a056c1850e6212fc0568183033e0d640ef868501ce116c1b38731097e02b40c1834f04d9039e34f854b0bfe09b41e190db01ce05020efc731150a12fc05681830d3e478c0ef87271296008410382250681077e0cf83590c5a18bc22d40e783be078a056c503015a039c11542078cb213b40c183590e621a7c25f88710db615542ff859915c5039e39884bf033e1a7c07382950db5039e0cf85850e620d643658207097e14ac05681830d0e19ec129839b106616542cc9221060213b441b82b901ce10ac201844c857302b411342538a9617fc1248226840f067c1ac873102d6081c2d983550346024c1c64207833e1cc434f84bf0db60a5411580ad815a1cc425f869f23b2067c1ac91e31b1a19dc2ae40ad8e6212fc0cf836b04a60da411180ad040e179c15c40ad8bce363437080ad16e1081e1b4822304a61cc425f836b0a561a7c0c183590db61334103844d07de151418a85690b7626ea103c359099a12fc34f87310db642fc23f80af040e19621b4c19f06d20a649e0436986d212fc34f87310db6196441983c286d7138c27f865886d30a540cf435783fa048c09289a284a71cc425f819f06b205ac29e8253052a1cc40b584bf033e0d6429e82530bc20d5c3418d8c86af088c15cc2970421067e0c1819f060e0ae21aac5ed0bc2066a15cc36906aa309c15c86591c520e3411542b986d20d5461387310dda1bac1b58731097e1bac37684e906d20d540cf8c2714ea0d641ab837b06ae363415c834086f717e41a0857b1f5d0dae5ba8e29071a17e21b4c19f01aa309a1aac19f184e0d6439885bf0b8a0ef41aa869f184e16fc2dc835908fe1cc41de85ff06d212fc53a90bf1b1a089a1b4d0db0b5602a42d14367860e09b21acc2150306227218cc66104e719a439e422f823a44fa0fec22f1332263c4c4801f131607f44cd8167228622449db80ff130e4f2c2ef422f931208bc4c082010e620b3c4c38129150a1a7c4a5917902ce1bb4281842d132244546b283de845f08043988a85087a263a100c01f031107f600f81890dc21cb4328898e837f13ac21d83c0830f131c351812f189a21dc13c86f90bca0744020805b037d055634186c90a7d03e607c888b113e031445640f9911603e445e88b502fe1cc44438a85024610b4456843d115e227c34f836b0dda4134063889281f322e407c8695112e29a444f40f9911607f407c88a302aa230c0c3888705d20d9c25285df096622d4442845906d214540918529090e479c45687510b5a188c45341fd916a03e445181551186061c44382e906ce12942ef84b308b20da413d888b0a2a048c8f388ad0b5a1114453418782fe22d20aac155112e03e445188b502fe29d444384b30cc2)) (q (ReplayFast.packedGroup 6 0x2b4009c01f002600cc4e08033000241b4009808320c248b479c818908a60eac09b80911cca01e41418754810700cc0c4801320e200048368dc1085a09944e08285083e0e742ca85c50e361c54681862d0e6e414c523850f0e22059c0cc8eb8802700cc00980850a1a3b8c001876118221d5c36e8f7b0312064c1d5813700f239940a7804101060f9a042c00120da41c483385950026370438a808b07e60f143594077906e051430687368027004c7fe807700663b8c00187610eba30443d286dd1ef603dc10d8fab1f9a20ac79c802104da414c0f0824121e6399203bc00120da004c7fe90670b2a2eec7bd8ee3004b00d42274013a0e20004836803304aa004c833850d099608ac0a2873e8027004c79c800120da00cc286837c80270954000906d1dc608ac11380030bda1d843d2910909ea3eac2d082110a4a05b4732853720b608bc41b4001802602140198dc10136399402080011f5607440e493652296131404b81c28003021404d8e650066000410d81e11f9a09144db40019dc600948308ffd0c7a08e412e87bb0f721e943af80770002217204dcee3004a4184015809b1f5602ac7fe863d016902ae042821b01923f3204dc013004a021430e803301363ff40e6914b0b4a02aa04dc0130066095408440139dc6009483080850c3a00cc79c80a10812054c7d580131cca013c1258fcd04363ff431e823f04ba1dbc0a44013832601040e88012804b026c7fe8033029a00947d5810901a9009604d8ffd01da40e400f8033029a26f40a880251cca3b8c015823900a20694171913682a3026c7fe801f0066053413589bc829b007c0128e6501363ff421680850c3a4d1c0a6842f03a63eac22080510f4e1d64771803316f201c20a6c09b1ffa0214019814d03a63eac11c89ee829b026c7fe80ed004a399401981f902123ce411f8ffd1dc600ac12e914921ad042628f822681db0094732809b1ffa021430e80ed03ce073c2178fab047211048a287b7063503b621693470066007c4de82e101363ff421689c501da07f42568521104a1fbc1a6823d136d03b601980251cca026c7fe8dc1026e05340a881591eba26740168053034a27247d5869f05fa083a012c09b044e00940768faa804b0214020809b1ffa18740198dc103a2016c0e49365059a13141d583c720ce10bc82d85652556205c3df88131e7200940958ac881db3b8c07680b981721e8a076d2a71f623ce206acf39047e26da04dc085043602147e6809b03c239940e68fab019319c40518ee28167080c3d987650142102405980010495026e0ab8108810b08ac771809b1ef600cc0429067229a03547d580c90f461e5c3a740c9a072026c0648f7a810b02147328f7b0dde1e548a28141010a399404d80ed1f5643cc127844a81db02a40199416810b026c0ab870920ce3dec2b3809b02ae00cc0ce879504da07547d580851f623f32064c3290895026e79c8f7b1dc608ac0a080c9013603b47328157006610340d08faa81db08ac04d803303de05da04dc09b20b6419c7bd80ed1cca013c1db8aa681db08ac01980ed03aa05de0ab826c821300cc13640ed9ef6419c77180351f56199c953409ba0ce08ac01980ed021239941e381eb0135055e1b1907082133b8c2b08f7a81db3dec83385671dc600d4115903901da399402781771eba042403a83ab02ae232483741099ef63b8c01a81090ea905de01a813b1ace096a0abc03501424b14507413587562322076cf7b0066010c1e3936715ce3eaa064c1971e723b8c050861d0066418420480ed1cca04d483389ed02ee416c02180c91f560754009c013138504d60768e651e723b8c83080a1063e0602076cf3920c2102477180a10c3a03b4833813502ad06060648faa82af4184019905b07fe3d248628a34826b41842bc8f391b8203240eb8faa81db159c2c5863907721fea019c2691cca060479c8ee301da419c09a80ef20c20ee402780331ef600d429c40ed826a060479c8ee300663dec01a81570abe15e482d80ed1cca066c1da8aa1153903b60c08f391dc6028409a80ed063e41847d5818f019241b20c7c1811e7204d418f8fab00aa055c77180331ef600d40a58407031e09342159052831f02843924157826a098c09a818f03023ce46e0813503ae3eac77180a102ae41b4064819a82af00cc7bd8ee303023ce48aa83ab20e22a748a0875520de1e5c507415380aa09440a94033806607a40ab8faa83d341b41348e651dc604d40c08f3922363f3410184590f6500ce0198f5d026a055c7d581cd0b420a4c146842b1211055e1348e651dc604d40c08f390436128c7e640c980aa09440ab4033826a03a409a82b5039a07a48338ee30066060479c80a11cca03bc83083b901910ad67d58ee30066060479c80a1026a086c7e6882b21f909a60748134831f03a473240b7831e02da0f4c57b1b82019a05bc0b70ec21d743a091290a45066e0779060826b066c0c08f391ffa04d483682691cca07a477180a1005602cc8a4881283d307a409a842f03a608aa134c1e903a208aa0f4c1811e723ff409a906d047e07a42178b8683d307a40cdc19b1f5507a66e085050455066e0c08f391ffa04d483692a70f461d7c0cd863d20c203ac732818104d23ce20cdc1811e7204d4836859124fe3ff209acdc1026a3eac1158505045604d47d581811e72) (ReplayFast.packedGroup 6 0x29d4009857d0e5a0cbc0b5841106a60ca453a8661080a05fc0fe84b30a060ec41b182e709fa177c209c12309a505ae370872102d610a4371845688230cbc23e872d082242fc51d4411865e11f44f784051426003430e817f03fa26bc0918a75002615f425983b114021a5420984111485104e209848488fb05fc0fe840505d212cc2818351802617d453a86610e5a437c1a886930fd21fac4368815109e187423e86490b5a10b43f8800c880b285453484048823295422f44058e5e10145018a1513e210440bf81fd024a0b8c28189210fd2455c9b693b701fe430c2ef4405942a26c42028a50899b04dc100437586ea0e4215cc01314ea15f4396916f0572219211bc3370d2a0b9c25981232166437c43480d90f9608dc0bc44cb8dca1e3211bc2370b61131634f862d0c5e128e22d861287d30fa40f240778696092a00fc01f00ed025e00f809684a7007c1294483803e1df21aac01f06a9071e00f81c683c7007c0f1447b803e29b222cc01f0d4d0d0e00f834288a3007c35241af803e06ba227c01f0d51112e00f942c8883007c5d64433803e42f2217c01f106910ae00f8a468853007c425441f803e465220ac01f1261104600f8fd8881b007c4784409803e25621fdc01f176509b600f826c87d7007c5a343c7803e31f21e2c01f19f90e9600f895086fb007c4a74377803e33ea1b1c01f13ed0d4e00f8a06869b007c5104341803e286a194c01f134d0c7e00f8a268637007c511430d803e341a185c01f19610bf600f8a1c85f3007c68242cd803e32ca15dc01f0e6d0ade00f8d14856b007c68042ab803e2ed2153c01f16010a8600f8bb0850b007c5dc4283803e2b1a140c01f14e109ee00f8cb884e7007c5cc426b803e32ba134c01f1565097600f8cb484b7007c497424f803e30ea126c01f1895092e00f8b7c848b007c6274241803e2d2211ec01f166908a600f830c844b007c689420f803e32ea105c01f196d07e614086fa83df149c7b141eb8986323a0f4c44d098630bc24c8bae81271174049883683a70a5495d41d187ae00320e6c01f166a0ba452f41c989c213b43874199866a031c2198627082205e4185847b090613641fd4033806621ea053c71b0e2e029a0c7c1a303f50616624842882af089c11185810c2101ee7fa871b200100360068cc500f607240068b51018a346a03dc00d030628ba006c07b135201ec0e681570306072403d8b2502ce00340e882e3024a1cd42568b4b0fd2458489f415780f62cda006c00d165a01ee006807b13f2063c0e8800d00f627e428b8c6f0332322203dc18500f605ec0ab8ab480f7074403d8157030a145c0cc8acf02f6061603d8a09018a28a200ac0bf0029055e0e8807b0666060412b89e9030a01ec0e8802300d60b8c1998d0d01fe060412b800d03a630f40628b7f0c960c1c0d1854702ad074e9de8152830b074403d83330302095c1d78c5a80f70724056817f03a20ccc09481eb05c607a4a1b82570b5e1f940c287cb031a060c51880f900f628a40e98a3283d707bc0e441e983d207220c7c183039100360c7800d03d606c40e4818314d22822006c18f001a02b45348cc6801b07e45348935039207ac27c8477198242b440d85b704162ad45048b9b09420bd40d18e0504fa192c131800d03e6179c22d854f06ee1a3c150420b82f628220fcc01f03d61bcc39b82cf198d07ae5348a0914d2082c10781c903d6014c59b41eb841607ac30e91c7198d07ae10581eb0e56331a0f5c20b041e07440e481f9044a07ac10592670bea083c0e4864910a644945ed91a702f62b52112c433030a469c1148d1c83f3082c10781d10392014c592825703f210cc5a582290309083e1d881831411082e5348cc883f31b84933874b21d507be0c181fc83d7095c61e41e9830627a20f3c4670735078621e82bb092237246cb802121b9074600f81d103922d1465680c519dd075627d91e483a70f8421e81830e5a478c13d848b0749074600f81831431073e39684b8830f044c0c341cd82f629820e4c01f198633d45168b4f033234620d2d1bf08a1066e27682068333031400b80c502f62b4c0cc82e314d232320ccc0c518b203140b3817b15a6048c28681710b5e0614376912d087e0be415d418f94d22cda0c4c01f0e6e003a0c2ca2b030a060c68f4185969a32fc0c4818515a106260bd8a2a830b007c6788185066a315a0c2c123095a3484410801f19e229a4645873518ad060609484ad05c64c020bbc45b0da905667db83b71f65055e131800d04160dda05ac0b518e9055603f811882a7007c465407180e22e540c189b880e32e2c57e80c5171d001e003800b00e24f543bd4151a00e390c1db9002829f064c0cb80c0829b051c0b8414982d61c8489d845682130c1c0aa40f7803e0d02076c3eb1e55035615582a71f4d03260b383f9261102d663c8053165502ae1f293b0813705940934097865e0c745234085879a497482388e50b9d020e37685ee80f31a445f093228067412c24240138a020892000c013000210ac83640138026140c0199053044a020c03c808513e60cd44d940798106414c03c803313e20cd44d84085810600cc009817f03fa414c174934706320d4c9f089ae810700cc009817f03fa140c112818500f2289451380830cc2134443e8815216619cc4fb4083802600cc139906e80f3)))) (q (q (q (ReplayFast.packedGroup 6 0x58e773903d205a3f3c7d68003036a1d720aac293051a055203bcd83201201dc821415599aa0dec07b8097200a40fc15f80768167064c0aa407b843e08847908ebb1ff23eec050800301661d747ff912900f6091c0ff415b82f6053e062814d961a296c3a682a6828f01c40bd8b0702520fec5c28a7717860b8c2d7412f8a120fcc2388170825b039400940dba2ba036a095cd431b760edc6df41218dda059c15641178dc21c42046c08d1ffe190483441139f960edc7e4411181c6004a07ec22b0afa09fa07cc0f7085611ec82140d7854e0a041fd890b0509034e07b841f037503060c18012817b163c91b40a585761b84103409da06640d41d99036812338941db8fa0811b18dc3198ffa80430a3414982d5012d00661eb8379001900561db800c8027004c04684048027005400c81750d5e004c10080150f9a006604684050122006451c80531355006604e81fd022600841828019010344fc0d1832c8033008400c809d03fa044c57c8015029e02f404886e10a1e04c40698027034e045c89f80c10912122c27790bb2152069200cc0190043024404680a4803302740fe80190d56044c04081bd0d7a4f6c24780210b99006600c809d03fa044c04682530122101417e830503464d0a05ec0bd013a07f4095812f0936126424a8091028e11449a140bd813a07f400a850f0326035c088817109de03e414d80bc81f3023420280911472014c0d1899c81af04b428783c10299029e0d18228813b04dc1008091811a0054009814f1155004e00982b8811b469c00a404b9d2a003200dc29b0455005600d8187030a0054046809d00960244202404b815a012a04ec18713ea023600d8137013a02340e38200811b0274046801b030a005407c80ad14220254315409d803604dc0c2808d0666073c10a801b030a0b8c0c3813706ae005420286950402029c1c2826f05661f2c43490b302d215c2046c01b030a0b8c44489a5135e012c05680a7080a0e1434a826f097e2682025c4cd003707f4025801b0809012e13e817f030e061400a81b1134609dc04e401b8226006c07e8163046d006e0c2827d08ee177c856881b0b6e206406c84a1098e1a7c0898309011a0a240bf818705ce0bbc0b386ed009609b413f81ab02b618640138479065e082426f84e1064a07e46c28227051e02fc06b801b0bea4e2c19e85a91c2230cc8ed8121085a05e44d790630c99056e0ad82f708a609946cb8dbd069636ba13fc22b271a088a025c3090512044c8eb81a304fe19543308479109a0dcc0258619004e0c3c11180211b090bbe0c39343034626ea173c113228644fc57c934309d606ac0ad802684fb05fc51c91f3142102561718333094e145446390ad03021e443a6802302c220643e780d9031a0252048c9fb05d202448a141cf815a08020c3c1cf015a061a0f0c2f50d92181c7ce81e106e61fe423685b901fe188413e829e83c3348c1ff8c0907fa18542fb852709ce48820c3c201039e131c089812f030e0a240f086bd022e0f0411bd13f141507860e781871375073e0e781fd02fe19b41778404839f04dc1008a69038f061400a81cf1425061600a8341038e10140c2817f03fa0d4c8a18a6906c60b9c04841c7815a06161a68341065203141a9409181fe04743a34015863e071c52989f313660c640fe831b140a07842028a57033229142638129030a0cc446084770bbe42b44e58819142e024426280d9018a114c00a8178830b0c640fe823714ae131c18d8a05063e27cc19881c714a623040898309189a11dc4d991c30242177c0cc90ad09ee12845228a171032206c4e584c501b216dc0bc80bf099e061211bc23708090c6e4e589b3038e294c18d805308090c6e18c81fd025e23042638113022e475c1e0913f147d0c6609b8201038f02b40e342ff873a0032106c40b041a2a4211bc17f046d0bf64ce89b9075e271213bc66104021f842ef8669046f0bfc4d941c79182071c52b41e193660ebc52941cf934a073c20241d5899642c20e7c17f03fa282c09182e909662794a009437046e136c3f385d10bbd071e05382b9142e05fc0fe8405070a09bc0e38a691409071e18f82e90d2a12fc4f940a7880a05fc0fe84b30a06145c1978013014e0ba40e781d5136614540918a3f142e059c376833f140a071c4f98695070e2f2c82085af097e1f943f484d702be194c5228277102a455c1cc81e10f92202421b41d5814e101400981cf02fe07f4174850303aa0cfc17e85df134a048c58a89e501fe1b7ca0042fd880a05fc0fe89a5046f0ba40918a0b13ca500c11741d5839e05fc0fe850303aa08dc2ef84b5134a282c4fa822f0dca05743c690b0846f269433482e9162a27d407f90b302e221a40ae93e683ab05fc0fe82e9065e12cc28193b70bbe19a40ea841313410756334816702fe07f4259825703aa41044d141d58cd20ba411b8b15107a27ea0e7c17f03fa26bc52b8a1302ce224450089ef063208da0b5c4bd0019029e009831f065e10140bf81fd09660ca41a08123014e42fc222871b28be10bc439878b0f1a16dc8ab862303aa177a053c00d014e0d8c19f8352814f05fc0fe832902460c6c28182a505ce1a5407b81670dda05ac17e843d07c2029c0fb91e282d7144c21883970bbe11d41e840138026073c1a04013802605ac0e78a3a82d7095c0e789ea8027) (ReplayFast.packedGroup 6 0x2e8c8c7881f109e12a4324864d01220edc7de8d0b1d7902360c180410012111c00780e5034601ec1fa858100c200342868171055a44ec02282990526087c090828d021a026c4da87150e2e109c038842b011a253404b80b1194e029c7e38fe9077a3b3a058cfc51fc63b2c1de902e814f0aa46538f9f1d520ef47cc40979ca6395c1548e26811b0c040a8808d1cba120c72b408d811a3bb41db8ee8811b000c015876103724424840853720f501ee2c081930a1a12242758171008a0a4c14c829b08e6087c15d80b1129a18a2000c08d000101e62ea86331d823c9c811900d01421bd41b540778322407a034cf292042404472682eb1d89018e1db8e6e80c303bc004400f801203bc007405f9c163d141db8f4a80bb05647154021a0563d3c7828fb9017229f2007c04103060024223800d032614340bd81ab034606b4072805d00be003c8f084031ed20fe401d84e707c60a641468293004213242e780630a4e3d6c1cd86ad062100862e3869d0dae1b541cd859b091d003e020800901ca111c02e81ab0326143410f809b0042003c01dc11907cd003e0d581a308e6087c04d8193035a171c030800d001e08cc24781c50b42302c0348299051e4f048a18097085239c47a0803b201101a636a829309c900ee83e803b2105003e0d581a308e6087c04d8193035a171c030800f1c22166c1c6848f00d21b5c14982872782450c04b84291e823d84777907d074e4212034c1a30356064c14c8295051e450c069809700ed01860c981310a4e009c0308e110b361664034406185ea064c36a81770382074a010c0090346039410f809b08e60fbc020818302f6111c02e805f004206b40d5800d087e064c28684c90b9e018c0988527004e01e403d80b124c2018203dc1c11fe2118435b8f5a80f313a49e0828d052618947b180690cb61ab47f8406388f6029c4688e5a80c3450c0d681a30356064c030806304ea0a1c114840f05be3d6c293849d0852167c2fb406388e60a7c07c8f5b084e0b242fb406183260a54147807901f2195c0f7405f834606ac0c9850d023a4edc4bd8cf726460f9c7b482950cfe123c2fb81c101f101760d681930a1a0fd40498837044e04749db93c11a1e10a4302402186b2183441b400980c6143403d83fd07fe16041f184ef09ce44b429a8d230082064c0c1821f04420084078848d0936125c2e383d5001a4eac146805d064a068c66a8008804301ec691853507fe302428683fd09de018c02080f1034601140c98293043e0a3408c832500be018406982db0042259403840638a1a01ec1fe83ff0b020f8c27784e70a6a01146048d230082064c0c1829b043e088415d80f108ae0a3419282930232018c030915d01a62a4c366802108aa0032042d00b076e405203dc18300f626fc28683f302e2100404283e5009201040c98299003e0a3408680a510c21a7434d8c2e813b161c0498193014a171c20b80da810b01ec1f9822f106e0eac0c9850d02e210041f2811905260a3414c81a302f626fc02485870126010404e808501e2086c19280b303ae07a422680f90cbe070431040b3881e123c06982df0dae03e2042c04d01c6021204ec1930a1a01ec1f9817108020f9408c8293051a0a640e480ff07c626fc020818304aa03c4113805f00c217c404c807102b610ca04cc0931eb64e5c33c407b834601ea042cec71ca234f4001407b87e201242c380930082064c0c1850d08460a6c239822101e201ec04282bb08ae130c8ae83e707820a64149853308fe1b62042c3f10846088403d83ab008203c40428ec71ca23f0c00180a30ec21d743ab9129013240ac94a841b1f4902667e185d9040902160c983f10092108c14d822100f6043c1d5804101e2060c239817b0126143404283c9013202cc04e859b0b2e45741f38119013e035475b8eaf0ce23c1206ac02b00061d843ab841b1f3606e47dc409d8092161c0498193013a1722059c0490b0e024c0c982170b2a02762e3845b22ba1b5c14983e681330fc402484230536088403d850d030601040bd80f10326043c04283c9001e11cc2c38df51c7a000c051875d0ec644a43ee82d310ae3a1c73885950c4215241e18b6501ed021600480851d0637d471e86450006028c3ae912905a63a1c94a8e2b045a2e1a042c009001e0eac02481930132021494a80610e660f9c2e5801701fe039c1558b09178a43c41a591888133027475b80991e01027634c8002813308b432290af0a5902167578fb7000619143b0801716121cec02985b4801300247ef8eff21260794015876103721e9484c852d252a3ed203dc04101e2060c02481930a1a00348e78145003e04749db85cf07ce018491c805d19aa3ed47ef822d16f5017680e8e5107724092020c19303061434020807b09de059c2a183c100ae01fc02e805b00b202642c086bf08e603ac0b6890106ea48e4042801f013a335480e409d99aa3d1c8498fb5001a4a042d68ba6813301ec07583f280f701ec28680eb02e201040c9810d013201fc047802718120f9421185bc813314340b8811d00f603ac41b821f07fd01ee286817101fe037407580e90082064c0bd8183044e049c2c080b3001a0264086811d051a0a4c08c855905860e44085805909ce13b41f1870b064a05540f6807b02c60aec1bd845706ca01c421d809d093e0354125878314d5)) (q (ReplayFast.packedGroup 6 0x762848477023a33940b8815d216207543c6801d01e103561528152817302b40608b3c815b02b400084ad05c6049405c80d5066605546868821286e03fc190850f02e205744638c4081ab0b8c59d90ad104a1fbc4ae8b228173000417181250a1202e45a18b39025e10b400983df131a03fc4288b408173142400082e306660ebc68680ff02e2057485880d9103232840789323026202e40368cd0817302b400b8b42815b00041718603104a1fbc4ae891f164602540718509188101be5a0809519bd005e1908154800302e4037800101aa0892000c097015a01bc0008a0100c2082a000c06f048a01bc00082b70b9602e405680170416059c37684f9247e206406c8c9d061a05a4244811b078905a605c80ad002e000403782b709f2172c91f881901b20cdc43980bf193a0c3410581670dda102415584c509aa0f1208bc2ff084902b603780ad044a035405c4013822e004a089c113002502260448012811f023c009407f80fe004a0b1c4490025056e21f801281df03bc00940e981d2004a070c0e1002503ae0758012810f021c009415984c6004a03ec07d002503460688012819f033c00940dd81ba004a06fc0df002502068a1808080c345d40304155866606020a7c55b08cd04be14d812e800f128400340ab8a1a02aa0a3c3ab071505161d5839082870eac2e7400d87b6003209cc3d3001904c61bf800c824f0e0c0064117888e0032089c4430019043e1e4800c81130224006408f811e0032085c381001904162dc800c81f30f3400640f58796003203fc07f001903c625b800c81cf0e8400640e5873e003206dc4c3001902c68c1830280df004c0c1806f140202e406a800101620aec1678ce8816302c40378a0114d2333a058c017017202c423b80e48163004c05c80c50a1a036c0378a01094242b440e915702f6172c05880ff02e205749e787928163048c05840e5818a337206dc0b90002035469c80ad00de28040308cea80df004c0c180b90666000400b806f012e172c190818080df005c009806f05c612ba037c0b9002601bc06d8509095e038e199874d17fe1e4a06dc0b919ba031456b406f80de00340098129066612848569301103220740bd825501b2455c2e5943d0286025405f806b0e8625aa037c01302520ccc2549407103220740bd80d90f96455c2e59199287a0634258814302ba057c0b0804f01fe01bc89f81710a12036c4b5809481b7041c4b9839481ab0c5c00940b98172004c257800116c6035450082410e9a03fc59f8167227e2d5a06aca69167d02de0d582d881670b8c199936f1a1902c609f806b01622e92052c1a30035000605b872d002e1cac059801300a634bc00080a5179102de8ac8683016e02e60608016816f12e405980531a5d02ce59f80c10cca2d845348a01276e2d74287801709ee005c04b85cb26de2f72058c2f50346121c131802b03e101960328e7e814f171400640a58536098c11540a38a160a6c08b409782f6004a048c0f100250236021808d071e300c283811d27810236287808d00863a541c9868b022d02362608e9518fd0216146801e80f730041d983b91c6901e67ee8fdb076a38e203bc3d7001a01dc03c80851c8d01e61d983b91c8901de1eb800d202a39241da900c80d30fd4a264065a1260edc84440159de237b477c83d70029018617a833f12561aac16793f904f239dc15d85ed05ea0db49c384a30c3501567508e8909ea3a5a020c45b0b8e084a015c59b032a088c11585e70aea079a00fc1670649003e0be81d08013252c07b8726800f13dc6064001830614340c980410012111c006800f00c203940d18007044e007c35991e11ed2100c1fc81ad01fe0a64146811907c60294103869d073600ac273846b038225341e7807102b6005c219800100ee01e4034402b8012001c00781830346111c00f8f69053202941fc820700c206b4146869d044e0a4c015824918be0cbc0c9850d23c206ac07280410232103c0dd807101fe05ec21f8055029e051c00b405584e62bfc53782e31a1a2e8a015c0070012039400780410326060c28691e11ed2100c0d6829902320f8c052848f0c51001e00483f5034603940bd8061001e10fc223842d0082060c046815d02ce05b410f8055129a001c015807b0536024471a8e0300ca37aa048c2bb001a024404b8ddd1bb6120c90a8de50f5e1b1c88486011be5025e00180370372028c3ae9129242a07fc615871b21cd02466fd8de11c1a120c0508e2f07ee1b1c71d407b9bce38c46ff806580061d7489492148057001c4a6800d0056044c03283b71dc23cdc11883e880cb3fdc1f48edc8057001c5d1800d231e206406c8273068e150457f4007974a2534006809100f616040c9850d053611cc22b8065012e3ef475e8f231ea6028c0158003009e1d843ae8777000e041464380b7027604e4206940111a9001e00380f502763f941438368812f0edc8118fc11d821db47ab40658576064c36283a900ca06ac1f340919bc638b46fe80a100061d7489482031c9a1c6c87381fe80ab02340b3821f02da00241fa81a301ca01840208091012e39147128de31c5a37f470780a1000600dc1218055016e1d8407a91091c7e18041478e4e812f025c5d24091811a059c10f800907ea068c0308183088e10b40208ba50122025e139825716f502460068ba50bea) (ReplayFast.packedGroup 6 0x158473840b581de08ac2bf827e81271ccc000401d8576007421c4049812646d42c38049127e04749b68006813b1aac099849c81330c4c03f809b0075024e0498006810b02148a1409381321bb40248587012624fc8a18167026e13cc14683ed064a086c048409980021bb40d180490b0e024c0c9893f2286059c9db810d0236025c06080ab06de13cc22c829305320a349848533028a044401d83e3064a0ac4073809d0132115c4a5849d0b56165420b80b4826f01242c38093032624fc9db80ab028a04be03f803a822f0cfc00341098a5e001a03cc07903a103ce2ba87050d8609fc0b182ba80f735ac003407980f601e2071c11d0289035636286d10539033e62f82ba818f18ec00040bba872001a05cc105014502d623d8fec814f166c1b840a59d0a18fc74040a381ca0032043d391000d0206073843b001901be9fc800680871a24000402b863a001a011c22b0aea0dc200ec2fb04c1001e003801d060e008c2878683021205640d182230456179c17287010a360d3a011c01d08ee001c02180a30a1a008c043807d00de05640e5822b00760e24015406f80fa021c2868193035200ec015c145029d008e00380a3003a02ec003830708ee03040528043004601bc0ac80ad0172068c2d48925124e31cc59580810456000427b80ff0bea1c0c165802b0a31028e00e8023014602e463840a381d201ac00e847701820294145806f167218240924043803a029c04783070159001e0038b9c806304140ba4007800e01bc00e8031004601c406080a5215a206c2db84f7094e010c2868477019d010e0608273014a010c57f4007818209cc0528aff000e2e74021c15b173e00040cc8b7a800f2e7405a80a3003a036c0378031004601c40608273014a42b440e9157103616dc27b84a705ea2bfc47688e928a6010c33080ff01e626b400383b700560dcc1ff943f000102d600e80db0182029421a8000814700740378031004601c406080a5215a206c2db84f7094e0bd457f806b01d60b2c07f8b9d0087514c29a8661082e0a8a011c0c7047a03040528023014609ac03782a5003a054c10784f90d3e096c28683e102b60ff42de857f017601ac02182cb03d603fc0df8170814701bc06080a5095a008c152801d02a6083ca03881901b20c2c64e824e803b01bc09d801d0182028c05a40c7803a01ba051c0a319a2031c00040d189c24ee2063c06f02760ba425980a3018e143c06886b1065e0d4412b8c3e81a3028c0718b38818f034466980a3818e04bc06a80a3022e193a06ac06f02760ba4256850d085a004c5ed80010b5a26348b4881d2432120440a87ff22420eec23480d4825f04ec0378b410246045c67680010146004c0ad8cd90066311a051c0a30cc204bc385868101a9045e068800081c7014c05240d181a22d0403784b3026e073409d86f30182029415d940701c620949e087ef035e3cfc59140e380de0ba407f8b15023a2cea068c0d10182038c05240d180de048c09d86f30a1a030405282bb095a13e4a0381b1022e206440d881d02e203642db915701fe26b408e8ba7031203440d18159068a0d2c003846f1eea3b1c0bc856f25d104ee063827b00a608f208bc15d09e206bc3c940f187c2045a037c09700dd038e66880531671035666f80531675034666f81b1167501be000806f156d033e0f0866128a501be0608a5f00de2b0c13480a5004606c45518ac108ee0bd455d80d1019e0dcc00385fb01fe198489f82a30c0e0fcc2c381450025034613480a514be01bc56181b1158211dc55d90ad103616dc250802315460bd427c850d019e0dcc1fa80070bf603fc33082a3082e0782067ca8f04d2029452f850d03322ae41f0815b07f901be06080a50e8a014c560403188ee2e82015c001215a206406c806b06960d2412a85170046095c015919910e639f405f8161012210b4018402b80de00ac57f40318276013c5f680310e921d043d387b30f921d840d981ff04e2435c7588ec91db60b1c75340bb8176031e06080a48177031c000824f012e09a411e812308ee0b34253825b09ee147440c91a70d3e0364401887302e60cbc0ae84d924da0c2c06a80bb041a03440678119227e4f0408883550c5a055a063c24f047a02fc063830b017603560ad826a817702440ac8272815b05640c7406f847a2cac011c09700de029428880e3066602b423b80d5158625244a38ce105c612b401181551a1a02ec85640d581c6035405640e381e20292056c0a5075e02b4560406f814a025c0b7817703622b044a180e30a1201ba0bbc0a5012e03c20b7c09708ee05bc0528a6f15fe2e84476809482df05640d1822b0bea0c1c23b80a5012e13e415280ad14be2aec19984a1215a231c40d84db0b6e21e470286f727e21984151926b02de19741a74169894206da078c0ad14bd02960b48ba302b233340528ba301e2339412e82e9167a3334000801d057631d435593c719ce048c12e817701fe05b458a822f19b505de9e0913f0e460574197917a82eb039409c40f184ba03c463a801d02d3025c55e414f81d63022078c93d02b2068c115822303e6179c0a785f7199902e60ac802b834619ac015860a803b030400080ad01720b8c00e8cdb094e03c407f8e5922ae1fa44ae8c4281e3000405680b901e2057489f8ccc824b068c179827e81e30b8c09294011885))) (q (q (ReplayFast.packedGroup 6 0xd742ba80130046029c2c48021008200ac7058e5104a200c2020cfa51e3a08fc018402b80563cac11c8030805709440d080311d8d007e00682230456179c2ba816305761b3c079801f0a3608ac00682230e32166c09685f50b5200040b18013085a00ac5c9918f103e213c32387fd006300340b18b7b00de092a015c4331ada00946a5401f801a08ac0908006802303bc006c50d003e10041ff800d000200440608049028217c40ac89bf0056034409a82d701fe025c8d493f90065007e0038031001a0874276815901a203fc060809707c20a6c0158001003e09e40194031871200ac28683fd026e450c003402b801a00ac08583ff0aea03a40e8402b80220034000850d0056100427380d1012e044401880410de60abc0cd8159052e4fe423d804300ce077c19587df0eca20240018ed51dae3a3c5858ed0808727b419587df0eca000c3ad8ed4808300ac1f989bf0182143420080d100624c1c1f183e509ce004408c80430576115c06d8041020a0202018c15507fd00ae0608011001a143414d802b07fa348c1f180e903a2011402c82bb019e1b0c1af803101ee1b2430a85f680b310a405d83a2808b1434060802b07fa13bc1f18d23053600449838149057600c4020402b8a1a0034008829b07e2001c0b380e9005604cc02282150172099a021c167008501160b382bb0dda010e983819e80571bb40fb401180560034286801123520f841fe857f02b2010c23086e9007614ca021c45f042a23aa008c50d0aa2052c2a680110b2a0f0c2f5839a8023052c2868011007604dc0b8403b82ce001a008c00d00020ffc691821d06760444074815900f601e438d806500ba017c21882431705003628680c1001a0004021853507fa348c0b684e707c200ac04585950022037403b801900d2005403280030e361d8c00787dd10ad004602185350a1a0ff41f0800d09ce05b4691808b0b42165401580c100760004008821f00b21c6c044804500d310c421a82f904ae319a02cc03b043e348c19180068023024402185350a1a0ff41f08073001a139c0b68d230116167401580ff0022030401d829b0002025c2fe808301621c8c07d82bb0c3201f402c82dd006701c40348129018a2e141fd80331785020e00885fd04460244035800d0a1a010c1fe84e70a6a05b4691808b0b2a0f8401580ff018200ec14d809703960cbc38d891d067e02248b8811900fa020c219806f0cc220b4150408988424092041c08305c20a72041c07101ae01a4037813d018a03b2039d30b007e0242022cfb51dfe3f7c7a3858d0005010e006803b0bc201241118211001a00ec1c4816d008e00ac8b881448023003401d83890022302457c80e3005500ee0ab83fe801b0034022800100760d9c0088c090712038c021403b801a00041b380730092087c01d40738bfa00340e5800106ce0e240998696808b14340b88af90a6a059c02485fc801b03040e5850d001a089c111829b00920d8429a83fd1812348c02283e1019e01cc048828d05620a4c19280d280e70304113829b019e088c0e58293010a011408c828d00b6034a006c1330182072c2868211001a0ff41ff870b1812348c27385f10712087c15d8457019e0c3c08c80d508764574048403181b600c2006c16d026603040578047009208ac00d83f10576038c0e5850d001a041409d8a4d0169010e006800106ce15d4021807301f214c40484073801a00041b385750266072c691819e80df000421980c515f5010e11180490077348c0428006801b0304021806f007601bc0e5850d012e12242488463001a009c04780990412001a021c0430536024c03f80e7001a036c15d406f8112049c0e8403b839614341e0804305360304049913b0076348c08582bb08ae10e406d806f01ca169c18380728077072c28680ab007501be01580430d3e036c0e586d90cf617dc05180e50b4e023c03792d88057004c286814d005614d41fe8c091a4605b4273808b0b2a074401f812e80570534009850d024e05741f8802b091212442318419001a001c03f80dd00760824065402b82ba04c4093802b09261bb4003402b8056049c0a681670782054c21580e7013900ae0ae829b0182036c15d802b09e2059c0d78152805703d40ae829b0182036c15d810f009204c4093814d002644fc2498083022208740a780f101360cbc19d802b091e1d9a041c4930092088c041809082bb049c0a680130a1a10044df83f309ce0f94045859d0b2a168401d807f0102123c0888157809208aa0aac0490be205020a9c14d0026049c2868153078213c41f9807f00920d3c08880f107860cec2ca848f0145054e0a68013024e14340a98401137e0f942f8808b044e03942ca85a1022203a4006848f0075054e098812709261c54024871f1dde00947c2414f822203a438f811a829b004c0e58551022203c209dc46110621b3c08286c9073504de02380e28267143423986a0823b4edc00340cb89561dc205ac457097502be2bf8579008501ce06581c280d30534583402980e6044c02480ef044608ac00980b500521c1c380857f015e01a429790a880d31174574841c805301cc0098049016a00a408980ef044602bc11593890022059403486e105a100a6287802926d901ce07780490cc608ac111857f0bce01cc0a38011008e14249b6821882373e147778f412106) (ReplayFast.packedGroup 6 0x87c0008f8f1d3e3e1c95992e50b863db200fc5e70012023400880c7043e0004035801f1f223e3c74f8f87007e3db402780371e21013e06e8008807f087c7bc805b120e4acc38d82a503b23e047bb834705da1f4c3ec8326803f03ac004c011018e087c00f803f00521b040968009236e101c02a83b717b23e2c74e8f0f21ae1c6c050804f0eba3dfc3b4823b019901566fb8e171c46386c6ef871b25ca38643b2834704760962004c0c10012101c02a83b71bee377c08a8e1280ab3dac74e81151e1d00fe00f8011018e087c2f3821d000238740488d6f1f1e0edc02680e71f0d007e00880c7043e179c10e80010b52007c0488d6f1f1e0744013c04d01cd007e008821f0052044c096801f236e009c6fb8e1b1bbe384c01bc0370b86435a013c5a917b2009c78b8e891e1200fc1608f0e807f08d438d8f0c804f4b4c3a98755228a1d7c86b8054803f031c7c48e211e2a3a9401b88228023087c10e800100223dc400f812d00523dbc70a83b71d322264785401f843a004410f800101d63dc2008c011043a000475f801f01d6378a00fc21d0022000475f80291d7a0edc553804f025a3a32008c5e7043a00042d4801f00223fe403b8e470afe1bbc051879b0de6036a008c1dd043a00a40508011025a3c8a008c0a1000a16a410e801f0052009c0968010804f0874553812d1bf9007e10f821d004e00e4800821f043a009c06b86f30bce023400081dd014203b400f40278ace4ba4000821d0bce023400f8567004e03ac7924027806a08740cb80e10152406c2b192f90f2a002c42f802680731c1406b402780ae00e47aa803f004e03ec97d8fe6803f402c0708f22800301e400f8001043a179c10f806f011a3af47b7856725d20374791406f8002087c2f3821d00f201bc21685a900ee02e42bf80a3012201347628f731c9a0b14002856c809b02bc084400180f2007c039800102ae403a000c1590436000403980d31d4603a46f7856d009a01449598eac81a7034c06f856725d1037e06980e9043601cc70f83b91131034e10d807301a6044478940d38ace01cc97c80050ada04440748e06800301bc039842d0b523c0c069856725d24be47a6800501be15b4000401f8b520dcc21683b303a203a400f807300f215941d985e31d85007e1d9856500f201bc10e85e31d8a01e410f821d0aca0ecc2f18e991d76007c37980ed9caa062a06dc7dd0655007e10f821d0b520dcc21683b300f202c41e182ff0272007c06d82bb12763dd2046c08d01cf15fc05140e5a5524be2004c0092595038e0048124814b00240a34001814a0002046c0090119035e00480fc81ab002413f40d387b20002068c0090759033e00481e28197002422740c9877e0002062c009089502ee0048440817300242c140b792ba000205ac98d000102cea1b8000816300249c540af801217a2055c00911e9029e0048c9681470024308409f80122b6204ec0091a55026e0048d2c81330024597409380122b5a045c00907d502260048b58810f00245aa408580123252041c009078d020600483a480fb00241be407b80120dda03cc645000101ce31f800080df18e4000406b8b5a0002034c0090569019e0048bbc80c70024539406180120a0a02ec00915b901660048a628093095c000404580122a52021c00918c10106004824c806700245ad403180122c9a015c0091e59008e19b811e804303fc09f806b0121007e0b58138800f02cc003401d80c2001a00dd3bd000d004e5348006802337f479183b71e4d00361db8df4801300340778009003a006a004c021001a03bc00f822b071211cc11180110052072c07580090002058c009802302a2115c1a1840b013e00ac0188eed094a3e0a018c63b00c500ae83c863b20f5008e00680ef003e08ac23980210712072c075800902c6008c0fa81fb057a03dc34b83070575008e003800d01de007c11584730446084407f833f012e0034000815b0026058c0154021801a03bc00f822b08e6088c04b80eb001200040ad801302c646dc0fa82110042008c07f802b806603da011c11700430034009800901d600a4008815b01de007c1158473044608440b691b703ea0fbc286812d0002046c0a88715006213cc12b8d61082a0a9a00fc00d005203bc00f8f6907f247ec11386b30be24c2400680ef003e089c01491fb02c6004c04b8f690be20cfc07f800102b6068c019401d801a00a4307829b05323da2008c32f010e0044197800d0052087c7b491fb019217c2008c00d005203bc075800902b6058c00d822b044611cc1c4821100220084003800d02c6004c00480eb01de025c00e815b0c62167c0e5845702da03fc1f7832f0a1a000409086ed070a43340198489092a04ac14882bb054a18a417080d7068e36646ca864306b635ca010d1b7003b0cbc1a1800680230cbc0e581f5236e18141a183a3003a10aa004c00d0052004c28680090c1e0a6c341867d1ed247840a180eb01de0a5c14c85570bf9002600481a30012004401082270a1a003401484030be23da407f80970af6064c000815b0026058c0a1810d016e00ca010c009003f087c00386ed0109002600680ef001a088c11585e702b60d74075801f0042008c11585750396115c1788008804700340ad822304560d742ba81cb002607c42cd85ff24e1008600680eb003e04b40ad82230456)) (q (ReplayFast.packedGroup 5 0x25c06840038002025c8d3805c8003000400280010026026406080870006180c17188250fde02dc01840018026000c0608009023a024c000807100ce02ac04a400181821bcc0ac81a30456035411180b1000215d42c9830705763c040128f928013025c00180c1013e034423b8093215a20943f786f3008a02cc170801300c605640d1822b01aa02c42ba8592800b025c02c4003800a020c04580c1012e018403d84f9247e206406c8041004602fc40e9157095a033c09486f3000602ec005815901d6008407140038182025c030807b09f2022c91f881b10f20014041881901b2031426d811d0126032402080230186057c0b08337095a04a428a807d010200243c38101005a040c19c87610f5e1f6c3ca8003064e429437e85531d763a6c2fa8aed0cc2086c616400b85c202ec0ac81a3015a170406a40098116242c03d4005818201ec00e80ca8003000400880c70012159c00292e90032002c77f8f0500523bdc0c587950f2e45143dc84f5001e3abc77791b70b42045c08993570019002e00280090022000400580150052007a00ac001043a087c0088009000a006401c800b0ace4ba477e87390f2e1ee40078014803f087410f8039003200242b38011000a4ba400f802703161e543cb91450f7213d4007871b1d51009e77a8eab04be1ce200fc21d043e00e400c80090ace004400292e9236e044c38d801f1dd23bd400783dd0e71007e2b392e903160edc3cb87b9001e03ac6f440198012159c008800525d2031c0008ee51dbe00a476e818b0f2a451427a8ea7236e044c1db80eb1bcd005638d8eea801f0d1c3e3400b8ace06743ce875925d2031c77d80291de600f407581db1be1001600580eb001600a40088009018e16a4096800f000a017c00a83b70dde1e6c3ee8f35064e0d1c38d8f3c802b002c002812d005200442d4805f018e00240078ddb1bfe1b743cd87dd0e36215c70040058022031c004800b005204b40078567022646dc00a8ddb1bfe37e436e803525f21e6c00287dd017a012419340158ace1bbc017879d0eb2039403a80511d15003e2d48e091e8630ac74983150589002e00880090ace031c2f3821d000216a400f8091002a1b7401a879d0eb2002c07281d11a8a009c73d400b80220024063821d0122005436e879b0fba00042d4800b00320194629871b10ae003a005c0110012031c10e8091002a1b743cd87790ace4be400580350bce00042d480b90afe00ac05280a3008e119402681071ec900562f380010b52354c77d80270029007e004800101ba185c7484009843e0004004801f01d60374788401f8012007c03f808f0bce023400880eb018e) (q (ReplayFast.packedGroup 2 0x30404b809e800b0304001803b0246000404d93bb01fe010c0248335000a469c04e400585d24f72001c003000a001c0008013002e029a003c0050006143c00380530026469c0424005800600040198005012600240098098801305a407f801a800b0004019850f000601b404482e9016a012a001c0030a2e) (ReplayFast.packedGroup 0 0x30182000403491a7019d000e00280030182021a002c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30465 : (runProg 6 (evenMask 217) (s30465,get4 s30465 0) p30465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h38 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R (R Z7659 u64 64) u94 94),(R u1 Z3 1)⟩,⟨(R (R Z1064 u22 22) u29 29),(R (R Z4845 u8 8) u120 120),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨(R Z1993 u70 70),(R (R Z5465 u22 22) u38 38),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R (R Z2760 u22 22) u38 38),Z6740,(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨Z175,Z3879,Z7809,Z175⟩,⟨(R u90 Z1287 90),(R Z4956 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2222 43),Z5666,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2984,Z6875,Z2984,Z2984⟩⟩,⟨⟨Z463,(R (R Z4326 u22 22) u29 29),Z463,Z463⟩,⟨(R u90 Z1451 90),(R (R Z5198 u20 20) u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2358 109),(R Z5766 u38 38),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3186,(R (R Z7030 u64 64) u70 70),Z3186,Z3186⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4734 u8 8) u79 79),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1769,(R (R (R Z5332 u20 20) u38 38) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2555 113),Z6410,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,Z7462,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7679,(R u65 Z29 65)⟩,⟨Z1134,(R Z4863 u8 8),Z1134,Z1134⟩,⟨Z2041,(R Z5500 u22 22),Z2041,Z2041⟩,⟨Z2791,Z6790,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4008 u8 8) u29 29),(R Z7850 u64 64),(R u1 Z195 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4977 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2243 43),(R Z5694 u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),(R Z6941 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z512,(R (R Z4380 u29 29) u87 87),Z512,Z512⟩,⟨(R Z1515 u94 94),(R (R Z5220 u22 22) u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5798 u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7109 u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z4770 u8 8) u79 79) u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1819 107),(R (R Z5367 u20 20) u29 29),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z6494,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,Z7505,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7745,(R u65 Z64 65)⟩,⟨Z1159,(R Z4883 u8 8),Z1159,Z1159⟩,⟨Z2080,(R (R Z5536 u29 29) u87 87),Z2080,Z2080⟩,⟨Z2853,Z6819,Z2853,Z2853⟩⟩,⟨⟨Z315,(R Z4042 u8 8),Z315,Z315⟩,⟨Z1393,(R Z5009 u29 29),Z1393,Z1393⟩,⟨(R u107 Z2275 107),(R Z5719 u29 29),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3083,(R Z6977 u70 70),Z3083,Z3083⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4540 u29 29) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5265 u29 29) u79 79),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2505 49),Z5990,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,(R Z7151 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z982,(R (R (R Z4791 u8 8) u20 20) u38 38),Z982,Z982⟩,⟨Z1866,(R (R Z5395 u20 20) u38 38),Z1866,Z1866⟩,⟨Z2669,(R Z6586 u94 94),Z2669,Z2669⟩,⟨Z3553,Z7573,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R Z7783 u94 94),(R u65 Z126 65)⟩,⟨Z1238,(R Z4928 u79 79),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5561 u38 38) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z6850 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z386,(R (R Z4240 u79 79) u120 120),Z386,Z386⟩,⟨Z1413,Z5037,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z5741 u29 29),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z7004 u70 70) u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R u45 Z633 45),Z4600,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u80 Z1670 80),(R (R Z5307 u79 79) u120 120),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2523 49),Z6138,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,(R Z7271 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1027,(R (R Z4810 u8 8) u22 22),Z1027,Z1027⟩,⟨(R u109 Z1918 109),(R Z5444 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R Z6718 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3604,(R Z7626 u64 64),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R Z7666 u64 64),(R u1 Z11 1)⟩,⟨Z1076,(R (R Z4850 u8 8) u29 29),Z1076,Z1076⟩,⟨Z2006,(R (R Z5469 u22 22) u120 120),Z2006,Z2006⟩,⟨Z2777,Z6745,Z2777,Z2777⟩⟩,⟨⟨Z180,(R (R Z3982 u8 8) u79 79),(R Z7822 u64 64),Z180⟩,⟨(R u90 Z1336 90),(R Z4961 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2226 107),(R Z5672 u38 38),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2989,(R Z6886 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4330 u22 22),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1455 90),(R (R (R Z5204 u20 20) u79 79) u120 120),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5771,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3205,Z7068,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R (R Z4740 u8 8) u29 29),(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1775,(R (R Z5338 u20 20) u87 87),Z1775,Z1775⟩,⟨Z2575,Z6434,Z2575,Z2575⟩,⟨Z3460,Z7471,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3769,(R Z7684 u64 64),Z35⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z4868 u8 8) u38 38),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z2047 u111 111),(R Z5506 u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2809 u63 63),Z6800,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4016 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,Z4995,Z1362,Z1362⟩,⟨(R u43 Z2247 43),(R Z5702 u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z6951 u70 70),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4484 u38 38),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R Z5233 u79 79) u87 87),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u80 Z2481 80),(R (R Z5828 u38 38) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7115,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4775 u8 8) u79 79),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1833,(R (R Z5371 u20 20) u29 29),Z1833,Z1833⟩,⟨Z2628,Z6526,Z2628,Z2628⟩,⟨Z3506,(R Z7522 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,Z7755,(R u65 Z71 65)⟩,⟨Z1163,(R (R Z4890 u8 8) u120 120),Z1163,Z1163⟩,⟨Z2090,(R (R Z5540 u29 29) u87 87),Z2090,Z2090⟩,⟨(R Z2864 u64 64),Z6824,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4064 u22 22),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1398,Z5014,Z1398,Z1398⟩,⟨Z2294,(R Z5723 u29 29),Z2294,Z2294⟩,⟨Z3092,(R (R Z6983 u70 70) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z593,(R Z4547 u29 29),Z593,Z593⟩,⟨Z1630,(R (R Z5273 u79 79) u120 120),Z1630,Z1630⟩,⟨(R u113 Z2509 113),(R Z6050 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z7164,Z3325,Z3325⟩⟩,⟨⟨Z986,(R (R Z4796 u8 8) u20 20),Z986,Z986⟩,⟨Z1877,(R (R Z5412 u20 20) u120 120),Z1877,Z1877⟩,⟨(R Z2676 u120 120),Z6606,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3560,(R Z7598 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z139,Z3858,(R Z7788 u94 94),Z139⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z4937 u20 20) u22 22),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2175,(R (R Z5577 u87 87) u120 120),Z2175,Z2175⟩,⟨Z2958,Z6856,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4269 u20 20) u29 29),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1432,Z5042,Z1432,Z1432⟩,⟨(R u109 Z2323 109),(R (R Z5747 u29 29) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7009 u70 70),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4632 u38 38),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5316 u20 20) u22 22) u29 29),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),Z6209,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,(R Z7282 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1031,(R (R Z4817 u8 8) u87 87),Z1031,Z1031⟩,⟨(R u109 Z1931 109),(R Z5451 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z6723 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3616,Z7644,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7670,(R u65 Z20 65)⟩,⟨(R Z1089 u87 87),(R (R Z4854 u8 8) u29 29),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2021,(R (R Z5481 u22 22) u38 38),Z2021,Z2021⟩,⟨(R Z2781 u120 120),Z6758,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z187,(R (R Z3992 u8 8) u22 22),Z7834,Z187⟩,⟨(R u90 Z1343 90),(R Z4969 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2232 107),(R Z5681 u38 38),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2993,(R Z6895 u70 70),Z2993,Z2993⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4338 u22 22) u38 38),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1504,(R (R Z5210 u22 22) u79 79),Z1504,Z1504⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5779 u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3209 u94 94),Z7076,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4744 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R Z5356 u20 20),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z6454,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z7478 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R Z7711 u64 64),(R u1 Z39 1)⟩,⟨Z1151,(R Z4873 u8 8),Z1151,Z1151⟩,⟨Z2055,(R Z5525 u87 87),Z2055,Z2055⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6809 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4025 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1382,Z5000,Z1382,Z1382⟩,⟨(R u43 Z2251 43),(R Z5710 u29 29),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3054,(R (R Z6962 u70 70) u94 94),Z3054,Z3054⟩⟩,⟨⟨(R u107 Z554 107),(R Z4515 u29 29),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1577,(R Z5252 u79 79),Z1577,Z1577⟩,⟨(R u49 Z2492 49),(R Z5853 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 Z3296 127),Z7129,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z953,(R (R Z4781 u8 8) u79 79),Z953,Z953⟩,⟨Z1847,(R Z5376 u20 20),Z1847,Z1847⟩,⟨(R Z2651 u20 20),Z6550,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3522,(R Z7545 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7762 u64 64),(R u1 Z91 1)⟩,⟨Z1167,(R Z4895 u8 8),Z1167,Z1167⟩,⟨(R Z2100 u120 120),(R Z5548 u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u49 Z2895 49),(R Z6828 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,⟨Z1403,Z5022,Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R (R Z5729 u29 29) u38 38),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3097,(R Z6995 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u80 Z603 80),(R Z4559 u38 38),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5281 u79 79) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6066 u70 70) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,Z7209,Z3339,Z3339⟩⟩,⟨⟨Z1018,(R (R (R Z4802 u8 8) u22 22) u29 29),Z1018,Z1018⟩,⟨Z1882,(R (R (R Z5420 u22 22) u29 29) u87 87),Z1882,Z1882⟩,⟨(R Z2680 u120 120),(R Z6685 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3581,Z7605,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3862,(R (R Z7793 u64 64) u94 94),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z4942 u20 20),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2201,(R (R Z5655 u29 29) u38 38),Z2201,Z2201⟩,⟨(R Z2970 u26 26),(R Z6862 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4275 u20 20),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1441 90),(R Z5047 u120 120),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2327 109),Z5754,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3151 109),(R Z7016 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4644 u38 38),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5322 u20 20) u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z6350,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3390,Z7428,Z3390,Z3390⟩⟩,⟨⟨Z1036,(R (R Z4823 u8 8) u87 87),Z1036,Z1036⟩,⟨Z1975,(R (R (R Z5456 u22 22) u29 29) u38 38),Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z6728 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3620,Z7648,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7675,(R u65 Z25 65)⟩,⟨(R Z1094 u87 87),(R Z4859 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2029,(R (R Z5485 u22 22) u38 38),Z2029,Z2029⟩,⟨Z2785,Z6785,Z2785,Z2785⟩⟩,⟨⟨Z191,(R Z4004 u8 8),(R Z7841 u64 64),Z191⟩,⟨(R u90 Z1353 90),(R Z4973 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2239 107),Z5687,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3019 43),(R Z6934 u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4357 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1509,(R (R (R Z5214 u22 22) u38 38) u79 79),Z1509,Z1509⟩,⟨(R Z2456 u64 64),(R Z5791 u38 38),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 Z3244 127),(R Z7086 u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4748 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1792 43),(R (R Z5363 u20 20) u29 29),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),Z6474,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,Z7493,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7737 u94 94),(R u1 Z43 1)⟩,⟨Z1155,(R (R Z4878 u8 8) u38 38),Z1155,Z1155⟩,⟨(R (R Z2072 u8 8) u38 38),(R Z5530 u87 87),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z2846,Z6813,Z2846,Z2846⟩⟩,⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R Z4035 u8 8) u120 120),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1387,(R Z5005 u29 29),Z1387,Z1387⟩,⟨(R u107 Z2271 107),(R Z5714 u29 29),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z6972 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z567,(R (R Z4524 u29 29) u38 38),Z567,Z567⟩,⟨Z1599,(R (R (R Z5260 u29 29) u38 38) u79 79),Z1599,Z1599⟩,⟨(R u49 Z2497 49),(R Z5869 u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3317,(R Z7141 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4787 u8 8) u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1856,(R Z5380 u20 20),Z1856,Z1856⟩,⟨Z2662,(R Z6566 u64 64),Z2662,Z2662⟩,⟨Z3546,(R Z7565 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R Z7777 u94 94),(R u65 Z116 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u22 22),(R Z4901 u8 8),(R (R (R Z1222 u8 8) u20 20) u22 22),(R (R (R Z1222 u8 8) u20 20) u22 22)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5554 u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2928 113),Z6842,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4194 u22 22) u79 79),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1409,(R Z5031 u38 38),Z1409,Z1409⟩,⟨(R u45 Z2310 45),(R Z5735 u29 29),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3102,(R (R Z7000 u64 64) u70 70),Z3102,Z3102⟩⟩,⟨⟨(R u80 Z610 80),(R Z4574 u120 120),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u80 Z1659 80),(R (R Z5289 u38 38) u79 79),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z7237 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z1023,(R (R Z4806 u8 8) u22 22),Z1023,Z1023⟩,⟨Z1887,(R (R Z5426 u22 22) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z6710 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3599,Z7612,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3874,Z7798,(R (R Z166 u8 8) u20 20)⟩,⟨(R u90 Z1281 90),(R (R Z4948 u20 20) u120 120),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2206,(R Z5660 u29 29),Z2206,Z2206⟩,⟨Z2975,Z6870,Z2975,Z2975⟩⟩,⟨⟨(R u1 Z423 1),(R Z4292 u20 20),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1447,(R (R (R Z5193 u20 20) u22 22) u79 79),Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R Z5762 u38 38),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R Z7022 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4694 u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1754 u38 38),(R (R Z5328 u20 20) u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2551 113),Z6374,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R Z7455 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1040,(R Z4840 u8 8),Z1040,Z1040⟩,⟨Z1986,(R (R (R Z5460 u22 22) u29 29) u120 120),Z1986,Z1986⟩,⟨Z2745,Z6734,Z2745,Z2745⟩,⟨Z3637,(R Z7654 u94 94),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,Z7660,(R u1 Z4 1)⟩,⟨(R Z1065 u22 22),(R Z4846 u8 8),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1994 u70 70),(R Z5466 u22 22),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2768,Z6741,Z2768,Z2768⟩⟩,⟨⟨Z176,Z3881,(R Z7811 u64 64),Z176⟩,⟨Z1299,(R (R Z4958 u22 22) u38 38),Z1299,Z1299⟩,⟨(R u43 Z2223 43),(R Z5668 u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2985 90),(R Z6877 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z474,(R (R Z4327 u22 22) u29 29),Z474,Z474⟩,⟨(R u90 Z1452 90),(R (R Z5199 u20 20) u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5768,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3189,(R Z7031 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4736 u8 8) u22 22),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1770,(R (R Z5333 u20 20) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R Z6414 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,Z7463,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7680,(R u65 Z30 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z4864 u8 8) u120 120),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z2043 u111 111),(R Z5501 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2793,(R Z6792 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z200 1),(R Z4011 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4991 u29 29),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2244 43),Z5695,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),(R Z6942 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4392 u38 38) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1516 u94 94),(R (R (R Z5224 u29 29) u79 79) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u80 Z2476 80),(R Z5823 u38 38),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7111,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4772 u8 8) u79 79),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1827 107),(R (R Z5368 u20 20) u29 29),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),Z6506,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,Z7506,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R Z7747 u64 64),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z4885 u8 8) u120 120),Z1160,Z1160⟩,⟨Z2082,(R (R Z5537 u29 29) u87 87),Z2082,Z2082⟩,⟨Z2856,Z6821,Z2856,Z2856⟩⟩,⟨⟨Z317,(R Z4043 u8 8),Z317,Z317⟩,⟨Z1394,(R Z5010 u29 29),Z1394,Z1394⟩,⟨(R u107 Z2276 107),(R Z5720 u29 29),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,(R Z6978 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R Z590 u16 16),(R Z4543 u29 29),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,(R (R Z5266 u29 29) u79 79),Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R Z5994 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3322,Z7155,Z3322,Z3322⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4792 u8 8) u20 20),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1869,(R Z5398 u20 20),Z1869,Z1869⟩,⟨Z2670,(R Z6590 u94 94),Z2670,Z2670⟩,⟨Z3555,(R Z7577 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R Z7784 u94 94),(R u65 Z127 65)⟩,⟨Z1239,(R (R Z4929 u38 38) u79 79),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5562 u38 38) u87 87) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2947,(R Z6851 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u80 Z387 80),(R Z4244 u79 79),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1419,(R Z5038 u120 120),Z1419,Z1419⟩,⟨(R u109 Z2316 109),(R (R Z5743 u29 29) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3137 109),(R (R Z7005 u70 70) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4608 u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u80 Z1671 80),(R (R Z5308 u79 79) u120 120),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2524 49),Z6154,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,Z7278,Z3376,Z3376⟩⟩,⟨⟨Z1028,(R (R Z4811 u8 8) u22 22),Z1028,Z1028⟩,⟨(R u109 Z1924 109),(R (R Z5446 u22 22) u38 38),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R Z6719 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3613,Z7635,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,Z7667,(R u1 Z12 1)⟩,⟨Z1077,(R (R (R Z4851 u8 8) u29 29) u38 38),Z1077,Z1077⟩,⟨Z2017,(R Z5470 u22 22),Z2017,Z2017⟩,⟨Z2778,(R Z6747 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z181,(R (R Z3983 u8 8) u79 79),(R Z7826 u64 64),Z181⟩,⟨(R u90 Z1337 90),(R Z4964 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2228 107),Z5673,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2990 90),(R Z6887 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4331 u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1459,(R (R Z5205 u20 20) u79 79),Z1459,Z1459⟩,⟨(R u109 Z2363 109),(R Z5775 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u94 94),Z7070,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4741 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,(R (R Z5352 u20 20) u29 29),Z1778,Z1778⟩,⟨(R u49 Z2576 49),Z6438,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R Z7473 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R Z7686 u64 64),(R u1 Z36 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4869 u8 8),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2048 u111 111),(R (R Z5521 u29 29) u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2810,(R Z6805 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4018 u8 8) u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1365,Z4996,Z1365,Z1365⟩,⟨(R u43 Z2248 43),Z5705,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z6952 u70 70),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u107 Z542 107),Z4485,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z5247 u29 29) u79 79),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R Z2482 u111 111),(R Z5829 u38 38),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u127 Z3291 127),(R Z7117 u64 64),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 Z926 90),(R (R (R Z4776 u8 8) u38 38) u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1837,(R Z5373 u20 20),Z1837,Z1837⟩,⟨Z2639,(R Z6534 u94 94),Z2639,Z2639⟩,⟨Z3517,(R Z7535 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3823,Z7757,(R Z87 u70 70)⟩,⟨Z1164,(R Z4891 u8 8),Z1164,Z1164⟩,⟨(R Z2096 u120 120),(R (R Z5543 u38 38) u87 87),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2865 u64 64),Z6825,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4065 u87 87),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1399,Z5015,Z1399,Z1399⟩,⟨(R u45 Z2297 45),(R (R Z5726 u29 29) u38 38),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3093,(R Z6984 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z596 80),Z4554,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1636,(R (R Z5277 u38 38) u79 79),Z1636,Z1636⟩,⟨(R u113 Z2511 113),(R Z6054 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z7166 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4797 u8 8) u20 20),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,(R (R Z5413 u20 20) u120 120),Z1878,Z1878⟩,⟨(R Z2677 u120 120),Z6634,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3572,(R Z7600 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R (R Z7790 u64 64) u94 94),Z141⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4938 u20 20) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2176,(R Z5579 u87 87),Z2176,Z2176⟩,⟨Z2960,Z6857,Z2960,Z2960⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4270 u20 20) u29 29),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5043 u120 120),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z5748 u29 29) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7010 u70 70),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4635 u38 38) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5317 u20 20) u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),Z6298,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3384,Z7404,Z3384,Z3384⟩⟩,⟨⟨Z1032,(R (R (R Z4818 u8 8) u38 38) u87 87),Z1032,Z1032⟩,⟨Z1939,(R Z5452 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R Z6724 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3617,Z7645,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R Z7672 u64 64),(R u65 Z21 65)⟩,⟨(R Z1090 u87 87),(R (R (R Z4855 u8 8) u29 29) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2022,(R (R Z5482 u22 22) u38 38),Z2022,Z2022⟩,⟨(R Z2782 u120 120),Z6779,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z188,(R (R Z3995 u8 8) u87 87),(R Z7836 u64 64),Z188⟩,⟨(R u90 Z1347 90),(R Z4970 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2233 107),(R (R Z5683 u38 38) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R Z6898 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4349 u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1505,(R (R (R Z5211 u22 22) u29 29) u79 79),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5783 u120 120),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3210 u94 94),Z7078,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4745 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R Z5357 u20 20),Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R Z6458 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,(R Z7482 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R Z7734 u94 94),(R u1 Z40 1)⟩,⟨Z1152,(R Z4874 u8 8),Z1152,Z1152⟩,⟨Z2057,(R Z5526 u87 87),Z2057,Z2057⟩,⟨Z2841,Z6810,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4027 u8 8),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1383,(R Z5002 u29 29),Z1383,Z1383⟩,⟨(R u43 Z2252 43),(R Z5711 u29 29),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3056,(R Z6967 u70 70),Z3056,Z3056⟩⟩,⟨⟨(R u107 Z558 107),(R Z4516 u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,(R (R Z5254 u79 79) u120 120),Z1578,Z1578⟩,⟨(R u49 Z2494 49),Z5854,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u127 Z3297 127),(R Z7136 u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4782 u8 8) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1849,(R Z5377 u20 20),Z1849,Z1849⟩,⟨(R Z2652 u20 20),Z6554,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3524,(R Z7551 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7772 u94 94),(R u1 Z92 1)⟩,⟨Z1168,(R Z4896 u8 8),Z1168,Z1168⟩,⟨(R Z2101 u120 120),(R Z5549 u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u49 Z2902 49),Z6831,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4084,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1404,Z5024,Z1404,Z1404⟩,⟨(R u45 Z2301 45),(R (R Z5730 u29 29) u38 38),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3099,(R Z6996 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u80 Z604 80),(R Z4560 u38 38),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5286 u38 38) u79 79),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6078 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z7231,Z3351,Z3351⟩⟩,⟨⟨Z1019,(R (R Z4803 u8 8) u22 22),Z1019,Z1019⟩,⟨Z1884,(R (R Z5421 u22 22) u87 87),Z1884,Z1884⟩,⟨Z2681,Z6690,Z2681,Z2681⟩,⟨Z3582,Z7606,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3863,(R (R Z7795 u64 64) u94 94),(R Z163 u8 8)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z4944 u20 20) u38 38),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2202,(R Z5657 u29 29),Z2202,Z2202⟩,⟨(R Z2971 u26 26),Z6863,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z406,(R Z4276 u20 20),Z406,Z406⟩,⟨(R u90 Z1442 90),Z5048,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5755,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3158,(R Z7019 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R Z746 u16 16),(R Z4679 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R (R (R Z5323 u20 20) u22 22) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z6354,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3412,Z7431,Z3412,Z3412⟩⟩,⟨⟨Z1037,(R (R Z4824 u8 8) u87 87),Z1037,Z1037⟩,⟨Z1980,(R (R Z5457 u22 22) u29 29),Z1980,Z1980⟩,⟨Z2731,(R Z6729 u70 70),Z2731,Z2731⟩,⟨Z3632,(R Z7651 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7676,(R u65 Z26 65)⟩,⟨Z1122,(R (R Z4860 u8 8) u38 38),Z1122,Z1122⟩,⟨Z2032,(R Z5494 u22 22),Z2032,Z2032⟩,⟨(R Z2786 u120 120),Z6786,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z192,(R (R Z4005 u8 8) u29 29),Z7843,Z192⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4974 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2240 107),(R Z5689 u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3021 u63 63),(R (R Z6937 u70 70) u94 94),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4359 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1510,(R (R Z5216 u22 22) u79 79),Z1510,Z1510⟩,⟨(R Z2457 u16 16),(R (R Z5792 u38 38) u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 Z3246 127),Z7087,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4749 u8 8),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u43 Z1801 43),(R (R Z5364 u20 20) u29 29),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),Z6478,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,(R Z7500 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7738 u94 94),(R u1 Z44 1)⟩,⟨Z1156,(R (R (R Z4879 u8 8) u38 38) u120 120),Z1156,Z1156⟩,⟨Z2076,(R (R Z5532 u29 29) u87 87),Z2076,Z2076⟩,⟨Z2847,Z6816,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R (R Z4036 u8 8) u120 120),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1388,(R Z5006 u29 29),Z1388,Z1388⟩,⟨(R u107 Z2272 107),(R Z5715 u29 29),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),(R (R Z6973 u70 70) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z579,(R Z4528 u29 29),Z579,Z579⟩,⟨(R u127 Z1602 127),(R (R Z5262 u29 29) u79 79),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2499 49),Z5915,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3318,(R (R Z7144 u64 64) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z962,(R (R (R Z4788 u8 8) u20 20) u29 29),Z962,Z962⟩,⟨Z1858,(R Z5387 u20 20),Z1858,Z1858⟩,⟨Z2663,(R Z6574 u94 94),Z2663,Z2663⟩,⟨Z3547,(R Z7569 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3845,(R Z7778 u94 94),(R u65 Z117 65)⟩,⟨(R (R Z1223 u20 20) u22 22),(R (R Z4921 u20 20) u79 79),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5556 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2930 113),(R Z6847 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4212 u29 29) u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1410,(R Z5033 u38 38),Z1410,Z1410⟩,⟨(R u45 Z2311 45),(R Z5738 u29 29),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3103,(R (R Z7001 u70 70) u94 94),Z3103,Z3103⟩⟩,⟨⟨Z615,Z4581,Z615,Z615⟩,⟨Z1660,(R (R Z5290 u38 38) u79 79),Z1660,Z1660⟩,⟨(R u113 Z2519 113),Z6118,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7259 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z1024,(R (R Z4807 u8 8) u22 22),Z1024,Z1024⟩,⟨Z1888,(R (R (R Z5427 u22 22) u87 87) u120 120),Z1888,Z1888⟩,⟨(R u49 Z2699 49),(R Z6713 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3601,Z7613,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3875,Z7800,(R (R Z167 u8 8) u20 20)⟩,⟨(R u90 Z1283 90),(R Z4949 u20 20),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2212 43),(R Z5661 u29 29),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2976 90),Z6871,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1448,(R (R (R Z5194 u20 20) u79 79) u87 87),Z1448,Z1448⟩,⟨(R u45 Z2335 45),(R Z5763 u38 38),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R Z7024 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4700,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1755,(R (R (R Z5329 u20 20) u29 29) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6386,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,(R Z7457 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z1041,(R (R Z4841 u8 8) u38 38),Z1041,Z1041⟩,⟨Z1990,(R (R Z5461 u22 22) u29 29),Z1990,Z1990⟩,⟨(R Z2756 u22 22),Z6735,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3639,(R Z7655 u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7661,(R u1 Z8 1)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4847 u8 8),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R Z1995 u70 70),(R Z5467 u22 22),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2769,Z6742,Z2769,Z2769⟩⟩,⟨⟨Z177,(R Z3895 u8 8),(R Z7817 u64 64),Z177⟩,⟨Z1306,(R Z4959 u22 22),Z1306,Z1306⟩,⟨(R u43 Z2224 43),Z5669,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2987 90),Z6878,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4328 u22 22) u29 29),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1453 90),(R (R (R Z5200 u20 20) u38 38) u79 79),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2360 109),Z5769,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,(R (R Z7035 u64 64) u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4737 u8 8) u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1772,(R (R Z5335 u20 20) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z6422,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3437,(R Z7467 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R Z7681 u64 64),(R u65 Z32 65)⟩,⟨(R Z1143 u94 94),(R Z4865 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2044 u111 111),(R (R Z5503 u22 22) u120 120),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2794,Z6794,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z206 1),(R Z4012 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z4992,Z1360,Z1360⟩,⟨(R u43 Z2245 43),Z5696,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z6943 u70 70),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4469 u29 29),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1517 u94 94),(R (R Z5226 u79 79) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u80 Z2479 80),(R (R Z5824 u38 38) u120 120),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7112,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨Z921,(R (R (R Z4773 u8 8) u29 29) u79 79),Z921,Z921⟩,⟨(R u107 Z1828 107),(R (R (R Z5369 u20 20) u29 29) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z6518,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,(R Z7511 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7753 u64 64),(R u65 Z69 65)⟩,⟨Z1161,(R Z4887 u8 8),Z1161,Z1161⟩,⟨Z2086,(R (R (R Z5538 u29 29) u87 87) u120 120),Z2086,Z2086⟩,⟨Z2859,Z6822,Z2859,Z2859⟩⟩,⟨⟨Z318,(R Z4056 u79 79),Z318,Z318⟩,⟨Z1395,Z5012,Z1395,Z1395⟩,⟨(R u107 Z2277 107),(R (R Z5721 u29 29) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3090,(R Z6979 u70 70),Z3090,Z3090⟩⟩,⟨⟨(R Z591 u16 16),(R Z4544 u29 29),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1626,(R Z5268 u79 79),Z1626,Z1626⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,(R Z7157 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4794 u8 8) u20 20),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1875,(R (R Z5404 u20 20) u120 120),Z1875,Z1875⟩,⟨Z2674,(R Z6594 u94 94),Z2674,Z2674⟩,⟨Z3557,Z7580,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R (R Z7786 u64 64) u94 94),(R u65 Z128 65)⟩,⟨Z1241,(R Z4932 u79 79),Z1241,Z1241⟩,⟨Z2155,(R (R Z5564 u38 38) u87 87),Z2155,Z2155⟩,⟨Z2952,(R Z6852 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4254 u20 20) u22 22),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1420,Z5039,Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R Z5744 u29 29),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3139 109),(R (R Z7006 u70 70) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4616,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1673 u94 94),(R (R (R Z5313 u20 20) u22 22) u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2525 49),(R Z6166 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,Z7280,Z3378,Z3378⟩⟩,⟨⟨Z1029,(R (R (R Z4815 u8 8) u29 29) u87 87),Z1029,Z1029⟩,⟨(R u109 Z1925 109),(R Z5448 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R Z6721 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3614,Z7636,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7668,(R u1 Z18 1)⟩,⟨Z1078,(R (R Z4852 u8 8) u29 29),Z1078,Z1078⟩,⟨Z2018,(R Z5471 u22 22),Z2018,Z2018⟩,⟨Z2779,Z6751,Z2779,Z2779⟩⟩,⟨⟨Z183,(R (R Z3984 u8 8) u79 79),(R Z7831 u64 64),Z183⟩,⟨(R u90 Z1341 90),(R Z4967 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2229 107),Z5675,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2991 90),(R Z6889 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4332 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1464,(R (R Z5206 u20 20) u79 79),Z1464,Z1464⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5776,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3207 u94 94),Z7074,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4742 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R Z5353 u20 20),Z1779,Z1779⟩,⟨(R u49 Z2578 49),Z6442,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,Z7475,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R (R Z7704 u64 64) u94 94),(R u1 Z37 1)⟩,⟨Z1149,(R Z4871 u8 8),Z1149,Z1149⟩,⟨Z2049,(R Z5523 u87 87),Z2049,Z2049⟩,⟨(R u127 Z2827 127),Z6806,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4019 u8 8) u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1367,(R Z4998 u120 120),Z1367,Z1367⟩,⟨(R u43 Z2249 43),(R Z5708 u29 29),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),(R Z6955 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4513 u29 29),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5249 u79 79),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2490 49),(R Z5830 u38 38),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 Z3293 127),Z7120,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4778 u8 8) u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1841,(R (R Z5374 u20 20) u38 38),Z1841,Z1841⟩,⟨Z2645,Z6542,Z2645,Z2645⟩,⟨Z3519,(R (R Z7538 u64 64) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R Z7758 u64 64),Z88⟩,⟨Z1165,(R Z4892 u8 8),Z1165,Z1165⟩,⟨(R Z2098 u120 120),(R Z5545 u87 87),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2866 u64 64),Z6826,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4078 u29 29),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1400,Z5019,Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R (R Z5727 u29 29) u38 38),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3095,(R (R Z6992 u70 70) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u80 Z597 80),Z4556,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5278 u79 79),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6058 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,Z7167,Z3327,Z3327⟩⟩,⟨⟨Z1016,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1016,Z1016⟩,⟨Z1879,(R Z5415 u20 20),Z1879,Z1879⟩,⟨Z2678,Z6646,Z2678,Z2678⟩,⟨Z3575,(R Z7601 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z150,Z3860,(R Z7791 u94 94),Z150⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4940 u20 20),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2177,(R Z5653 u29 29),Z2177,Z2177⟩,⟨Z2963,Z6858,Z2963,Z2963⟩⟩,⟨⟨Z398,(R (R Z4271 u20 20) u29 29),Z398,Z398⟩,⟨(R (R Z1435 u20 20) u26 26),Z5044,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 Z2325 109),(R Z5750 u29 29),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7011 u70 70),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4636 u38 38) u120 120),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5319 u20 20) u22 22) u38 38),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6302,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,Z7405,Z3385,Z3385⟩⟩,⟨⟨Z1033,(R (R Z4820 u8 8) u87 87),Z1033,Z1033⟩,⟨Z1970,(R (R Z5454 u22 22) u29 29),Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R Z6725 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3618,Z7646,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7673,(R u65 Z23 65)⟩,⟨(R Z1091 u87 87),(R (R Z4856 u8 8) u29 29),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2025,(R (R Z5483 u22 22) u38 38),Z2025,Z2025⟩,⟨(R Z2783 u120 120),Z6781,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z189,(R (R Z3996 u8 8) u87 87),Z7837,Z189⟩,⟨(R u90 Z1348 90),(R (R Z4971 u38 38) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2234 107),(R Z5684 u38 38),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3009 43),(R (R Z6916 u64 64) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4351 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1506,(R (R Z5212 u22 22) u79 79),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5784 u120 120),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 Z3239 127),Z7079,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4746 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z5358 u20 20),Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z6466,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,Z7483,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R Z7735 u94 94),(R u1 Z41 1)⟩,⟨Z1153,(R (R Z4876 u8 8) u38 38),Z1153,Z1153⟩,⟨Z2066,(R (R Z5528 u87 87) u120 120),Z2066,Z2066⟩,⟨Z2843,Z6811,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4031 u8 8),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1384,(R Z5003 u29 29),Z1384,Z1384⟩,⟨(R u107 Z2269 107),(R Z5712 u29 29),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3067,(R Z6969 u70 70),Z3067,Z3067⟩⟩,⟨⟨(R Z559 u79 79),(R Z4518 u29 29),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1580,(R (R Z5258 u29 29) u79 79),Z1580,Z1580⟩,⟨(R u49 Z2495 49),(R Z5863 u120 120),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3302,(R Z7138 u94 94),Z3302,Z3302⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4784 u8 8) u20 20) u22 22),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1850,(R (R Z5378 u20 20) u120 120),Z1850,Z1850⟩,⟨(R Z2653 u20 20),Z6558,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3525,(R Z7556 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R (R Z7775 u64 64) u94 94),(R u1 Z100 1)⟩,⟨Z1201,(R (R Z4898 u8 8) u120 120),Z1201,Z1201⟩,⟨Z2102,(R (R Z5551 u38 38) u87 87),Z2102,Z2102⟩,⟨Z2916,Z6833,Z2916,Z2916⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4191 u20 20) u79 79),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1407,Z5026,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R Z5733 u29 29),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3100,(R Z6997 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z608 80),Z4566,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1656,(R (R Z5287 u38 38) u79 79),Z1656,Z1656⟩,⟨(R u113 Z2516 113),(R Z6082 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,Z7232,Z3352,Z3352⟩⟩,⟨⟨Z1021,(R (R Z4804 u8 8) u22 22),Z1021,Z1021⟩,⟨Z1885,(R (R (R Z5423 u22 22) u38 38) u87 87),Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z6694,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3585,Z7607,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3866,(R (R Z7796 u64 64) u94 94),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1278 u26 26),(R Z4945 u20 20),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2203,(R Z5658 u29 29),Z2203,Z2203⟩,⟨(R Z2972 u26 26),Z6866,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4283 u20 20) u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1443 90),(R Z5051 u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2329,Z5756,Z2329,Z2329⟩,⟨Z3176,(R Z7020 u70 70),Z3176,Z3176⟩⟩,⟨⟨(R Z747 u16 16),(R Z4680 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1745,(R (R Z5324 u20 20) u22 22),Z1745,Z1745⟩,⟨(R u113 Z2549 113),Z6362,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3413,(R Z7433 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z1038,(R (R Z4838 u8 8) u29 29),Z1038,Z1038⟩,⟨Z1981,(R (R Z5458 u22 22) u29 29),Z1981,Z1981⟩,⟨Z2734,(R (R Z6730 u64 64) u70 70),Z2734,Z2734⟩,⟨Z3633,(R Z7652 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7677 u64 64),(R u65 Z27 65)⟩,⟨Z1125,(R Z4861 u8 8),Z1125,Z1125⟩,⟨Z2035,(R (R Z5495 u22 22) u120 120),Z2035,Z2035⟩,⟨Z2787,Z6787,Z2787,Z2787⟩⟩,⟨⟨Z193,(R (R Z4006 u8 8) u29 29),(R Z7847 u64 64),Z193⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4975 u87 87) u120 120),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5690,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3028 107),(R Z6939 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4373 u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1513 u94 94),(R (R Z5217 u22 22) u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5793 u38 38),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 Z3250 127),(R Z7094 u64 64),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z4768 u8 8) u20 20) u79 79),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u107 Z1815 107),(R (R (R Z5365 u20 20) u29 29) u38 38),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),Z6486,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,(R Z7503 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R (R Z7740 u64 64) u94 94),(R u1 Z45 1)⟩,⟨Z1157,(R (R Z4880 u8 8) u38 38),Z1157,Z1157⟩,⟨Z2077,(R (R Z5533 u29 29) u87 87),Z2077,Z2077⟩,⟨Z2850,(R Z6817 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R (R (R (R Z273 u8 8) u14 14) u22 22) u38 38),(R Z4039 u8 8),(R (R (R (R Z273 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z273 u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1391,(R Z5007 u29 29),Z1391,Z1391⟩,⟨(R u107 Z2273 107),(R (R Z5717 u29 29) u38 38),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R Z6975 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4534 u29 29),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u127 Z1605 127),(R (R Z5263 u29 29) u79 79),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2500 49),Z5978,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3319,Z7145,Z3319,Z3319⟩⟩,⟨⟨Z970,(R (R Z4789 u8 8) u20 20),Z970,Z970⟩,⟨Z1862,(R (R Z5392 u20 20) u38 38),Z1862,Z1862⟩,⟨Z2664,(R Z6578 u94 94),Z2664,Z2664⟩,⟨Z3550,Z7571,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R (R Z7781 u64 64) u94 94),(R u65 Z118 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u22 22),(R (R Z4922 u22 22) u79 79),(R (R (R Z1224 u8 8) u20 20) u22 22),(R (R (R Z1224 u8 8) u20 20) u22 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5559 u38 38) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),(R Z6848 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4220 u79 79),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1411,(R Z5034 u38 38),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R (R Z5739 u29 29) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3104,(R (R Z7002 u70 70) u94 94),Z3104,Z3104⟩⟩,⟨⟨Z618,Z4583,Z618,Z618⟩,⟨(R u80 Z1668 80),(R (R Z5299 u79 79) u120 120),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2521 113),Z6126,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,(R Z7261 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z1025,(R (R Z4808 u8 8) u22 22),Z1025,Z1025⟩,⟨Z1889,(R (R Z5429 u22 22) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2700 49),(R Z6714 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3602,Z7618,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z173,Z3876,(R Z7802 u64 64),Z173⟩,⟨(R u90 Z1284 90),(R Z4954 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2213 43),(R Z5664 u38 38),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2979 90),Z6872,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z455,(R (R Z4315 u22 22) u87 87),Z455,Z455⟩,⟨Z1449,(R (R Z5196 u20 20) u79 79),Z1449,Z1449⟩,⟨(R u109 Z2356 109),(R (R Z5764 u38 38) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3182 u64 64),(R Z7025 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4712 u120 120),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R Z1756 u38 38),(R (R Z5330 u20 20) u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2553 113),Z6402,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3420,(R (R Z7460 u64 64) u94 94),Z3420,Z3420⟩⟩,⟨⟨Z1042,(R Z4843 u8 8),Z1042,Z1042⟩,⟨(R Z1991 u70 70),(R (R Z5462 u22 22) u29 29),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R Z2757 u22 22) u38 38),Z6736,(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩,⟨Z3641,(R Z7656 u94 94),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,Z7662,(R u1 Z9 1)⟩,⟨(R Z1068 u29 29),(R (R Z4849 u8 8) u29 29),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1996,(R Z5468 u22 22),Z1996,Z1996⟩,⟨Z2770,Z6744,Z2770,Z2770⟩⟩,⟨⟨Z179,(R Z3975 u8 8),Z7820,Z179⟩,⟨(R u90 Z1335 90),(R Z4960 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2225 43),Z5670,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2988 90),(R Z6882 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4329 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1454 90),(R (R Z5203 u20 20) u79 79),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2361 109),(R Z5770 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3198,(R Z7052 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z820 80),(R Z4739 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1774,(R (R (R Z5336 u20 20) u87 87) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z6430,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3439,Z7468,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z7682,(R u65 Z34 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4866 u8 8),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z2046 u111 111),(R (R Z5504 u22 22) u120 120),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2797,Z6798,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z231 65),(R Z4015 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1361,(R Z4994 u38 38),Z1361,Z1361⟩,⟨(R u43 Z2246 43),(R Z5698 u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R (R Z6950 u70 70) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4471 u29 29),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R Z5227 u38 38) u79 79) u87 87),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u80 Z2480 80),(R Z5826 u38 38),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7113,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4774 u8 8) u79 79),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1830 107),(R (R Z5370 u20 20) u29 29),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,Z6522,Z2626,Z2626⟩,⟨Z3505,(R Z7513 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,Z7754,(R u65 Z70 65)⟩,⟨Z1162,(R Z4889 u8 8),Z1162,Z1162⟩,⟨Z2088,(R (R Z5539 u29 29) u87 87),Z2088,Z2088⟩,⟨(R Z2861 u64 64),Z6823,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z320,(R Z4062 u22 22),Z320,Z320⟩,⟨Z1397,(R Z5013 u38 38),Z1397,Z1397⟩,⟨(R u107 Z2278 107),(R Z5722 u29 29),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3091,(R (R Z6981 u64 64) u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u80 Z592 80),(R Z4545 u29 29),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1627,(R (R Z5269 u38 38) u79 79),Z1627,Z1627⟩,⟨(R u113 Z2508 113),(R Z6046 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,(R Z7162 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4795 u8 8) u20 20) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1876,(R (R Z5408 u20 20) u120 120),Z1876,Z1876⟩,⟨(R Z2675 u120 120),(R (R Z6598 u64 64) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3559,Z7589,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3857,(R Z7787 u94 94),(R u65 Z130 65)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z4933 u79 79) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2172,(R Z5567 u87 87),Z2172,Z2172⟩,⟨Z2957,(R (R Z6855 u64 64) u94 94),Z2957,Z2957⟩⟩,⟨⟨Z389,(R Z4268 u20 20),Z389,Z389⟩,⟨Z1423,Z5040,Z1423,Z1423⟩,⟨(R u109 Z2322 109),(R Z5745 u29 29),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3141 109),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4624 u38 38),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5315 u20 20) u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z6182,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,Z7281,Z3380,Z3380⟩⟩,⟨⟨Z1030,(R (R Z4816 u8 8) u87 87),Z1030,Z1030⟩,⟨(R u109 Z1930 109),(R Z5449 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3615,Z7637,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7669,(R u65 Z19 65)⟩,⟨Z1088,(R (R Z4853 u8 8) u29 29),Z1088,Z1088⟩,⟨Z2020,(R Z5478 u22 22),Z2020,Z2020⟩,⟨Z2780,Z6752,Z2780,Z2780⟩⟩,⟨⟨Z186,(R (R Z3990 u8 8) u22 22),Z7833,Z186⟩,⟨(R u90 Z1342 90),(R (R Z4968 u29 29) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2230 107),Z5678,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2992 90),(R Z6891 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4337 u22 22) u38 38),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1503,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1503,Z1503⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5777,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3208 u94 94),Z7075,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4743 u8 8) u38 38),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R (R Z5355 u20 20) u38 38),Z1780,Z1780⟩,⟨(R u49 Z2579 49),Z6450,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,Z7476,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7709,(R u1 Z38 1)⟩,⟨Z1150,(R (R Z4872 u8 8) u120 120),Z1150,Z1150⟩,⟨Z2054,(R (R Z5524 u38 38) u87 87),Z2054,Z2054⟩,⟨(R u127 Z2830 127),Z6808,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4023 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z4999,Z1381,Z1381⟩,⟨(R u43 Z2250 43),(R (R Z5709 u29 29) u38 38),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R (R Z6958 u64 64) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z548 107),(R Z4514 u29 29),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1572,(R (R Z5250 u38 38) u79 79),Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R (R Z5832 u38 38) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 Z3294 127),(R Z7128 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z932,(R (R (R Z4780 u8 8) u79 79) u120 120),Z932,Z932⟩,⟨Z1843,(R Z5375 u20 20),Z1843,Z1843⟩,⟨(R Z2650 u20 20),Z6546,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3521,Z7543,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,Z7759,(R u1 Z89 1)⟩,⟨Z1166,(R (R Z4894 u8 8) u120 120),Z1166,Z1166⟩,⟨(R Z2099 u120 120),(R (R Z5547 u87 87) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2893,Z6827,Z2893,Z2893⟩⟩,⟨⟨Z330,(R Z4080 u29 29),Z330,Z330⟩,⟨Z1401,(R Z5021 u38 38),Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R (R (R Z5728 u29 29) u38 38) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3096,(R Z6993 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z602 80),(R Z4557 u38 38),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5280 u79 79),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6062 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7171 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1017,(R (R Z4801 u8 8) u22 22),Z1017,Z1017⟩,⟨Z1880,(R (R Z5419 u22 22) u87 87),Z1880,Z1880⟩,⟨(R Z2679 u120 120),Z6674,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3578,(R (R Z7604 u64 64) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z156,Z3861,(R Z7792 u94 94),Z156⟩,⟨Z1254,(R (R Z4941 u20 20) u29 29),Z1254,Z1254⟩,⟨Z2178,(R Z5654 u29 29),Z2178,Z2178⟩,⟨(R Z2968 u26 26),Z6860,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4272 u20 20) u29 29),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u90 Z1440 90),Z5045,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2326 109),(R Z5753 u38 38),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3150 109),(R (R Z7015 u64 64) u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4640 u38 38),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5321 u20 20) u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z6326,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3388,Z7427,Z3388,Z3388⟩⟩,⟨⟨Z1034,(R (R (R Z4822 u8 8) u87 87) u120 120),Z1034,Z1034⟩,⟨Z1972,(R (R Z5455 u22 22) u29 29),Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R Z6727 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3619,Z7647,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7674,(R u65 Z24 65)⟩,⟨Z1093,(R (R Z4857 u8 8) u29 29),Z1093,Z1093⟩,⟨Z2026,(R (R (R Z5484 u22 22) u38 38) u120 120),Z2026,Z2026⟩,⟨(R Z2784 u120 120),(R Z6784 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z190,(R Z4003 u8 8),(R Z7839 u64 64),Z190⟩,⟨(R u90 Z1349 90),(R Z4972 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2238 107),(R Z5685 u38 38),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3015 43),(R Z6932 u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4355 u22 22) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1507,(R (R Z5213 u22 22) u79 79),Z1507,Z1507⟩,⟨Z2435,(R Z5790 u38 38),Z2435,Z2435⟩,⟨(R u127 Z3241 127),(R Z7081 u64 64),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4747 u8 8) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5360 u20 20),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z6470,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R Z7492 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R Z7736 u94 94),(R u1 Z42 1)⟩,⟨Z1154,(R (R Z4877 u8 8) u38 38),Z1154,Z1154⟩,⟨(R (R Z2071 u8 8) u38 38),(R Z5529 u87 87),(R (R Z2071 u8 8) u38 38),(R (R Z2071 u8 8) u38 38)⟩,⟨Z2844,Z6812,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4032 u8 8),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1385,(R (R Z5004 u29 29) u38 38),Z1385,Z1385⟩,⟨(R u107 Z2270 107),(R (R Z5713 u29 29) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R (R Z6970 u64 64) u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z565,(R Z4520 u29 29),Z565,Z565⟩,⟨Z1589,(R (R Z5259 u29 29) u79 79),Z1589,Z1589⟩,⟨(R u49 Z2496 49),(R Z5864 u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3316 u120 120),(R Z7140 u94 94),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4785 u8 8) u20 20) u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1853,(R Z5379 u20 20),Z1853,Z1853⟩,⟨(R Z2654 u20 20),Z6562,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3545,(R Z7560 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7776 u94 94),(R u65 Z115 65)⟩,⟨Z1210,(R (R Z4899 u8 8) u120 120),Z1210,Z1210⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5552 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),Z6840,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4192 u20 20) u79 79),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1408,(R Z5030 u38 38),Z1408,Z1408⟩,⟨(R u45 Z2308 45),(R (R Z5734 u29 29) u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3101,(R Z6998 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u80 Z609 80),Z4568,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u80 Z1657 80),(R (R (R Z5288 u38 38) u79 79) u120 120),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2517 113),(R Z6094 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z7233,Z3353,Z3353⟩⟩,⟨⟨Z1022,(R (R (R Z4805 u8 8) u22 22) u38 38),Z1022,Z1022⟩,⟨Z1886,(R (R Z5425 u22 22) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R Z6698 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3598,(R Z7611 u64 64),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3868,Z7797,(R Z165 u20 20)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4947 u20 20),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2204,(R (R Z5659 u29 29) u120 120),Z2204,Z2204⟩,⟨Z2973,Z6869,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4284 u20 20) u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1444,(R Z5052 u120 120),Z1444,Z1444⟩,⟨(R u45 Z2330 45),Z5759,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),(R (R Z7021 u64 64) u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4688,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1746,(R (R Z5325 u20 20) u22 22),Z1746,Z1746⟩,⟨(R u113 Z2550 113),(R Z6366 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3415,Z7447,Z3415,Z3415⟩⟩,⟨⟨Z1039,(R Z4839 u8 8),Z1039,Z1039⟩,⟨Z1983,(R (R Z5459 u22 22) u29 29),Z1983,Z1983⟩,⟨Z2736,Z6733,Z2736,Z2736⟩,⟨Z3635,(R Z7653 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,Z7678,(R u65 Z28 65)⟩,⟨Z1128,(R Z4862 u8 8),Z1128,Z1128⟩,⟨Z2038,(R (R Z5499 u22 22) u120 120),Z2038,Z2038⟩,⟨Z2790,Z6789,Z2790,Z2790⟩⟩,⟨⟨Z194,(R (R Z4007 u8 8) u29 29),(R Z7848 u64 64),Z194⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4976 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2242,Z5691,Z2242,Z2242⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z6940 u70 70),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4379 u29 29) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1514 u94 94),(R (R (R Z5218 u22 22) u79 79) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5797,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 Z3252 127),(R Z7098 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R (R Z4769 u8 8) u22 22) u79 79),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1818 107),(R (R Z5366 u20 20) u29 29),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z6490 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,Z7504,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,Z7742,(R u65 Z63 65)⟩,⟨Z1158,(R (R Z4881 u8 8) u38 38),Z1158,Z1158⟩,⟨Z2079,(R (R (R Z5534 u29 29) u38 38) u87 87),Z2079,Z2079⟩,⟨Z2852,Z6818,Z2852,Z2852⟩⟩,⟨⟨Z300,(R Z4040 u8 8),Z300,Z300⟩,⟨Z1392,(R (R Z5008 u29 29) u120 120),Z1392,Z1392⟩,⟨(R u107 Z2274 107),(R Z5718 u29 29),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R Z6976 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4536 u29 29),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u127 Z1611 127),(R (R (R Z5264 u29 29) u79 79) u120 120),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2502 49),Z5982,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩,⟨⟨Z971,(R (R Z4790 u8 8) u20 20),Z971,Z971⟩,⟨Z1863,(R (R Z5394 u20 20) u38 38),Z1863,Z1863⟩,⟨Z2668,(R Z6582 u94 94),Z2668,Z2668⟩,⟨Z3551,Z7572,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3848,(R Z7782 u94 94),(R u65 Z125 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u22 22),(R (R Z4926 u29 29) u79 79),(R (R (R Z1227 u8 8) u20 20) u22 22),(R (R (R Z1227 u8 8) u20 20) u22 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5560 u38 38) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,(R Z6849 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z385,(R (R Z4224 u38 38) u79 79),Z385,Z385⟩,⟨Z1412,Z5036,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z5740 u29 29),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R (R Z7003 u70 70) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z631 45),Z4584,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1669,(R (R Z5303 u79 79) u120 120),Z1669,Z1669⟩,⟨Z2522,(R Z6134 u94 94),Z2522,Z2522⟩,⟨Z3373,(R (R Z7264 u64 64) u94 94),Z3373,Z3373⟩⟩,⟨⟨Z1026,(R (R (R Z4809 u8 8) u22 22) u120 120),Z1026,Z1026⟩,⟨Z1890,(R (R Z5443 u22 22) u29 29),Z1890,Z1890⟩,⟨Z2705,(R Z6716 u70 70),Z2705,Z2705⟩,⟨Z3603,(R Z7622 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z174,Z3878,Z7803,Z174⟩,⟨(R u90 Z1286 90),(R (R Z4955 u22 22) u29 29),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2214 43),Z5665,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2982 90),(R Z6873 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z459,(R (R Z4325 u22 22) u29 29),Z459,Z459⟩,⟨(R u90 Z1450 90),(R (R (R Z5197 u20 20) u29 29) u79 79),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2357 109),(R Z5765 u38 38),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3184 u64 64),(R (R Z7026 u64 64) u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4716 u120 120),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1768,(R (R Z5331 u20 20) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z6406,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3432,Z7461,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1063 u22 22) u29 29),(R Z4844 u8 8),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨(R Z1992 u70 70),(R Z5464 u22 22),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2759 u22 22) u38 38),(R Z6739 u94 94),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩,⟨Z3654,(R Z7657 u94 94),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30465 ok30465)
