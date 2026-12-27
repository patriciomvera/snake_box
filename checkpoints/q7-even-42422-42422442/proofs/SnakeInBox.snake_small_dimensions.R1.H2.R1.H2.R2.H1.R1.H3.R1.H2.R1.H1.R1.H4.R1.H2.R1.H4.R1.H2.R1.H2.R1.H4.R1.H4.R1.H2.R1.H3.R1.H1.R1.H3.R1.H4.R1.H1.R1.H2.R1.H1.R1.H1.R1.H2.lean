import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 352291) (lf 7084360459103108497438) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1044957720237375526) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 8781397866791225835556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 92919001325703) (lf 1144021519816441908) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342130965958639626) (lf 7600923348458071916596) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1744981) (lf 129757338239032) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 8560172060188781084734) (lf 16443547829) (lf 16443547829))) (node (node (lf 113810124972175) (lf 11543969816) (lf 113810124972175) (lf 113810124972175)) (node (lf 99517749035156) (lf 140751649439752) (lf 99517749035156) (lf 99517749035156)) (node (lf 16980386013) (lf 747672308692598792) (lf 16980386013) (lf 16980386013)) (lf 9445881521099197104318)) (node (node (lf 10671562903) (lf 116560312827956) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 1004407180440879124) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 1098959680723943444) (lf 16577847527) (lf 16577847527)) (lf 3260715))) (node (node (node (lf 873778601320824964) (lf 878288798419763216) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1026919682631073957) (lf 6715425583125804515368) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 130305886871749) (lf 1004407181917274154) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 9002866882067200196644) (lf 16040943823) (lf 16040943823))) (node (node (lf 7379454317793767399558) (lf 1080980471888609364) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819193999) (lf 9298077853035035983936) (lf 12819193999) (lf 12819193999)) (node (lf 778263) (lf 1099000917376532542) (lf 778263) (lf 778263)) (lf 17114783975)) (node (node (lf 3288473615) (lf 9297915701458217795608) (lf 3288473615) (lf 3288473615)) (node (lf 105015642742935) (lf 950363984375562252) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958095008) (lf 855758700152291336) (lf 123709958095008) (lf 123709958095008)) (lf 141304224686273)) (node (node (lf 88520954929301) (lf 113262583201856) (lf 88520954929301) (lf 88520954929301)) (node (lf 140750441922720) (lf 14161281072) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175145189) (lf 140748629737510) (lf 16175145189) (lf 16175145189)) (lf 3277113))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981128999046) (lf 7600959370658021179432) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532684431) (lf 14965735472) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 1098971775351849002) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 113259361976336) (lf 1155085) (lf 1155085)) (node (lf 1369129474381381648) (lf 9298113889528636407886) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6510288969) (lf 1071986468652433516) (lf 6510288969) (lf 6510288969)) (lf 17114833147)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 950349690858405902) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925315) (lf 87970325921804) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 10551960982613777399822) (lf 131955086458956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 950352990869733412) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 17181179952) (lf 15906726091) (lf 15906726091)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 9372080988917983051816) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510190665) (lf 1004407182454145074) (lf 6510190665) (lf 6510190665)) (node (lf 9224480056519836713138) (lf 855781789896474674) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891648401546) (lf 1144008873016803344) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133053122240658) (lf 116007603929096) (lf 133053122240658) (lf 133053122240658)) (node (lf 1728715) (lf 747685508200841224) (lf 1728715) (lf 1728715)) (lf 1153060609606975708)) (node (node (lf 117108257235091) (lf 12081004596) (lf 117108257235091) (lf 117108257235091)) (node (lf 173731159212084) (lf 1071979316391034894) (lf 173731159212084) (lf 173731159212084)) (node (lf 16443613413) (lf 1153025967741452302) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 123705863954585) (lf 139654889193596) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893165191) (lf 1071979317867429924) (lf 13893165191) (lf 13893165191)) (node (lf 139104127639757) (lf 1062953976402378814) (lf 139104127639757) (lf 139104127639757)) (lf 3342691)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 10773348927599102173218) (lf 9371765731446508404766) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15772262603) (lf 1071979318001647654) (lf 15772262603) (lf 15772262603)) (node (lf 13503584177088541573222) (lf 1044925280483147812) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 92918464454789) (lf 1135014320695902262) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 9298059832039456702516) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 134155384815672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 1153051259730493502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13892706443) (lf 109961363914776) (lf 13892706443) (lf 13892706443)) (node (lf 134152566636692) (lf 1004384090159480844) (lf 134152566636692) (lf 134152566636692)) (node (lf 1135030266232471756) (lf 1153012773199069192) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304359002353)) (node (node (lf 12282159251) (lf 139650057355316) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833759) (lf 1044957719029415956) (lf 140200551833759) (lf 140200551833759)) (node (lf 15503777959) (lf 765702107344224292) (lf 15503777959) (lf 15503777959)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 918841536031588368) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7084369471799921393704) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 1044957720505810986) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762366017742) (lf 140748628820006) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2885787659) (lf 1135039060579942512) (lf 2885787659) (lf 2885787659)) (node (lf 16040583335) (lf 9298113881832055013440) (lf 16040583335) (lf 16040583335)) (node (lf 2023635) (lf 1062972120760156228) (lf 2023635) (lf 2023635)) (lf 16577896681)) (node (node (lf 3288473609) (lf 9298023787849274884120) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161174) (lf 1044951121422778380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876645) (lf 7231979435594699227144) (lf 876645) (lf 876645)) (lf 17248821441)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 14161281080) (lf 581699) (lf 581699)) (node (lf 15638241449) (lf 855777398426681386) (lf 15638241449) (lf 15638241449)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 1597612) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 8855355982071061905448) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 127557509644336) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 107756703383600) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1207006482650996746) (lf 138548129792016) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11216124835161333628944) (lf 1004379691844468744) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1007709) (lf 140753462091886) (lf 1007709) (lf 1007709)) (lf 17114816747)) (node (node (lf 10403111059) (lf 11544100904) (lf 10403111059) (lf 10403111059)) (node (lf 11511056563710617616408) (lf 1004396184921784334) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 7315726437) (lf 76969572433932) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 88521357615247) (lf 123159127523406) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172896167502018) (lf 1004400584444756004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943787) (lf 1044932980823097394) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 878301993499017246) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 1144014372453990454) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510190609) (lf 1044957721042681906) (lf 6510190609) (lf 6510190609)) (node (lf 13724904574675183108148) (lf 9002866889763781591090) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 43432789811215) (lf 7600959357463881646096) (lf 43432789811215) (lf 43432789811215)) (node (lf 3557187605) (lf 122604673761288) (lf 3557187605) (lf 3557187605)) (node (lf 1663131) (lf 87970057486344) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 117110136316053) (lf 13691617356) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523358271) (lf 116009215361044) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 855771900063236116) (lf 16443547813) (lf 16443547813)) (lf 3195173)) (node (node (lf 106113677861009) (lf 7527028273677414498334) (lf 106113677861009) (lf 106113677861009)) (node (lf 4899512329) (lf 140752454975524) (lf 4899512329) (lf 4899512329)) (node (lf 132507057823949) (lf 140750643003460) (lf 132507057823949) (lf 132507057823949)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 7822284265248361283614) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634004080183119200394) (lf 140752454991910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 8781451909986754379812) (lf 16175194347) (lf 16175194347))) (node (node (lf 92919001391241) (lf 1135014321366990912) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119165653132) (lf 9371810780636921724982) (lf 95119165653132) (lf 95119165653132)) (node (lf 1098999269653364932) (lf 1004410481794383934) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800691) (lf 1153052362329145452) (lf 8523800691) (lf 8523800691))) (node (node (lf 13892837519) (lf 123155503644696) (lf 13892837519) (lf 13892837519)) (node (lf 34638441930791) (lf 950352989259120652) (lf 34638441930791) (lf 34638441930791)) (node (lf 778271) (lf 801715503818473480) (lf 778271) (lf 778271)) (lf 17249067201)) (node (node (lf 6715326495144419672198) (lf 113261912113206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592313) (lf 1098994317488193556) (lf 4362592313) (lf 4362592313)) (node (lf 13282160193960349040712) (lf 1044925284241702948) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227955))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (node (lf 12282306727) (lf 7379562412976084877352) (lf 12282306727) (lf 12282306727)) (node (lf 990904631520952460) (lf 1071979318270083114) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 1071947978161717286) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (node (lf 130854635782310) (lf 8265069196502723313736) (lf 130854635782310) (lf 130854635782310)) (node (lf 1826967) (lf 1062977069569114216) (lf 1826967) (lf 1826967)) (lf 17181884660)) (node (node (lf 88520417976457) (lf 11544018974) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558581) (lf 1071972719187050508) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 720654015100207116) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 87971199090824) (lf 116561655005256) (lf 87971199090824) (lf 87971199090824)) (node (lf 1613893) (lf 116011631378500) (lf 1613893) (lf 1613893)) (node (lf 15638012073) (lf 97867272699952) (lf 15638012073) (lf 15638012073)) (lf 3522881))) (node (node (node (lf 2617319431) (lf 13423370312) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128487) (lf 8855364989270316662824) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583948877) (lf 130856849883184) (lf 7583948877) (lf 7583948877)) (node (lf 140753663525096) (lf 140750239547440) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 112709673787531) (lf 7600815242275805528080) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617462112403) (lf 116009215262728) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827037) (lf 7010393326728413020168) (lf 1827037) (lf 1827037)) (lf 8389501021)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 122605076414478) (lf 417835) (lf 417835)) (node (lf 7315693605) (lf 87970460073998) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 105014166282383) (lf 131955623329876) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172895966150788) (lf 1004407181514620964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 104464342564920) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 1008913529518686238) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 1008919577772163150) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583899665) (lf 140751649783858) (lf 7583899665) (lf 7583899665)) (node (lf 16443662517) (lf 1062953972912341048) (lf 16443662517) (lf 16443662517))) (node (node (lf 9961593097067841052682) (lf 8265060158517142978576) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7852204085) (lf 1044951121154342920) (lf 7852204085) (lf 7852204085)) (node (lf 6510321749) (lf 140748226887688) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 954862087250813074) (lf 16107536496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228309023) (lf 950352989795991572) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 738671706507608084) (lf 7449944167) (lf 7449944167)) (lf 3326245)) (node (node (lf 864779649745617040) (lf 9297915704756752678942) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 110514274869385) (lf 950357389050527782) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 1071986464424575084) (lf 132507057627309) (lf 132507057627309)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 9371810767442782191646) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167947789) (lf 1004400584847409194) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735759) (lf 1044925280483213348) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6198790635083801870468) (lf 1135017070347386952) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129753983254668) (lf 9372080996614564446262) (lf 129753983254668) (lf 129753983254668)) (node (lf 9003002017000365523092) (lf 1062972120357503038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023655)) (node (node (lf 26939175854093) (lf 774706007527112728) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841255) (lf 950357387305697292) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826975) (lf 1044909887320358920) (lf 1826975) (lf 1826975)) (lf 17249050865)) (node (node (lf 10330573011789929414664) (lf 138550679928886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197744801) (lf 116009618112550) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789404873) (lf 91270202982438) (lf 132506789404873) (lf 132506789404873)) (lf 3522871))) (node (node (node (lf 10000343173) (lf 954870333587488792) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 8265006128515753967656) (lf 12282290311) (lf 12282290311)) (node (lf 1062970472097415308) (lf 140752455024682) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194665) (lf 9002866883166711824422) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (node (lf 35737416572945) (lf 8855365009061525962828) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568218308758) (lf 1099005866588143720) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 2056315)) (node (node (lf 87970662170764) (lf 109961766567966) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953558553) (lf 140752454778892) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 1152999579327774732) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 86871821664394) (lf 139651399532616) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115943859833552900) (lf 134155385176180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742763) (lf 127554087092272) (lf 7315742763) (lf 7315742763)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 15033172003) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 9298113868637915480104) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302198289) (lf 17181696048) (lf 5302198289) (lf 5302198289)) (node (lf 16443662515) (lf 1071984262045827120) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552868493) (lf 9371702673355143708688) (lf 112711552868493) (lf 112711552868493)) (node (lf 100067639189650) (lf 950350789967396872) (lf 100067639189650) (lf 100067639189650)) (node (lf 1810587) (lf 7010402333927667777544) (lf 1810587) (lf 1810587)) (lf 141304224719085)) (node (node (lf 10182836929063844724740) (lf 123156577386536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 532533) (lf 1004410478573158414) (lf 532533) (lf 532533)) (node (lf 15906709733) (lf 78069084061710) (lf 15906709733) (lf 15906709733)) (lf 3424537)) (node (node (lf 8191210140627843072142) (lf 138553498501216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 1044957720103157796) (lf 13893181639) (lf 13893181639)) (node (lf 13429788191944845590604) (lf 134151156957240) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 1008913530189774888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 1135030262943416416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1745107) (lf 122608700391480) (lf 1745107) (lf 1745107)) (node (lf 16980549861) (lf 140750642249784) (lf 16980549861) (lf 16980549861))) (node (node (lf 87420906365063) (lf 8855446040869469945872) (lf 87420906365063) (lf 87420906365063)) (node (lf 99517816152213) (lf 1071972718918615048) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369941) (lf 8560027915313891016712) (lf 8389369941) (lf 8389369941)) (lf 140204578889919)) (node (node (lf 2080579607) (lf 105565196386356) (lf 2080579607) (lf 2080579607)) (node (lf 12953575607) (lf 950357387842568212) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 801722101290909716) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 8265006124671624741008) (lf 954857689606422558) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 110514207752328) (lf 1004407181648838694) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127393965) (lf 747687701318516772) (lf 139104127393965) (lf 139104127393965)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 417827) (lf 7084369466302363254814) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 1062965521677123622) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007367613317292) (lf 1153012775078117412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 110511187370119) (lf 878307492667850806) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 7822284277342989189172) (lf 11611234443) (lf 11611234443)) (node (lf 64327135043605) (lf 130856044576824) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 1153029269497610302) (lf 16443416757) (lf 16443416757))) (node (node (lf 13892722831) (lf 98966247473176) (lf 13892722831) (lf 13892722831)) (node (lf 134152566751396) (lf 140752454746120) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 7010510420318724866056) (lf 14832804045) (lf 14832804045)) (lf 9445881518900173848766)) (node (node (lf 10268893319) (lf 123157382692916) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 950367283447365652) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911047) (lf 140747420925972) (lf 16040911047) (lf 16040911047)) (lf 3309867))) (node (node (node (lf 1089541) (lf 878301992559493136) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 7379508369780556333096) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 112713566560397) (lf 950367284923760682) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 91263223595046) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379454317793767399556) (lf 1144030866671910996) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040583339) (lf 9371873836529263165504) (lf 16040583339) (lf 16040583339)) (node (lf 974871) (lf 140751649882174) (lf 974871) (lf 974871)) (lf 17114783927)) (node (node (lf 26939175837705) (lf 954857689203769368) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802505322663) (lf 1004407179904008204) (lf 135802505322663) (lf 135802505322663)) (node (lf 1153045214564941984) (lf 1044909887320424456) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224555201)) (node (node (lf 84122774184073) (lf 116561118134336) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922720) (lf 14966587440) (lf 140750441922720) (lf 140750441922720)) (node (lf 132506789388489) (lf 93469226172458) (lf 132506789388489) (lf 132506789388489)) (lf 3309881))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 8265042157312772997160) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 122608297689136) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419363565) (lf 1153025969620500522) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1206973497100812292) (lf 116557896908816) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1369155863667154984) (lf 8855446074954330406990) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 6510288921) (lf 1099008065611399276) (lf 6510288921) (lf 6510288921)) (lf 16980599027)) (node (node (lf 10134659219) (lf 131951999451166) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 1004392886386851854) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990851) (lf 1044923083876270092) (lf 1990851) (lf 1990851)) (lf 3195149)) (node (node (lf 10551960982613777367054) (lf 138552156323916) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 1004396186398179364) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 97867272749106) (lf 15906726059) (lf 15906726059)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 900818893063913524) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583932489) (lf 950367285460631602) (lf 7583932489) (lf 7583932489)) (node (lf 2007157) (lf 1071954575231483954) (lf 2007157) (lf 2007157))) (node (node (lf 918828891447050372) (lf 7527136352371890192400) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 122604673695752) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 765699906710355976) (lf 2056403) (lf 2056403)) (lf 1153060609606910172)) (node (node (lf 117110136283283) (lf 12215222326) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1098994317085540366) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 738678309751390228) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 106113677910161) (lf 6641584558137745408030) (lf 106113677910161) (lf 106113677910161)) (node (lf 8486430125394151096454) (lf 1098994318561935396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639725) (lf 1098982773421408318) (lf 139104127639725) (lf 139104127639725)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 7379562407478526738462) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980235) (lf 1098994318696153126) (lf 13758980235) (lf 13758980235)) (node (lf 13503521126143666995278) (lf 140748494602276) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 110510650499205) (lf 1144021519950659638) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 9298086853637220974644) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206597) (lf 17181597752) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 1153055657777070142) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480967) (lf 112160387203096) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 122606285062156) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 765686706665242632) (lf 794719) (lf 794719)) (lf 141304359002305)) (node (node (lf 10671546503) (lf 105565330604086) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 1062965520469164052) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 90170691289124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337))) (node (node (node (lf 1409392645) (lf 1008913528579162128) (lf 1409392645) (lf 1409392645)) (node (lf 10846928731713944436742) (lf 7600878305864728363048) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130305886822541) (lf 1062965521945559082) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 855775192826708006) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 1144052856904466556) (lf 2885804043) (lf 2885804043)) (node (lf 16040386703) (lf 7600977402648716738632) (lf 16040386703) (lf 16040386703)) (node (lf 1728663) (lf 1098994320709419076) (lf 1728663) (lf 1728663)) (lf 17249001705)) (node (node (lf 79724190736521) (lf 9298113859841822457880) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986125593821334) (lf 1044957718492545036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 8560145008904202862600) (lf 876647) (lf 876647)) (lf 141303419248833)) (node (node (lf 87971199107220) (lf 139650862661696) (lf 87971199107220) (lf 87971199107220)) (node (lf 1614019) (lf 14966587448) (lf 1614019) (lf 1614019)) (node (lf 16175145161) (lf 1044928582776586282) (lf 16175145161) (lf 16175145161)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 9298077839840896450600) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 127558314950704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124990184) (lf 127550328602672) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1207006482449645572) (lf 139647641436176) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1466419) (lf 1004380791356112904) (lf 1466419) (lf 1466419)) (node (lf 761883) (lf 5239505895649074839560) (lf 761883) (lf 761883)) (lf 1144052860663513322)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (node (lf 11511056563710483300376) (lf 122605076348942) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 7047258149) (lf 855760899175481356) (lf 7047258149) (lf 7047258149)) (lf 3162383)) (node (node (lf 105014166282395) (lf 131955220676686) (lf 105014166282395) (lf 105014166282395)) (node (lf 7822338331541218279556) (lf 116009483042852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846250155) (lf 1062947379332612146) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 954875282731991116) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583932433) (lf 1062965522482430002) (lf 7583932433) (lf 7583932433)) (node (lf 13724936101521842143284) (lf 1153025970157371442) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 43432789794823) (lf 8265042144118633463824) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852171315) (lf 950363984107126792) (lf 7852171315) (lf 7852171315)) (node (lf 2056347) (lf 855771899257929736) (lf 2056347) (lf 2056347)) (lf 14093884496544902398014)) (node (node (lf 117110136283269) (lf 13825835086) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356211743) (lf 950349691261059092) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 1044923084413141012) (lf 15369543845) (lf 15369543845)) (lf 3227941)) (node (node (lf 123705863905425) (lf 7600815249972386922526) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 950352991003951142) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 1062977066146562152) (lf 132507057823917) (lf 132507057823917)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 8265006123018195828766) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 116009885630506) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 9002812838871671652388) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 110511187435657) (lf 1144021520621748288) (lf 110511187435657) (lf 110511187435657)) (node (lf 129753983303844) (lf 9298086854736732602422) (lf 129753983303844) (lf 129753983303844)) (node (lf 990909030104334484) (lf 1044951124778221630) (lf 990909030104334484) (lf 990909030104334484)) (lf 8523800631)) (node (node (lf 7600770206283894702214) (lf 131951596797976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855638) (lf 1004396184787566604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 74770549178376) (lf 1843423) (lf 1843423)) (lf 141304358904033)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (node (lf 4362592305) (lf 1099000914557960212) (lf 4362592305) (lf 4362592305)) (node (lf 13282160193960349040680) (lf 1098968479770247204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 878300893584719896) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 7527136365566029725736) (lf 11342766215) (lf 11342766215)) (node (lf 1062962225558880396) (lf 1098994318964588586) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211049) (lf 1098969576328593446) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624254603) (lf 92368640737296) (lf 13624254603) (lf 13624254603)) (node (lf 130853293572238) (lf 8855365006862502707272) (lf 130853293572238) (lf 130853293572238)) (node (lf 2023623) (lf 1062977070374420584) (lf 2023623) (lf 2023623)) (lf 16510779624)) (node (node (lf 720655664502898824) (lf 98966650126366) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813353) (lf 1071979316256817164) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925349) (lf 639588116121894924) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 253979) (lf 123158724870216) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 129756533358700) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855486620552901755048) (lf 10737877040) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 13691805772) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 9298086847040151207976) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231057) (lf 134154579509296) (lf 5302231057) (lf 5302231057)) (node (lf 1990771) (lf 1044942872669356080) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835723) (lf 8264898028930557345808) (lf 112711552835723) (lf 112711552835723)) (node (lf 133602945179827) (lf 122606285029384) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810643) (lf 1152998479547695112) (lf 1810643) (lf 1810643)) (lf 14020088513050675347548)) (node (node (lf 46730922074131) (lf 112161460944936) (lf 46730922074131) (lf 46730922074131)) (node (lf 352283) (lf 950363984509779982) (lf 352283) (lf 352283)) (node (lf 7852564549) (lf 801728704132038670) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 8191075032088930599054) (lf 138552693194836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 950367284521107492) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 127554087092280) (lf 68727060930637) (lf 68727060930637)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 1080971123556745246) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 1135020367338766414) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096273) (lf 116011227922488) (lf 7584096273) (lf 7584096273)) (node (lf 139104664576213) (lf 1098982770468175928) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87420906365067) (lf 8855355968876922372112) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557072917) (lf 1044957718224109576) (lf 3557072917) (lf 3557072917)) (node (lf 6510321741) (lf 6125057697579801018376) (lf 6510321741) (lf 6510321741)) (lf 141304358985967)) (node (node (lf 954862087049461892) (lf 16912842876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341879) (lf 1004396185324437524) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 7010501419716539875348) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 1008894837821472912) (lf 9371702681051725103134) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128106595147913) (lf 116009617260582) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 1099008062188847212) (lf 139104127590605) (lf 139104127590605)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 9371873817837565493278) (lf 99517413499013) (lf 99517413499013)) (node (lf 7315496973) (lf 116009885696042) (lf 7315496973) (lf 7315496973)) (node (lf 17114734831) (lf 1071946878650089508) (lf 17114734831) (lf 17114734831))) (node (node (lf 7379382255801213173892) (lf 1144024269602144328) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819194023) (lf 7822320312737077985344) (lf 12819194023) (lf 12819194023)) (node (lf 974937) (lf 1071972722542493758) (lf 974937) (lf 974937)) (lf 2023607)) (node (node (lf 1140973581) (lf 9297870665461944008728) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841239) (lf 1004400582834143244) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1062924286098276360) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 10330573028832560988180) (lf 139650191573046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953567392) (lf 122606687879206) (lf 12953567392) (lf 12953567392)) (node (lf 132506789404841) (lf 1044926383753330726) (lf 132506789404841) (lf 132506789404841)) (lf 3178809))) (node (node (node (lf 11074084997) (lf 1080971123154092056) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 8855301938875533361192) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 116010422517808) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 1153019372550635562) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 105562780467216) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 9298113888429124780108) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288981) (lf 1099005867393450088) (lf 6510288981) (lf 6510288981)) (lf 8523849851)) (node (node (lf 87970662170760) (lf 112160789856286) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772715033) (lf 950340894765252622) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 747685508469276684) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 1302559) (lf 113263388508236) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 17181597856) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960491) (lf 129753110380592) (lf 7449960491) (lf 7449960491)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 8855446054063609479208) (lf 26940786647049) (lf 26940786647049)) (node (lf 7584096335) (lf 116010422566962) (lf 7584096335) (lf 7584096335)) (node (lf 16846348531) (lf 140753058463792) (lf 16846348531) (lf 16846348531))) (node (node (lf 112711552835717) (lf 819749699845537808) (lf 112711552835717) (lf 112711552835717)) (node (lf 133053122248883) (lf 1004393985495842824) (lf 133053122248883) (lf 133053122248883)) (node (lf 1827019) (lf 1152999579059339272) (lf 1827019) (lf 1827019)) (lf 139104664527069)) (node (node (lf 83418980840614172431630340) (lf 131952670539816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1024065) (lf 1044957718626762766) (lf 1024065) (lf 1024065)) (node (lf 16443580645) (lf 855761998687109134) (lf 16443580645) (lf 16443580645)) (lf 3490073)) (node (node (lf 8191210140077751713934) (lf 139653010145376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 1062965521542905892) (lf 15503794375) (lf 15503794375)) (node (lf 13429788193594314358860) (lf 17181179960) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 1144021519011135528) (lf 84122371432583) (lf 84122371432583)) (node (lf 127554691580040) (lf 1144037462198173792) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728707) (lf 127557509644344) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 140753058463800) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956871) (lf 9298239956233342550032) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 1071979315988381704) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 8781388844198808289288) (lf 8389369933) (lf 8389369933)) (lf 140204578824383)) (node (node (lf 3691192343) (lf 109963242962996) (lf 3691192343) (lf 3691192343)) (node (lf 106115691372703) (lf 116008409301012) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577798375) (lf 7010564470111323176980) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 1008911880453030032) (lf 1008900885134966814) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1044945627757707400) (lf 950367284655325222) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167116) (lf 747687701855387684) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 7600878300367170224158) (lf 1351717) (lf 1351717)) (node (lf 5167996939) (lf 1062972118746890278) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 90163711967268) (lf 1957999) (lf 1957999))) (node (node (lf 110512261111943) (lf 954870335600754742) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772000427) (lf 9371810779537410097204) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726248130400632900) (lf 130856849883192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 8707908142365311565886) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671480971) (lf 100065759117336) (lf 10671480971) (lf 10671480971)) (node (lf 134152566751380) (lf 1004380791624548364) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980353237) (lf 8560036922513145774088) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 12282175639) (lf 131953475846196) (lf 12282175639) (lf 12282175639)) (node (lf 12819292319) (lf 1004410478975811604) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 1153025968144105492) (lf 16040911015) (lf 16040911015)) (lf 3326251))) (node (node (node (lf 872488965) (lf 878307490117713936) (lf 872488965) (lf 872488965)) (node (lf 1026919682362613892) (lf 7527082322370501181480) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 130305886871693) (lf 1004410480452206634) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 855775192826642470) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 1080987068958376032) (lf 1138699) (lf 1138699)) (node (lf 16040419471) (lf 8265096213702441074752) (lf 16040419471) (lf 16040419471)) (node (lf 103367511432038938879508502) (lf 140752455188542) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577781943)) (node (node (lf 1140957193) (lf 1008900884732313624) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 950367282910494732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140752589668512) (lf 1071931485487300616) (lf 140752589668512) (lf 140752589668512)) (lf 17248952545)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (node (lf 17181450400) (lf 116010423418930) (lf 17181450400) (lf 17181450400)) (node (lf 132506789388457) (lf 801734202898137130) (lf 132506789388457) (lf 132506789388457)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 1409059) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 7600977385056530694184) (lf 26940786663461) (lf 26940786663461)) (node (lf 999912930287337614) (lf 116011630624816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303419363561) (lf 8560172049193664806954) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887797105876965343236) (lf 123154966773776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660448272) (lf 9298239993616737894484) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5973286937) (lf 1099008066416705644) (lf 5973286937) (lf 5973286937)) (lf 16980599019)) (node (node (lf 10403094675) (lf 138549069316126) (lf 10403094675) (lf 10403094675)) (node (lf 94298575369917379513745432) (lf 950350790370050062) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1089999768121016514) (lf 1098966279404814348) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3244301)) (node (node (lf 86441664369572064459407374) (lf 139651667968076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 122606552743972) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846282987) (lf 855781796473192498) (lf 16846282987) (lf 16846282987)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 878294296917508126) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 1135006073687605300) (lf 31339370061833) (lf 31339370061833)) (node (lf 5167980561) (lf 1004410480989077554) (lf 5167980561) (lf 5167980561)) (node (lf 68727329169461) (lf 1098976173398360114) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828891648401540) (lf 9298023783451228373008) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639475) (lf 950357387037261832) (lf 3825639475) (lf 3825639475)) (node (lf 1728667) (lf 87970057420808) (lf 1728667) (lf 1728667)) (lf 1139548161054703836)) (node (node (lf 99516071190661) (lf 12886310976) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362592311) (lf 140751649488910) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 87970862727188) (lf 15906676901) (lf 15906676901)) (lf 3522847)) (node (node (lf 123705863954577) (lf 6715371534432717832222) (lf 123705863954577) (lf 123705863954577)) (node (lf 1646665) (lf 1099000915631702052) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 140750240350270) (lf 130307900154029) (lf 130307900154029)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 7527136360068471586846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772278987) (lf 1099000915765919782) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735787) (lf 801730897383931940) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 92919001325701) (lf 954870336271843392) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125901) (lf 7600923349557583544374) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 17181696056) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 8781713156148537688168) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113810124955783) (lf 113259898847256) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930803) (lf 1004392886252634124) (lf 34638441930803) (lf 34638441930803)) (node (lf 778319) (lf 7231889363602151653384) (lf 778319) (lf 778319)) (lf 17249067249)) (node (node (lf 12282224791) (lf 109963377180726) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 1062972117538930708) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1908841) (lf 801730904363253796) (lf 1908841) (lf 1908841)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 1135014318145765392) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 9297978760649094119464) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130306960629901) (lf 1062972119015325738) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 882796790993584166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (node (lf 16040583311) (lf 8265060189303468556360) (lf 16040583311) (lf 16040583311)) (node (lf 1827015) (lf 1099000917779185732) (lf 1827015) (lf 1827015)) (lf 17248985321)) (node (node (lf 88520417992845) (lf 9372080980121890029592) (lf 88520417992845) (lf 88520417992845)) (node (lf 1107989974220062870) (lf 1062965519932293132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942183) (lf 1153025967338799112) (lf 942183) (lf 942183)) (lf 9482770506746634698944)) (node (node (lf 84122707067016) (lf 112163608428616) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 116011228725310) (lf 1630403) (lf 1630403)) (node (lf 16175145129) (lf 1062942981286101034) (lf 16175145129) (lf 16175145129)) (lf 3440961))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 9371864816135868874792) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231113) (lf 129756532932656) (lf 5302231113) (lf 5302231113)) (node (lf 140753663541484) (lf 134148203675696) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1207006482650996740) (lf 6198817656675055681552) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3691421747) (lf 950340894362599432) (lf 3691421747) (lf 3691421747)) (node (lf 1007643) (lf 720652915320127496) (lf 1007643) (lf 1007643)) (lf 2072701)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 516147) (lf 950357387439915022) (lf 516147) (lf 516147)) (node (lf 7852630117) (lf 140746883989516) (lf 7852630117) (lf 7852630117)) (lf 3244303)) (node (node (lf 88521357582479) (lf 138552290541646) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 122606552809508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772246187) (lf 1071954578587369522) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 1080976072298594380) (lf 92919941079177) (lf 92919941079177)) (node (lf 7584096329) (lf 1071972721737187378) (lf 7584096329) (lf 7584096329)) (node (lf 16980549875) (lf 882809985133166648) (lf 16980549875) (lf 16980549875))) (node (node (lf 9961376916589078724614) (lf 8855337954478412857360) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3825639461) (lf 1004407179635572744) (lf 3825639461) (lf 3825639461)) (node (lf 9224371956932425629850) (lf 882793497022201864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544365527102)) (node (node (lf 810731505810817156) (lf 14228488276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956087) (lf 950350790772703252) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074085041038983332) (lf 1098966279941685268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260709)) (node (node (lf 123708011454617) (lf 7822176178857304195102) (lf 123708011454617) (lf 123708011454617)) (node (lf 7047028745) (lf 1004396186532397094) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091597) (lf 1071984265401319528) (lf 139104396091597) (lf 139104396091597)) (lf 3195245)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 8855301933377975222302) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 122606955397162) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058063) (lf 1153019372147982372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 110512261177481) (lf 918844288233209928) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 9371873831031705026614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653364884) (lf 1044957721847988286) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023667)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 116007872364556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 855758700152225800) (lf 1827023) (lf 1827023)) (lf 141304358904001)) (node (node (lf 31337759285257) (lf 123157516910646) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543153) (lf 140751649538068) (lf 4362543153) (lf 4362543153)) (node (lf 108807456308923179341512744) (lf 140748495519780) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 878301993096364056) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 7600923341861002149928) (lf 15503532199) (lf 15503532199)) (node (lf 1062970472097464460) (lf 1099000916034355242) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 140748628885542) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403045515) (lf 11543904272) (lf 10403045515) (lf 10403045515)) (node (lf 130854635782286) (lf 8855446071655795523656) (lf 130854635782286) (lf 130854635782286)) (node (lf 1630359) (lf 1071984268823871592) (lf 1630359) (lf 1630359)) (lf 17181884648)) (node (node (lf 720655664502898824) (lf 100066161770526) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813337) (lf 1098994316951322636) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 639588116658765836) (lf 1990885) (lf 1990885)) (lf 3285391)) (node (node (lf 10671579283) (lf 131954818023496) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 129757338665068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 104464342564912) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 13826023502) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 9371873823335123632168) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510207049) (lf 134155384815664) (lf 6510207049) (lf 6510207049)) (node (lf 7852679219) (lf 140750642249776) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743109) (lf 8855193839290336739344) (lf 95117487743109) (lf 95117487743109)) (node (lf 133602810945683) (lf 950349690455752712) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810635) (lf 720654014831771656) (lf 1810635) (lf 1810635)) (lf 141304224768245)) (node (node (lf 46730922074117) (lf 113260972589096) (lf 46730922074117) (lf 46730922074117)) (node (lf 1007659) (lf 1004407180038225934) (lf 1007659) (lf 1007659)) (node (lf 7852564517) (lf 87970460139534) (lf 7852564517) (lf 7852564517)) (lf 3375385)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 1004410480049553444) (lf 5302198343) (lf 5302198343)) (node (lf 13429788193594314408036) (lf 129753110380600) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 1135014319085289502) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919873962120) (lf 1144027566593523790) (lf 92919873962120) (lf 92919873962120)) (node (lf 1728595) (lf 122608297689144) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1044942872669356088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 8265069165716397735952) (lf 9731956875) (lf 9731956875)) (node (lf 7852171301) (lf 1062965519663857672) (lf 7852171301) (lf 7852171301)) (node (lf 8389402717) (lf 738665108900970504) (lf 8389402717) (lf 8389402717)) (lf 141304358985919)) (node (node (lf 954862087250813060) (lf 17047060606) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523341855) (lf 116008409235476) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 9002749779680795328532) (lf 7449927719) (lf 7449927719)) (lf 3211559)) (node (node (lf 1008911880453079192) (lf 819749700785061918) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595131529) (lf 122606687027238) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 140753327358060) (lf 139104127590573) (lf 139104127590573)) (lf 3162479)))) (node (node (node (node (lf 1597579) (lf 878285499884830736) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 9298113863140357341214) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132458639373) (lf 122606955462698) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 1098968476816965668) (lf 16175194319) (lf 16175194319))) (node (node (lf 7379454313395251101828) (lf 927853686511222860) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11476983951) (lf 9371846814931498893376) (lf 11476983951) (lf 11476983951)) (node (lf 729111) (lf 1071979319612260414) (lf 729111) (lf 729111)) (lf 17114783987)) (node (node (lf 26939175854089) (lf 6715371531134182948888) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 116007872430092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348696) (lf 1071931485487235080) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249050817)) (node (node (lf 10330573028832560988168) (lf 109964048269376) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17181450430) (lf 116009886548010) (lf 17181450430) (lf 17181450430)) (node (lf 15638257865) (lf 1062940782262845478) (lf 15638257865) (lf 15638257865)) (lf 3211577))) (node (node (node (lf 13221568645) (lf 1135014318682636312) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 9298023796645367906344) (lf 15503515783) (lf 15503515783)) (node (lf 5302214727) (lf 122607492284464) (lf 5302214727) (lf 5302214727)) (node (lf 7584194609) (lf 882798990016839722) (lf 7584194609) (lf 7584194609))) (node (node (lf 13624500363) (lf 109960827043856) (lf 13624500363) (lf 13624500363)) (node (lf 62125695639569) (lf 8855446073854818779212) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973385289) (lf 140753059340392) (lf 5973385289) (lf 5973385289)) (lf 1024123)) (node (node (lf 87970662154376) (lf 113260301500446) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953542185) (lf 116009215311886) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 87970325856268) (lf 1892547) (lf 1892547)) (lf 3227913)) (node (node (lf 10551960965571011592206) (lf 116561923440716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 950350791846445092) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 130852622024752) (lf 16040960235) (lf 16040960235)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 9298167911833444024360) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510206993) (lf 122607492333618) (lf 6510206993) (lf 6510206993)) (node (lf 16577880243) (lf 1071986461069115440) (lf 16577880243) (lf 16577880243))) (node (node (lf 774698310208405636) (lf 1008900884195442704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089971177462849682) (lf 950352988990685192) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 2056415) (lf 8559955857719852957704) (lf 2056415) (lf 2056415)) (lf 9445872513900345131228)) (node (node (lf 10182981059645284720644) (lf 138549740404776) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1024053) (lf 1062965520066510862) (lf 1024053) (lf 1024053)) (node (lf 15638241477) (lf 140747018207246) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 88521357598865) (lf 138554572243056) (lf 88521357598865) (lf 88521357598865)) (node (lf 13490512007) (lf 1062972118612672548) (lf 13490512007) (lf 13490512007)) (node (lf 139104396091627) (lf 882809991307231294) (lf 139104396091627) (lf 139104396091627)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 131954482970736) (lf 92918464454791) (lf 92918464454791)) (node (lf 127554691563656) (lf 7084369478396991160372) (lf 127554691563656) (lf 127554691563656)) (node (lf 1990867) (lf 127558314950712) (lf 1990867) (lf 1990867)) (node (lf 16980549813) (lf 1071986461069115448) (lf 16980549813) (lf 16980549813))) (node (node (lf 113809185431687) (lf 86871619387416) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322573461) (lf 1098994316682887176) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101305045) (lf 1153011673687425032) (lf 15101305045) (lf 15101305045)) (lf 9445881521099734106334)) (node (node (lf 3691241495) (lf 112162266251316) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117047) (lf 122605479067668) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638257863) (lf 9002812830075578630164) (lf 15638257863) (lf 15638257863)) (lf 3195179)) (node (node (lf 303139) (lf 1135001674701570078) (lf 303139) (lf 303139)) (node (lf 127556839325832) (lf 1004410480183771174) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368016167084) (lf 7010510435711887654948) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3228021))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 10773132748219717271556) (lf 9297978755151535980574) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893214411) (lf 1071972720931880998) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574799) (lf 855774093315014692) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84122371432581) (lf 1008913531129298998) (lf 84122371432581) (lf 84122371432581)) (node (lf 128654404575370) (lf 8855337974269622157364) (lf 128654404575370) (lf 128654404575370)) (node (lf 102762089264516544363790356) (lf 134154579509304) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 9003056047545201262654) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 113810124955787) (lf 105563317338136) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098977826827436180) (lf 950340894631034892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 8781397851398063046664) (lf 16980353229) (lf 16980353229)) (lf 17249067261)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 1044951121959649300) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 747687708834709540) (lf 16577781927) (lf 16577781927)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 900827137522073616) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049348) (lf 8264952085320225423400) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130306960629957) (lf 1044951123436044330) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718415) (lf 1044926379994775590) (lf 17114718415) (lf 17114718415))) (node (node (lf 1006739467) (lf 1144037463741677664) (lf 1006739467) (lf 1006739467)) (node (lf 12819161231) (lf 8855392024062220468288) (lf 12819161231) (lf 12819161231)) (node (lf 1728711) (lf 1062965523690389572) (lf 1728711) (lf 1728711)) (lf 17249001717)) (node (node (lf 3288473613) (lf 7822284261949826400280) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161190) (lf 1004410478438940684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843877) (lf 140746615619592) (lf 843877) (lf 843877)) (lf 17248952513)) (node (node (lf 88520954912905) (lf 131954281152576) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 122607493185586) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 93469226237994) (lf 15638241481) (lf 15638241481)) (lf 3277117))) (node (node (node (lf 13221666949) (lf 1409091) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 8265060171711282511912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 122608700391472) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303419347177) (lf 104457765847088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887797105876965343236) (lf 131951059927056) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155863667154960) (lf 116010422886450) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 761939) (lf 140753461993582) (lf 761939) (lf 761939)) (lf 17114816755)) (node (node (lf 12013707411) (lf 139648580960286) (lf 12013707411) (lf 12013707411)) (node (lf 11511056563710617616424) (lf 950352989393338382) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1876069) (lf 140748226920460) (lf 1876069) (lf 1876069)) (lf 3260685)) (node (node (lf 88521357615255) (lf 116562057658446) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111747289221) (lf 950357388916310052) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943819) (lf 882803394237464626) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 878300893987373086) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 1008906383632629814) (lf 57728186064937) (lf 57728186064937)) (node (lf 7584096333) (lf 1044951123972915250) (lf 7584096333) (lf 7584096333)) (node (lf 13724936101522781798452) (lf 140749434191922) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171471) (lf 7527172381168909221904) (lf 1171471) (lf 1171471)) (node (lf 3557187621) (lf 116007603994632) (lf 3557187621) (lf 3557187621)) (node (lf 2056395) (lf 801728703729385480) (lf 2056395) (lf 2056395)) (lf 1153060609204256988)) (node (node (lf 117108257235077) (lf 13423181896) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592287) (lf 140752454795278) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 87970862792724) (lf 16443547845) (lf 16443547845)) (lf 3178789)) (node (node (lf 123708011454623) (lf 7084306415907579953182) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047028805) (lf 140751649669156) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091621) (lf 1062957274937262148) (lf 139104396091621) (lf 139104396091621)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 7600923336363444011038) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197963) (lf 140751649685542) (lf 13893197963) (lf 13893197963)) (node (lf 132507192090831) (lf 7010564478907416199204) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 110511187370117) (lf 1008913531800387648) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 9298023804341949300790) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 950367286265937982) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1153052362060709992) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 116558433779736) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 1004393985764278284) (lf 31339772796967) (lf 31339772796967)) (node (lf 1040479) (lf 8560054936911655288840) (lf 1040479) (lf 1040479)) (lf 17249067233)) (node (node (lf 12282159239) (lf 112162400469046) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1071972719723921428) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 90170691354660) (lf 62129453998121) (lf 62129453998121)) (lf 3162419))) (node (node (node (lf 4630618117) (lf 1144021517400522768) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 9371765736944066543656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062970472097464516) (lf 1071972721200316458) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211053) (lf 1044926379994841126) (lf 7584211053) (lf 7584211053))) (node (node (lf 10403029131) (lf 6198790635077291409424) (lf 10403029131) (lf 10403029131)) (node (lf 104465014505614) (lf 8855355999663247949896) (lf 104465014505614) (lf 104465014505614)) (node (lf 2023647) (lf 140752455237700) (lf 2023647) (lf 2023647)) (lf 140753999134952)) (node (node (lf 88520417992841) (lf 92369580261406) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076653868811560468630) (lf 1062972117002059788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 1153029265873731592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 87971199107208) (lf 113263120072776) (lf 87971199107208) (lf 87971199107208)) (node (lf 1663171) (lf 122608298491966) (lf 1663171) (lf 1663171)) (node (lf 132506789159081) (lf 1071950180540858410) (lf 132506789159081) (lf 132506789159081)) (lf 3506497))) (node (node (node (lf 1006706695) (lf 13087801408) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 8265069178910537269288) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510207053) (lf 129757338239024) (lf 6510207053) (lf 6510207053)) (node (lf 140753663541480) (lf 17180327984) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95117487743115) (lf 7527028265980833103888) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 1004384089891045384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608356753915930) (lf 630578717843881992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389566573)) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 116008006647822) (lf 516139) (lf 516139)) (node (lf 7315693637) (lf 765699907113009166) (lf 7315693637) (lf 7315693637)) (lf 3227925)) (node (node (lf 105014166282391) (lf 123159530176596) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412670170696942895236) (lf 950363985986175012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 1098976176351641650) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 954870333990141982) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 1144026467081896012) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510157841) (lf 1071979318806954034) (lf 6510157841) (lf 6510157841)) (node (lf 16443662549) (lf 1044939574134423608) (lf 16443662549) (lf 16443662549))) (node (node (lf 9961593089371192508422) (lf 7600977371862391160848) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825639445) (lf 950367282642059272) (lf 3825639445) (lf 3825639445)) (node (lf 1810525) (lf 1044923083607834632) (lf 1810525) (lf 1810525)) (lf 14093884494345342271550)) (node (node (lf 954846693886673028) (lf 15033794656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 1004393986301149204) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 6567779561946705330196) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 123708011454609) (lf 8264898036627138740254) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 122606686961702) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091565) (lf 140753058922600) (lf 139104396091565) (lf 139104396091565)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 9298023791147809767454) (lf 99517145063557) (lf 99517145063557)) (node (lf 7315497029) (lf 950357389318963242) (lf 7315497029) (lf 7315497029)) (node (lf 16175194343) (lf 855774093315080228) (lf 16175194343) (lf 16175194343))) (node (node (lf 110512261243017) (lf 927851487487967304) (lf 110512261243017) (lf 110512261243017)) (node (lf 129753983303820) (lf 9298239977124063477814) (lf 129753983303820) (lf 129753983303820)) (node (lf 1098995421161226388) (lf 1062965523287736382) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089207)) (node (node (lf 9346855575561) (lf 139648178307096) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730988573316399126) (lf 122604942131212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2089183) (lf 882780298319101960) (lf 2089183) (lf 2089183)) (lf 141304358772929)) (node (node (lf 10330428896601853558792) (lf 131953610063926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 122606553661476) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16175145191) (lf 91270202916902) (lf 16175145191) (lf 16175145191)) (lf 3506487))) (node (node (node (lf 9463472261) (lf 878307490654584856) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 7822284270745919422504) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854107422429315212) (lf 140751649718314) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 8707718977986822127654) (lf 7584210993) (lf 7584210993))) (node (node (lf 11476787339) (lf 98965710602256) (lf 11476787339) (lf 11476787339)) (node (lf 130854635749518) (lf 8265069198701746569292) (lf 130854635749518) (lf 130854635749518)) (node (lf 2023575) (lf 1071984269629177960) (lf 2023575) (lf 2023575)) (lf 17181868264)) (node (node (lf 79724123619464) (lf 105563719991326) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558569) (lf 1099000914021089292) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876163) (lf 7010402336126691033100) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 10671579275) (lf 138551887888456) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 130856850292846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 107762877497392) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 8855392010868080934952) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583948873) (lf 17181597744) (lf 7583948873) (lf 7583948873)) (node (lf 16846332147) (lf 1062977062656868400) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787525) (lf 9297915697060171284496) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602945163411) (lf 1004392885984198664) (lf 133602945163411) (lf 133602945163411)) (node (lf 2056413) (lf 639585917098639368) (lf 2056413) (lf 2056413)) (lf 141304224768237)) (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532353863706) (lf 950367283044712462) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 6778560549) (lf 140748226936846) (lf 6778560549) (lf 6778560549)) (lf 3408153)) (node (node (lf 8191210140627843104910) (lf 131956428636256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217785703672605851654) (lf 1044951123033391140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749317144652) (lf 130852622024760) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 1144021518340046878) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127554691580068) (lf 1008922876307046484) (lf 127554691580068) (lf 127554691580068)) (node (lf 696403) (lf 116011630624824) (lf 696403) (lf 696403)) (node (lf 134706483601589) (lf 1062957271447273528) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113809185431691) (lf 8855364976076177129488) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852171285) (lf 1062972116733624328) (lf 7852171285) (lf 7852171285)) (node (lf 6241820749) (lf 738665109437841416) (lf 6241820749) (lf 6241820749)) (lf 141304358887615)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 122605479002132) (lf 69823216672799) (lf 69823216672799)) (node (lf 6912794663) (lf 1153011674492731412) (lf 6912794663) (lf 6912794663)) (lf 3227943)) (node (node (lf 1008911880453079184) (lf 918828892587393054) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127556839325892) (lf 950363986120392742) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307497500845) (lf 140753461575790) (lf 130307497500845) (lf 130307497500845)) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (node (lf 810742502202318980) (lf 9372080983420424912926) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 59928551661581) (lf 950363986388828202) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 140748494667812) (lf 17114718443) (lf 17114718443))) (node (node (lf 7379454317793297612932) (lf 1144026468625399884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040419495) (lf 8265060184905422045248) (lf 16040419495) (lf 16040419495)) (node (lf 974931) (lf 1098994320306765886) (lf 974931) (lf 974931)) (lf 16577880247)) (node (node (lf 1140973577) (lf 7084306412609045069848) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 122604942196748) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589668572) (lf 140746615554056) (lf 140752589668572) (lf 140752589668572)) (lf 141304224686305)) (node (node (lf 10330573028832560971784) (lf 112163071557696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441922720) (lf 122606956314666) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257833) (lf 1071947981517602854) (lf 15638257833) (lf 15638257833)) (lf 3227961))) (node (node (node (lf 10000375941) (lf 1144021517937393688) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298439) (lf 7527172394363048755240) (lf 127005875298439) (lf 127005875298439)) (node (lf 7449731087) (lf 14160429104) (lf 7449731087) (lf 7449731087)) (node (lf 7584161841) (lf 1062942977796014122) (lf 7584161841) (lf 7584161841))) (node (node (lf 7453250302387237781643) (lf 112159850332176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446929) (lf 8265096221399022469198) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385241) (lf 1071986467847127148) (lf 5973385241) (lf 5973385241)) (lf 1040507)) (node (node (lf 1204243) (lf 116558836432926) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 122606285078542) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 801728703997820940) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 10551960982613777399830) (lf 123158993305676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 1004393987374891044) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846266603) (lf 134151156957232) (lf 16846266603) (lf 16846266603)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 9371954888128416448552) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583948817) (lf 950363986925699122) (lf 7583948817) (lf 7583948817)) (node (lf 16846315699) (lf 140753461166128) (lf 16846315699) (lf 16846315699))) (node (node (lf 918813498284261508) (lf 1135001673762045968) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133052988022930) (lf 1004396184519131144) (lf 133052988022930) (lf 133052988022930)) (node (lf 1826971) (lf 738678308946083848) (lf 1826971) (lf 1826971)) (lf 1153060609606975724)) (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389140533) (lf 1062972117136277518) (lf 8389140533) (lf 8389140533)) (node (lf 15638241445) (lf 855761998687174670) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 106113677910169) (lf 139654083887216) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503843527) (lf 1071972720797663268) (lf 15503843527) (lf 15503843527)) (node (lf 132507057873069) (lf 1044939577892864062) (lf 132507057873069) (lf 132507057873069)) (lf 3195235))) (node (node (node (lf 110510650499207) (lf 878301994975412276) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 7379562419573154644020) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 129756532932664) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 140753863868472) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671497359) (lf 92369177608216) (lf 10671497359) (lf 10671497359)) (node (lf 134702322458773) (lf 1099000913752653832) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 747672308155727880) (lf 15101305037) (lf 15101305037)) (lf 9445881521099733975230)) (node (node (lf 10268893331) (lf 113261777895476) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 950363984912433172) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 1153019371074240532) (lf 15638257831) (lf 15638257831)) (lf 3244331)) (node (node (lf 319523) (lf 1144008873956327454) (lf 319523) (lf 319523)) (node (lf 127556839309448) (lf 1044951123167608870) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007368015970476) (lf 8560036937906308562980) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p30967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5a7ddc4790a0a3eea7f2c1810a3207740e981af035603cc7f24fe780760c22754ce2704d63aa27f2c15f1fa53f8e23c8fba9fc31afc7efc3751d47143c751468b9fba0c1433b868b0a893f760b5816300413f6e25a84b306513f6628286e49faf1c841ce4fbf880e13b2193c50b09ea1aec7df4325864a12dc1934ea39d4606fa7e4c6a30a2e1c2c7e44f459e8a0e5a7eac093035d3f4e043807b00413f4639083a48f4b20343d24fcf88ee0ecc242479390261e4a7e6c0ad00413f2e34e86a10a891ece2668f5a8a3f144c28f47b18f661ec27e4c6c10dfd3f1e038819c9f8b1a247e1c5050dc13f0676d83088fb314441bb87d89f7f1bac7b2851c9f7b1c8c28085229f7705a424a4fb982023ad27dbc0b300413ed634d86b09f671aec7ad4fab8b423eac2a24fb186c60e6a7d7c07103313eb61bf839e9f57177436286dc8fb31aec3ec8e969f53141424a4fa782063ad27d2c81310223d727d1c0ff03f53e8626c84eb0dc93cd623c8f349eaf3d5c0bc87dd037e1d963d987648a4313fc2904f9f8ec23e76189879590061e527cdc7d70eb3200c3ac4f998d321a542a24f978d7e3e243eccea11eb51f16252875510261f123aec7ab0f5e204c3ed875d0fb206fc265851c9e873d0c40847fd90021ff27b6cf6d0eb93e5636486c70a893e4e23e86c70cc13e4608084449f1f11e428184949f1b11e424a4f8b877612427c4c17d1d793e1e6e883951b693e1623c84909f071f6c3ec42d9828e0b62752cea503353e060bc8ebc8147145c1c5861b0e050286050800d01453dfe28b838b0dfd3df628086e09e9b16847a64f7b8c3e188c2a24f798ce21a042a24f778c361bf27b9c70d0d2e145c33686790d823dca7bac6b50ab61a327b9c6fd1ee3183430985449edf0cd41894f538a1e3d4a7b6c8130fa53d4e28e87d310261d744088f529ed706dc07981d28eaf12fc23b87568f331ecc3cc4f698b561ad27b3c6bb1d323d6c7b2c7d31ec7204c4084f618b5619427afc5070bda1b8a7aec50f0d260db43754f5b8a1e1a4c1bb86ea9eb316ac3274f57898614727a3c5131e8d3d561ec83fc901720344054ebd8a220d9c0d981be8f8311dc25d84891d7a3a623abc48903361f0440687569ea706fc25186ea9ea3077c7a7c18103553d3634b85170b2e1514364860d0df93d2e0c281aa9e9319b433c85448ec71f6c3b14f478a021c6c2914f458eba3d0e40987aa8c07144c301420b806a082a7a0c5030776124a79fc5890b0e12e279ec6a30dfd3c662c48f189e770a142a2475b8fb61d6a3f9c5c301620a34143422d85821fcc3b440e5862215d411640e181c2003c0724f3783260d2a18fc65d063e3c8e79182408efb16ec79b477380a607f43b9822f0a4e14ac1048f311e6d1dce0fe87730eea201440387670efa08242948f3680c3018425c47a78fee1e9a79cc14705fa3b7279bc0ab05013cd627e84949e6716c4359422d83fa091c1164f3188721d9a3ddc7d10f753cbe77987669e5b109421684ec9e5710a427645d98b721762794c57b0a893c9e36785d49e4b0f7401043b7874e120c1db4f23802e0b82790c1fd0aaa0bd41044f1f814e04640614f1d8ab616ca78dcec90b653c6603482409d7f011c75f4f178cb20b6a3f3c8010fcd3c5602680208e5f1cbc3b94743900e1d0a397c72f0f360d1a789c6cf0bb13c4638e839c9e1f04641604f0d8ee620143c382c09e1715942fe4f098ae218d42c94f0790021fba1e8c3ab08560f42782c3a70aa6120c1dc4f03884e1084276478f900a1e3a373c4e708691b7e36f84d70dcd3c062bf824100ce01a435584b89dff0eac1e84efd80d212e277dc5790b653be63dc87ff8fee1ffa77bc5d505861cd63f987ec8cd31ee439a87ff0cd13bd63a187f3900e1e2239cc7390fe53bce40287728eef01242b582248e671ccc3bb47e18a5e1ce43f04ef18bf63bbe2df85c109d93bb63b988050f0d08fe2a28021047e151401086a5031e0cb2775c7751dd3201c3be4ee788721d02772c3ab009215ac1e6477b875601242b583ce8ea707fc11647378e6e1d4a21cc8050ef5001e1018007009a0b3c1858240886710e426a84329dc7102c21a47498fa21d22770c7451dbf20043db4edd8cb20b7a76dc0490ad6088a3b5c7ef0b9b20043b540bd8b9a02f4143460389fa14822ffc5ff0a66180a76cc20100a608ba76bc8130eb923a64748ed91dae118c22688f691d33b6c76b88ed08a223a276dcedb155e114c5594edb88d6117c5554ed988e2119422c8ab89daf23bc479845711cd3b560288573045d3b4e05e84ec817302d405c84ec9da3144c2904ecf8a263b3623c84b89d67144c7594ecb81be13fc0fb4eb18a2a3ac2764c3ef09713b1e6238c4509712c865908b2309713b162e386289d8717cc0ed8ec1836e008275fc3ab091e159c1e845c78b8e17142764ebd8faa3aee40687c08df3145c25c86f909d93ae60f689369d6f05a40d644a1894612843754eb58a2a0f64759c40708893ac61ec84489d5f0f6428984449d5b144c27f851e9d57101c2174ea999fe344c12a8d189d4f0674752c75d10261d52751c6eb1d431d8c3ed88189d3f16e42ea4e9d8ae216ec30545f3830e06d40ed45e18bc217cc2a24e9b8bc617d42a24e998a1612ec278851c9d2f05f40df40b3815e02cc2764e9583fa082a749c03f01bd) (ReplayFast.packedGroup 6 0x19944b951038ac60f32880c1b7020e074a87fc3e3097141a60be9068a1fb06dc08281d2a1f71a4c2528816a1f3159c1e450f78e1e401287acf830a3943ce05680dca1e30f6422150ef8102060c0d650ed8d2a1982875c5ed0ca143a625b81aaa1cf13a421a50e58ace0f3a871c0e9038143862d686b4a1bf03f401050dd8b5a1ada085c1050216008286dc70d0d2e1ad23efc6970fbd436630e8448a1af08cc03550d5812206c2869c7070d82434634b86fca19f0604866c091035d432e3499074a19316a42a250c78ad63bfa862c4b7035d430e1b881b320a1430634a82daa17f0fe41d88486a17b188c30f8f48a177017413b50b98cf61ada85bc4e70dc942d61ba902ca167187422150b1896e0752844c4b5096e0fec84486b2a15f13e40ab8665091142b633d8f849eff1b047bf50ab8b6216a41e65069836641a2854c01702d9429e7fe84ec9ff7198c7fd50a5830e12e2851c043079d3f9e01c8fe6a14310242a2509f870a418a84ed09b0bc21b9284dc69f05a6198274bc4cd0dd51ece76b8f630f663a5a84cc6a3070e1bfa84bc0390135425600d816ca0e30624838508786ee421c7ad509387b21112848cff31ffa1b82847c17b066a0672844c6632111423620584308a5f164c29787e4a07340c41fe83b1096640e4242508b807a0f2a844c3b10909420e28090828feb063c3fa508790321d8c0e150858e4a147a841c71b0a3d42060818446a0ff040c09d507d8c3a111a83dcf650a3941e62438ebb0faa147283bc187004141d635d86eaa0e70e2c7f8507185a2053a837c567079941b6302906b880e110a834c6bf06e23a8a833c187029d41967728308a0c708c419650618f1a0b0282fc6190d821bf282ec2f904de0caa82dcf851f1a05ac1e65059877640c282bc231064941562d883fb20a712cc35950318b620ffa7d5c00b0e893d3634d86b29dab0f641fb4ec38cc61b4a75cc039007a124a406c05f0971201e1e28f84900b09646e9480384c236ca400c5610ac61abc25983f68ff313f428f47f78cc6174436947f5831200823f6c6ad07ea3e123f4c5971f551f7e38690308ebb142c3ae47db8a323b0a3e8c70d1e991f0627887c08417155c10547cf84ae3b52167c1e11d71070628881c0845707fc115428184060b3a117c1ff045d08061008280876b0e9c1da43b9874e0ee2104c1fd0411083e0fe820e891311dc244448588ee1212375c50f0dd5071628881c4837b14440de41c38a22070a376c50f0dd91bc628786f0841b07f4106420783fa081a3e3c7db0f8d1cc63ed873080172004005474f90021d3a39ec8010e791e7e400879e8a5f201c29747b5900e1ed23b4c8070ed11ef640387ec894b200c25247a9901a1ef21ebc7a907ad1f363d487f88f971ea43f4473f8fa21cfa3d0c7f70f411d463fb87508f9320143fa474b900a1d2a297c7df0a5d133e3e784ce8f8f1f3426747bd8f96133a252c7c709491cc63e484a487af1ef41eb400b8e62002a7efc6bf03663f7a828c17d037f14440df4f8b8a063e2a827c18103a91bbe28786ee892314142484fbd8a263ef218fc587063d3c160198f048efb08043be43c987560f221e7c3ab079d198623e8660829f11fc0a745238a26148a24cc4790931124e23c8492892f11e424b4411875e10421e5c3ab079541360578e92879b0eac1e644458a2a1112292c5130a490f8e1d683e2888f145422344438a2a110a224c5150891112e28a844a8e0b145c38246fd8a2e1bf2380c5170e01412e0c281ae83b314640ec41d38a32074a0eac51903a9075e28c81d68dff145c37f47038a2e1c0a7f8c6c11fe13f261be8fc89f271a747c945f38a3217ca824c03d0131411e2d586b2a08b1b2436386131e9a3de435b5043831a0e140edc51903b541061698544a07f0f6c25c503d880e10d2248c4790d0a124281dc51507b212e281cc6630d653dae28c8f6aa06f0fcc25c50358906314a290c5130a413c1e28987250a491ede78387b6a06706140d650318d621ad43388f4c8a3b142c28e502f880e13fc217502d8a2205e40df4fc38cf63f0a815cf43072d3ff636286c30a89179e38c8ffd0d6d065e7cd81968bbb179c2ee5029898a0672813c7090d823d7a2eec5dd0a893fe638486c11eed204e360838b1ff12046409850f10221baa7bbc5171eed1e464008790a04b1c64811c6c10a2e1a5c7bb50218d36407e33e86b09ea71afc28783730d261baa24ecf53093a126c751501d8d361ad280dc67d0d6d40660ee81810a3203fc09d81d300f6021c0da8ec0a02f07740c085190202074c274861d088d405628b86190dfa12cc08184489f2314641ec8f909e7b14641c48f3ca027035c010448788ee121a808c5190a020784291500f8c0a3ac2806c1511fdd402e19b82bb072d402635a857d0971401e38390058d2e1ac23e1c3030f860c127abc5111ead3eee3448fbaa00715642a2500182f2066a7ffc2451b653ea623c8fa89ffb190436f4e978a220ddc74b4ffb88ee054424447c3808a088a0cfc7db0f85065e0cf849d032d3fe628b8ff89fdf11e47f74f8b88f23e2a7a0c4791e813fe6384861b0e013fde25b86b09feb141c2f686dc9fe71a642cb86ae89230f042484ff18a2e1c1c34b86fe892b11e4282868909293fbe33d8fa89c4b345471282491c0d3fb638c864c9fd714f40104fe98f56)) (q (ReplayFast.packedGroup 6 0x38ba8bac5050a0e3bfa67fc5630ace1b7a679ccff04ba09441348cf299ff45d4131824b19fd45d68ba8cf4a30b004406f5183861246060a382e0a2ff003c00d816ea2fb003400b816ea2f7069c04c51798aca088a721c3511c8545de0f68fbca2eb095c6fc5173803605ca8b8c565044145be01f8172821b13f42914107821a041c010516d815a037a8b5c29d04f145a605880dea2cf01140248492a227444c28e516589fa457e7c2915f1f19458e74d86e2a2c33e347c2814722bf011c0b6515d846a162a8adc5f30316076c3ed84e907c211120c5c4b5031611148acc40f0041455e2248447096a13a40ed5155807e010c24951539ffa1b8a760d13f03b2075c0c58ec0a2a303d407d8020a29f022403e8020a23b010488e514d898614728a5c5950f961dc2896c1e3225945266d883511b45451e273842ea28b12d41fd4f6d9eda41428a1c3e101fa11128a0c693064d44fe0da818703a9419e0da906686270bac189513d8a0e17e4371513b836a13b289cc03701bd44de2f786e2a26b181c3775077831641da899c0ff03ad44c627f85229af70b9c6bd50b18e2e42c2897c17b02f224d2896c37f01fe0762858c52309b2135c1c190b107061bfa1d0c38107413a960be8ea520a144ae2e68744a25317bc14c512782860642113c0450ad2089a892c5ef0525448e0238efea243132428e448989ee122288fc57d0af612e288cc445055a110a43ec55b10f9373e6e782eb223144762b2828f044d446e0bd819a9b9f446c6e74f9b9f361472243c3b3090d446e1738d92a2330bd46c647998f32206a7cec6931f3a205a774cee90f11428e6988cd502463542822d11107ed3aae2f68eaa8de31bc430286489fc31a6c7ba481190221f4a0bac5070bda10ba0b8c175002205c27b9c5ab07ed3c2e34b86ff208a1c0a71ec6931fc129de02080dc91b702dc010487d8ab21b7a3c9c5590d6d1d5e1c18ff08ccb0444225443d8b863c2a1e9c96511b610f40f781e7120225c44b6908307a5179e30e864e87a724c41e988b4894b1a8c88643d38e563ab44b483d312c61a6c7b4846512cd0f4e4b984f9097e11dc0bc83d30cca25840ab83350ead0f4e3958ead12d205e428888490fbe25d434986bb06ee39b40d9875f0ec21d8c3d484a51032100420183d31ee61bc2267c4d50a3d10f646d896510fa25c421e84cf12620dec7eb44cf887a3f244ba890112da25bc35f87210d363da44b3850b09e211dc0d98e6d0ebe1ea4200846112d2141c2f690eb085e10d42d090a2887b25bc4b6890114ee258c0bd88490bce25d4349843d1c7a0dcc267879312c1133e390867d0dbe17b42348968887b1a4c0bd850b09e211dc0d9837121861d843b1876510321afc25284cf0de20f4c21e84011ee71814221896a8bcf1c843608f730d2e179c37e511786f23f5a88ace9922271ecc3e9479382ae0cd4166819b06261e4c3aa5111807a3bfa887c3af09d921f646d896512e225b44b7910f10fa25d44b78e990fa63b5c393911112620dec1ce51119cda240243ec97106fa1c5435187030c3225ac43e845512cd443e4b9896f12da240453b8963221e25d43498373064d443e38a89630d2e443c0518930a21f2124861875f1d7642bc3ef8960a21b186c381510b8e4e39027bac7271ed121f634b871106fa1bfc3638f6910fa3dd2882c61908853db67b68e9891b7259446d81ef12ca1ca445a8ead08d625a2802c5a90d6d236e46d896e9eeb1c4435191051eea401273dc7111cf5442638883830739441e1c086270e05236e46d846d12cd441634d87111cea0df435a86ff0e061a042bc8f94a16b08e401046c98dfe1c0c73a86b50d921b1c7b3c5790ab6151246dc96f12ca236c7b3896d1d321f4c2398ed712ea24047368e3ca11306cc1ba86bf093941561188276a073086413b4fc1846609d27b3ca7712de24047b3896d09e23a643ea8ebb0912055c4b0867d1ce93d9e33190069e03158473fc5bd0a8939f61c086fe91b7236c4b64e758e22401246dc97311b625ba719c5b10d69236e2398a7712de3a643ea8ebb1202236c857896091b725bc46d89651c7a3a643e98ed71c66258c73a8e6d12ea39ee1be839c9ceb259471e871112ea39b60d990b49c6738f419d8f67129216c44ba8e2d8d2e1c4435a48db92de3a643eb875912ca38f40bc819d00da1f5475d84f911b612141d88e330b62415484483fb09661ad41cc871104fa0bec1948e2c9c673a643ea8ebb0fae1d644b28e3d02f206740cd8e6d1c663902726c5d312d139061bc839c9c67252427c8485076201b41cc8e330d5a0ffa719c69b02a2393418283091ce61acc12782d30b3a169c7198223002615141a78e410c6e18f414f85c31cf939b64a48e990fae1d644b28e3d02f206747368e7f0d0239d47274e7786e2258a73ac25b049e09a470f8e351cf6088c2bf800d048139b671e87111c5b258c7b3897491b70674036819b09f2236c2d8903891b7198c46d869b0d621acc1cc859d0b4e38b271ec8b503c624c2716c66302a2120c182830905a63b6c1118e6d00261b3c2a28e770b860d3c71e48db9292198c46d819b02a2120c7168fc11cf1392612d8e4e91b705ec0bc88db03c627d2716c663033606740a8848306123b6c7248c7918ee093c1348e2d1e0239d253bd1051246130c53b5105897e12ec492466592c2) (ReplayFast.packedGroup 6 0x144089812b15ad03ae02981212345009e257851709621464108802705160a248df80eb13e6248459982a3053e2c8c1b8832d145d248628b851514aa2cbc2db863112422c3c14e843f160924862ba86090f921e1c8e082c481d708440138289237e0a2c59780eb13d2145428c89eb09b6134449049e9895a12bc258837516420a8414d82a3160a2c3c59980530aea08bc2db86310ef2468c3e680e90c1503ae28a84ad095e145c28984b10a32297c52789ef06ea2c84150829b05462c145878b3301d203ac43c4921886a27a2469c395163d21e62ba86312345009e0138921004e21e45898bb9042212b4257851309621464515838f11a607cc08a812f162e2c140558f27058214ac2dd878b16661ccc76c8b0f069e0aa459048d384222ee401388791456086c171819303d2234c58f4a438f420d2a469ca2b0a2a290c58b829711a2234c523845d08d22912523c5150a26293c2298a4691a7145426d851309a217c47a08431232a2cac31f8a5b08ba2942468c5150a26234446991c308b617c446a4a43813a01645828b1702424722515c5150a2614640fa81f701262c7c58b8395147228d422a8a3090f3009c589821114560be443c4a2b963e2b242588b09035a065447f492185f224824f8c1ad03e92486589887986a22c6a013cbb904220a3c013887913e228ac4908a409457146428989ef0a2a293c09888d301d22d2c05691c493e30a3c43c8c4f004e2ee4108851509ba14642688a2b14820bec49086e518aa04c436789f111ae03a45294a4186a230f2490cae3189e137425884d105f20bec5bb86e518aa31040d686cf124128ae1478879004e2ee410885150a2612c428c8b4b025a02b40898059148629248e08a411455292628a851908ba27aa515c34f15c6137428b84b10a32134462181b306a228ac1c687d9187a0e6417c8c41035a1b8c5bb8921832a2482521cb4b015a04b4108821b239a037a520c37506a2310c61e837905f206b40fc48799772297443c8a4304220a3c52691d11482473452488cf23a713cc8444a418a2a12bc46880d9025a29145af8b510c7a11841ca8a5114823dd451a51cd81b222ca524c4ad026204b45af863d08aa113c51f91cd1491293628a851714aa236406c844f1499474628a851913d6233406c89e9889e27a2521c8791772084428a84ad0a26293c469813101b2291c22684511486296c8e6c5ab07f921e652e828f1772084428a84dd09b6144c28c8115183206cc8e083750d7e07043b2881b239a21e452786ed0c0a181c2e78a5b23a21c9c0fb51d1895e473e35a86b10b2e3de2515c51508ba28aa8e6c1150a2a12bc289851908ba11cc2378a5114823dd40fb51cb85f206b28c6c6832319470628b851314be145422e8a54a37319f43724c198a3208444974a5d804e2ee4108851914ba04c460c892f0a2a03a44aa4c5d8a2614640fb4c19851e144c28c8c5d03ed297601380ab051e2ee452e838f2372045460c51b99772009c52e838f01560a3c17185130a32317408e8ae915ee16e4100877f0f3e3cdc0f94c5d871e02ac60ccf27058214ac2dc85bb0f161ccc1a78ed92372326252ec2110a2614640fa84b1035a0be44a78395145b0d4462e4027851e2ee410885150a2614648e0802714ba2b7c5168b49023a30640fb80d9183a0e5451c8a35238f113c5194c19985a137425884d103d206b417f8c350dca1b3c46b4a2d985a145426e84af09621464268812d015a044c0318bed183a06b417f82f9186a1b9460c832b0d9e0c3c5164a5d804e064c10882e30a2a144c28c813103ee30748e380d314ba47145a44a5d8a2a14648e48a5d12a947261c782c10f161e7c1a551c7826245b45a4812123852976074892e804f29740138b72a38b016408951c38a2a144c46988d1089e233a013c28f185a144c28c81f503e60e3c08a813101b204b456f8b49009e009c31e82c90f161cf403c83e507d23b946124a5d851e30b4108851509ba144c28c84d105fe07cc61a86e501b21b3c52e8a53089e292a8e0cc15237f0a2458b4b9397261b3c5c651bd882e3c128ddc6cf12b946e666082a9180946a60558f27a3520b025dccb0b05120a3c5cf8bb517462eac1ca8bb9176e18f45d18bab072a16e48dc4bb98b7218c416187890f7a0d445d382fb1772153479351b985861e1c21c820101560d3c59f82ad175d46de0168206a36b46d463e8c4104ba2f328dad1b5189609845e251b584b2099c5ec51b384ba098c68951ad8346449a062c02f076a3b84062476b8aa246b43b585d6a36315c48d7c54b229646b60168e94a35716ec16291a99dd208028d2c0532349469e1628ef5018d46962b991a3858a3bb411751a18a4e14ac2eb519f815208026bcd19f1af20bcc706519f85d20b9c6b8513386fe44ca8cec71d203d44ce0f19132a33707a41cd42dd8cb20b728b6c037025645b2559cab3155e115455c4aab88ce2aaa8ccc45108ae2ab2555c45b08da2aaa559c44f08c22aca8cbc5bd0bf542b628290ac8bd318541ef8442878b140c20385e9078a10ba853c507214d46561fa855d007a0f3a8c6c1691f1e463424b51938ab215843575191828a02d4010518f831a0dec0f181d8a31b1a6c0c2918b8d6606b48c4c03d0aba0fd41e640e3851201040715187a30e38646ff825319f1461e8c3824704be34128c3cd230492))) (q (q (ReplayFast.packedGroup 6 0x1dcc16082c5071e18ac2938cc90f9f46e439647738a2a146408a811d0ee6044c152829d054201346048c9d04560c44642477396c2149c161839516a1151e03681fd05260a442a387730f9e248413c892100da1454256851302520b1446880d907fa2aac8cc8a4e8f9f145c28c8c0900a208ac185834f193a0e341c7812905811dce28a85190ee602b40318113022a0aac15382c1072632723b9c5170a321dcc5b0811d05820d441a7838f18de327418c838c8ee7145428b85bd0b0a18a43158a608a8f30c44908c290f9e2fb415482ab18422d241c9811d058114a600285d501d6009c171852905260a443dd8c3115f6151c5158b610ee6302428b8519149a32dc2a582090ed21e241a8834f18de327418c838d071e279a526c27102422342515c5150a3228aa3ddc5150a3224843dd8c2915e629345158b5a949b24843b98c0105520d3c64a47bb8a9608243b487890f762b7c5268acb0ee62b6c1a782a915d9293631f82c307260ab457647bb8a2a14643dd8a2b815a2bda3ddc54b04121da43c487bb13cf18fc16147bb8a9608243b487890f7618fc1624529800a03ac1718529051a2ccc4908b2b0a9608243b38ef311a7234c14f8b0e91a715cc1178053054a2c12294c0050baa03ac1718a2b0ed21e24294454782622eda294c2e30a520b0c51587671de6149c31e8cc08a4f18ac28a85170b920a7c31482a50ade15e42a3863b16be149c60245479802149c5ad452987260e3c17185170a3228ac1ca8767152a31d477982a1071a0a8c5b0830b13cd00162ea80eb05c6145428c88d30a5200140588547159e18dc1618a4d02260a8402c839315d9293617180eb0baa234c2948005051a151c31b82c3149a0e4c1ca8a94949b29347978a2a952b31d414d8bf4949b181428b8519045215d452d8753056e2d7c1858631071a0e3c1614a2b83fa082c10382091e4200c42a5855114551eee1ca812116a1151e17185291529001617180eb0baa234c29480270526151c3b3876f1de610e43dd8a4d0009291e2dd8200800b001401a85570a52291c55883b50c6e2ac428a8513058a11642378ac30be22ada558c637058a1454289846908a611945584af782564712523c00507ca0ed42098637095a0b141fb85150a2611a42298a470b5e2b0a002c0050b763092526c54705c6010c2158563079a0f945648a4c8a8f0b8c1038547041129362b1804308560f3452685bb0ece10e410080a501be2b3e08a86370589293654a8a4c9593152c31a85712296082254ac63714c304a41624a5f822a037a002cc250efa08041a78b59000a324452482a717f9293656f83f51851151e2aa854b0aae151c01180290062293452f8b85195a0bf41a88c6494bf10ac1e68a5f1d7e32ec8c48afe94bf2b3c1fa8b888a5307f43c587870b9a10e410582070412000c01480310a8e14a42a585550aa228ac1468201149b30945b98c350856123c8914a2b945632ca469c5d511a603aa4f4c20713d20822469c2e3149a08243b4878911a618dc1614a4d8a9615545958b370d5a2ce24f4c555166e152c5958557164e00a40188ac913d22c222eac5d501d6009c1718b171886297c1498c15149a1d9c779843914c2314415482ad17de1dcc5a54a618b761df41008b4b000a0a9c5248bee94bf17546218b1701d60b8c1468c4f0aa2082452ec7671de60a8414d82a316962fbc6288a5b80a6292252ac05d0041286e1cc8ba2940b0e6462c49e780a608aa2eaca5101d60b8c58b828d189e154410487671de617545f7862d06223102316c753045615d40298c51054a2d2a304c5150a2e146431645d585c60a34627855104121d9c3b687a10ee21ce43e480b10a2a145c28c829f053a31445a585d50c1208c421f862d8c5a286c1b98a048c5b145428b837506e22a52304c60906160d8c17185150a2e0d3461e82d118820e441a281930c5a0dd452a887b01d2008406a88d88c5b144c28c89e710ca0e6c01080d503e518262db8519048215bc2bf8c4b0c5a18241b98a5386ea27922eacc4f0b6e145426e851709a2005c11c8233069a30f4170865918aa1b9436785d514c2181c5294a51869e3052526c1fd095a12bc258820b040e3c84763803118aa10ac75f8b7694572bdc5c68cc5195227a624791948a4f014c11740eb804e03ac4f4852717c20a4c490c5790a2a145c2de86410c51149e5e18a2b0a4d1cbe399822e8a4f2f0c2938bc30a2e14643978351071a0c645e4472f85c62efc2ba8bc50a2e1464490838d06161d4c3978bcc949315d41174a458b763c9a51cc5bb235127a601380eb178628ac4f44a358bca1512515cb9717d20e6429349e9804e2c345e28bcd072a28ac13e89e90122144c28c81f7172d28ae28a85130a3228e451a8b9703ee03648e349e98a2614640fa8b968a4f0d3c5e840eb804e2c341468bdd178a0a14075852712430e545e64527851a2f745ec8bc50c760a14161878b0e66149c32582a5053e2d0c5df859380a615cc117452797ba18ec161878b0fce15242c985150a2e15bc2b8862917c103ae0758bbf053e0a6c14e8be117a22d0c2db863107260b0c5f487870f92149c21f860a8a4f149c77b86cf0d5a2f92075c5150a2e24845a180eb17c215e4314864517d103ae318857501d5248605885150a320a841528bd117c20e4c318857505861e2c399822f009a) (ReplayFast.packedGroup 6 0x96463c4aa981d22cfa50cc37114312a765e28c151696314401685550efa3cc41074a9b94ba31045e2824717dd297652e8bbf04b22fd252ec24d048a2f32528cbf915da285e2bf8a1580ba0902509cb7d049a2dba508cb9b049a2eaa507c4af09620cb24f9cc89049a303243cc9f310f22bca4f9c26904ca31f24f6c9ed17de2b8c1248bc493db27b4122824f15ad27b656d825b177d27962db85d6919b10fc74e487984ce09a457447cf8a2614640fa460980720272294cc050d9e3032146cee9058d001629487cf000a29446214005800a0304146852905220a5c10887cf13ca087410d838f095e12c443c89ed0c1203d407d88cd0a7215042de802105620904168832893db12bc61080a91e4e16ec1a88c9d18c224844f5c2fb0d65279628a8517055e0ad42de85850c52190c1ce4879824e00123e7c00501820a34294829104220de428b851912be27944974529851a0e3c00282e3050614a43e7821113d60a8414d82a310f22f145a58bef142231424f5c9ed18851f3e2948283051a001417187cf13d62f146218a5d236d27ae1c782e313da21e64f5887893db145428c8bd1236e1da43c48f0f05822d5408a81230226016457649eb871e0a8414d82a3073227aa43cc39b172e0a8414d82a3236e2cfc5cd8a0f176d1f3e2948283050a0a341c780050436087414587cf05420a6c15189ed07322e8c59f8bb517362edc08c805310f127be187894c93db31644f5ccc916ce304452d8eed1e1d1f3e26e84d119321f3c4f582fb0dca46ec65049eb8a2e257c25784b1065227964a688d98d2641a23e7cc750a2a145c289851913de27ac4f988650f9e27947a988191f063a644f6887b18c20c3c5fc829d053e2d5421f8c9c90f7134417c82fb1f191f3e25784b10f9d14a61418285000a0304294887b11b20a6243dc3630a520a1425785170962146443d89f310ca0dcc50989e490f70d8c2948285095e145c258837106ea21ec5178a1386520cb4169823b0a8a15842ac86b291b3086c10e88cd86c612bc28b84b10a3223344f9886506e61f3c4f248cd86c612bc28b84b106e20dd443d8a2f0f9f0ca416882d3047d182628b8519119a0dd446c452986c60a0c14680050182084414c839b142614a43e7829f17c208c45a1843f0c11284e28a8519053a09d409791c48f9f0b8c00291b70ed21e243b787490eda1e84016828d07360e7410880c105320a0c1c78529053e1f3c13e8a131e1e31046288c4b142e3cdc50a4a17989615c431585f10bd646bc56583e5007a0f3250ac0a70a2a144c28c8a15018e104c0f980950c662acc21f8ac2942b144c28c811503e5284e5a58b5b16c2283631a82c28f9f09c450685130a321f3c0f94a0d84e212c40d6815f02ca149c35683028f9f030409b452984ee248415b428d851a18b414687cf000a03041718291141a0a6c15182a11492284c1ca8bc50a523cbc8db4a13979a2d445fa8a11a36e283e7978a5a941b0a343ffcc43072a31d2316c39307223102146c94f0c5a1f3c00280c105c6144c28c829105060a3462e87ff03e9149e11882330a4e46023ffc4b1012206b413a814702ca08c411982e10a4f150c010428d8a2a14645cb8ba3236e1da43c482c1022a048c14691c50a4d18b63ff894f0ffe1f3c00280c105320a442e1862d0a26223c1818f790b3e282e11a82768c5b1ffc28b851514162a8c00280c10f9e18b462e82910532170c44983031ef2167c13e8455012a2a72505c00501821f3c3168c5d0532174408a87ff05c6145c2898a0b0d9a1aec27a8a0d0e5a191c181827d0cc61a0c04a86d3101e3e0c28e8e9909822a6a506cc5917d208b611691b69417282c84487ff0f9e13c4181867d0d062aa2505c00501821f3c3168c5d053217443ff85150a2e144c28c8a191426283c5058a172252116c50a4a0b8d7613d450587d510161b4c33183029417115474c844f141628445068a95812a4162316cba7095e12c41a68baf06a22a543168b9e959f13d484447ff8f9e001406082e30a2e144c5308c5d022a2b3c54a829915ee31845e88c43236e32943b687690ffe1e24162862b15561cb465086cd0aaa19543334af786d2145c28c836506ce282256fd12b01852b3e3e78005018212bc258832906560a6c1484acb978a312c62383e723612ac6646839518b12aae28b85130db21cb254ac5170a320e32530cba3072a2eaa527c513096214640fa81f700f606b2526c0190a89292662883951909234e35d849c8f9f08444a78211095e12c428c87cf11a624bc52482f90651234e10888d318322926289851712b2257c84484f509e613c44ae895312ae1a247c749e7825e3f4c14180be91a7146400280c104221f3c25784b105f20cac14d823b052e24bc25784dd05f20bfc33082110a2e257c28989592112210c27a8e9b12b9234627890888f9f084428b8519125e257c7cb894c8c5b0a6c19545d5895e145c2588519071a0a9c195454780a22922294c5170a320e3414d830b0c5a2fba293c5130a3204540fb8ad2851b144c28c8115023207dc59f40eb86221d4a013c0ab04010016075802705c6175400285290052081c3b387691de61e242a3828d05322ccc49088d316550a3601380eb0baa001429482e30052081c3b38ef30ed21e242a3828d0162149a3b9c4dd0a2e144c26887ce8a4f137428b851309a2)) (q (ReplayFast.packedGroup 6 0xabc2c286288f6b144c28c813103e5199e14180208a53264c1b989d489bf1614120423f80563c7a002c4df0f9e001412184af09622b5c10d823f0d661ad417d82ff029e199c6208c4b187a09541358bef15c614a41a68c428ccf12c426f814f095e1ad41218b0f10f201742948b0d0652090411e8283145a099c1a78c288a53017426f84db09620de41cc829b054e09040d5823d161202fa11fc6670a52001412187cf047e0de42bf824100ba0a6c56b84af13e60e6435882fb143e28b2333c529000a090c3e7823f06f215fc120805d00320a9c154829b15ae08745718c1518a22d2c055877d0efe1e0c3fe87490cce0a3c58b8117004a030a3cec2ff0d61199e17184dd09b6313c2e78f790a8a315432986cf0a9a199a294c5290f9e08fc50d8c590a5300143e78a11047f2b5c3e784af233a0014258839d0d5a08fc196879d0f6a14a45038c75049a2fe23dacc4318aa21ec627479d85162484158423f8f9e0e743568ad7043a12bc8ce84dd000a090c2bf879d047e090400b801900c61ed417c86610a8a0a1415a89210fda281c1a78a508fdb310c63a826515d91ed600287cf073a1c9c56b84af233a145428b84b1035a0c14170853f0c520ad414587b50fda0cec6408c8918ea21ee3678a068fdb145c28c87ed1236236449647ed8a2e284c1b989168f6b1ed450985170a3224d41ba899a8f6b145428b8a07152e2a4c54c8607193908fe3ce800504861f3c1ce872715ae08742bf85b30d5a0e6c10d84dd095a12bc28984b10a3208e4194909b05a221ec17c81ad047e1ed414b892103e60ad407a802107560fe23dac4ad07f20eac77f80d300411e7600282430f9e0e743938ad7043a15fc2d986ad0736086c257919d09ba0e3c17184db0962134402e87ed07ea0904185832921360b4417c823f15b602640c98ae9085e0a5c06f801d014a15142da8af306921e6c3ce84390f6a08046168c35184a46f45b94ae98a2a136c28c84d1051e248421882b50bf6044c2da80a515d20d24579cc1d069e31d2574c79b0f3a10e43da8201162630d46128b7308323c1256dc5b307ea04c40978adb052e2b7e8cb82b495af1f3c0028243095e12c426891b515362b4c2bf805d04820de4194839d07360b443568309034e00e404f87ed02dd2b4e5698ad7178a097c5714ad784ca096456b4ad398822f3412d8ae8943f09945814a1194220e64646824d182127ce5d58a1104ca0174569452993e614a4367824d1901281e28b8519140e2a641b88a1e940f0dd41b98a0694a330d43678c2c942732843678c98847f1374268828505060a24145823f0dca21845c984d109b60eac21b8a13198a2cdc656841f10a5284e1d586cf1952120c42b47cf8a32145c5798a1318860e3400287cf236a2a6c18c83030d5a3162509caf3000a284c3e78ade9427145c28c838d14a22c323e7c7cf14c22bcc57b8a13175d2bde3e78a110009284e10e84dd095e134411d823905360a9c1548af70d62426c58d83ab1f0a284a58dc4dd09b6145c28985450b9e177c74d872c95ef086c26f84dd09b60bfc341907114263de401085cf051e02fa56fcaf3000a46d454d8a5114820a6c18c83030d5a2fa412c8a2c948331d412c8bd093cf2b7c10747cf93ce1f3a509c5170a261464449888f10d6234444649e793ce29041ca800515e62c6c52889e71426069c5588a5d1482293c57b8c4306321ab41824af7800a136c25784b109a22a6c19582fb10f646541598289051610dc1ca8b77237e311c62a8c4f0906107c4de4a4f825e3172520c00515e62c6c52884df1426069c83884af096231d46208b7d14822a6c19582fb10f627cc8ca8c790906293c42b8af694bb2484322877294830c6414d8a2c9427279c0028af31636294425784b1035a284c52e8329053629041ca8a2c94bb0be418c8bd118ea097c5764a13895e12c454d82f90655279e0028af31636294425684b10a32284c43589e7035a31740af8af7047203ec03549e78a3221ac26f81a720e2279a528c2430a2e14641c68a511885284e0028af31636090c28b85191642284c1c68a5198ea09341328a509427001425784b114ba0b445098c75065a0964132823917a22bb443d82fb05f22bdc8ca888d19422e042418c9094bb12bc258832b047229740d6815f109e2bda52ec4b1095e0cac11c84df0a2e144c26881a720e22bdc449888f21120eac27884931119284e00284b106320b4452e887b05f60be44f981ad142646545938c79049a2ff2590c00515e62c6c28b84b10a32310c1c68b2106320b4454d887b05f60be462a81ad16ee46546238b27890622344f34b218a32145c621838d095e12c4590832a9637145c28c8b1b18863104625838d04aa2fbc590c29b063229065208c149637145c28c8b0d071a2c3c14d8319145a099c6348351185128b65168c1c961f2c3c5fa825118f92c3e126826718012c3663a82671929279e4f38c5c942328445d1423d8a7a08f40104b09806e017404c8241019e3faa582c57f04812bfe02e805905652bce3168af295f70a0c85a4af38a3224dc1ba8af295ef137c26d8513096214640fa81f713ce06b40b28021050603d406780be93cf137c26d89e695e7145c4d549e78262279a56dc4db09a203642184acb95962b6c12c8419162d2b6e20c8b1e959710645864ab3895a12bc2588bd51d8e) (ReplayFast.packedGroup 6 0xe140ec448789ee121a504c36506d22822549c25d159129ee12891a494f305f484348018ab220021ebc26123650ea61d483d694b7145c52d47ff8ace1ffa53ac05b2359038e05880e294e71ca47da4a71897e42ba534c1e72161089e17f8226893b1aec1b7849c8e03112422383e122b11a86350869d1f2a3dc43804a6780be0fc41f14a5d83ba06040d78f6b1fa5296e23d83ad0d2e12e21c8cf8707220e4c6d94a5187023fc2527c71d149b19f436f4a438e4e0e92520c4fd1f0928ae1d783ad02061112502c6cb09d927fe679918693eb0dd437581bf894606fa44ec51708f60eb435189f4912f0dd4871489593f605d444a844f08c2225a44ac89d08aa22520bac3ab075e05d24fec3ab075a024c1fc49fb87560eb47b949f988f60eb434d89f5830a12e24f8c15710ad27a6108827c924b19f4803491992320b941738e1a923338441768e62913f227c44d83b31145238607b840f0889237e38690d091bb13f424947ff891e0f3a3ddc59f21911ed62bc85c50a8916a67b28f52845b07cc1cd420b812e16c413e40ab81561454002896b0a2607f622e896e8157001428b897504f602ac4f882e30b5208b458b8bc5188246dc3b687a103fa082c1bb834683fb07f4502892c845b02ac0fe89f1125a1ed41cc827b05c60b043c585cd045a2fa23dac5a9015609ec4f882e304160ddc160878b0b9a1e7c1168347179916a628c8005126108b68db89e8841709ec1718c4317a208b459141fd815627c413d82e316162e5c1168ba2815700144f88949125a12c42d480ab03fa082c3ff81ab035e05a451588b50a2a25ac3da85170a322aa44ff89fd13f212ec4fa47b58a2a144c28c89fb155229c2105c0ab0b5224b4002839903d2316445a812102522d9c5158b0283fb1374002892d01563eec2d489f11292136c25884d103fa0e643ff81ab035e00fc04b80e1041610bc87286e4841724b42d481fd073202ac00289f112921ffc25881ab007e037405881af145601b413d82e3172e2e8c59f87bb02421ed20fec4dd000a24b4055819313e209ec17184d1074a2fa464686e303d207f4070842b195e082c521876c815716a449680ab1232001428a851311c2290446f892514e2237453c817901d21aec843837914cd237e526908909ea117446f4a4d959e29ca470c5150a2e144c4708a7b08ba29d2516c4c9099a3d5a48cc005095e145c289851913fe24644fd84c313ea46744fe49f586c60c9c349837913e902ae002892d01560e943938a2c94731d9440d86ec945b1454289896f12e2283e22d896a8f6b2e8c59f8b9f14722eda055c1150b5200144f88949125a0e64098812d04ea0a6c1548c5918722d9c66480ab145916a600289f1129224b413d839b073a283c3da827d04ea08cc52681e907a600fc26886ad0b5216c47c283cd075603447ee4a4d800a27c44a4892d0736283c3da8275007e08c413e857f073a145428b80dd21e602c415a86450c5214fc35691810605283e496839d073600144f889490612283c09886ad04f92926534837513e9283e18483010cb224b41cd800513e2252428984b10a3207cc0d6803701ba006c1708231141d2906257919c8f6b069c3da4a2d8c6e46aa50fc727073927ce2b0830893e32a6c569805d048624b400285170a3246d4508837907360e7450f89f3145a46245598acb14de27dc1ba89f0945b136c268843493e715fc2ac86470e3a16cc4f985fe943f00dc098917b14371ab418443d18086158c1e84a1780fa3f02509c6170c2215124f9c4db09a20fd4218492d800a09ec4b247ff896243323aec5cf0a89175602991a2850f1d741cb427b871e298462e8a6115620a1c28c8517071e24b41c687ff0462175409681310566297413d42878a32145c1c7892d071a12c425787ff04620cac16885d5000a12b405882a1050e29842a089f3026201ac13a804100411ffe002894914c20e3c2ea800514261ffc569813118b9284e8da8041044615a450b4a07808245e24f8ca4118851ffe2af804104451dce09881f68bab1754530462d9e6246da2eac62d0ee60e3c5038a4f13e21ffc50982f90ba9284e527800515a625241538274940f2d441ca8b4a8ee71dcc55849f3871e317248dc1b3205921ee28b85130b5a1cb23e1c55f140d1dce530892d01ce0e3c00284af0a2e12c428c87731236159443d8647140e2aac4f882f90f8641741c6487b8aca317400285130a3227cc01d887b044527ce25789f105fe1aca4f8c513096214644f8491b81ce2984496877314260e3c62e80050a2614644f9891b179a00b4620838f05c6191c5558c890aaa083c3b787491e3d27ce073892d0ee6284c1c78c5d01ce0e3c00285130a320e544f98a1b123746d448d4a1b85c629743238aab18aa0a6c54e49f3978a0e3c00282e315362fbc4a491b704ee1d9c52e8ef314b629223b9c38f0ee627ca509cb1f072a2c5a3b9cc5d000a1dcc509855f026e281e1398a06942712bc28b84b10a32285c17d832b07191dce3b98c5d000a284c154864a942f12bc3594a138abe09bc09b8a078076088a4f9c38f18ba04dc50389f2942309c450b4a0798ba001428b85130a320e3418c8a9b10f625224f9c38f18ba04dc28985190602069c0fa492d8c5a1ffa48dc94904fa21ee04881f490f3106c4b447fd890625b23f6c285050608f452682408f9f)))) (q (q (q (ReplayFast.packedGroup 6 0x460c17482f71c25460e6b782eb1ae9460608d8d3c93cb18c44f2517b801e0a0c111420d848e0832864c18d219213ac0ed511b8672446a0e1c17d03853f1e2628fc68ef31de4010808307f145e63958524a11b0da43764f21836a074a16ccd6705b2370a648c11103f62a5a1dcc0930a060eec7a08c9107f205843bc80d12119056e0ad8f21077105660a081589c2b092412d8e289aef45e46bb82e91c2945e617982e71afd4566206844aa2ab05140dc514b89e213cc4de48059386113c4e6480383d2024c0d8452d90062012140c52d0501087e5be8297043d44b60d781ab00b200e48c84c4398860892895c03b2253157c112512388fe11e40b94e5b8c6e18cc72d5113830244b25d3c2ff174d443e88782a10521443e0228b7d05420a5a886cfdd1e6939960f683d281d709340754e1d9c3a384c1768e649c3b0b941738e1ca20f0df435186c98e221b227abc6990d2a15147a48f56a20b186436088dea1ff00ac06150f59c0a38641288dfa900b362c6c782671b21200e401825d1009200e4018db8a1e73cfc87f50e58d260c52871ca130c91437e0a2816ca1b311e423e868ca1931a8c38250c7820241740f284d509b2111485fc4b503a542ee30e8f309b0306040f081d89ae3360417a8d709fcb3f940da8a5ca16b1a5c38690e083830dbc0e050b19d6a3ae415582ad065942be34b910698633e5461850878b4e16747ca41c19ec63b5c0e050698e323da2403c67f100d2bb60428aeca0bb0794768448589761212243c4bd090d1fa638c87e8893b13d424e4527828e149a0c5c18703153c2e3868f0a8e2b1a5c38a50598cf63e2a82ac2fb20a3196434649f583663d8c76b86bf13e93dc61b78607037d13360be8f70838307040e184cd094141162f88434a02b16741ed83f68ddf186c46f41bf9dae3d8c37686ef099a06fa803c6ed0c0a3cc27f5c29716fa0a427ecc6990d693f062ce86b49f7f15843464fb785e21b4a7cfc6271e613e5e19b83969ee71d543ac8ed70fae3dca7b2c06f1ec93e1e7c187631ee74534265902c9d47130c0bc83770d26444c51684cb1d453dc63498ea29ecb0cec0ce4f578b421ada2d1c4c3185116662d185990a893d1620580be9e6f11ec8874f3182063bda797c5f90dc93c962198435091e42da790c7510f71121627884849e1f11fc23e82e09def101c2234ee98a2a3efa1e3c3c709252ace2038ab29673042459c4ed9857a3b1e0398d189d73101c8784ea5880e441274ec3df0891399e1ec8c7c9cc71b045f64af384722bca708cebb217d33ce25581831f6d0c5e1658316998b0d446d54cc18c0e268265dc5f901b22e0265bc095185932be2b18efe995b1c243609014995301140b94ca19942376a3ffc0470ffd32961ac898499430e546e04c9d830a0e3264cd0f50f5d325628380d90bf240f2648c167009532261ac897a990b1a2479a4ae9849e151a0c7c07f031e2ba2640c6891fb131f608190d898f3018c1204c758ac615847c24c6f807e05ba634c4d71eed01961b88c6480c301940304c6589ea3d5a630c0590041317646c899898ab274c4db83b3138531460108b0901ea04ca627c4d51d5d311e03d8b090271310e29b8020988319dc3304c3d8a96083a61cc9d10576255a44bc1b3112d30d6480821111fd2f6605984108787455406f404b87863ae48aa916700951bf65ec861909aa135c22184b30df930c67bd8bec985b036409e4c2989ea1472612cdc119e2096c6ca4c218ba6275a60ecd4d1a3e045c6ae4c198d4a40fa60ac5630791304632086dc981b025c0d64c098d0e19d42a24c05846209e2600c1b306ce3d140e04be18d460e1c5f04bfd87b20fe25fcc21d05251de61d68f248e3f1c7c89b43a9845e0ea43bc4bf587b241147aa4bef8f5a0e5a5f6c6a3070e1c125f4c6a3070e44325f2c23104e92f86389910c97bb18743254bd98e26147a3d4c7a90ebd2f562018ad6961b08c45864bd182f23a9482882e91f3d2f361f0806a979301d40ce4bc580822d225e1c2f31c392efe79f8240940b150c2a083af14092ee6655841f19850c9619683250d3e0b7a5dbc049218d2ed60388cf0974f01141124b9f84220c225cdd18306052e5e0a382de97271a9434f8e9a971b03ec11982b2971308441484b438e162d0a5c2c2e91ccd2e06108829896fb15941124b778b8617ea5b9c6570d952dbe02c809896cf0de41704b61864a0cb40c482de96bf159c0218efe96b708c41574b598a6a14fc2fd4b5587ba0ff25a8c0fd02752d2e07b90de969315a41124b438d821b8a59fc61d21012ce60878020965f2cbc13e46a18d42443259bc21b05312cce2ef8544965f42ec04d47158e2a0e048864b2b86f20e6a57dc2b715f60ad2593c21120a912961be871509492c8e1ec88e09643017404e48ed88c223b258fc4f322992c6e15d82bf11ad2c5e0bc8fde94cb0d641ad8a64962737441a78da6961f31346588635197d2c36108827496170eb423d84b89613033c06a802095d303ec11c8ae8960705fc0a74af7895606aa11ec23d04812bce0c1806a95db0f7486b4ae987ba01aa504c36714112b8e1fe83f915b7157477f48f588d6119c22888f495af11dc27b87a89597215c0104ac9909a0082559c61d21e12ac60c290cc95570c24180865905c121a64348020953b040c8494a9986d20d944cd4a97831a) (ReplayFast.packedGroup 6 0x20ee42a845b112a20ea408c51903022c2c34789f9075642b4939888b110a1afc1b488111d3149ce1d590ad0026007c00e801915963a643e98f631ea6218a454c18114b5225642a8455112a27ec44c48a18756228485688a8a4db1a5c939926c8e2749dc3898854a4eb1c9475650fb82f643ec7a94d858d7e181c37648a3914e228c7b6888a9ac303a41c68d608e271c4c7c0876510360d9c43186bf162e1bb4347860710be0d6c1ac884b10c219f438c86b08e27004c00f801d00320d6c42088612502218c1b48d85103249ec7a3926303ca2b2440f871308be212c93a885e9b0b004c0c9801f075642b40b786bf003a00643768f530c0e2b2442f83850e323a0c6c289f10906212c33e8e8aa4ef49dc420835906b649fc93c92818756004c00f801d00322b2c8568860a4f33e0476b87d324f149fe34b851703261c3c91488612042212a93ec1b31ed949ee7c192799d322172051c697014549de1ad927681471c340515277a0e6218293ad1ad109149ce7f881cf1e8d23761d58013003e237452092718d0605b2937c69b24d9490e3419242a4db144c585512b84e644aa935c1df074949a61bf9232a4cf078c905526583c646ba931c69b0a320634585526189c6137425c4b338bd62cca92fc5610a891f363e68784a4bb025409d50558ad24152164c63d024e0b2292dc5b9233d49660b48f40a4af030414b525582323332927cce306a2339a899c1690355424684883ab215941d6614849b20e93fd61b191408fc3130c8a041ff83fe15d43f04c1184b238a2199c9750666492c608896512de212407f837f22663b04233896908da3fd2608cc1106da493a608d24b12e625bc90589631ea6205c40c87591f06304448084c30e263a6488d896112da054424a4c1190920d647f28960866730444b9833312e13fd68ef8966866717b442485070e320ccc33e8ff50d861fa48754333a4161c6492889611292258c1998ddaa4a70dcc38952518b5a1942608d24b12e625bc4b889690e3249444b0867d089e25ac0809253096a12dc22484450d5e13542738c10a4a7074c274907ca4a325d4928890110924062928d20b12c60dcc90589630e271a4c3898f52a49f482c4b14f9183a613a47c8524d83ca3d1a924c17b2491492e8418972a49301c4262833917df2fbc0ce52478e364082900c2471c9519d633a9200a48b1a6c91f47998d364382389c7991edd1bf638986fc9edf05ec1668f6ea48705a424b524182d247da5f4c70d17d148fe39290e0a47b1a0c79a523b86b625ca748c6070ba63a42888c1e51e0d43ce0c6869b213d3da628f85ab1ed213f435b84b321e53ebe2628faea1e70fdc1fe856722213bf677e90f29d57141c75552399b3609846c343a386f20e8a91bc6990b2e1ad291ac6990d2a1944780864e97a30cd45e850df867e359a36ec50508f242b433d8fef0d6e1ac41d5855d008e12bc34c869521be15147fe86dca467078c1d15231815a3a4a917c1e91fa148b60f488b4a4570ecc4b450cd83d24332914c019003e064458552279c5e097471146c98d2e1b22814c0752051489612d8d86a447011c1e54ea79d4e39b25e8c3770d262f42910c4c31ecb05ec7b25091a15a19ec2828cff21213cde00e801f03723cda90fc1eb0a492f460d98bd08dbb3bbc36e47fb9de61fea90ec30b05c1379e2418de6a43712cc357521987ca026a7cbc2b91f2d485e08587daa42b3b6c24b52138d36418a0dfc36f037d484626790f0a41f20543af86bf09423af27f4c36f037e3fa2906c4a30936067289bc721226d482e07f8a96a41341dc25c4f1d8d36407478e86b0a40f024409952058d7e1bb23e8c6970e1a1f443574cb58c6218ec65a52038d9e314a900c6c3213547fe0f78522a3fb078c1cd51fb8d0639d20ebc4eb03ad47e63948eac809705ac02551f78d063e3a8fac4ff086147ce2d883fca3e3079c8dc45238e52148a8f7cfdd1f1947b628284eca3d707ac7a351e99d3629328f3c1510359479634c86951d35434e3418fe2a17b447c2d946c987021b2275cd0bd21a52fbe3ac8bee9d6b3ae41568eb4a3c706cc63251e18aba1aba538c7d51d7629c28efc4e909b20efc06b8430a3bb385c71582451c8d07560c081d4974f15a45d351db8a060eec21751d98716044438284e709d6112c25a81daa0a31a6c80e86b10ab641428ebc097035d47560bf815f0355065e0cb851ca3a302bc06f51cd8302074a8e4c6f70565471e69e811719c9471677080ca97b32f6427649e78aa2279a679c17f19e52ac60f58ab0a3871a6c25c518f8202463a6b8c1b703a52f0e6b882f71785383617a8e0ca3830bac70e460f8c1e43c28dfc6b50ab639d28dec69b065146ee2618326a3731ca41d251b586f23c428d9c37903be0e6a896d12d03b146c639481ed0a4946be38e83a4a35b17bc8d5c7191499360610887bb04ed07560f081d51b011f463e886c711bd075689681d4a34b0ab43274e9789363a5a2bdc6e10d6e1ac42bd8ffca34727d43e94fa381a6036c0104ef9831a07547d181da8e071a5c381475d88f611f427084e30eb90ede2a983b6804f16e401343b789060edc77c866a8cd3120c33483b6975f2ebc5d684b89b530d341a88da8a33315fc8c351918be210ca8c3cf190482019c25c5183802a003c04e4e1385161f0a6bece1305e60bd41738d7c9c27)) (q (ReplayFast.packedGroup 6 0x82401a8551185500d623c8035005a308c1e88b109ddb3bb460f4f4389521aca011c2ed00460c3c60b847d061611fc1704023848e008c3b687a1068e0e546094f37834e2e72794c6e5041b1b3c4b940238046091c23c85570aa2308c61583d1236e2c42014c6ad186d008e1068023005200c456e8b711dd73bac5ce4f25a32a2b72776c34d182d318601b847b08fe02b46304eeb88f211fc0d3816e9d7b11e423f8c6e9d532dfc0ca8aea9d232b640ca8b6c95c32dd40ca8ae09c7b106c6534aaf88de11cc55744bd897a3f3a717c0971ea92ab6556846b08ce23aa556c8e708e62ab26bac3971e861bb2435d1c110d52f0e5e182ef05da0bc46ba4e2789fe14048cb45478b76151c77582009c471cb435686e49c3b1a7c7944e0d828e05ba6ffc3c921f24782697c0711a5d0ede01983b693cf00b44f34dfb8e3242426fcc7251ed137de0f492069bb71a5c8df4b5180fe2d4221ec28b0879183e206860e9ac31c2482f4a2b945602aa503c28f140d201e28188069a27141c84e4d058a0a3c92502c47b1409340626190008e3f140438f4cf586f22842646c6990afe1ad25c9cddb1b8209945858a1119e12c2e6e08ddb049a3682554c7271ec1056e74d8b93018b08ec19640098aa6120c062800902b529a6021842b07fa440a1e3c503078d19a62a9866884af095c5348ea904ce09946824a6984ae340471182691c5d095e5348257049e0944691425794d2344c12b8e4a94d3093412a82531a31296e5348a5b21ea093412a8e0894d329a4913825904c2389a534cdfb1bf2099c6ff4a5b848a092c90048f7889e23da192c18d06490b0e1618eed0ea527f61f283e2914f37dc3178df4914b189c8ec48a381b217c4444864b232a04da450c4b307f9225e0f78f06912b1d6488d489384ce098467a44938756004c00f85031f0a49c42818492911f14141d58013003e223c249489186ca49f2447cf850d1205b2446c3391f8d222e0f29130911303648c8488583ca180a434c389219121562fc8a4e8e271a0c7c545239b523712055c52310ba215422e80ab10c621d4389884e81571c4c42780ab110a207c43491fd108121a6009801f003a00641bf837910d102ae05588890986221442a8373111620841bf845b10be45047eb882c9117215422d885f0e4e49a44204889910a148c41582fd10e1221605581b302f2221471e8523110e0dd40d98c65205a3b5c3b287d3103621546c28e99112a2282442c0ab1cda1d9440d852310aa20dc72083750e4e42246c288a485fb078c43b40ab90620bf4055888383be21de1bf839a90731c9c93540ab8a4620e442a8883015621dc291883910aa207c861876510363d4c22e88a6910721c422e882090ef0bf443ac71110e70e041ce486b9c3a38341788e1c85fb1c4c42a85231072209422e888e815720e4291871310aa007400c80ab104a220c4fc926310d6044c0fb8aa8815720e42918875015620e4291885510e6061490940ab9072004c2a1801f003202ac3938877110a061434d8fe11f6a0ca404e82df05fa06b2442c8230a46221c22e885490ef20e4291887590aa0de4439c88708ba208a055c83910aa21d443980130a86007c29b818513f21a6c19482df000a088c055487590aa0de4439c99708be208a41fc727106520e641c885513fa115442848398a461c4c427883903d2290c452483d8e4e0e8a41dc72721c212dc8664837906e217241cc52310aa116c42e483789ea222a1d0c711074120ce0f483a4902307a48d745238e26213c8d88013003e007400c88dd15962044389884f106620444208713109e1ca47de85231062004c00f83ab003a006453492631592218c1b98837222227ec40f809b10a20ecc038837f1a5120de4318861082621542a0853d0a6e18a42fd8e9110bd148e4088713109e214c27f85231067079c420481d83ca1482408c71310aa2044419884f1e8e14041d590ad0d9a06ec28981ef1e6e1ae4360881d2502100c0d9850d15ae114c3af8e6d105d207620181b30a1a20e440e883f15ae1d7c44b4833906620d4229881e906b1ca40f785249067224428681b3080620dc419875f1cda40b444983630d2e1c3c37f84d70a3d20ce35e8ad711ba2232408d08310a606ec289847b003e007427f88728e271c4c408835b10ea20ec41e88350e3640841ac8832907721d41ad88110a2620ec4208367071e215400e801913f22224280871b23d63cdc08988230d82358243ac35b102220ec420886102fa144c0d985011e6e38f4360886290e706e4439851e9023204442e483b90221c4c41d883110ba0784783885e90771c4c41d883090e71c3c502483b8c56204442a85410a7a22a4314883b10b921960ee90ce907707847a388a910760d6c455483b83c2181c6eb83951b79204642a881110760d6c1d5888510ea42b44378e990fa63d8c4328873114621dc492835910cd228e1b48d8490cb004c00f801d00321c6481288770d7e0da43758f530d1e21a487089f920422194646833d10cd221641d835b1146221452d81771d7a3b5c3e98e992501228e42a835b2112116c44a84f1114122160d983670a360eac45590ad114627e413d8359110120ee1ad871310752046389881111520d6c839883c90230d6c3898811110a20f2445c4f12501221642a84551132117422d889513fa23ea408c7131022) (ReplayFast.packedGroup 6 0xa6011830d04e6154c017800701520be41a88c6d0b7608043bf87831dbe1d241da80c707ca045405081a71749008e92b87c280130d4463540079826008c5e084e308f211fc25584d3043e001c020800905fe0be46198c1b072a00a4147821118561b943678eed02ba085c61b8399035e05ba10bc00700462f0400480411dd500a60118bc1043e002417c8c17069a307c6098c1b072a3ef2004cc1314c600240118bc1043e00a41088964805300a400480231782001c6098a0718561b3c6198c3718361ab46138267129d00a60048007043e304c0118bc109c6134c0148c1b072a2594108815d0dca1b8c17d8a890d5a309c1338217213a2b741f68a30842f008c5e0804108f611e423f84a700ba0084584809d01a62d7c1fb415d982611ec23f8a3d049a09945f58add00ba31845848b470242239203cc2a90eb901362098bb68053001c0118bc1140e002410f8c13095212ac60d839500520bec60b807904da2fac195830f009a2a3a03ccb71005200246098c1b072a12ac56e81ad032a24a4026c6d9186d00a66098c1b072a001c23c83d11846008c5e08a07051e00245b884ab186601342418553124e085c0d6400996e2008c5e08007043e11e425484ab071e306c00482fb186600a402680791846120c2a9815d051e281c10b81ad233a24aa10bc243000e087c1718023178231843e1826d168e309c5f585930ff619aa0aecb7100462f0410f800905f630cc1c78c1b0052013403c8c230906001c60984e309c211f423d8479094e12ac26986e5125625cc0d68af703be07a4108821d18c228744618a59168e03a415e8ac1158a284c225407980462f0410f82fb1866001c1718c1308fa11e423f8bb707a2104c615854d0c7a176c3f7879f05c20c2c1a2826704ca3c94613404d983611e4254819515ba013461191950d6501366198c13000e065456e8c61168e2e7409884790906048446140299866306c1c7800700462f0425486cf1856281c014819515ba09cc3594029800e008c5e086cf185611e41e88c23090600cc5038243043e0b8c0ae87370f460d2a004ca7f1dd9001e02680231782001c01d802918262c4410f82e308fa11ec23c847f095212ac60d8079052e087410b9195061a308c01782c3049a2fac2bf8a1119ea2ccc2d9832915f60e6c1f282fb05f229f46198b710326049c20c80088587001c23c8217232a308c60d804d0052087c0118bc1095212ac1a38b7112ae120c61982fb182e0d341618c1e868f008c5e0800700763baa161ccf517d60cac4f742178052087c0118bc1173a3d0c17d8c17069a3af203ccc1300462f043e1894904ce309a026c007043e008c5e084a9042209b413989eb17d6306c25484ab182e0cac012c30f12c5001e014838f043e008c5e084ab000e084410b8c3505f2305c01281af1ed20b0a012c47908fe05ba003cb1115ba0094609812300520e3c10f8023178212a479b8297183630d417f82f91866305c359802317820874171830d185e2ba45f5857f1826099432a847d08f62ccc2d983e5000e1cec3cd8079068e01341858b04800f1e3c00380790e7e418261acadd1826306c132821f00462f042558b71035a065461a4ae998263f3c7798ae89f9f0144609826505c6008c5e0873b0f3601dc1a38195061e3f3c5b84f0d95d2093c7864ebd9d7a307a79bcc131292099460d40299826087c0118bc10052086c4b28a63872a306a014c47908fe00a40b78a629513306c60b8c13095212ac5f5832b150f09341878a2894fb04bc5b74a638052304c10f802317821394270847b08fe2dc460d839512ca241c1088195129e2b745ce824d17d601740108099025e02fa1f5c35b13b900a61f58b711826087c0118bc108f212ac60d81ad072a25944d18211129e099c61391951846120c0148c3287d73cdc0118bc1043e304c60d839512ca084456e8265129d087e23e847f05be305c10f82c3869a307a10fc47d08fe0b7c1f582c31836305c0118bc1095212ac172832b204a2b7401d826d043d0b0e60b8023178212a425580410586306c19582e514c609bc8944a6398260e540118bc10082298c84843eb88fa11fc16f8c171fae11f423f82df182e417c5888c1b05862b740118bc10082304c1328a7d22520faa53ecc13072a0b0c0118bc114c609bc5f5830f14fa29fe75e8b9c94c72b7460980231782447461584e309a6309c31d83ed213a29fc5438a63226e085486c8a890d9e30ca84ec4a707f90b0e60980231782447461580412256309c31d8c1b072a099c848826d17d615cc18782c2a123008c5e08b491e85417e23e847f05be305c0118bc10182417c56e803b043e09b45f58c1b061e0b944bb505f88fa11fc16f8c171fae40960368023178212ac60d8ca916e206b40ca8902995311e423f8ca887d7309c03680231782129c3bb8c2307f60fac5114fd785ca306a7e7c2f9182d39fe2b486b28f4300f465745958a96092c2b985948edb0f94050430d8af239fa102c483083e29aa01ac35b2495008e60d820500462fac1768c13072a096401a876d0ed21e843c4830d05813ef67b48b9c9cff11f423d85591cfd3da64b28ebd873230da186cb9d182604845a382a718260e5423e847f183e3af40c9834506160c341708c169d7b304c1ca847907a60a446308ebd15ba2dc40ca834a806b304c12c82ed040e))) (q (q (ReplayFast.packedGroup 6 0x960128219005a008c00385c9041a091417182070ede1d2478f8b4e841b03045a08f1f0e8a1ccc1068bd704a2164a106c4e309a60c3416082990dca2f6c1068be2843300941158c730046001c23c839304320a944b28b4f0736046491683d28433172410c8c7b08fa11ec1458211043a31fc2a2863b0b0a2fcc1288a1312b508ae01182a3000d086623e847b0af2157c2a240258046001c14f822b0046001c2e4847d08f600942a28219043a157c1a98948804b008c00382a30046001c15285790ade14c411584e508fa11ec23f84a909560cb40ed82e1047e08447bd835508fa11fc170802506222922012c02518bd08fe25484ab065a0d4c01180071292086c1b0894908f611fc11f82831e290d8623e847f095212ac19682e106ab2fc41a68bf686a709341338bfe847f08bc3ba8743047e0c444a6423f96fe08fc5a9422b8046001c23f8aab095212ac115434b9716107c5c142c188fa11ec7b3422b853e0a8c19640c384ee296c4a44077987a083c2aa8cb8805b00b40158b6a809b11e4253822a8047008c05480c109c211f423d84d3009a049c03b85bd061a2e1c31f80c3082610c42b185450ade16145b68251058a469c3c580010e5d030e011804d00ee0c3413f80c108f2129c0618419170608ae6578c15007a0ff2061c30d170e18fc23c84a701860a441088bb716f62e0c1fb826707ce28fa061ca6d0c862e5203bc0c109a609fc270829700522e2a026c0c109a609fc03b829709c210d44b482e308f201340618bb701d7106471e40c3805602a423c81270832106c87f8bdb194e32c43a291950b9a2bd412d8206809b0d3c06084d304fe01dc14b84e1086a25a402680c301d6106c63f40eb8b1a008c30282670612252413b82a9083608aa061c58d095227aa03bc023015200ac09380c30e921e343a387a70e8a173418680c109520d3c03b80eb0c7e25c432186b481d70c342de82e3192632f432180eb17ae081c12282a917fd03ae17185650bfa31ec366839506c101de18685bd04fe11f423d8291043a15142c2807718f62ffc1ca824d058101de31f82c504a2099c5f9404d80460d44054827f018211f423d8b79024e43fc3a4878d009a16f403b8291043a1514186858518ce2fc431f8251058901de638830d0c86319c31f8970809b030427084d318d60a5c014c43510f1008e03b835101520b8c23a847900462b1c6368b79148e00ac3c1878106a60d543a487a70196104c5db8c6318b60c1420a841d083e0e5433187c706c2203c36940238152008c5bd834b1905008e011807701d6084423e847f072a00a4603834f049a326c5b3894e8053008c03b839505f602a413f8479148e1e0c21c87490f0e01441cc8b6d18162ffc0158029009a032a1ccc0a9148e1dfc399847d08fe15d412685b881d701dc17d80230152176c5c78b7b16da2e5452383950aea1dfc4b2873316d203ac1cc8b7e8bb711f423f834f0c5a320c2ed8c9a8c5b11e44b6802b015209fc23e847f148e1e0c15887490196104c5db852b0bb70e545b389648a57321c2418c7680ef02a403b8b6b06962f7a03bc02305c60d4403b80a918da2fc45e38a47048a18b203bc02d0a561d9c03b8207048a2fca295c0a908fa11fc7798439148e320c6038259233e14ac2dcd21d0ea5008e011839516f60e5464180a90697291c3c18749024e43fa011c35106960d3c01580a9004631b462f8a470f061d2478f82a71699008e171834f005602a413f847d08f211fc170831918e6326c523877f0f0610e42e687490f0e01dc87f80cb00a22f3c091841319260bec5758bb7193e008c647434b86a211f423f8b7905c20c641a78b7e8587074409781f08457326c64b8585042f11f423d8f00809b01345fd420584a22f5a03bc02d04b2081a028c267141900a601183b10182157c270847909a6085c21b802900a22bd420f9257044629ac02284831599014606082970182134c1d884e1086e11e41118949008a09945bd820518fd00a610b8007004600bc05482c3024600a463f841f24b63b9c0634029800e008c10b8211058611e4255802902a2120c0ca81ad124500a6003855f04de084416182430aa6198c01783a709c611f423d84d3005215e42a285b500a23ca46014051824602a4028919f1e4e1dfc399873d04560ce403b42c38aa62bd420f85b924b61e1439c8f12842f001c0118553074e02a423c84ab061a085c121826f04220b0c0148151090606b449181951d222be45688575148e0f4c3bf83390e661d4a014c26f0486001c05480290b76291c3c2834b159a2b6417c81ff0caa2b921a5c0a90246176a161cae71906151c5f94217861a001c01182c3042e2dec17c834786a2316a10bc023000e0c3416180a906960d1c091821705f22e3c2edc3951489085e011830d000e0b0c1a58347024602a41ca8a45042d0d1e1a38006869709941a3cacd05f20d4457242c38cc6120c2558151035a02a423c8305069e255c48782c315ce320c0918345948e3b9c87f42c388f20994754824d06762b6418c89928047001c05482c300450c3e0c98a7c858700bc20c91c51e09008e20c8022843f0be40aec351187500a60038b8f05f2085a011c023061a09cc01d8553000e00a40ae421786a231b20aec02f01522e3c5ba85bb04021dfc3c18edf0e920ed406383e5022a046404e80591675) (ReplayFast.packedGroup 6 0x1c347b0441d8952171c7cc441b83c23d3a20ac2fb16910f8e2a7802f07690e661cc8121025233521cccce5023e35421c0c66d0cc10d86283843486ab0b5433043538a0640f21a5cbc3172e21aa188c00d21510c3e2f882c981b210d2161c00f212908662b5877b1832151210bc35d1265081e1ae890281cb081c072887512f1081e1ae820680cb06cc032420d8462252a103c6c101ca26a41c086c101ca26a443082070d8e1c0c7168ddb0f69081e36080e50e2226a2102c55d0ab63e120eac0110139039636080c386b203061ad8986811b151411d8b6080ef055c488404f8b060f8a026c5650ac22f0a016c18d01fe076a014c38503a9009617882ef0f81008e03b80250046001c23e847b094e12a404685c3009a00a414d858b018100a602682e3009e01dc0168029040e1dc43e580250186326c649854b1e11030e01284a909c61c14072804f00ee008c003847f018608141858aaa840b08d411d84e509560a7451781db14a503960268025094e12a42c580c380ee023401180070b8611ec23e80c193e61512026c07714360132046c04f00ee00a401280c10532252404680c30c7a106c23e847b0ed616d43dd40c381820a6465f820d0182138423c84d30b4a16bc21a83c901d625a2046c04f00ee030414c894909a60b8c0168029040e1da43c480250046001c270847b08f211fc0468cbf19622c3c10c8a9316ba25b405b916b00b2008401e84372456329a046c04f00ee030414c82e3005a00a410387690f121dc439c80250046001c65a821905920e3c2a88949072a0e4c6418205169e11ec23f80b722d60164010803d011a2ec41618c8e809b0094171804f00ee00b40148023000e081c3b787490ece3bcc6638f1f16ca0a741508c0f19460394645402980ee00945ef802917ae18d402780c10186085c14c895b0be201344a9841917a5085e03b802517be00a45eb8635005a013c0118007042e2d0414e8276818701dc0128bdf00522f5c31a802d009e008c003821716820a74061421982320b1210bc119042d00a603b821917b6030427084d3053200a210cc077004a013c011800709c611fc10c8be70c8e256c187895f17da2aaa187cbdf09c2129c303895508960444150892f06ea2f3a10ccbdf0b86080c10c857f08fa11ec6c042199292166c106c63712e101de10c8077004a008c00384a70952083403b8025061e32d4587430f8432084403b804f004a0c3c2718479095225b4423884512e248fc46f864912de25d438c8727097625cc4b28395072631fc64183270a9216dc2b886910a5d0c3e10c821100ee32f44b8872718f60e544b2421980ee013c0128023000e25241458219196232d41874219804a013c03b8023000e25241458219061f256c32491ad0e4e0b064ae822b86b6253a10cc63b161d085e78f8ef50589083e5c58cc30906329a106d15d043101de0608077047e03ac06084d300ee138411f8437009e254c108896880ef008c003828b0b86013c23e847b0f762522027c0250046001c25384a9009e0834126824f00ee083c10c828b0b161f0c573420f841a09141268bca80ef083412782450182138423c84d3041e01dc56a8bdb232a10dc5e9841f053225a2107c20d04a2093c12680250046001c060847b08fe2dec6418c7f15ce31ec015803b0f8608fc63b854f040a1fc4141874900423c7c02c8b4e841b083406084e108f2134c107822b009e083c601820d16da00ac0128c070486030417184e109a62fec21b854f083e08143f787f11dbe1d3c3a48f0518160bec78f80cd12d22fc45a281230436056456c830f1731083e106804f16da090c0128023000e11e425384a90516086476d858b17f6303c323843d0db21ff4605420d809e2ef412c8bf2840b18c42db841f0bad080e23e847b0409013e02782030afe08345eb82671795083612c825d18f5080e2558023000e0a74272829b03b6009425484e30e0a03040278309040625d44988375179e0964639420388fa11ec142925f0531013e0118007041e0834121804f04060bec2b4917b05822b941a6829b15d5080e10c847d08f6080c2a2917b05822bf41428216858311ec23f803b14a9080e26984e30dca030427084790ad6087421b896d12e625a45dc84830d9e329a0a0c6cf1971013e10c8265058200ac06082fb18b6080c0a0829d047e2d3c0278c7685830b04643404f814e013c78f83a71f550b0626984e30dca03042708479047e10dc63b8c7f0a561b3c20f8aba847f138423c84d3045710d45db421988fa11ec2e185650a89083e2bf820f04ca09a463d420f8afe083c578826715cd085e23c8edb12da120c577420f8a62090c011800708f611fc01d805d0cce088a106c2e30046001c10680250486083c566826516f5083e06084e509c6138423d847f095212ac269803b00ba008414e829b050645ec38281db16fe3b6c2b2834b086e27dc1ba8a6e841b11f423d8479005a2dac12e825b170e2b3414e857f232a2cec5c180a70232155c107876f0e92031c1a582058b86400a012c023000e0a940124077848a0812012c023000e009411f820d043200b4011800705c6029c08c8f1f0e8a173403b829f177a279c6014077861a01dc10b8585177a09745ff407785c601dc115423f804a08640168023000e0b8c1068f1f0e8a17348db822b853e2ef2106c29f1689)) (q (ReplayFast.packedGroup 6 0x1d6e23488c28eaf135427386e08aeb1d5c7e4893f2186264a2aacb5b20ae2c3414182d1229d14a67558cff0edd13261bc91bc852b47e42098295139d12963948e40852b26f414a89d1094a11cc46144a5852a2744236892a862b24fc46c8992852b12944d1835b13a60a543b8835913010a5625289a3062a0a54409835b13a50a5618a84a51346215c28d8295204e1f7c5324315894a268c4c989d50d7e3d7440c87631f1224fc40d87b1062a243c1b284c911863e5c2378957136216b4717845d138d132642b9018862b12944d1835b13a614a449f83151026275218ac35b13a605ec19c84c306ca1afc7ae869324a613243d188171302230c4b687590f2a32ec0ce8315049e255a294c4a513460d6c3fe89d2894b1d6c252893f06f614a442b8574894b1d6c2528555159e274a3adc5290eb620e449f479783661f623adc993036615544e9875b0fb227523adc8570d9114a62aa89d30a52243c390c721127e0dec3938fe1246626c423788c28e431c84252c4a513a91c860d9837518c914a6487855513a6264c390838390ae1c9c29483830f3514a64c984c313aa14a48a04721921e15544e98065127d15564f785550e42243a2aad117098627bc3ab89d5132614a4349817b0442230c2f68a4f13020cd47b787970eb6423c7e3806d0aaa26c24f7d117127e264c46c8a5113a9227626b84e708610a5634b870d052a3fe40fb889d21b5279e38c90ea913b42d45c9822a8e43077c3908fac8fd3227488347718a0e05d433a867d0fd110de28385f916850a562f8888901b210dc328877b232a1dc414a492b88b626c47d389c692531f2c52d492781b62cda491c09723e524762af8e7e91bf112c05548d78a8a17dc5fc48d5a46a1ada3f4c7190fd21ada467c5e5050a0a5a450c6970e0921e60689012908b0dfc50f44c986da0ce426184c88ffb3a8c81389d48f47130c7ae83390e6605ec40b875902520672264c733072e132464c479b9e1617323c6c5ab01263d52399cf5d067240aa36cc299052231d45bb43138d761a4c0be83771eb6205440b880b0f2a1b4c7db831284af0dd46c2416d83c206040d440bd89fe3ba2026c101092a405c3c680bd04ae05b4399879b229e187408081370c2a125477b84470e021354273840d01aa01342a286010f46196436c8d768f471c64370479b84ae1e340f185ad0c3a193c3bac7190e6f03044bc4733a23a453c09b433f8b5a09da12bc0bd0f1a405c3fe879b0c3a04040b681e3092a431c77b8eb108923c643d1873304ae1dd45e1833f05ba35e2399c101092a112478c87a30966111c20686470d620b743998d79067a0cfa0b6c16d0e6e00fc09b47338e6603023d1c7a316f9185630a8e9c8f3704041c2879a8f4745c401d87a28ffb1e3405e81e302021ff4323864322ae11241f083df070a090412b894e8ffb1e3405e81e30202259430e91570892193c1f083df070a0904080894f05660a2c3e5425794b6095c01d8b7c817b1e3480b8bdd0ffa21140808495026e211c30e84470892193426a83e10d5a457c0b88bc310f22c2405e487985262582423c04122512116098873722560a6430e912b0c9a1ab45e189608ffb16b45ee47fb9e921b7a3e3d14b0a390cfe3e3833f066224723e3ca29066a247a3d1c101026e0354584818b17991e6e30e9156832f130c0cb478d8c3a0404223844909d242fa3baca27144611845124221a45e0882157c4df055d088611087a3224a17bc14b80d50e421b7c7e8879b025a193424a877516921844604477584421c842f792508b370b941778d7e84430884390859b0e4242e22cdc38f07a60e9224ac3af0f1909be26a84d9017d088e13787fa84431c843e383a510fa0e3c1e985050f1e212411182210eea166c2ee86e2844721f47e2849502d63ff42cd82228ff715fc63c47f18f020ac23e3d1170e420e3c1d283d3109214143c787cb0f8e25223e5c7f10f9628443fd8e4f048a38d23fdc24718211fc670f8e0b04ca093467e8a111c051fbe3e58e1f1c16099467e47cb8f96349c12c8d1e8f97097c72447c790fa166c2ee91528f4f0eb41d7844301551dd63ba82208f473f443d1838f1bf60f4a27bc3ad075e42cc05544bd89ee12f23d1c7210bde0e74151864c8f3719442bc864c8f1f141436186730dc11e361d6844501551e0630e80ab142514362868bd48eeb166c7fe4771826e0a94326476f89ce17a47fe476b88f247b2197c2d7065d1d9e91b8f491eae1ac23a9c017001a05ca3a7c10b1d811d1e1bf85748933141424c473f829a06e239ec69b06591cee00791728e6f069c01c816c8e67165c7a4472f8cda19e42d690e28dff12ac25483288497092c91c8d988497092c6e982471b21092e12582551b1d1a4600d91848cd7235446785d311ad199e33382f505e2363a333cdd905da364a316c5071e5d17f60228b970a6a0892291c5231b520d3c6d2422b845625722edc6970dfd173634b80e50dfd16e60f480870361164e2fc84328b1b163412f82651c111636725825b1c3115d60ef8571830244b4827422b925e08ac4a645578e221a5c0728e7c845708ac4ac81b30aae0dc40d98e7506ba252c3418f6d12ad155e3ec895e8aab3dd42d588a081af13a426c80d7020210c401e81348a5f1b0438386e288f73d8c7c1907488eb18bc31b8dba887b05c47068302886f) (q (ReplayFast.packedGroup 6 0x130c4874acd830230340af816502162b3260cd07b1ea5305e2f880d916cd30564948a150fdd304e39390dc98230ab4325447b901211ec4074c0f921624247d3890c980f04444604bffa112250a5fdc68120092fe67158dfd04be340a5facf4d0b4e421c5fa4bf78d063d325faca6f17db19c484d4beb84ce09346cd4be786e23db25f1c939218626325a9ce550832353257cc18502ca023c0d6407397b62d4c03989088bff17fc57c8df497bf0d7c4bd4aa99552334a5edc19300de2d4a504d16d1a8d280e5048a0297af063484f4bd58b1e33725a3cb47134d2f4e02f8eb2974b13e45d24a5594aa03223e7c7cf05692f3e02d805f1d9d2c0e0af8b02855f0abc0104bcda2a22b525e5c4fd21a5095e0d98256978f143c87d487990f210ca548c35d116d28663658f029407280c50c8a9094070dd4501474fa27e1d3a549ca931cd9280e1b98a029783236447e4bbd86be240a5dcd0f312b52ec629c853b0d952e9627d89bc973b04840938cca972b04946994b8f85aa053a5c5c44709aa3b425c3c28b1db52e0e1bf81f28c031594147860081c33a6c0704b7f91e623e2330cffd0cc23a6a3c9c1871e4117867a486ae81c3178407045618ac21e4a466c75321dd1f363e688cc96f304c489c4a7781620a2453b45d7882e175a5b8c6c122792dbe08e91a8901b016c4064b6d80762d225b5c4d70dcd2d9e26c90e696cb06040ed4b6188463caa1cfc37d073d2ab62388aac90fb1b0c43e87b496bf245c03889b896bb069425c4aaf802a003c04f43539dca0d4c3bd47e58cde1ac23f1cf7917891cd628c92088bab41dc0ed40cd85a60caa064c7f50655000e0648003019916560e881f8879b0f941e642c58c7a04842ea82c50e6a46822b9c14b097108be4b4844f12d5000612e854b0ae616543f187e51de61da411780011d29239e47388f788d22aba479c8f711e523b6017841f07c63b8406648e791ce119c47648e791e611b44734b53916623fc0388950969f00dc5b74b47998226aa54cca9913560dcc4c54b459222494c4c14b4388c623c25a0c4cf167d122625f8488966f236448b4b0593b62c144a04b1191b2265a587c36706ea26aa586d1b513292c1646c899495f325c4726924a8f5306cc3d445cb93b230844df450d8b961b2a12bc6bf0a1a205412b46a5849e380a062c6a5018929ce0a3916e8ef329cc3bc4af7a2c2457c0c491bc855f0a0c15782b495e3036409c44cd86ee1332059c47901652bbe393879895db1cac28f4aeb82be0b448334ae9a2060a62125c1a704952b761b6913495b3422c911816c95ab311c09d4acd95da485a334c0330cd11c063d3870093470344771459381b2164a466c633119919961d686648bfb0be42fe43e3883e0f8a1c0c6950701184e14a89a28c1b184c306861901561512563c4b119e52b161ba920e9583428c8e3811d24a92aee27e8299052602c41e140b381660f0a554c11919b51a7634e8f76878f05ac1e34a939d42095a3bcd1db08163d041dd81610ef1199629b85430cc9237e1d683af11bd05de0bb8198951f1c3c34b91931c4d296634181692482490c0d890e914b12a26260851c94c71a0c5314a7f8f020aa481c4a7d85763942539c167078d29be4008bec94c73fdc5314a6d9ef24372399c36d0e6500a60c0926f005129ae08884cf20f9229634b88a49427060434d838514260cb2514ca291db9299634191ee94c71a0c0b49243248206b48c486b691c31a0c0b488e1248529668c486b291c349048c542058d06416c1028f4c809b23840264a5388f231d47784a4d8b3a1aca524c7070d823f0a522c5f914991ff63fe8ed0947f02ac8a84a359e4201324eac9d5060528c67cc91ce945f1a6434a8b32924712cc4914a299dfa04442f946658f020ebc33280aa944f49d46fc45ed8bda46aa512c5831d89288e35c8fa4943b0a6c13a4a1b83020ca61c28329065a0b44509c239242d27de0b289f6941b060c03d81ae93ef086c18449f3925610cc21a83bd214127be4f782ad242127be627851e93ab3fec18049c782223bda4c9c3851df108de11b8276927f1a6c0c29051065124ae2fb8a3490af0e2c15b48478526211c14b483585262f1414b46ef81ca1bba409ceb921ed200631380ab1ef51ff626c81d28edf040477b45a58bd61694328431586da49220c7c5f10c9500b60c6802d01fe063c8ef87da852b1dbc393831511860a541d243158ede20fc18a4295862a0a544de81ed08d2273a3b7c76f062a27440f488330e52273c22d846d138e0e0c4d847d98d3e0ca23e3c5d306251e6e1088b810ee345a4149475b82ca16e21c1c09320fd0c561c1831503ce1d6c3958fac8eb71d6c3b7c295137a274423588c2862b0e0c18a87238a021c8c28f431593a60a544de875b1186114c4e3876f062a27443b885ab155220045fa477191860a544de846513610c5646183150edf1ca41c14315852a26f42e9893f0d7a13ec22989c7070642bc4ea831513ea29cc4048ec28eb720d41c147218a0247fa1d1c72903de0e8a2bac7591ec90e0e4e78295137a0e0c4e9857524ca1d6a2bac38313a6273c48784c3052a26f4279893f0f8e42243e989d51dae15d21c1c9cf121e0a544de876f0e420e0c3b84721921e273c39089cf052a26f43b8c46713a11dbe4e7890f052a26f4279893f211201944ea8e7b1325) (ReplayFast.packedGroup 6 0x253447f871712be1a4c58b484593de211410b822a93df0e8443981e7042e2534497871711b2257a439c2171166256c23989588fef11ac4e144cb90e6077c45644c98d323f0210bc217094a132a10bc4cb06f2287c10b8349919221dc4ec421789960de41d0821703e60d2426488c513ae1fdc088892788be27223fbc18d0d36217419489d7118a0cb406281db09d2117c4e484470c420a7c7bc8c1a8993132c1d0821703e60634264834905a227bc35f83790d360cb427a8adf0e561f544058927053a042c60d821b1e721fda493c18d0fb203140ed9263124e24ac64949278d360634493832895bf06341bc88c715be076c22d8c0695bf1a6c272846d08b622f481d88c0924f086c14c8293124e41341428f7906110d2664c834915211cae61484730986244a1a4c35d0e55085e2658379143e132c1d081df13de21d443983491936085c43b434986f2061434d832d0472317c0628e41071e0b8c002918d05a227e414a8af3069200842fe8f3905060a441498f4d1f4602b42ac8ade842f13d410b49ef89960de450f88751a12276a395c4731309132e1d084cb03da1cac45c89ef24ea289c4c78465131927be45c890500de265c6658729073a347c050845f13de2642395c87509960e840f381ed192e32fc3498cc70e560e7435f83630dd6205c3ac8bc11eca12fc14a84fd15d9331e1d08875099607b40f38c97197e34cc19d87291c9e23646634d33874221d426581ed03ce325c5e08cbf922e01bc19d8cbf0e56349c51380a0997f0cec65f87291c9d325e45888d91195132e43a83a1099607cc1bf8c97132a23144ed8911067634cc15e8a1f13ad34ce4ca83731c8d325e1d084cb03e60dfc50f84cb10ea325c45c8cb588e6265a64bcc9710ee232264bcd91192e13d465c4c979196278427a8cb4899721d41d081df192e132c4a08935128e21044a284f51832130446a893889970e8443a81df192e21cc69984cb19ff218c23788d51371325e1d081df10ea33fc6a38c971281351e43a8cff1a0634ce6a389949a07340c265c6bf2112132c27a84cd133133fe1d081df10e50e8659583a090ef11cc4ee4873916223244628acf11950e868dc83a08e2f1c5c43943a1874236041cd43a199fe0e844ca8999133613d48448877126933fe6c28d3312220cec52188c519fe275a6c2c3a11a66290c6c28d9106760dfc6d98dd106e632fa6c8c8ad08e6244a6c2cb37067636cc65f8ea3198d2cde59b88fc9b030dfc1154d33a3722cac699886113321b243a389e111b225126bfcc1515f32be435b86b122564312699c3a114860e6c1bf8d331609351e46c89da987b30f485e4d3386fe31d627a8d0918ea422464b4c75918e11b42338c75117a3ad445f4d099196340e23989de842f422410b4cff857a36ca67ec2551b2d33d674486cf1d15334e6698cf389ea42246604cdb931242244994b17962e24ba447c4f313851e3e23c85050cf642b47f7878f111e336a66ec71d0d9a0a5494084790a0a19ec8568fef0f1e336e37086df22be011c74d84dd0bf2440c0a18c2699ab390c73545758aea3d4a669c9471266494c49a4ccb91720af44cb4cc791620af44a14cc186ba262265fc8cb057a277a2bac575102d32f64f08999130e494c48a4cbb86ba25dc48189891973130c60c4cb5922e130c7cd9220994726641ae8976993f232445880651159326e4ec8c9986ba260a649c46908e62702647c4e909b210c4147842e8d4b324c6478e150d49325e239894283531d4c0d44c93991e33f41228d08991f347c70a8e0a98f727844a289151d4626621bbc17d06ee3e747d94c7588b611cc46043c387861b62529d1d114a531ce184830505f248522e6c37d0b9931c6403868323ee0f1c5fb85551f16058c77d852898cb16f431449f387763e2c80a866f13e5317e0c284c8989f0a6414b821d1e752db62f786df0cf21e0432485ad108e0a8414288df0ecd075600b81d496431ac48f286de8fe31afc37547c3a04219f480f869517361a647fb8305035a0b843e1801f23d11e7e599821d04361e042a28529050a1fc414b82391f9914ae1428f78869300144fc8185018a2bcc168869b065a08e40108283014a1f648318193035a2c841a4830905260a447bc85bd015a0ad21a4c69b0616247417d85451e9a16d48ca8c3d000e08043bf879f069214ac5bd47f786121fdc14948d58e4e3dd42d588d495f32e9c5b681b095e7059410d81ad061200dc7bc82850521248e4918e32943714644fc8af915d606041c28a1b0216485c259808315e5311e0b48683248649048324c4385360a4a61ec6ab206d1dc63b88298942714644fc8a12986f04047c84c35803e0eac8568172986700ec6214c2f89763062615d10f0265309e34c903e946b00946c14a29831a0dec23c85190d3646f47f0832d14521ac22e6c7110b99013651a84b5030e013251ac1011ed628d2574cee515d1303606c8c0c86af0b2c1ab47d985a61f62611c309060a086c168810b0a512f6e08a8bda82eb05d47af47a386da1e8a0c5c4950315308624a915a955b04545564b4f8e3a406a57dc12b169d1f9634a87e487031b0c1c0472f8e321cba10cc3ab043114a646f8afa82eb05d4294402d870a00b23b3c7190ecd1076257841c983f1a64804410b822202ac0854c1b84360c2401f8290981b24ac14c490f8976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c1b183a50e2246e414a847b0b862cac005c6a908ee04544ed89d710b2216c48889d9128226544df850f0d7e44bc25f8bc70366432c12b88151032272475d8ad70ec6040c2008405038a424c02a89b301de121c005874c8d53243c2cd85a78b4e0b922e1c47b001a0e6c1b183a50e2246e406c85c3165618864ed891113b225044ca912f0366432c40c8763038a039c09c45c388f60e6c1b183a50e22243c2cd85b985ca0e6c1b18b2b0b4f45040f9456da11224f223dc00d237211ec3ad880323aa1374288c85d1799137600684dd10be2f3226ec46d10a22f3223dc295074a1c448dc812b19360e762cd820709e2336c538914c825700341cd90d50b7206c40d5817f062e04ac1bfc49515a90c5e7f5828305420a8c46f8fd285cb245c8f18946859b430c47e41f3920a478c49a419992f632dc4be417782ee239c4758b4311f1003e6bc82ed05de0b946b7400d801e1c8c006800f0cfa2d3c42a871d073a0dfc1b191b514a20b340f9901f0f863eec590868f034e0a5400e8e93062e066407388630d7e1bac40c8f831d3221c453c8886862f232c41188d910410036007871d073a0dfc8da8a510a2219b433d86791e2e15b426e851322ee14040b8831713120ef434c84c908f61ad4050857f0b4e24a45a4800d0022064460f8b0118ae099464545a7944223644f1456d802630d42b644dd801e1c741ce85110cda0b341bf81f316da46d478b867909ba134426984d509ae141c36d85a7062e22dc2e186b5096e3e640d682850b9e20d4310809711d1170e36d850709ae135435485c30ff613240bb45c3850a173c42386211c6623a22d3c67b03421cec7498c1f052e0a147a444dd801e1c741ce85110cda0b341bf81f316da19e42d388b7077a1a64264847b0d6a15f40bb85f9227a20d427184dd09120a845ae818302fe3e8c0cc45a7801e1c741ce85110cda0b341bf81f316da19ec14a91b51e2e19e4331831702a206843e083bd118a1a6426486b502ee122489e4511801e1c74288839c8adb0c5c43f886711b22202288c7570d622c8425991190155122627184dd223e3ff21decffd22c50d263bb916716923e12166d1af001d05de47b82cc82a71a6c359859d0a8a054c3ec815102ed0b365568ab508ca2af210bc5b1164d0556340821d077a17dc2d3856c82a70c24182821d2081002e0aa81530015082e3938c130b5a08443388a7f04ee192415382350bbe237c53641ed9fea287a0f3c5b123ae082c04b8bb72289066660e8aa9023a048c69c400f859a085c1a48729001e05447208510801f085c1a491b9033207b448a81e7128a0b34394839d06c6246c3b087590ebe3aec0bc88c904223ebc4db8a2723f216c44e1800f0d6e0a5433184888b370a544a288d113c10d260cc89d911920b3410b859b06920e945c1839c8b370844105846f136d0f0e393837388da2772166c2cd0332085c4648987236224548dc872903ce0e744a2836302f2246c3b087590f2a0dcc720899886e70cd47b78fc70d1e38cc4db42cd859a066410b89d9119211cc57789dc86931c9c43b42cd83320b342ab8cbc859b155c1668199042e21844cc89e113b21afc3a383730d262324430894508e6430c4ee876521c216b440d8a2f0de10b363938349033306641668e40833306641e182cd0ff10f0e10b83c303320b341d2839d03da079c5fd847b0a2245f48bf84f90b36425c01c8a2723f21e6c74985fb0b862e222cdc6710422144c4f482750d520a6c9148b89052624ac749452b966e2412288c47b17f608441808aab05aa006c008801f0a8a0a145c482931256037a27cc211087a306c01c8a1c899714443d4891a8787066416683a503ce1c5c1ae893312ee1e5c4c442cd8e520662007c4fd059a003c1e1447b8b3e3f6218bc59b170a360a166c4fd0a262aec52986d8845b0eb41d583f6845302145aa4199842e066411482110b5a287c13b82a90e4e16b432742298332085c11687270b5a4374114818d06f63f848d98a29237a3b7482a8011165d08a610b81990e4e437411682291e2e0c5c4ed8983132a20e4166837312220cd41bf8e60862f13d410b81990e4e437433185ad0452287c1b18cc10d7611ec36985d10ca108b664c821703321c9c2d6901d042e06641148727152208b41b18ca3148607cc67f91411246432c26088190ec62f8a116ca1f033108a638a8199842e08b487984cb045a0dfc10b884504220e741cd81df0332265446289db12221a4c1b98f5302f6205440b8ebb0eb21e5429586ad0d0609dc14a822909f212fc18b89d48a5726540bd830906062e6c0a8865d1f5e3ccc4d94199845a085c1bf88450736077c265839d09ea21cc65a84f510e61cac3eb87590faa202c3e98f6304223644261817b0d7a3d4c43181990cc61ab436982770ba208d4295829283330c241818b9b02a219740cc8f3316bd21ce45c88cb197222b2422c4cb045a220c4228995168a276a422c4cb045a220c27a8cba8997442411643a18612051c181422d842e0e8411883790d360cb40c2822c874321d410b88730422132c1d08b0513de1caa265c8730326082c6238295160a13e442284ca93df1f4c7b18d03128e3d4c49a44cb899631d41cd487399322a4427a884588e612965ff89de8743231464f88b8842f085c1bc8a1f042e12944394217842e0e8442281ed03ce) (ReplayFast.packedGroup 6 0x81e1a78da282cf18fc0b341f387e212e20f6cca5134d0716068840b06c106f672d8e5f0c7e3a3a0ccc94b06b2253a0b5c16b1cae18bc72c416b8c7218cc72e41678c6e18f4746408d8242049c69a404d9e622732005d1b5001500360978495229d002e005800512e5002e046804d001a00141c7800b02ce0df48cd400b800a25c4026800b231e283a0b3c3d3165505561c182b4809b00140468971000a0132046c08d06f6287a046c00d000a0e3c0aa83d3011a002a0aac00512622b3c3f48974811b1c441cf400b800a13d400540759b6609a4674400b801624c2006d10b000a25c4006800524ce013623988b4801b00342e68005126233cc006c005001a498c0c686830d3643cc194816b18e50036002893109ea47ec002800ba11225d2002c0052216003417e800b02aa265442e804d000a00344a0817d143e20fc04689111366131438a820b13b6256419d80748017003417e80050e4e390443a8005001a002c110883f18f5023646a8004801700143938e4109ea00140068a1f06c620fc0f9887500160b9426181ec809b055402681bd130501360068005044206f44c384f5037a003443a8989009a25dc9338cda809b06f40b38903011a00140068ea31266078c026897f08aa113c0cc41bd811a06f45778004837b0034002822106ba21d465e8167801a001441d808d82aa02344c18005001a02340aa822106ba276203ac0751d4d023600680050e4e08842ab808d037a059c4ae898713c2251448a817909860d045e88e6d13321d847f08759179226da0b3c0050e4e06f404685571c82059a0ded2690019059e6698206811b003400282210e4e05540f49113107a02320aac005112e0032002c00502ce05540de8a4f0bea178c42e8f99233906f6002816702aa003438e883319ba1b744c1891102ae05c46c183351619059e390800c82ab00148da81c502ce0554002800d037a2154932893b11fa24d42798cb8837b07140b3800510aa422446c84f3131d059e002800d24ca05540e2816703790716002800d045607149328946845700141158155038a245c788836312363b5c3e98b1f10aa2712115c167000a08ac16583631206246c76b87d3163e262421b897c85973fc44c4422b82ce001400688330e1626220e2ca51000906f64bb89331d46240a0b3c2e3000a055438e8cdd0f1e05c400683a503c613c425d851d146a1f4c0ab8ed700163f24166890482ab0034408800482a7036428189f2811b00340f4822b15f202346468928811b00340f48d7f0455001600682fd000901567a8816114b9001602a800d000a07bc0f4808d137e275c48889d9128213ec0bc887513b61aec1ba81b315263f7c73688d91392127c3af8765132a132c3d2881b08021bb4302810306f20ad4225827f06ae3f6a046c055001a00140f48875011a25144f091d313850236046894301df119c49d408d89ea002c2618c290fa627d44e2846713bd0156006800503de07a402a89d7122227644a086bd10ea276c736837515261d944e4881b200d015602a800d01b200140f48875119e0234430859b18f647dc1e3837902a5023600681e9001a02341bc80ef23ee124c1e3815398e2058c8a840ef811a13d4005829501de251c4a1815308da24e20a9c00d1f4e116c2b640ef86f2130c61487d70eb21f5475d87d309ea42240bc8ed710c6277c0d981bd01ce03bc23689b881df130c00680d902aa04dc03681530cc63de424283b12029023627a800b098602344a38c191269023627a908913360dc41724055801a00140f78c9b10ea003400280d903d2233c07784930a06201c7cc8055011a14aa077c39d052902366698cbc80ab0de4046866f15ed002e47e9089122d001600683a5073646e402a8167038a2cac0058211142e03bc06c80cf22aa00140b186831736150c58440058422001428484f918de1ab4340847f04ee3bc462140ef84222e24141829b05420a8c13b88df0d5a3f7427c400b801a0e6c59581c502ce01541b183a50e2246e411583170016058c0b58683070611e400280ef10ba26544df85cb13b6275c48889d912820cec1bb82cb06060d4410e831b026629d461e86b309661a6434a8f9908a2313c2de915913910c6e14782891c7d03be63d82e503e611ec3f080ef10622d445918fdc801700340058294862f003459581c5000a059c02a83a501b2233c18b847902c605ac3418493100e0e0c7cc81330d6629d461e4317801a03641cd8b2b02ce0d8c1d287112372188463d890f0b7107160b381c483cf004400f81470191059e02a81e7090205a40b08167001a28341c1831716124a041ae884a862f00341cd8df7062e04ca0f3c00d2372079c8ea875b0a2200340f3875b23aa2834006831b09b90e0e0818a3e86370e0c04980ab18a1079e02a800d07360e948dc81e719360c6c1e189b683cf28341c18093185a3f540f380ab02fe2c24615431b86ba2614095c46d12f501560958055001a0e6c1b183a50e2246e4202800523ee1a0c24b830506123e3477282cb0422135454e831b045611ec4ca89db122227644a0833b06ed11ee23d8c7b03e61f84172431b88f21a6c5fb831b1d9111ee489845b1219101609581c587360e9438891b919360d8c0e283790986169c65e41c586c623f448b8915036613d4469412b80aa296409540ef922611b44844055801a)) (q (ReplayFast.packedGroup 6 0x1a2a19ac0131f950cce0098f948637004c3ed431780263a6a17ec0130a890086009802085cb05fc25c42cd8aba03a2165c01310f10a5e1f285b2806b00d417882ed1c410a4e622903516e908be0099237166508b614e8132845708b4115822f08a6117455e422f96fe08b647a822d08b6117c478422d91ea23bc2398ab684572b0c47984691571089e0098c271e91082e36f81fd8bde002a0fcc2930015077e44a8816832f1eb43ac87ab1ec63b5c8168e97200105d6036813681d3135c8a340ab8026236a04dc7090ca1009679c8b970cbe1b9200ecd071c62097c700401980261b7c2b085010af5004e515801310ba207c00e89fb24ea214423288528027007407480050026006441281970cca208200cc005109e03a40098197003a27ec332846f10d9004e009801d13f6226c237882e802702ac28d80250026006400e89fb013603a400285430a6e1c3430688df0e0616540ba8bb510a105d61ad882481570074055817503be20bc882882c83bf05d428d801d03be0094009801913f6026c07480ab075607e485691050e32227c697889a83f300940098019003a27ec04d80e9000a150c29b88ab11321c343068bb511be165438141df81560eac1d68eab1d4a22aa0bac01d01560eac0ba8eab10c105d60ba8481250105d628d801d13f605d40ef885283df46b400541df83be00740f7866510dd07be074851b004a004c00c801d13f6026c00283ab03de01c41d98ced0cca07e20f7c01d13f621420efc0e9000a213c0cbc36f1f0e28b440c86ed0c0a1e9a074c02510610076012801d1061037635d8a38803f0f9c695401d903e217c06e81fd000a207c0cb815103be007c00c8013003a2b2c42780e9004a082c11381f124c621340f785010e3649b437088630d721cca113c85310be0eac2a085371e8e21842fd85d31bce37ca110c6bb0e65082e00280250156004c00f83ad0a423acc08581f083fb001440f8197109e05440ef89f1109619f40f7c35b10c1077e002884f0756120424b92810d060d7c4254197804a02ac1d58013003e14f429b8019032e026442f884300de037446e8bfd02de21442d98bd4832f00940098019032e026c2d8822c832f02ac1d5885f17fa11c442840dd88e62172012c005004a0374427835f10c10376427802501ba207c430884b032e1484783885308d6217a0cbc01f0032004c00e83ab24862b2c055851513f22b2442e819711222102012c0dd1e8e077c42e86cd015614544fc8013003e007400c881f1592213c420928106d6445443186971ac2249442f80251095077e06e8f4710ba20dc36680ab0a2a27e4009801f003a00644548ac903de218a06ec0ab0a2a27e4009801f003a006406e88a903c2077c41b885d1592213c431819703df30bc94041978026007400c80ab0a2a27e400f8ac91152218c1b683ab22820d7c25d884b24862b2a06ec0dd000b001400540dd83ee03740cb80ab0a8214dc24a87a72106187415285fb03d30a5c005419787560ebc8fa40dd81561454009801f003a037406f8005032e07a40dc8ecb03ee3ab4841870f140907a6009801f03d1065e009801f032e07a60858494832f004c00e80dd000a037c055852109ee14544fc85430a6e065c0f188010f4d078e1c6872d140637920cbc85d0756004c00f801d003242b42fc85070a5e218c5648acb222a21020bac8291056118441340e9909e207c15f885e80cb05440cb4025897613c428e87dd0f620afc012839680af1894835405580ae15dc1d440359c2e0bd4739400b80aa002c4b2803506ce24c201ac00b12ca0154105803500ca07944b7800b12ca01541b4897501fe21a430d80e880cb482c01a400b806a002c49881e31f620152005c0551cee00d400583a312dd015642481750d9205d40fe896f0016258c0f4803512ea08844b3805512e60ccc38e8931044e3a8c480405582ea07f44b7800b12c625d427a90cb10323e0c02a914d120101560fe896f09ea07bc4b6822112ce25d40ba800b12c607a40328971006a212402a8a59077224c44b087c712d107be110896702ea07f44b7800b12c625d40f4803509e212ec0f789311d4624040498fd5036212d40a882270e3a25cc7d98e111029089e0f48175006a024c86281b11faa07f44b7800b1c6613247fb8949044e3052110c1fd12de0194236897083fb07a416541ef80ca03a6074897083d300d40ba81e9120207bc4b7800b12c6078c4988ea312ea0e3c1e98a4923c625ca032c175006a08844b981fd12de002c4b1822b03d2078c4808065126108ae521817483fb225c01a417582ea08ac4b7417592ca00d411782cd05ca24c4117923b03fa1c646fd897502ea452c84442e5845e00d442480e9020225c430a82e506b625cc0fe87191bf625d40ba89692296118460c896712c616ac307869b0bc108be4b5822f08aa116c4b389710b560d6c4f3897285cb00d426184c112021e344b342cd92e2119c23689691f4e259a0fec035195a409c11740e9806a116c233846d12d625a47dc8966806b00d44b780e9116a11a4237896912ce11cc5598970806b00d44b2872905961fe40fe42cb806a25948fc872924961b348bc85fe83fb39944b240e983fa03a4115c03512c903a60fe91f1126225ac45a80e903fa492c42487290d9225d435d8a791c82258a0fec96b03fa22d2105c36512c5) (ReplayFast.packedGroup 6 0x4232001c0d1001a077c02680ff022a06ec20980d9014e1c2400140a78576257c108835f1311014e23685a3121230a40a9890e809b089c00689e103be014c30286070099014e06c80ff01a2089c00680051352077c08a81bb08261c2400182bb12ba084406189a88007353472f8d5d0006029c3a0874b01e203b421d80530c52161471442cb8a9e1762113c50701a217e406c86e70e15034600280d0838b07144e4845713650716236845b135d034600682cb01a201242c940d1801a0b2c06885070a3217e406c82c9038a2dac270840908f6089c31642cb903a1cb2068c0d10b25089633e80e90dc905ae23d81d281a305ac06880f3036e0a0c7a2416b801a1dec442872d02d619ec28185f901b208945b58c810eed089600b821110ca457a0b5c77b001a2214396867b1f1e140c23c856b0a3214dc0108225036a051c1c0804f0c19059e0b3816a809f14e4204839e801b146407f85f10dba1ca439180d9075a15ac09b830f0596003403e809504e611ec23f83530ef6063c28185c7009e10da187c0ff01b204dc39181dd0dba15ac1d68519078e2abc3bd809f08f6140c02f830f081210de2648ecc878f17c406c81e9050603fc06c86dd07761b842f881e9075a1ca419ec2a30aa90b2e00a801b01a2268c16581370a060cf21d6c041007604da19ec0950ef509ee2c582fc845f0a0c05f42178d2a1a641bd83170dc907b63598f4d2181077e002819b934e277c10b88c70cc20da40f686bf045e244c261833d03be306428e89970fa61f5c7b1875909421bb41f586051226130c33e8bb90686066c0a883850e55077e261827b09e213d427989d113ba27047f78151075a265c0ef8f52875b201c3418479031a2fdc009911f07590cf611789130d7e0da44a18bff1f0e478c27884f3103227744e889c10dda3fbc1e390590c0a058c4da84551396121477b422f886e250c84484ef09e2434c4e84217822a1a8428d8217045e2614198833d132e256c1af89dd0c661aa2117c9df06d2085c35089df045e265c19c85a9122508be4ef86a1042e08bc34d81bb031a2f5c1c280c512b60d0c489857114363c72117c4a509e213d42378c9313a2183c4ee42178d42277c117899703da0da42dc83970572256c10b846f136916e63d587af1ec63e0c30a907513b908be65289df0d4208bc489836d0b53146c2d489dd0e5a450453184bb13a116a611789130c2a19f43e987b30ae216e2117c36d0d2646ec4ee85a90c29002e117800a85930b240054217842e002a0a9c15300151d3e822800a8e9b323c00545d58baa002a2e6c5cd00150c3e187800a8e8f1dc400545c38b86002a2dcc5b900151cd6574800a8e5f2e04005472b9846002a2ccc59900151ca660b800a855f0abc00545778aee002a393cb7100151c8e578800a831f063c005437f86fe002a390cb89001515062a0800a8a7b14f4005471f93ee002a38eca4500151c56423800a8e2320d400545a58b4a002a288c51100151c2e89e800a8e13233c0054703992a002a2c9c59300151bc65cf800a8dc3228c005415b82b6002a24ac49500151b76444800a8db73fac00546d9996e002a364c71f001514a6294800a87570eac00546b18fda002a18bc317001517962f2800a8bc7178c005428f851e002a109c2130015086e10d800a85130a2400540db81b6002a145c28b00150a16142800a85070a0c00540d381a6002a108c2110015177e2ef800a8be317c400542998532002a2fbc5f7001517d62fa800a842b085400545eb8bd6002a10ec21d00150a46148800a819f033c00540d581aa002a354d0f3128518b6316800a8bf317e400546a1800a275c35089dd134e329400cc71b00311a86002835b134d006633e80188d17143c349817b0f8a3eba1dec3bd0015199635f84ca8cc3275c30d89df118e0fac926894306b226149238b1081b3036400545e18bc2002a319c9d7118e277c8d186148c3700144d345718c36250c2b888c7086e32922b8c57107d518866b880208ae31c6c4eb86150fa63d8c7a98997070a15c230dc6e9071e250c0f0872d0016250c0f089d7071e077446386150fa63d8c7a9899703da19f457589f71425185674c846908de27444e0860fa0b226d2306c3a30bff1324359407780ee260a2f7c5c905f9122634d83a90659004e0098488877b004c1de41538026054a2f0c013189d17760098b388bab004c7d145cd8026235a083c013020d172e0098c308b87004c3cf45b980262c822d3c0131599166e0098bf48b33004c6064571802615c22cac01314a915ee009874e855f004c157457780261982070c01301c115b6009887c8ac3004c3f140c9802603222abc0130e69155600985d48a8b004c518454380261de22a0c013145d14f6009892a8653004c194453780262992295c013102514460098554805b004c01644f980261fea27bc0130ecd1376009872e8993004c7cc441d8026107224fc0130d41125e0098e1c82b7004c0ad449580262cca249c0130bb912160098b4a8903004c604447b802641da225c0130fa110de0098fe4880b004c56343d38026438a1e1c01322190ebe0098598875b004c68943ab80262c221d4c0130fe90e9600987b48747004c3dd439f8026429a1cec0131d810e6e0098f0a86fb004c3ef437b80263ff21bcc0131ef10dde0098f4886af004c7ee43418026))) (q (q (ReplayFast.packedGroup 6 0xbc614181e885df001425383fb0abe11f426982ef21b21ab42ce83bc85df32a40df82f117220bbc64342f185e20bdc5bd45779872184a2a1c4a722560fda295c2670bb113be0df835906ba26a226ecc4d18fe17bc57a44a389c2134c217828f0861127614a83a1028e21ac0e043d387a626b423788be87a711a423088bc860f0c1c6be81c0871f09ac449429586122f0c0e0422b85f22e5a106ce711d0a095471b417784563ac40bb41d3852a2a0a0e0c005037f01344bc415386b62a2a095c36d072e1eac3d78f631f0644847ae40d7868640a2026c04d01ae1bbc4c240d7809a035c4c1835b0a56261a06bc46712fa0e3c026873701831c1c39340538e1e4342026c153130a030409580c102a626140268473116d013606080d70fa601340a989850182035c3e9846712fa41641dc8053130d035e06b8153130a262449981c11ee206fc073900f12fd030606090831305054e4c480d7126606cc0a989832112127427889871bf626020a9c3b3144e25ec93a846512f9035e1c7815301ae1dd44c241538182074c4c180d7130a054c4bb8dfb13023a643e98f631ea6408c4c441d383a6035c888898483a722dc10689890186035c4c2815312ee07f40e98983144e1c944bd901107a6240a0e9c15312ee3d4c40c8f830d7e1e8c234846f1d32240c4be897b0a86260206bc0d703a6260a106c38b04190c963498adc83a7119c239846d08b625f40e988b681af035c481815312ee128c19288b7218e20744bf845112f90c9615f83248947149475681e512fa11ac45b43258e1e420c4c48221130d074e4bd8fb912fd035e0e9897f01ae22dc239898303c20d6c7a3898681af06040ee90c7186e260c06b897a83a7074c4c4815312ee3d4c40c8f83064a260c061844f08da3a644be897b20b22602192c1e11e8e030a0e9c38b1fe2030a0a9c15303a508367f880c083a7074c4c284a3116e08342398982841b13bc0f0890313121afc1b481d3130a128c45b82bf070a063426e81db0be613941068d75072e181c3d587ad12fe3d8c3ac869b21e640ec3758bdb241908361c28343041a0c9226ec1d3130a128c26e88b689df128c45b81d3130a0e140c681d909bb044422f897e840f081c6da44a3a416074c4c281e5130611b423384a282a7054c1c787070e6d128e4be802d12f5074e05380c281af44042378461116e25f4080840703a61e4c8a180d70041126e1a183970f563d8c3d687590936128c3f8449b80da0d0c24d819c898b273c7f789d88937126c3f8404f8a66013a0f3c01b03cd0d2e171834a846f167c11b44938cbe1432201c12d24610f5632c82fc862b14d42a2415784863052039c5f50aed01c60c683288017289c1d9872524ea13bc038890b08062454039800b062901ce039800b80162ef2038ca2707661c94038815700e611941ea4073822a01cc0508d1e87ab49144c686bf0e65055e1d98a2709de01c418a87250016055a18ac2b912a211344aa415782ae0ecc15c8a270e4a25445ef89b7092607f426e415780e211941d94071876613bc513872524ea26b44de89bb07aa131423b80710572254c922800b131e25f40ab868a80e326b40388115062a263c3cc80a112a60d0c69344ef87660454392838f1e0e29ac0f844038a02124c3368679246e18521d9c403210a135439287f9118649d445f8a27117a13bc1d988c10c3a110c2598dff1cf20e5472a44ef917e113445e44038e4a49d4888921f0a3e1fe48418b4106b613bc4e18915128a27344e9840306de11dc332463386b62322249cf7d0dbe3fcc36184928c2b124c1bd86e287a701c4262817b067206743aa8a230d91002e2d68bfb21ba19c400583d28c1f12542f04609821e07a20cbc197072d089e06d82268bdf09942ecc395129d01ce08a80728b532f0c4358171028e45922c9c2a30c9514de60186cf1815050627184e10282164a08dcd45024e36fa046c08d1a92046c6ac433f89fa4212055c0590155098e1318d31024e3542131c1212301089e1098298821f18740878725099d07560ea82630a6e335a0eac11f044d043e2d48111053a0a84081810f0c3a1bf400282851e0e1c948418f5903e21fe4326833f0bd6151449f800514061cdc0cc81d5065f38945fc824d23b902de05b80ab07520cba2e3cddd1ad2120c6f1424599c233941228cde8b730d6c4ae45a98c3a0a2c392864c899f133c22345a38bf210ca031c0ad00c600822c9ccb3196213b22b8cc49189613b229bc129173913de2bc85ee894b19f418441d5a30607541718c330c122f0c76e800e894301645e944858cbe1b2a130c48504ce098470344859c2e0974723443b87ca027a1e3c58b09290eb6199870486bf096468c4353937a230c2348453157d005600a80690aad0c3e4cf89a5089e2682131c1210236333a113c1291729054e0728f3c81db163407682631c0903c615a8319056503b6134858c81a3119c22d89ba814f07f427b86111fd9013674c8980801b27641ad89a4800701340068005000618143b7835b168d000e00681df01a2222c0028003134a11b422d899d1f4e2682001c04d00061aec05383690dda206c3d880d1111603fc1b4804d001a077c1d680ed132a0d7c805898304222562076c0ff005a0e1461081c4814f00340ef804d01b2000c35d80ff082611b422d813903ba303c2d187d31ec6) (ReplayFast.packedGroup 6 0x135c029870f0bb6011487b803305461c42019c70f0d2e1ad407584ff008a02fc26b80530e2e16c43138032821719c43408800808b03ac02284d7151e014a075c70f0a3d00ce0618032817f140429740798b9216f40fc406b854607e2022c70f0d2e31a484240339342267c226899c8057001445d402380b20082004c009095202fc01983f50282002401983f508f202fc0158b8707a21ddc00284a913d6001c0ae8023163a14ac5944033801200ac23c8bb708fa14f4253859d07f900ae05f8009000a012423c8bb708fe011406c8033232a00ac035816f03f62da45688ba1175204a40ca8265115d01ae015800908f200cc8ca804505122edc23f85d501b20014024856b09ca12ac0d781f700f211fc25384ab021601aa015c00908f200cc8ca80bf176e00140158ead24ea1ab426e92030e1e18f40cd407980c615fc03c81da8067002405f80450512001c23c8bb708fe175406c8777000a104c024856b09ca11f425484ab213a318402e808301d605640fd81f11d5a49d40ed86f7033601c401982e1059505665cc8b3d17422ecc5d4824d058905065d386b281d7129c25483ae817f00ac366800908f215ac23e84a904221a34799402b88f200245db856b09c211f425584d3005602fc8ca800502821a3435682ff0b3a06b4756853d059203aa0a0c00908f22edc27186ad0e1502fe015800908f22edc270847f017e17e41b085d5045219f45e240bf805600242b5847d08f2415425383fd176e11fc0a083d10c2a29dc0038159017e27720acc0330595050601580090ad611f423c868d05fe2edc82a84e109a610d43a7828b13ba001c0ae80230c7e2ca205fc781031d00ce31f8639189900ae25486b308f200245db847d0066002427184d30dca11fc015847d017e0b7c23c9195045640cc25480050422137482389dd0c7a30fc570891481d707ec5dd40bf9e1e00aa019c59d0a7900ae0158f430516001c23c8009176e11f429e83d1232a0c342bf8032805700ac62d80eb008b08fc004402b88f200245db84e30c5a00140158395135100ae0158c3b05263132015c5d1001230ec075823e8013128c177802b05fe0be40228009017e311461d92031386107c58a80eb8512056205fc3e509460bbc01582ff05f208440228009017e174410e84e508fa134c07581ff04ce099412681410a6e15fc17e821f041e0a143ae421f8d9e2bf2107ca1105521bfa0ffc0eb00120bbc108800500560bfc25184a903fe28cc2e99047147507fe1f284a305de00ac17f82f9042201140048395017d03ae1f284a305de00ac17f82f90422011400480bf000a03ac1448007000a0e545508351082e318a075c3950ba22a8420b80eb164902fe0028c3f18ee321c62d86cf06a2001c1448b1d083e2a8452582b911d9011627182ef00560bfc26985430dc90026177802b05f212a425580090dfe0cac022829b000d0116177802b05f205741a382ef00560be400482ff095201141ca835118d60a3c359827f095212ac19586ff09ca138423f830d18da0a9c2dd80bf0b2a087a004c2ef00560be4107800703fe0a3c004420f85de0874108800500560be4022828b189a31fc6358395041e2a1c601420f88fa11fc35841ff85de00ac17c834705de00ac17f82f9042207fc10e84a7041e0fdc23e857f0446284417e85b5072a0d4410fcae5169a09945b7420f85de087c01541ff9e8609fc0f48005061a083c58e8c77190e316c5f98c8301520e9c2a986550b7607fc3c28a46841f0574107835117e1083e12685d8806700cc58e8c3f17e62b9c64180a9049e151a019c351163230ec5728bf118da048c1ca8f0c805700cc177820f05f600ac61d8293851605661a88006805700cc177820f05f60b8c25183e5000a084414980070aee30fc5ba8c451876313458a802b083e0f8c4a9899f0f720d0c3a8815885270bbc107803305f60572019c20f08fe17bc019829318c20a3c30a82ef000e001417d84a306a2318c6358b4d18b6105c090839511c50b2e1a88c6685270bbc10782fb0066001c011829280670bbc011820f0ad215dc583803305162cb2019cb2500660f9423e84a70a9e0fdc27b841716620ed43db89e485270d4458c420f841e314c1778211000a2e44255829315fa06b46438265032a0e5448f4293841e32ac1de8577000e0a3c661854f172200cc1f28c6116c6009c3bf8edf082e0ed2107c3bd041e0a4c271847909a60a3c37283fb1899083e1de8577000e0bbc25184e3094e134c1078005051e08443728ca70a9a1b3c2c582cb1d3e1fac21c802716ae31841fc42cb8c562c6c2e782bd1479083e1de8577000e0a3c1a9820f09061b3c2f78c611676009c3c28739082e0b2a2e7c66b11ca0aec47d458b88fe129c30a83f88aef128c0714353877a0bbc25184e108f211fc002828f051208442f78c610c2a230c2bb909306a50ebe2c5875c86a7138c270847d08f2129c26983f7075e173c322851f06a5185603f83aa8bdf129c1fc45778aee0ae415e8aa68aef28dc15f8a5687f71b3c4e943bd85de0f941fd857705260ef40118b348aef0b8c23c861306b608444e981fd0aee314c5ba83b71889150e23e84a9149a0c5a1dec29300460ef21fdc4e309a61b9423c83fb13a60d6c30943fb85de150c1de83fb05dd150e59a83fb80460a4a1decb0709062c92177c54305dd)) (q (ReplayFast.packedGroup 6 0x116c60c88c10d5222e2304c4ab118a065446184bb09e206644658c19143622e21e9c4ab117e23140ca88c3097613c40cc88cb183222e41e9869b20d2037c22888c114361aa20cac1990d3a12ac46588c51f76141445684c3032a22fc2798c191172063434d8bf7040a42b41f78ecc832b1a2434e8f8b0c5a06fc27588c508da115406f81951181066625588cb118a22c484488d109e6230c45f8713033206fa255c49f005624941eb444388c612aa1f5c2a50521043e05180df821e077c7f8836301be275c0ef810f0d820e2c1c38943132e06cc7b689d10e0e3f0a087c3eb0c35012e02581be81bf00cc0ef4041821e010422181f8808301042218608808349d484284d5008241f408480de8dcf078476840058c960a940f44003800a000a371c0050e6d0b1600282c484570014115421f800a087a0ffc00503fd05660028158861f0014187400d800a00320f1c00503c51b860028b468dbb001450146c9800a2a62363c005161d1b0e0028e228d53001464846a1800a264a34ec00512591a36002887a83ef00140fb41f5800a07d20f8c00503e11a2e0028a9e8d0b00145404673800a2a8a336c005151919ae0028aa48ccb00144d24661800a262a32ac005120d18ce002872c8c2b001449b45e7800a28021c6c0050719133e0028a8481bf040c06f4443800a110c2f386470a4a18cc26a8a6b167e07c2221c4cf0c6618542f3864109aa110c25a81ac899f18cc2f3864709f2179c93a86470c82133c292840309aa110c259810f0f3a0a4230ac5e70b5a179c3238641099e49d48b68525025e135422183e12422027401d86148c930fa474146338bce191c28f45e78e4a179a13cc9ff04f2056a30ac10f0521127e0028633117503361d480cc85ef0ea43ec42f58df6127a004c47900121dea179c2f31b260bdc6b142f385ea0bcc6b645ef800a26aa2f4c093037d177632b865f0609176e1bc8f4c8bb30ffc0df45cf89aa139c37145c987c231f22dccdef07ce37a22c5c097037d15de2388501880e12ae87881be8713296c0ad41c5871222940e2439b800a26821b9c35b06e600cc83989d886e706fc051907306e506fe2c581bf0aed0e2637783890735129610884a4837f06fc4dc86970e0e12ac7bf8938895706fc4dc8033136629244d887070d8206ec74c87d31dae42645f141bf837e14042558f47136512ae2dc845b135e140423984ab0e0622f22dcc501014e26d2280c5770b150ca63568c5683f703143ec860e837f06fc2c5835b065226da0dfc58b037e16e44da85010aed06fe00281fb0b1606fc1ad89b703de26d44d981c50e06119c4d645b98b1632242c589090b9224e446c85b88b93162c35f81e5117a0afc39985b9931a491c2bb43298b160ca40f0893911b226349238c88865326cc0df8fbb136213c425d88d1183224e44c6869b065106fe00281bf06b2162a280c5010b150376736837501b9162e002899c8aef0d6c4db42c1800a07ea0ccc46f08da37ec463415b858200142bb858b0b92257c1b485b9129a056c3e989f5125e3d8c35f86eb0d1e0664194c185065219f438f45778b160b040ad857712b23a641ac89571f7601320adc0050aee162c47f85b9129a17244af835b12ba173c3e989f5125e0e144c9818d033219f43ec815b1f41173e2bb895909863a6428e895709e6254c2e7905912a1173e2bb895908de11b422a88b312b642ec4aa45b98b1617244af857712b23d4c40b88190eb23e0c2dc88ff09863a6488d82c1201a255a2dcc58b0aee25642e4895f1ea620647c183591d3201344ab8fbb0b7117261608005124a06620bec17d09860ce4143458b800a253a2bbd083058115a60bd888c85830014160454f806e00ec14c454d800a26a2183c65f0cae0c1a2a3c0051342117c4d34543800a1dca277c00509f21c6427744f98a86151c32486170c2213e429b4547800a150c2d685970e2a0a1427c84ee8a8700140fe84ee8a6f0014277452f84ee14ae14f81f88a030d640f781c080af0f7c02b44dd800a267a26bc17f02be06b2255c46708da26b20e2c1c5136a272c22a89d687af00141eb44a991a2274a251c17f00410ba62518d7305d2383a251c2f31af5120e2fc81f8883f1b1c34e441785523082209c3e50ffd0fee0a5814306090f8e2ad83d487af0d640df427b895209ea1e2c70d0e32278438c89450e3231721dec86b00890b9e1c2857a81db03b417343af88d611a44eb43a79e0632ba011c037015a008a146c7cd0ef9009e146802683b30a9415181d8873f18f46e0400383ea000c0fd437d8bf21b7a1a9c53b0a6a0d1e1bd862c867b0de4169830286572fb417e430d901a008200fc01f1a520fb4740401f87d2007a17fc6730d0a0bf2177cb0300410bae2908bb684f7129c23e827a85cf348c1eb8cf685bf0df437742cb854a0cf2164c29b0be50b160d989368573092469242938aba3c6a13fc14522dd08fe19a87048457060464e40ef81de250205dc0bb1da508a63678de28447088c71082eb1c1d088e17a82e71cd1087e15d82bd1175083e1368a1483ff269c4cf84511341076e4e68457136d066e49e845f1285065623c8407078a17a41cf415d8cea0c5a0acc46f08ba267476a89a082171774380400f801e03ae18081c0817f1b543654053835a12dc359404586060702019d0f701d6135c029810b01d6) (q (ReplayFast.packedGroup 6 0x15320bbc69b005a03140c2811503ee289c4ee845f139a42c43fb41758fa63d8c90240c58a9a0f5c50d802c818700b42a68175133203144a283731436030a062c1bb02ea2664351802d030a15341c38033018a27640fb835903821f642e58681123a166c0df84610b32270a0bac2df00662764016854d13ba05d44a281dd071600ac0c08373057e0d940bb87af0d2e3e0c74c89d311c20f5a0bbcf97072e056c19885a7038105d601989d90a9a06ec1b581f7021e3b5c7c4410f8a9a1eac3e9900b1d32119c236815b13a6270c54a81be80df3e7c23389c2805b00b44cc854d06ca24540bd833900de27640fa82c1098603fc08789e10d261afc3758c19102e13cc3ac89c3033a03640ba410f914a043c22d89cc80df00cc48a802d133205ec2a689e10d261afc7ef8f5d0e66251440b81e50eb200ac2b482bf037e289c4ee402d8a9a01bc4ec81f5058200b44f083690d420e1407f85370a22056c0bb89dd0c6629f20bbc4e90e522cfc402402d80de07d416081c513b200b405189c308ce2772037c0330a9a27841b486bf0a1e05dc4ee891500de25140f881b31f022a4c56283590eca27340e0881b02061bb430290811d623cc426a8401040a270c56b89d280df0da40f2838500560afc879815b068601bc24d8d2082ef15345f089e10e4a1fe4005416f850a00420b1c69f0076006c16b80c882af0a2c2c9415597ee274a01ac2e91d7e00d2078c4bd0cd5038610e85eb03f103361c6829b019902ce00884f903f217ac2a240698c9234b201fcdc10c7e37ba008c0b300f207e42e090810a7214fc24a80df0a7a034401980b300f20a44008803f171a0eaa01fc0b302ae037c0fc85c10a7e14e4299803f00d216cc54e853d01a101a603c853f0a7207e40de83170c6500fe01f80b3002201e414883ab15fe08a201fc157002200fc05980790a7e14e4299829103f216cc29e83ab01aa2bfc1ee8ae31e6a1ab43fc401183f20a4429c853f062e177c05980df0022006c01f80f10b8201e403484d9085a058c070838d0dba0ad4096810301a213f41e8801f0a4a076416d832881c3037c0088017030e03fc0bb844701a101a623f80f103f216fc2e08069071a146489d406983f20a442ef80b300f20ad4096810301be3b440aa80d0807f02cc07881f900f20a4401f8069003611fc0a2816f02c60384777869d060d058e1868131056a05ac1c640e18a7e07e429c829100d210b418b816309a205bc00b803f028611fc05980f10b8201e4070908102ee0e3436e82b1056a31e40969031003e14943558efc82ef03fc0f2849e82df14e429f81f9052201a40a2847f0b7e145c79683170b8213b401980e181c214220b1c48d07a103860b1830680d314fc03c81f90b7e03c4148803f01660e0c15980e107562bfc03480670466056c28b86971d9a43448b780ed0d5a2e6a070c1f90a7e14e418b80e082af177c0fc415581b20a42070c1f90bbe0a4401f80f1016601e40aa838d01c20e0c15985390c660eac119815702b50386059838305220794255813a816703c40fc85bf0a7e14e414880e102ee087c34881df05c202cc180803f06fe05bc82681e123990c060fc830106533efc6be86e283bf0a4410f869101e201e419481df05690d7e3568228865305dc0788033071902ce28984fd0165087e2f281f882ef07e42f281f90bbe01e40bb829101e21a440efc1f924622aac18340f18a7e14e429985cb01e201e40fc8291061a12540ef853d0b82111c10f802b04fb11ac22f89ba843f14fc29c85330b9607e4078807915fe0a4418682b3056a08c418b849506460c8418c821f0d6a18cc29e827d060d087e29c853f03f212540ef853d0522056c18685c100f214cc2d9844707e6087c25c851301a1087e29c853f03f212540ef829108fe0eac183821f06520c0a186c5e522d903c65f2830d00f20a440fc835f06060e8418480f106ff00fc29f8539015a0e0c29e8e9286bf0c1c0fc430d8452056c35687ee860f14fc29c83170a6d09f603c81f902b614cc148869d22da04c415982b50642177c768852509a630f4296422984fa056c076c0ed071e16341af8cf88417111c380840d06f20e820ecc6ad0741017e0fc8299016203645bc805f01be06e406a869d041636ec5d9863f03b237aa105c69d0c7218f45d08db903b31ab435583a1061906e61cf8df4813f1204105405f84520dfc14c80d903f202c45bc80d50d3a16b42d581ef013e016c02f81b90c9a1ab435582951d9a10f20dcc0170b4202c434e807909ee076421b847d0a1245f42e481b9060e2f62114c29901b207e40588b7901aa1944325807903b208a213bc277071108a614f861705460de4244870d0d920f141148de083b311ec0ec437f853203648b681f901622de48ea837e803f007c2ec44f189e241e2068c0d1137e11444e441179a2a352c08b8d5a8d1304e4131802a8c432284319413382661882116c22d053a1886560802a8c37129c23c83d107ed18261d491988bdb060424f44ab819e00dc23d87fc893f1e4c31043fd8c060baa1ecc3fd037d0f4e14c8b770521021604281be81af035c0df428782f2130c1a18286832b0f640df402b80560d64026835b119200640ca849e833340ec0df419580560f5c1e98195037e23142f6846d01bd065625588c5032a230c25d84f10332232c2f680df0c12) (ReplayFast.packedGroup 6 0xe0e23980de86ff04741b9c19507b10446088904286db0f6456d831486d706542224115822a486204ec1150139026608a80988227045408942c1822a1db20fbc11503ed07c608a82c0827b04540f8402b827a00aa09ac135005504e609c802a827704ec015408b811600aa04ac095005501fe03f802a86d317a401540d981b200aa096c12d00550226044802a8207040c01540ff81fe00aa0f2c1e5005501f603e802a81f303e401540fb81f600aa07ec0fd00550406080802a81e703cc01540cf819e00aa06ac0d5005504c6098802a80f701ec01541dd83ba00aa043c087005503de07b802a81eb03d4015412f825e00aa1b0c4ad144905f61b5817c82a7054c342434985c616a2038c69b00e10cc625d84f085eb1bcc17a40bf8cae02fa04dc1fd01350cae2fc8d048387134c0e143298bf20d8204ec3e501390c961f283c8862f0f941e741bf87ee06fa18ac3f9037d0c361dd81be860f0efc0df408b811606fa181c3f1037d0c061f781be85b716bc0df42bf8b5606fa04ac095037d0ae61e081be849716740df421f87e606fa10cc3f5037d01fe03f81be8107020c0df408f811e06fa102c3dd037d07ce1ed81be83d714fc18a41df8012086205bc69f016d076e26b802083ab4174015406f89fa01bc10241d189ce1034195406f831a1a6c81d84d309c23b448788eaf055601ba08ec5b1037d007600e811d19f6094c70d411d848e0ae208bc0a700150246048802a821f0d6c0054097822e025c08e81231a6d025e668811919b101ce5db867b012e012403990ab0eed01ce5db80490ad645d47c680971dca0be408786e5042e1674039410f9dca025c2b5810e812f2edc024856b22ea025a0e4c29d026f0754050c1370055025e33d82170d65024e308864a80bf00f402f80930ad62edc77291751f76025c1a44093807a024c75f85671fde3bfa049c05f01263eec3d080a109a6138c37240a180be024c05081a30611028602f803d01263eec1e5809701061a748c481f302b61a7434d8bbf04960c22049d1890126178c2fa81d10f41024e02f803d0142024c3a340a1a11614147d480250779017e8c4803d0392076c02f83cb01420a0c0fc40a18e8e02845bc8298814302540f5405f83924624050805f03be04c40f5c52d02b5077e0e481db0531017e050805f20920c447f740a183b6072401e8747039200f404a807d20de1cd424e83aa80bf076c0e4803d03be41bc84580a10e8e07e4397807d01620f0c02f40a1807a422c050873500be04c430141df839200f40ef8eff0d0e0c0c706830883bf076c8c4849119021b140e841db8f4246242fa81da839346242b58bb70392076e2f181d18cf617fa0e4c03d0ad645d45db91890cf61b9436285fe838f186c0df84e509c631141f38570838b1b5c5b5412599ca049469e41c389c2002421741b387ce0fb468641799c8a0fa4687415587fe06fc0aa83e707da345a0aac3ff02aa06fa0bbd1c9071904360e3810c82ab34641f48e52821f16741bd410d8392072c18d40d78736116c33240c589ba11a433240c388de11944df40a39ee60e546808151014e037c15d84a502b501be0e881cd0e7900b616f80de801701bc00589e1018a028c4a2400b818a2514037802d0a9a030c4ec9275144e1c94086800b15b231546f440c38a9a030c4cc80d7122a043c01586bf0f45043e06b89150986030c0628945133200b407f8723111e306206bc54d018626640168f5306b220640e08f831d3229644e940c58186031462e89e0818b0b7c03740c3818a2514037802d17d2278478389d911a2274c0618915030a44cc29b40c38a9a00b403780c5128a2fa44f08f0713b2422427989c311a2274c4fa87d30eaa05e41ac81c101861c4c06b815a818b00b42a683850721030e037802d0a9a328439289d91d3216b40aa406f805a030c015810f133201bc905894480df043c4cc80c3005601bc4e689dd018a2784303802d0a9a05dc0ad82bb1fd20d0c48a81851faa076a0bbc06f139a277406289e10a9a00b4061802b021e2664650863315622a4c48a410f818600ac03789cd13ba03144f0802d0a9a0db4192881910363d8c3b187b12016056c0d989450386039c08789d90a42270c2318176836703144ee89e10a9a0db403789cd064a206c3d8900b02b6030c015802d01fe115c0bbd25d037d031603789cd13ba00cc22d89d880df2774061802b018a00cc03789d8818b030c01589dd018a030c01589dd005a15344ec86331b820aec233846d02b6270c36c81be818b00b42908ed11386135454e8463037d030e4ee802d10ee276429087f6805b03144cc80c313c200b40bb81b3128a1ecc3e981c513b207dc74c89d303be06fc73383b91009077e2308455138642ec4e641c582ee030c4f0854d0766010493a89cd08a6270a0d9c0c51332030c4f0802d0a9a07740f0802b13b20d647a981c110323e0c74c846908de274c4e19259037d06760f5802a82ef030c062899913c200b42a68c5d06b23d4c4a281c1103207847c189d90c663a6453189d2818b00b40bb802b03d6276406281bf033a2734236846113ba42ec4e1419d805a05dc01581eb13b2031422a81be82ef03140df817708b227320bbc0c5037e05dc020847113b905de06281bf08de2762062c02d018a251406189e102ee00ac0f589d9033a4634254419d87ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac3444037804e090c21d880d0d361aac5c94017804e44ac34e82890076384c2af8689015600dc0a18016806f009c895803b05121a240558e130abe00dc0a58305057e1ab433880df09ee229a01bc02722561a742af8017804e090c15f8c3d0372037a008c80d0875001e0138011006e44ac1218a11002e045c00382a7063208b46d3839500a219d43448007055236bc1538d4f14220e1c01d82e7140e36b4005843f0da20e6c2f7861521122e2c00640518486009c0088037022e005c2bf8a11000e0c641168da7072a0aa46d782a71a9e0464191912b05c60c2c01d855f05fa16d40288a071b5a18c4090843f058e033c3c587870b2a1e443e4813f0502182a028c0270022090c01b8007054e1a22003c52300a2001c1a78bac822f44ac2bf803b14220a24709829b05060bdc2f04051a2561a742bf8a110abe0b4c1688319063a170c14b821f238500de00b80a5053a0a9c589826519c60d3c6754017806e0294013857f04860a7400b8c78806f0044013857f0486284489580170512384c14d85e11b6a0b4c02840179b4645241a783191b690046013857f0486005c5d18ba11b1636cc12f8ce51422017408b81f9052200442ac803705fa125c0e981d7019e02741e541d780420b5c8a441d3806e06141d48099019d045e00b80271b1636cc12f8ce514220a7414f8dbd0d121fcc08b847501bd005e013857f002e07e42ac824303a6029400882fd1422075c11683e305a6199c0e041d79b4e09646c441d3804e005c0fc8559048615fc1538c790a46004418e83e305fa199c3ec81c0802f0a743448243004e0a742bf8017142a029200bc017053a029408bc29f05361fcc14e8037022e14a200bc0df057a005a08bc0270c9a1ab424e4017853603542bd829f0162009c14e80df0576045c29a855b0aba005c29483a9053e0a6c8de834b0742051c29b85e70932398c0e984cf06ea171a00bc02701aa045c29a829b048615fc78c8a150482005c03382e1184a009c12186ab00a22eba08bc285053e0a6c1218027053a15fc17e847d0992045c50a8ad3230d045e2bf852905ae0cf41c08536814b0e6409d4051869a014203ac11701bd00c605380de804f090c2968207004e36e46d9826b19ca00ec018805d014a281c5be8d3d0516368c054807509be36f42dd82010f061d2487f8d6505f2075a03ac03b1e9a10548a440278486009c296807504ce0994677803b16fa281c6a1828b1b56081c01882091ad60be41164209815243fc1a787411bbe10e41548a471bd901d6121852d004e281c1038dd31a8201d401d803100ba0a2c5be822b041218d46eb858509be16f42ed420984120b1a115cda70152090c3c4874321fe08b42fe8d6684130e441538138840f081c5f58dd304a23662103cdb919fa36ca018c52d0486017401d80990062081c01382bd01be00ec2ef8209082a2e9c16f8523045606aa103c52d0076090c02e80990062368c103834f1b6908262b285fe840f368c6dc82a7055235441468dbc8063090c296828b004e36e414d803b00ba36d4018818502fe0a741574031835617f401840a5804e36e46d982551b2e059c154829f040d009e104825b04ce094431d8d99014a059c15582a9053e35541c880271b4d0296296824304b6099c03a803b04a2366402e8ba91756082431d85490132027412e85310a7615bc2c28f3f1bae06140bf823d0d6202946d38a470efe1f9c2c8425d8486096c133852d00ea09446cc805d00760264120818503562e9c7a6425b9ba609346cd816705520a7c6ef834f1b5508266ea82671bd5059e0b38208845b148c15383510231075e0eb914904b6493c132822c84b728446628267045b0d446d342098c96037a0ebc523054e046614d82a91b9a370c0ad8db1072a36946a982591b1a04645038dcb024218dc0134051853a01446e4803105363712028c0511b620a7c14d8dcd1b8a0e4c0eb405180a2056a0ebcd531b62075c08ccd3f023204e20ebcdb105121fcc6c68dcb0aa218c42db8121058e03643c491890f7a175c6e340519b62339c099825b05123632018c34d1b6200c4118815b04ce370a018c34d1b620d8c291829f1b9a18d406f829d0062056c134825d19ce363401d8a15073a161c36e81d71ff2002a018c03104da0a2411640319b6236342a580310ed21e241c98dc300a20a7c6e6403184863a54104803105c60bb416c41d786b6198436483710e0a075c30a43ef857e037a1f6c24b02f50fa62f88b6a87cf06fc02f83d887cb022c03f831a87bb101c1b543db81b2168a1e7c2c1022a084402e82768797087c25c43c981fe2a5a1e2c1f309710f0693a80de877f203425c809d06050eee323912b05310ee607a80fb06ad0ece0f280ff026507ee0388385031a03540fd43ab8c3a037a1cfc0d900550e5e07f813a871f067429043838be2037a1b2cf0701bd0ce610284b882fb06540df417b83e606fa095c11d1e99028e0ca844880ab11ec010820521ad013606f8383021e05f4233836509860d6402680a301b2142c19c817b127604ac15d9073138a1a4c7a98c1908b6205c40c84c70f2a1cc4872846d00a904ae261851b067204ac4e288a501a105f6261836501be0e0c28d833902f6064c1c78bef057611b40ad80950715028e051817c871f0e0c036851b03260e2e050802b01fe07d21c4c1030141) (ReplayFast.packedGroup 6 0x140c18b84ff049a094c0fb815f020f041c0f642538092140c27f842709b209340fb8181035a465412982cb02cd094e213842903d109368ea824c84a3490418b424d8ad601240108183035e023c8998316848f1324406422783e2001a02cc059087507ce0c18eb683db11cc49341b381b20fa20bcc5d9036605e20b9c65b0a1905c632186470a820f1a090ccd5069e0d3471d4113854a04da060c0250a6d029e22c8112804b029c0124077a0d6151a012d0830182037c2fc86cd048e00947f781210cf205c40b9807701b2025414c8003073d01de0e081f108e61994262891100ee437a0b9c4710bf20f6c113831682e3091c01281210cf23fbc84180c10a0e17e4466817109c2136c27384e9080e102420585cf0d86132412885070bf2084c010817f04a505c67f785070bf20ca421780db0baa0c5c0bf858b035904860e083530c5a1b141d181ed02e1009612381c10a0e17e409083530c5a009436281718c1a085443541218242036c89181f3048e030428385f90cf61b5435386ad02e209fc0b98ee9049a10bc26d825389720d840b3424d8846104c276858b095a0f62090c1f30bf20cac2d183290e7605c43a9804709c2136c204812100420ddc353841302fe0f12123c1c12106030428385f902b6091c0f982530656168c0e2903d0e761d4c3bb80470d86008424181470499094e12381c10a0e17e4129862d004a03a43bb886a84a7091c06d912303e6056c0e080c10a0e19ec36a86ad178a29cc13f84831dd209320f9c5f90e161b7c3628b6b01d219ec33c837722de104c0b884c902fe07ca123c1c10bf23fbc129870b0dbe1b145b580e90cf22f141bb80d301b613246bb8247062e07ca129c1c12106037c28385f904a640f41ac80d684a717e41288bc50eee03a43164251838217e42418bc30d5a059c127c29f04ed09361268919053e296a126c3590dc109264fe84b8805707c40154173828605ca0f9c1f324c1091e0a583a905b904ce0fb813282bb1b3429b408f811e05720d2c4b5034a0f62122c21102de1bc433883790746282a00cc01900150106020846b01bd08f639280de81331c9404c41eb843a07ac17e422f86563212116d083001508ae02080de84133d1c005410183ca3b4426a8101088a12d43fe420781fe04e2100c6731ea619b2083c10707b9075e1868a4080ab11ec2f9831b010a01520dcc71b0e3905960c081e1083606bc0b2815d8106008209fc5310a6a183a094c283050a00841bc82fd05aa0c12093c47f09c213941178020824b059410d87ef06be0c22091ce630c461a8c1c381850d8219d40ae8a6f065a087429540138cfa0d4c3168b9b0d8a087400985fe8243135485b411b83060ce208ccfe700e1026627c82bf0ca2193c2de861706f21abc90d80990991044e23789c8819707cc1ec40c780c2044a054c021227e044a015c201024a04a4015403f85e6051c6e740378af20a5a000c037000e370401f815b01be0b6c06380010152030e04a802a807f00dc003803f023a056a01bc525006e037c238846d08ae118c4e489bf01b2040c09c4037806e17c400386510b5a056a01bc5250186001c0ad85a50b5a16e41e680d5006d031e06f85f10ca100be26e844d073500066e080a901be00bc2f5800702b6193c6f7828f01aa36540638001012a368415580a4818f0f342dc40a9825204840938cf11412355a04cc563037d016e768863280a307e42158290806f00ac04a8089079900be01f80278ca2037a011c2db01bd005e0ad8007802e001c011824f04ca3662011c017000e365c1298db2802f00bc013802301be18f400b86ad1b8100be01780071b3a36ec1268dd4802f009c02880230486005c01781f90abe037c01b8579052e086438a82e30c7a36fc6db86cf076e359417c9148806f11d46de863d1be100be121802f140e04fc00381d71b3100be013855900a2008c00b8243052244ac01d869d02322e8401b802f052e027402d911e805f005c6d18d3d01522e84013829122561a74171803b0ab2090c10f82191b6e1a2420c8059013200bc5238dbd0af216f41bc82fd0992046c32984b90cd2068c6b2402f805e005c6d180a90f061d240654037823234f400b8291004e156402880c7002e368c69e80a9174201440118243004e0a5c2bc80371b7a0d146b240c7802e368c0548027225608646db8419005e031c3a28edf076a154c6df82fb229104660138051002e0a44895869d0076156401180df000e090c15e8119037215e42de8689052e0bf42648059043e0da425c82070246148a103c14b05a6008407981908373001c01180df0372093431b8d9e837318dc6eb411982322e6201bc027002e0a44895869d007600dc0d1911e82470ab43444051800e0142011c007004601466728ce1049a33a2011c243002e001c01380510c8e19140f4802315f60aca011c027002e090c323871503d2191400382b323aa008a00bc007002e06e414481230403333467281270055048e00b800703720a241008d971a76048c015420184a6093c6d94125824a00aa0dcc245037209241278d8a8373001c9128d96802f005c0dc81d7827e3ffc6c740b18162297a0dcc017027e001c6cc413f800e04fc6cb82591b0d04fe12682471b15005e003801717322e8408cc24d175101460038b0a802f009c144803b22561a7400b803723aa)) (q (ReplayFast.packedGroup 6 0x6f406f405998b218dc6644053897213b437c81728093146426d81f701b210d2004c0090a6e0094039400980062edc341805921a62f2c52c81690ad601241e6800903ee0da40d684d700a6060c12580210252033c07a826e8013000c5db805902d21a0c1828a63179615ac02483cd00e6084434e80090302013c25984c90d2a1a5c355831f0c6605c4049405980060124039821102b6002c02c807f0caa1994261801300e2039c34786970d920c9c2f740e78422000c02c8bb70d06056c0098009009215ac1e682270d3a1acc027821908f6033c1c5407f800601cc087406f840e03fc0678793027601fc0104059800601cc108800b02b615ac02483cd176e00cc91e81510ff21c9406f80590c06079403780e709ba242c4e2893b05760dbc0cb40e780060164039800b06b6000c5db856b00920f3430181e50ff21c9406f803300e6002c2f786150d7611441cd80bb0cc20b1426640bb832a1a7405d406f8d3a01bc228835b0caa0e6c19d81950cc202ee34d8bf71d9a092c1d481d101ee111202cc003176e08443fc872501be056c15e805880df13741a1890a80b300cc039800b176e11ac13e83fd09ba242c4e2813d044201bc4c7401789ba114c1cd401383ea001a001c0030026016405d8017037200cc005835b24ea195430a85ef01ce01da05dc003210602ea073c0dd032a41b205fc24b05f902ee005801300060164290813d0422056c186804900660d6c32a86130bde12fc2ba80710cc10166001927501be15ac009821100b20a5c2be8579037200cc835800b08e249d400b80b586b601de32a86150dc203742f740598ad6012418b8683000649d406f80130422056c2c78059057a0b04763405980b2000c108856b00920c5c00980d9045e002c93a80df026e10ec250845700ed0166001927501be08442b58049062e056c79a801300b20ee42c78ed8802f07941fe4003802602d400b81f501fe004c00b80030d2e0124004801304221a7405d8011016a036405040bb842202d400b801303ea000c34b80bf0092036434e80a100fe02ec0c3818d039e0aba05fc0490d3a002407c80f3039a008405c804e8177012400484b900220c0a00bc211002d02e65d382fb20cd02d61088017002607c2027c6b3060212e2009c2110d3a01242b5800904a6004c05f83690106013c0d3815f034609342ea83bf081610d42f284c8809f01241298013017e020c10c8369009e15ac108869d001202d414785d502ce05fc1df81ab0366107205ac013017e0864129856b016a17c421a8b670812102c0478b0305f617fa05ac04904a6004c05f808306d215ac108869d001202d40c083bf0356132408685e508122dac27640b5802602fc1b4804f03ee004c05f8369009e0424126404f8ad60124128804e80ef0d6c1cd404f8026094c2b5869d0012148418182190dce2d740d38699009e177429e82fd0b8a059a027c69d009e0c1432e853d05fa1024276843501a61cfa027c6a70a3d004e12982110026013c03b80bf0a4206941ec84b3028206b203bc04900ee0e3c004816d20661a7401981ad0d920e3426b8183080a025c05c802080ef49d434e800902d20bac05a851e809f0844009927501be0e3c129856b0d3a0024027828f0512148428f86e708e202ec03b80b58342447c355829280ef15ac93a80df071e056c15e80b508e240cc03b40cb8dea0e3203bc38f023e01da05dc4eb01960f640b38333032a0d8203bd27501be0e3c22f815b057a15ac18085dd074a01dc835819b13220cdc60040b59a36342c31c862f06a2346468e8d110cbe0e92027c013009e40cc27386b90a420ca4005813706b6039c167866114f200cc2f7404f89ce004c93a856b04221a740048ba702d20bac0d08b6b0652179401985ff09922ec41494013816a02fc1088013174e195c26b81b1035a060c2ea8b6b034a092c29e4013816a13ac05f830d0176004c25b8183030206140bf85d5009e0df4005800d06b6184c3308615058a2f9a027c56b038a18cc359824b0665004e18683b1020e1a740048353009e077c0094107a3ce048205ac0bf0176037c02480b501b2034c12684d7020e07da05ac0bf061a094c024821100120ec405a8183035a05445d3862d0243002c006835b0662184a05ac69d09ae008420584ed016a06dc09980a0817f15ac02482508177094c2b580490d3a00242f880bf02420c5c0f984d70baa008405d81e8824302fc09080490be21a74004818f0c8a044c1ec81e9096a081406c8b61035e06ce08681f6817f0484024856b0366096418b818f0be22dac14486f30c8a17140e580cb017e0d4c2e641218be2048432686510ada072a12cc169036206b40c081f6839713ac02485f104a615ac34e80090b8a0bd42428b730d962c0c7f1865b062e046c2ea8b6a824301242f882530d3a0024326811303d203642028b61035e07dc0e591cb0241044e144811284a710a421384ff0a06141c129825b001615ac024831703d209648ca8167054a0f74006835b08ba0e6a12cc1e90ad6012418b825884b715ac024831706d207a412cc137054a063e15f818e84a7109c21482f104a5042606f847308be272408483dc84a70844129856b0092140c18b83690a0e002c213869d0012093426b81dd0042060c08d8205035a0f645d386970d561a6c364838d19e9094e06f856b0092) (ReplayFast.packedGroup 6 0x1aca023c243008e01745df800902de132402182830fe61ac42ab817f02920044009809900662864029401b823e003c1218057001205bc264801d00ba0bf4120847d0972006c09d83a8803b12d425385890039015e00a800f001203b2023c00908fe11e435880f8808717e402f402b8c9e037a00ec4b9077e0c0c53383cd02063bda00dc11f079a00240b782fd08fa00540078243096212d425b8067230e0f6419081d303120a440558528802b007408f800902de005423c847d062e02fa00ac01b0012003c08f801d0086005402386a50d5a27b40b784c900a20a0c02b822701b200aa02bc057062e046c251804e80af140c86980c0808f047c007801b003a010c00a800902de13240288283048608648ca8479008e0bf454d8011101a128c88f40478a0611e429d866f052e13bc34e8fe300210056004816f0992014414182430afe0a6c14e82fd08fa005402e8219232a008421d81610cde3e3a00ac13701b2089c04b857b002a04345b24043803a047c007800902de462477f83cd08f2092c02184c905fa19bc14a824b048600240b78ad3009e4664304833d030a0b0a021c01d023e0f3415f80df1dfe11e48c4801b001e00244f686a50d561ab402782950286042c068401d801e002401e804700921a9435682948037003c08f800902de420c00d8043008e0a6400e8307013217ea00ec01d01e60cfc192401da106090c93a8ead01be0a5c356853b00ae0d2c184845702a5006e004816f023e003c12184c90066144c00e83cd062e014493a85211d5a11e414182970d5a447c304847b07523cd400d81a100c2449a00ed083001205bc08f800f0486132401985130602092c04c82fd08fa12e400e8b591dfe0f4c0fc86030cde0a0c79a85570c12100c00d401d860200240b7811f001e090c264851304960bf423e84b90132037c10c803300a20a0c2ab8609075200741c686dd0c6e389200dc2b705660a0c1d4838c801f047c004816f0036003c15882b702b6018c13a803d232a02ac24e859f05fa1ab43f240638036018a029c05f07a500d63278072801f003c00d800902b609d408f800902de00f4029847900fe00d41e6829106060a0c264855680ff11e401e8519023e00240b78051138e0a0c23d8063223e299c21b4063801209da029c03d0a32047c004816f01f2465418b8eff0506059c13d8303010a109c21085f908f600840da8052801f006c08f8009001e03e4150815b00fe00f48ca83171dfe059c2c580950856018a03fc00904f201fc0218317023901fe0048299008a0a42007c01b0012056c0078274808b1fcc1508136801f047c004803d008a0a44150800f079a01542c58063827a098a007c009008a0a441418299023e05bc13b85f90842140c01e8479001e4554031838d092e03240f38493004213b4040869d0621018e23c8517066a2034781835701c9003e281803d08f23e34031838d0a2e0cd44068021001e052c88f83d480c7125c064823707a9011608f800902de00d4028842b08460a840b38447061a034c06c803d08f201141c6849701921cfc03185d5010220345e7813d14c201fa031c1e720e20302022c0d90a2e0cd440685d5022a05fc88f8248806b00f408f83cd22da025405882b28037047c004816f008a012401a829b01f20a440288479079a018c57f830302b608c42c58095027a297c301801b099203140c88a610971018e0048049006a01140ad82a70012012414d816f046208d4119811f001201441e680a301f211e41488063015e033c04b851309fa1fe40658bd8812f07dc0524063823e0bf402883cd014603e414881f9004210440318a69096a12cc256809705fa0e3419980ad09b205347c68c4105fe14da056c333029e1dac1ea844b0bf5025e0a3848f1f260e32031c05121550126021803d007f07241484035808a04a408f800902de056c11a823305fa11f40998097007e0a0c3f980210126050c0a2803516c210a428984af095a01245d740358042051c77f803506ae070201fc11f05fa014415a80ad00c6297c096852307aa0b5401f81c0812f00240b7823505fa11f4119829905220a0c04991550a4e025c34e8341074d025e0e085370bf200d2049c29507aa0ba40754055812a0282022c129023e00240b7815b046208d411982fd008a0a9c14d80f90522014402183cd0146015406780970cae024a04bc2a705360a44021811f00a20f3405180f9046a0bf423e8519020e0422049c23505fa197c1de4055808600240b782fd08fa14640108411036a0154049848d06ae13b41bd85368127419c7c682d522ea14da02ac48f0cee024a022c11f001205bc11a82fd020a011432c8055008600f404b405584660024010816920ce104c02a4045820a00240228141007a149c14a4141801201140828233028201540b48043012f0a4414e8097014105a62bd810d02d104160828283056905a62aa80ff053a297c1484055801201441838283053a01520a0c11f00120a540238527079a04ee14180508267002432f8657008b088c0224129823e00240b7836302b608c411a86c902430cd41d6411f8ac615740b341098086297c0578bd8820f122c246829481f307e41e8829081e70a642b180f31fde0c9207bc009053103ce1e6804307a5039e14f8278805700ac1c54093836a061c78b814e80ff199422a839a80e7))) (q (q (ReplayFast.packedGroup 6 0x11e02483c109fe144c00d80db004a000c01a82ad008e056c15e808300d600240e1874d02aa40bc04286f700b602c407580c10b020fb45ae83ce810b3ab4024408380920f0427f801b004a00d42f2842b08e2147c1ee86f702f6019a023c01b0552009402382768093006c012803502520e0c01381090756029c024822703e2056c04285d501061e4c29780a9051209b410a80bd02c605da054c0350092089c0ad81f10252006c01283830a5e0e4400481590cc9020e08480350252006c1d580a70092089c0ad808503e20e0c06980db004a030c0544049806a04a400d83ab014e00941c1808100fa04242c58049054a07e400485610231012609480d3006a006c1d580a70212023c2c5815b009205fc04180250006020403e80db06360aa413b8561026614da084c0250036042400480e700a104260948383004a00d42ec8109014d04ce10e85fe8253006c001800b004a03a402b86970c3e188c359837902b9047637b80568037006c012816720d612cc1ef85e5000614dc1bc86b2803700940b38383051e1fcc00d803480e713fc03980348233414c0df4073827a3b42012c11900e6009401a8471020a14041ee8195054a0c5400480508233000c0874073806a0094238811d004a01cc074c003006a11cc756800c80e7000c005835b02b600d4039822705821ab40eb803309fe3b4409e80030016184c32a85ef097e0d742ba81c102321982039c025000603a40ad81290432087c03986ab026501ce23f807301a6023a099cb5d000d04a6012811f88e200d2074c5130a2e015a012c3c1000600d41f7846f0019000601a81f700010056004828b0865000e2fc8507004a00540b3811f0dca03a400181218a5609da08fc67d0049005601280150af219f42fc85070dca0b341a340158bf2009428380150449037e3158c64807f00fc06f401b8c56006a029c62b00a5046e0fd80de809b18ac0264115827e037a02dc62b00b504361dd80de821707ac06f40b38166037a084cbdd01bd027e04f80de800b001406f410782ae037a070c0e101bd0416315854681fb18ac1d740f989f2037a07bc4ef01bd03ce20f80de81db18ac0ff40eb8c560d82072c60f01bd03662a080de81af07f406f40cb8c561f3a04dc09b01bd031e85a80de8187304406f40bf8a8a037a05ec78101bd02e624a80de816f07bc06f40b5a34a037a058c62b1d8902be2ef80de815b1c6406f40ab8e1a037a052c64501bd026632180de812f190406f40898c32037a040c61101bd01fe2d680de80fb185c06f40778b2e037a033c62b0c51018e32680de80c317ac06f405d8b42037a02cc64701bd015e31586328093150c003404784220302021c4c9018d00fe2f88048806f004c0fa80c302b500d601f800f006a1d3406c8073113a015c2fc800b0be2037c1ad8061001613fc1c78033017a00dc7684035807e003c02b85f9001617c406c835b006a13fc1c7803308623b44203803783ca01da01ac0d90522003c44e80570be217e401b80350c420a6c13b403f81b200dc01f824f052100fe02b85f9001603642fb8709099217c406f800905161d3444e807300c614dc1ad821b007e13fc1c78033017a0d8432a85ef0736155c5498614807f015c2fc853701b217dc3848037007e188c1bc85fe807f036402b85f70e1213242fc85f1006e18cc35a403986d20c5201bc03901b2010c01b803f0716022401b803901b2010c01f838b04e201f402b82910b3e080c2f283a3050617c42ac85f900b204e40fa851908f6043416589c7008d01661f5812f01fe0a8409080b703c500fe048803f04e900de06c804305220a0c02b85590bca13242f885f902b6016401b805d014200fc07d86a50042076429b405d86d201ec14b80210afa15fc54d847f05c900de02c815b01b2010c14882830072015c2f885590716004c07f847b006e019c02e82c9004100de07f82a3006e0f92033c0430072056c00980ff00ae17c42fc806680b3056c021803900ae17c406c85590bf201641c58013011603fc14b80370afe019e42b82b70c660e143e54059810e049429b404380ae17e403380d900ae0a2c01c80090e9a018c02c804280c703d47a2404381b215642f284c905161b6c34e800900e6010c44e874d0042018c0ad82fb01722c0c009407389a61384218406381b21b6c34e804300c5016606c80570ab2179426480390be2037c2fc821304e604742cf83a3026e0e241c5847d01f603d401089fd02fe12e4490868d00b100e606c80570bca156428984ff00720024218889d09c2102c20384c900863ab43568073042604742cf83a3004227f42b990ec80e71ab42ac85e509920a2c28985f900c6019e10d853680c71b6c01083550a7a0fec88f403981b2015c2f2855905220a0c0318ead09920e3c3568295069200e40e08067179e0f0a033c43d0529018e06c829100ae17c42fc838f0bca002c2ac83b301420e2402283eb001e227411f80b480c31994236850101ad015e06c804981ee10ca023c4c90b3e092408e4043901a0184050403d87c203f4222401d901a045200dc0df04fa151c241810e801f00240078015003600f402489fe803700540b380570086006c28985170d3a00d427786328037002400a800f14b600540b380570086047c0078243001205bc264801d003614ec11d804701f201442fd84ef0d06) (ReplayFast.packedGroup 6 0x52032c05f00163eec1eb406380be018c005800f112229240174063801e236400a4061806a0a1a02fc35b0035014e015801d803a00fa024c01b005605f4022402386d6014200cc3d700460d6c00c40238046012401f400386b2048c0e0400180060004029404d809a000a02ec00107cd016e000836c80b3000402f40578886000a028c00300020342024c0fd0005011e001800101dd0116001800101d9010e0008b78807f00044df403d8002452a01dc257000500de22d8002806b0aec00140318ba6000a017c001137900b6000890a8057118c001402788ce000a012c46b0005008e2398002803f00044dd401d88da000a00dc00109b9005e02b8002802b00044e2400f800224ea006c001131d0016001800108d611cc4df84dd2106043a001c001000a000c062822b002d001e274803c8007000c002c35b00e9000e00a8665000a000400680150cca1374001800702b61184048802306e5003600a8665001e198432a800d0c2a004c751815b018e17ba00ac00306c900461b48036801f000426e800306ca1994006800f209611841b4400f8c2a00c400586650caa004c8f1815b018e1b1a006c00109ba000c1b2866508c2000c1cb808b00dd001600080108007006c00a800f03ca0074006800301ee0014079816f0a7601fc19e815b0d920e34197401581ee001429d853f0215003e000800d01ee001429d853f002a027c007800b0756009200ec00d003603dc002847d0d3a01fc34a86711f6a466200dc005001a0294007823d00290036001800c80231374227839a801b08a40018009001a009c145828f02f202841a780b5003d003611e8009000600442ec801b02ce18140898179069e02b4005800d06b613d4260851d02ea17ba00dc0050a7e14d406b8537099219c435940118156000400480030bb2026c015800b0112006a002c00301ee004400280bd01c208740734005800a000c00881670002035c05780a10c0208a2002c0010006004407b8103025a001407280d700fa002c007801b0bb1004607b8011025a01dc07240118006007403b805d002208f405c80bd00c5004607b807701ca04b4067807701ca01fc02e80b9017a0bf403182850d5a1aac3ae82b3056a00bc0088239070a0c14010815f03e9005603f80f70006056c00a80f501f603fc0fa812503b50056001801d002a033c050401d81aa04da00ac0030d2a03dc338853f08fa0074169909b023603242758014803b0004050802d016e002c1f786c9005e01a400e80450c0202ca017c001016e002c03f83ef00ee1a7405291990566038c105801a803b000403183ab0035005611c82ef03e9004618c8f22800703dc09880030022007404c8014803b04c4097802d0006004400e8167005e08ec159828b04ed00be098812f005a000c008801d02ce02bc2ed401d8d360164052810d00ee0a640f4854f022e0a0c03880e5019a0ada008c01100ba007403180af017e03e200ec097002b07a42a78014802303e401586b7010201f41bc4003826204bc00180f9002207a439080d9003a025c35a402586b60c3a00dc35b005d0046098800301f2045414280be800704bc098800301320094097800300c202bc04c80590ba200c41458537000200b413b803100161af4007823d0bfe198c1bc868307da282c5d286d31012203c7b1819f1e3211241ad820108aa03c43454003826204bc001802d00620a642a7800b00360294086807707de1aac1398a110d3a178415b847d00220e3200dc131005a07a43648285053200c40b3810700fa0a7c29b83790422056c10686cf1d0e095471c4003826200b4097801b053207a42a782830d9200d400180a5021a01dc1f786ab14221a742f082b708fa0334008c1dd0021000e0f4829902ce041c14f8002806b01fc13681070005009614882b304da007200dc09900b208f4018806d0016006c048853706b60034122865509ea019200dc131005a04bc0ad801d051609dc364829b0035007600780d905220acc57f803b16fa083c78c81270d3a0fb45ae8010803709847374015853e0a8c1418488800738ac6af8e471cde023453d4001804a006c00084ff0006148402181a5003a002400a874d086610c42ec817b081600ec0d3858b0a7a023c5c786da803b010c01f801b003a0a4414f8501008d00760128276800700740398001803a000401f8003006a014408e857700910146001803f00ae1a5c028801b001e227438240518c4e012602d803e803b00740078009004a093c028403f803600fa00ec01d0006006c21983830092015c452805b83da00d2023c003008e002a024c01b0006002c27f8431080e10cc1c1804780b600d2021c01b023e00fa00ec01b01d200fa00dc025003a10ac004812100350076024803300d6020c042815b00d6011c02480250086007460286c9003d010e1e08025006a129c23881be803b1fcc2fb808502b6006c0358079009213fc76880470a26036c01a82470086189403384b509660654220801d06362d6c0d386dd0125019e03580490036009475982ab04ed010e02483c10fe617dc02385130036034c01a8067019613242ea8583214a010a042c01b00d601e402484ff0782144c06d8025006a090c15e8155010617dc21281c7048e02740df83ed032a037a041c01b004a0482035c04900060f040058035051e40bc02dc35b0209)) (q (ReplayFast.packedGroup 4 0x59200dc0030002195400a86e9001e005c30186130f7e1afc30a82c5099a00ec330839b1e96412c0a8848700820da200ac0030dd2003c0008655002e00940ce400f8006002c27d80310002195435f8009001e078416782c5099a27d433088091d863ed2007c5250011003601380028003000c0008014801300540014001a106000c00584fb0062003401281e50c2a011401581950a26064c00787f90036070418986610d363b340c491650d5a19fc0248373001204c4000401b89fa1854025868314820ae405d88d90cc1003e00580450c2611dc00186bb09f61ba436380dd099618142008056801b003c001802500560114081800c801f000c007861523a61992007c003001e00560138664801f011400180250201003676884d506d5000e00d8005000603fc001801f001a0074016818103ba003c02f800b239a13a401780230fa63d8c7a98015006e17b404380d5026900de03d8925035100be00e80650059007e001801d003e00b2011c03f007a2a24011401f83ba0f2200ec003003a003c01f80ff006e013400f800d022213a41b5401d803a003e007805f0411003e001800503c9000e001803f00be08b2001c05f0a36000c005800f009a0d9c1ac8053001a070433e812b00c2056a001c06300be002c007802d001a019401788d10006) (q (ReplayFast.packedGroup 3 0x13840ca800b00220284045818b03321aac02e4011800a040c1b5840f09c2065406a804306e61aac2ab40058012002c8418005008d001e002894101aa033c3c98021000e05aa002c009000600540ad80050022035400581bb2106004c0158515032a0da401c805d00b6157412584790a0a19ec1bd8217080a013a00ac015000a02541bf4011800a06ec0078103000602840158010802f2d4c00140158056000a007c22d00130d6c000c0010bde00cc00440018012420c00086550dd2003c00b80151ec63d4c330802913ea185200ac0030002195400a86e9001e005c29b86030c2647543df801b0302106c0a8848721fa) (ReplayFast.packedGroup 2 0xf00a2000400c80030056040c1b584d5000a07540048139001a001a004c10306d6103c008801300860dfc004800b02060dac00885cf000a004c147840f00860354051815b082e1a92009c0090002002c050805500b2056c01a801680230024002810306d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30967 : (runProg 6 (evenMask 217) (s30967,get4 s30967 0) p30967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h40 h64 h78 h81 h87 h88 h92 h93 h104 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5237,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,Z6384,Z1890,Z1890⟩,⟨Z2785,Z7408,Z2785,Z2785⟩⟩,⟨⟨Z175,Z4468,Z175,Z175⟩,⟨(R (R Z1065 u22 22) u23 23),Z5610,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2155,(R Z6556 u92 92),Z2155,Z2155⟩,⟨(R u124 Z2987 124),Z7798,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z335,(R (R (R Z4906 u14 14) u22 22) u78 78),Z335,Z335⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z6026 u64 64),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2358 109),(R Z6796 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3261⟩,⟨⟨(R u107 Z545 107),(R (R Z5121 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1607 87),Z6204,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2612 113),(R Z7255 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3522⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3984,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z931 u81 81),Z5340,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1975,Z6420,Z1975,Z1975⟩,⟨(R u87 Z2829 87),Z7466,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z192,Z4680,Z192,Z192⟩,⟨(R u87 Z1188 87),Z5766,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2221 43),Z6624,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u40 Z363 40),Z4950,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1403,Z6070,Z1403,Z1403⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6840 u92 92),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3305⟩,⟨⟨Z592,(R (R Z5150 u14 14) u78 78),Z592,Z592⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R Z6246 u16 16) u88 88),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u124 Z2665 124),(R (R Z7319 u16 16) u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4124 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z986 u81 81),Z5383,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2041,(R (R Z6456 u88 88) u92 92),Z2041,Z2041⟩,⟨Z2867,(R Z7595 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z247,(R (R Z4761 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1222 u22 22) u23 23),Z5841,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u43 Z2247 43),Z6692,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5068 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,Z6110,Z1427,Z1427⟩,⟨(R u113 Z2516 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3372⟩,⟨⟨(R Z748 u16 16),(R (R Z5168 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,Z6298,Z1771,Z1771⟩,⟨(R u113 Z2713 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4184 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z5417,Z1004,Z1004⟩,⟨(R u40 Z2060 40),Z6504,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨Z2942,(R Z7689 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z297 u78 78),(R Z4812 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5982 u88 88),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u109 Z2322 109),(R Z6765 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3207 u94 94)⟩,⟨⟨Z489,(R (R (R Z5089 u14 14) u22 22) u78 78),Z489,Z489⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),Z6160,(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨(R u113 Z2553 113),(R Z7151 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩,⟨⟨Z810,(R (R Z5192 u14 14) u78 78),Z810,Z810⟩,⟨(R u107 Z1828 107),Z6340,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2768,(R Z7373 u16 16),Z2768,Z2768⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z905 u22 22),Z5257,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u109 Z1924 109),Z6392,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2809 u23 23),(R Z7429 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z179,Z4508,Z179,Z179⟩,⟨Z1127,Z5623,Z1127,Z1127⟩,⟨Z2178,(R Z6564 u92 92),Z2178,Z2178⟩,⟨Z2991,(R Z7814 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4912 u14 14) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1359 u92 92) u94 94),Z6036,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2381 u78 78),(R Z6805 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3292⟩,⟨⟨(R u107 Z554 107),(R (R Z5126 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1617,Z6216,Z1617,Z1617⟩,⟨(R u113 Z2617 113),(R Z7294 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z5353,Z936,Z936⟩,⟨Z1987,Z6432,Z1987,Z1987⟩,⟨Z2834,(R (R Z7511 u64 64) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z200 1),Z4716,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1192 87),Z5777,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2233 107),Z6640,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u40 Z372 40),Z5019,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R Z1409 u92 92),Z6082,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2491 49),Z6856,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z613 u108 108),(R (R Z5155 u14 14) u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6254 u16 16) u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u124 Z2669 124),(R Z7324 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z5393,Z992,Z992⟩,⟨(R Z2047 u104 104),(R Z6474 u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2888 u88 88),(R (R Z7645 u88 88) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4766 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1227 u22 22),Z5956,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u45 Z2300 45),(R Z6708 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z5073 u14 14) u22 22) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1436 u60 60),Z6120,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u49 Z2523 49),(R (R Z6972 u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3378⟩,⟨⟨Z752,(R (R Z5173 u14 14) u78 78),Z752,Z752⟩,⟨Z1778,Z6308,Z1778,Z1778⟩,⟨(R u113 Z2720 113),(R Z7348 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,(R Z5453 u22 22),Z1008,Z1008⟩,⟨(R u40 Z2064 40),Z6516,(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨(R Z2970 u60 60),Z7710,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z309,Z4869,Z309,Z309⟩,⟨(R u30 Z1313 30),(R Z5992 u92 92),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 Z2326 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨Z501,(R (R (R Z5094 u14 14) u22 22) u78 78),Z501,Z501⟩,⟨(R u29 Z1576 29),(R Z6170 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2557 113),(R Z7180 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩,⟨⟨Z820,Z5200,Z820,Z820⟩,⟨(R u40 Z1850 40),(R Z6348 u64 64),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2772,(R (R Z7382 u16 16) u64 64),Z2772,Z2772⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z5271,Z920,Z920⟩,⟨Z1939,(R Z6400 u64 64),Z1939,Z1939⟩,⟨(R u87 Z2817 87),Z7441,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z184,Z4584,Z184,Z184⟩,⟨(R (R Z1142 u88 88) u94 94),Z5671,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z2202 u108 108),Z6604,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u43 Z3011 43),(R Z7850 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4916 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1365,Z6050,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6818 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u124 Z3297 124)⟩,⟨⟨Z559,(R (R Z5131 u14 14) u78 78),Z559,Z559⟩,⟨(R u30 Z1626 30),Z6226,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2649 u60 60),(R Z7302 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4052 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z967 87),Z5373,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1991 u104 104),Z6440,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2844,(R Z7528 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4751 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5797,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2237 107),Z6674,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z390,(R (R (R Z5058 u14 14) u22 22) u78 78),Z390,Z390⟩,⟨Z1414,Z6090,Z1414,Z1414⟩,⟨(R u113 Z2506 113),(R Z6885 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3321⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z5159 u14 14) u78 78),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1731,(R Z6266 u16 16),Z1731,Z1731⟩,⟨(R u124 Z2674 124),(R (R Z7332 u16 16) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4156 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z996,Z5399,Z996,Z996⟩,⟨(R u40 Z2052 40),(R Z6484 u88 88),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7666 u64 64) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z277,Z4792,Z277,Z277⟩,⟨Z1283,(R Z5966 u16 16),Z1283,Z1283⟩,⟨(R u109 Z2313 109),Z6723,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u30 Z3178 30)⟩,⟨⟨Z459,(R (R Z5079 u14 14) u78 78),Z459,Z459⟩,⟨(R u30 (R u29 Z1471 29) 30),(R Z6132 u92 92),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u49 Z2529 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3417⟩,⟨⟨Z758,(R (R Z5179 u14 14) u78 78),Z758,Z758⟩,⟨Z1782,Z6320,Z1782,Z1782⟩,⟨Z2734,(R (R Z7354 u16 16) u92 92),Z2734,Z2734⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4236,Z159,Z159⟩,⟨Z1025,(R Z5489 u22 22),Z1025,Z1025⟩,⟨(R u40 Z2068 40),(R Z6530 u64 64),(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨(R u124 Z2976 124),(R Z7744 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z324 u23 23),Z4878,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u30 Z1320 30),Z6010,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 Z2330 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5098 u14 14) u22 22) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1584 29),Z6182,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2576 49),(R Z7192 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3496⟩,⟨⟨(R Z824 u78 78),Z5206,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1867,Z6358,Z1867,Z1867⟩,⟨Z2776,(R Z7392 u16 16),Z2776,Z2776⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z5276,Z924,Z924⟩,⟨(R u40 Z1956 40),Z6408,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2821,(R Z7448 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z188,Z4616,Z188,Z188⟩,⟨(R (R Z1147 u88 88) u94 94),Z5707,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2206,Z6616,Z2206,Z2206⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z356,(R Z4922 u22 22),Z356,Z356⟩,⟨Z1397,Z6058,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6824 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u124 Z3301 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z5136 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1661,(R Z6238 u16 16),Z1661,Z1661⟩,⟨Z2660,(R (R Z7310 u16 16) u92 92),Z2660,Z2660⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z979 87),Z5377,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1995 u104 104),(R Z6448 u64 64),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u40 Z2852 40),Z7544,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4756 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1218,Z5819,Z1218,Z1218⟩,⟨(R (R u107 Z2241 107) u108 108),Z6682,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,Z3105⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5064 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1419,(R Z6100 u64 64),Z1419,Z1419⟩,⟨(R u113 Z2511 113),(R Z6900 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5164 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1756,(R Z6288 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2688 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4169 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,Z5406,Z1000,Z1000⟩,⟨(R u40 Z2056 40),(R (R Z6492 u64 64) u88 88),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u113 Z2928 113),(R Z7679 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z289,Z4798,Z289,Z289⟩,⟨(R (R Z1301 u81 81) u93 93),Z5974,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u109 Z2317 109),Z6740,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3195⟩,⟨⟨(R Z480 u14 14),(R (R Z5083 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u30 (R u29 Z1520 29) 30),Z6144,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u113 Z2549 113),(R (R Z7108 u88 88) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3434⟩,⟨⟨Z775,(R (R Z5185 u14 14) u78 78),Z775,Z775⟩,⟨(R u107 Z1815 107),Z6332,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2759 u22 22),(R (R Z7360 u16 16) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3762⟩⟩,⟨⟨⟨Z164,Z4296,Z164,Z164⟩,⟨(R Z1038 u88 88),(R Z5501 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6544 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2983 124),(R (R Z7753 u64 64) u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z331,Z4894,Z331,Z331⟩,⟨Z1341,Z6018,Z1341,Z1341⟩,⟨(R u45 Z2335 45),Z6788,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3250⟩,⟨⟨(R u43 Z519 43),(R (R Z5117 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1603 87),Z6190,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2602 113),(R Z7238 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩,⟨⟨Z828,(R Z5216 u22 22),Z828,Z828⟩,⟨(R (R Z1885 u104 104) u108 108),Z6372,(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨Z2780,(R Z7399 u88 88),Z2780,Z2780⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5248,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1892 45),Z6386,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2786,(R Z7410 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z176,Z4476,Z176,Z176⟩,⟨(R u87 Z1071 87),Z5611,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2175,(R Z6558 u92 92),Z2175,Z2175⟩,⟨(R u124 Z2988 124),(R Z7802 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4908 u14 14) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z6028 u64 64),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2360 109),Z6798,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3262⟩,⟨⟨(R u107 Z547 107),(R (R Z5122 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,Z6206,Z1608,Z1608⟩,⟨(R u113 Z2613 113),(R (R Z7256 u64 64) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z4004,Z35,Z35⟩,⟨(R Z932 u81 81),Z5343,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1976,Z6422,Z1976,Z1976⟩,⟨(R u87 Z2831 87),(R (R Z7502 u88 88) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z193,Z4692,Z193,Z193⟩,⟨(R u87 Z1189 87),Z5773,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2224 43),(R Z6626 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z365,(R Z4960 u22 22),Z365,Z365⟩,⟨Z1404,Z6072,Z1404,Z1404⟩,⟨(R Z2484 u108 108),(R Z6843 u92 92),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3306⟩,⟨⟨Z593,(R (R Z5151 u14 14) u78 78),Z593,Z593⟩,⟨(R (R Z1676 u88 88) u92 92),(R (R Z6248 u16 16) u88 88),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨Z2666,(R (R Z7320 u16 16) u88 88),Z2666,Z2666⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4128 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z5385,Z989,Z989⟩,⟨(R Z2043 u104 104),(R Z6464 u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2868,(R Z7611 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4762 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5843,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2249 43),Z6694,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5069 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,Z6112,Z1430,Z1430⟩,⟨(R u113 Z2518 113),(R Z6927 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3373⟩,⟨⟨(R Z749 u16 16),(R (R Z5170 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,Z6300,Z1772,Z1772⟩,⟨(R u113 Z2714 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4188 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z5434 u22 22),Z1005,Z1005⟩,⟨(R u40 Z2061 40),Z6506,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2946,(R Z7694 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z298 u78 78),Z4860,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,(R Z5984 u88 88),Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R Z6766 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3208 u94 94)⟩,⟨⟨Z495,(R (R (R Z5090 u14 14) u22 22) u78 78),Z495,Z495⟩,⟨Z1572,Z6162,Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R Z7173 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨Z811,Z5195,Z811,Z811⟩,⟨Z1833,Z6342,Z1833,Z1833⟩,⟨Z2769,(R Z7375 u16 16),Z2769,Z2769⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z906 u22 22),Z5268,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u109 Z1925 109),Z6394,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2810 u23 23),(R (R Z7433 u64 64) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z180,Z4512,Z180,Z180⟩,⟨Z1128,Z5636,Z1128,Z1128⟩,⟨Z2198,(R (R Z6566 u64 64) u92 92),Z2198,Z2198⟩,⟨Z2992,(R Z7817 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4913 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1360,(R Z6040 u16 16),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3294⟩,⟨⟨(R u107 Z556 107),(R (R Z5128 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1618 87),Z6218,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2626,(R (R Z7295 u16 16) u88 88),Z2626,Z2626⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4032,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z957 u23 23),Z5356,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1988,Z6434,Z1988,Z1988⟩,⟨Z2840,(R Z7523 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z206 1),Z4732,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1193 87),Z5789,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2234 107),Z6646,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3083 124)⟩,⟨⟨Z380,Z5045,Z380,Z380⟩,⟨(R Z1410 u92 92),Z6084,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2495 49),Z6858,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3310⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5156 u14 14) u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6256 u16 16) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 Z2671 124),(R Z7327 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3614⟩⟩,⟨⟨⟨Z87,(R (R Z4140 u14 14) u78 78),Z87,Z87⟩,⟨Z993,Z5395,Z993,Z993⟩,⟨Z2048,(R Z6476 u88 88),Z2048,Z2048⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7647 u88 88) u92 92),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4767 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1254,Z5960,Z1254,Z1254⟩,⟨(R u45 Z2301 45),Z6713,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u65 Z446 65),(R (R Z5075 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1439 u60 60),(R Z6124 u88 88),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u49 Z2526 49),(R Z6974 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3382⟩,⟨⟨Z753,(R (R Z5174 u14 14) u78 78),Z753,Z753⟩,⟨Z1779,(R Z6310 u92 92),Z1779,Z1779⟩,⟨(R u113 Z2725 113),(R Z7349 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3735⟩⟩,⟨⟨⟨Z139,Z4216,Z139,Z139⟩,⟨Z1009,(R Z5482 u22 22),Z1009,Z1009⟩,⟨(R u40 Z2065 40),Z6518,(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨(R Z2972 u60 60),(R Z7711 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z318,Z4871,Z318,Z318⟩,⟨(R u30 Z1314 30),Z5998,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 Z2327 109),(R Z6771 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z505,(R (R (R Z5095 u14 14) u22 22) u78 78),Z505,Z505⟩,⟨Z1578,Z6174,Z1578,Z1578⟩,⟨(R u113 Z2558 113),(R Z7183 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩,⟨⟨Z821,Z5201,Z821,Z821⟩,⟨Z1853,Z6350,Z1853,Z1853⟩,⟨Z2773,(R Z7388 u16 16),Z2773,Z2773⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z5272,Z921,Z921⟩,⟨Z1943,(R Z6402 u88 88),Z1943,Z1943⟩,⟨Z2818,Z7442,Z2818,Z2818⟩⟩,⟨⟨Z185,Z4588,Z185,Z185⟩,⟨(R (R Z1143 u88 88) u94 94),Z5691,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2203 u108 108),Z6610,(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u43 Z3018 43)⟩,⟨⟨Z348,(R (R Z4917 u14 14) u78 78),Z348,Z348⟩,⟨Z1383,Z6052,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6819 u88 88) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3298⟩,⟨⟨Z565,(R (R Z5132 u14 14) u78 78),Z565,Z565⟩,⟨(R u30 Z1627 30),Z6228,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2650 u60 60),(R Z7305 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z968 87),Z5374,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1992 u104 104),Z6442,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u40 Z2846 40),(R Z7529 u92 92),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4752 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5798,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2238 107),Z6676,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R Z400 u88 88),(R (R Z5060 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1415,Z6092,Z1415,Z1415⟩,⟨(R u113 Z2507 113),(R Z6889 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3322⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5160 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1742,(R Z6278 u16 16),Z1742,Z1742⟩,⟨Z2677,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4160 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,Z5401,Z997,Z997⟩,⟨(R u40 Z2053 40),(R Z6486 u88 88),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2893,(R Z7668 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z283,Z4794,Z283,Z283⟩,⟨Z1284,(R Z5968 u16 16),Z1284,Z1284⟩,⟨(R u109 Z2314 109),(R Z6730 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z463,(R (R Z5080 u14 14) u78 78),Z463,Z463⟩,⟨(R u30 (R u29 Z1474 29) 30),Z6138,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u49 Z2530 49),(R Z7057 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3418⟩,⟨⟨Z772,(R (R Z5181 u14 14) u78 78),Z772,Z772⟩,⟨Z1784,Z6322,Z1784,Z1784⟩,⟨Z2748,(R (R Z7357 u16 16) u92 92),Z2748,Z2748⟩,Z3758⟩⟩,⟨⟨⟨Z160,Z4240,Z160,Z160⟩,⟨Z1031,(R Z5492 u22 22),Z1031,Z1031⟩,⟨(R u40 Z2069 40),(R Z6538 u92 92),(R u40 Z2069 40),(R u40 Z2069 40)⟩,⟨Z2978,(R Z7746 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z328,Z4879,Z328,Z328⟩,⟨(R u30 Z1324 30),Z6012,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2331 45),Z6779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3239⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1585 29),Z6184,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2579 49),Z7194,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩,⟨⟨(R Z825 u78 78),Z5207,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1873,(R Z6362 u92 92),Z1873,Z1873⟩,⟨Z2777,(R Z7393 u16 16),Z2777,Z2777⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z5297,Z926,Z926⟩,⟨(R u40 Z1959 40),(R Z6410 u92 92),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R u87 Z2822 87),(R Z7450 u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z189,Z4620,Z189,Z189⟩,⟨(R u87 Z1185 87),Z5755,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2213 43),Z6618,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u40 Z357 40),Z4935,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1398,Z6060,Z1398,Z1398⟩,⟨Z2435,(R Z6825 u88 88),Z2435,Z2435⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z588 u16 16),(R (R Z5137 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z6240 u16 16),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨Z2661,(R Z7315 u16 16),Z2661,Z2661⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4108,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z980 87),Z5378,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1996,(R Z6450 u88 88),Z1996,Z1996⟩,⟨Z2853,(R Z7587 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4758 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,Z5826,Z1219,Z1219⟩,⟨(R u43 Z2243 43),Z6684,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5065 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1421,Z6102,Z1421,Z1421⟩,⟨(R u113 Z2512 113),(R Z6918 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩,⟨⟨Z724,(R (R Z5165 u14 14) u78 78),Z724,Z724⟩,⟨Z1768,(R (R Z6290 u16 16) u64 64),Z1768,Z1768⟩,⟨(R u49 Z2694 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4171 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z5408,Z1001,Z1001⟩,⟨(R u40 Z2057 40),(R Z6494 u92 92),(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨(R u113 Z2930 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z292,(R Z4801 u22 22),Z292,Z292⟩,⟨(R (R Z1302 u81 81) u93 93),Z5976,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 Z2319 109),(R Z6747 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3201⟩,⟨⟨Z483,(R (R Z5084 u14 14) u78 78),Z483,Z483⟩,⟨(R u30 (R u29 Z1523 29) 30),Z6152,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u113 Z2550 113),(R Z7110 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3437⟩,⟨⟨Z776,(R (R Z5186 u14 14) u78 78),Z776,Z776⟩,⟨(R u107 Z1818 107),Z6334,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2760 u22 22),(R (R (R Z7361 u16 16) u64 64) u92 92),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3763⟩⟩,⟨⟨⟨Z172,Z4312,Z172,Z172⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5502 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6550 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2984 124),(R (R Z7762 u64 64) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u87 Z332 87),Z4899,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1342,Z6020,Z1342,Z1342⟩,⟨(R u45 Z2337 45),Z6790,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3252⟩,⟨⟨(R u43 Z522 43),(R (R Z5118 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1604,(R Z6194 u92 92),Z1604,Z1604⟩,⟨(R u113 Z2603 113),Z7240,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3517⟩,⟨⟨(R Z829 u78 78),(R Z5217 u22 22),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1887 u108 108),Z6374,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2781,(R Z7401 u92 92),Z2781,Z2781⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5251,Z883,Z883⟩,⟨(R u45 Z1899 45),Z6388,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2787,(R (R Z7424 u88 88) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z177,Z4492,Z177,Z177⟩,⟨(R u87 Z1072 87),Z5616,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2176,(R Z6560 u92 92),Z2176,Z2176⟩,⟨Z2989,Z7808,Z2989,Z2989⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4909 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1356 u92 92) u94 94),Z6032,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2361 109),Z6801,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨(R u107 Z548 107),(R (R Z5123 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1615 87),Z6208,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2614 113),(R Z7271 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u81 81),Z5344,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1979,Z6424,Z1979,Z1979⟩,⟨(R u87 Z2832 87),(R Z7504 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z194,Z4696,Z194,Z194⟩,⟨(R u87 Z1190 87),Z5774,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2225 43),(R Z6628 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u40 Z366 40),(R Z4961 u22 22),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1407 u92 92),Z6074,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6845 u92 92),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u124 Z3307 124)⟩,⟨⟨Z596,(R (R Z5152 u14 14) u78 78),Z596,Z596⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R Z6250 u16 16),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨Z2667,(R Z7321 u16 16),Z2667,Z2667⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,Z5390,Z990,Z990⟩,⟨(R Z2044 u104 104),(R Z6466 u88 88),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2871,Z7613,Z2871,Z2871⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4763 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1224 u22 22) u23 23),Z5858,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u43 Z2251 43),Z6696,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z437 65),(R (R Z5071 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1434,Z6114,Z1434,Z1434⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6930 u16 16),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3375⟩,⟨⟨Z750,(R (R Z5171 u14 14) u78 78),Z750,Z750⟩,⟨Z1774,(R Z6304 u88 88),Z1774,Z1774⟩,⟨(R u113 Z2718 113),(R Z7345 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R Z5441 u22 22),Z1006,Z1006⟩,⟨(R u40 Z2062 40),Z6508,(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨Z2965,(R Z7695 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z299 u78 78),Z4866,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1308 30),Z5986,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 Z2324 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z499,(R (R (R Z5092 u14 14) u22 22) u78 78),Z499,Z499⟩,⟨(R u29 Z1573 29),(R Z6166 u64 64),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2555 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩,⟨⟨Z812,Z5196,Z812,Z812⟩,⟨Z1837,Z6344,Z1837,Z1837⟩,⟨Z2770,(R (R Z7376 u16 16) u64 64),Z2770,Z2770⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,Z5269,Z907,Z907⟩,⟨(R u109 Z1930 109),Z6396,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2815,(R Z7434 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z181,Z4568,Z181,Z181⟩,⟨Z1131,Z5665,Z1131,Z1131⟩,⟨Z2199,(R (R Z6568 u64 64) u92 92),Z2199,Z2199⟩,⟨Z2997,Z7843,Z2997,Z2997⟩⟩,⟨⟨Z344,(R (R Z4914 u14 14) u78 78),Z344,Z344⟩,⟨Z1361,Z6044,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6811,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z5129 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1621 u93 93),Z6220,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2628,(R Z7296 u16 16),Z2628,Z2628⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z958 u23 23),Z5361,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1989,Z6436,Z1989,Z1989⟩,⟨Z2841,(R Z7524 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4733 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1194 87),Z5791,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2235 107),Z6648,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3089 124)⟩,⟨⟨Z381,Z5056,Z381,Z381⟩,⟨(R Z1411 u92 92),Z6086,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2496 49),(R Z6862 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3314⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5157 u14 14) u78 78),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6262 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 Z2672 124),(R Z7328 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3616⟩⟩,⟨⟨⟨Z88,(R (R Z4144 u14 14) u78 78),Z88,Z88⟩,⟨Z994,Z5396,Z994,Z994⟩,⟨(R u40 Z2050 40),(R Z6478 u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7650 u88 88) u92 92),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4768,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u29 Z1255 29),Z5962,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2311 45),(R Z6715 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3158⟩,⟨⟨(R u65 Z449 65),(R (R Z5076 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6126,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u49 Z2527 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3385⟩,⟨⟨Z755,(R (R Z5176 u14 14) u78 78),Z755,Z755⟩,⟨Z1780,(R Z6312 u92 92),Z1780,Z1780⟩,⟨(R u113 Z2726 113),(R Z7350 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨Z1018,(R Z5484 u22 22),Z1018,Z1018⟩,⟨(R u40 Z2066 40),Z6522,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u124 Z2973 124),(R Z7741 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z321 u23 23),Z4872,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u30 Z1318 30),Z6000,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 Z2328 109),(R Z6772 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1579,Z6178,Z1579,Z1579⟩,⟨Z2574,(R Z7186 u16 16),Z2574,Z2574⟩,Z3493⟩,⟨⟨Z822,Z5202,Z822,Z822⟩,⟨(R u40 Z1856 40),Z6352,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2774,(R Z7389 u16 16),Z2774,Z2774⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z5273,Z922,Z922⟩,⟨Z1950,(R Z6404 u88 88),Z1950,Z1950⟩,⟨Z2819,(R Z7443 u64 64),Z2819,Z2819⟩⟩,⟨⟨Z186,Z4592,Z186,Z186⟩,⟨(R Z1144 u88 88),Z5692,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2204 u108 108),Z6612,(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z353,(R (R Z4919 u14 14) u78 78),Z353,Z353⟩,⟨Z1385,(R Z6054 u88 88),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6821 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3299⟩,⟨⟨Z579,(R (R Z5133 u14 14) u78 78),Z579,Z579⟩,⟨(R u30 Z1636 30),(R Z6230 u64 64),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2651,(R (R Z7306 u16 16) u64 64),Z2651,Z2651⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),Z5375,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1993 u104 104),Z6444,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2847,(R (R Z7530 u64 64) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5807,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2239 107),Z6678,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R Z401 u104 104),(R (R Z5061 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1416,Z6094,Z1416,Z1416⟩,⟨(R u113 Z2508 113),(R Z6891 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3324⟩,⟨⟨(R u109 Z657 109),(R (R Z5161 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R Z6280 u16 16),Z1754,Z1754⟩,⟨Z2681,(R (R Z7335 u16 16) u88 88),Z2681,Z2681⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4164 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,Z5402,Z998,Z998⟩,⟨(R u40 Z2054 40),(R Z6488 u88 88),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u49 Z2902 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z285,Z4795,Z285,Z285⟩,⟨Z1290,Z5970,Z1290,Z1290⟩,⟨(R u109 Z2315 109),(R Z6732 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3185⟩,⟨⟨Z474,(R (R Z5081 u14 14) u78 78),Z474,Z474⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6140,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u49 Z2531 49),(R (R Z7058 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3432⟩,⟨⟨Z773,(R (R Z5182 u14 14) u78 78),Z773,Z773⟩,⟨(R u43 Z1789 43),Z6324,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2756 u22 22),(R (R Z7358 u16 16) u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3759⟩⟩,⟨⟨⟨Z161,Z4248,Z161,Z161⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5493 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2102,(R Z6540 u92 92),Z2102,Z2102⟩,⟨Z2979,(R Z7749 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u87 Z329 87),Z4884,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1325 30),Z6014,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2332 45),(R Z6781 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3241⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5101 u14 14) u22 22) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1588 29),(R Z6186 u88 88),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2588 49),Z7200,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3500⟩,⟨⟨(R Z826 u78 78),(R Z5210 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1879,(R Z6364 u92 92),Z1879,Z1879⟩,⟨Z2778,(R (R Z7394 u16 16) u64 64),Z2778,Z2778⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3976,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,Z5301,Z927,Z927⟩,⟨Z1961,(R Z6412 u92 92),Z1961,Z1961⟩,⟨(R u87 Z2823 87),(R Z7451 u92 92),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z190,Z4624,Z190,Z190⟩,⟨(R u87 Z1186 87),Z5760,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2214 43),Z6620,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z359,Z4940,Z359,Z359⟩,⟨Z1400,(R Z6062 u92 92),Z1400,Z1400⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6826 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z5148 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z6242 u16 16),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u124 Z2662 124),(R Z7316 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z981 87),Z5380,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u40 Z1997 40),(R Z6452 u88 88),(R u40 Z1997 40),(R u40 Z1997 40)⟩,⟨(R u40 Z2856 40),(R Z7590 u92 92),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4759 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1220,Z5828,Z1220,Z1220⟩,⟨(R u43 Z2244 43),(R Z6686 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5066 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1424,(R Z6106 u16 16),Z1424,Z1424⟩,⟨(R u113 Z2513 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3353⟩,⟨⟨(R Z746 u16 16),(R (R Z5166 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1769,Z6294,Z1769,Z1769⟩,⟨(R u113 Z2708 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4172 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z5410,Z1002,Z1002⟩,⟨(R u40 Z2058 40),(R Z6496 u92 92),(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨(R u113 Z2934 113),(R Z7682 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4808 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1304 u81 81),Z5978,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2320 109),Z6759,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3205⟩,⟨⟨(R Z485 u14 14),(R (R Z5086 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u30 (R u29 Z1526 29) 30),Z6154,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u113 Z2551 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨Z808,(R (R Z5188 u14 14) u78 78),Z808,Z808⟩,⟨(R u107 Z1819 107),Z6336,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2762,(R Z7370 u16 16),Z2762,Z2762⟩,Z3764⟩⟩,⟨⟨⟨Z173,(R Z4356 u22 22),Z173,Z173⟩,⟨(R (R Z1041 u88 88) u92 92),Z5588,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6552 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2985 124),(R Z7763 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z333,(R (R Z4904 u14 14) u78 78),Z333,Z333⟩,⟨Z1343,Z6022,Z1343,Z1343⟩,⟨(R u109 Z2356 109),(R Z6792 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3258⟩,⟨⟨(R u43 Z531 43),(R (R Z5119 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1605,(R Z6196 u92 92),Z1605,Z1605⟩,⟨(R u113 Z2604 113),Z7246,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5220 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1888 u104 104) u108 108),Z6376,(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨Z2782,Z7403,Z2782,Z2782⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z904 u22 22),Z5256,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1918 109),Z6390,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2795,(R Z7426 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z178,Z4496,Z178,Z178⟩,⟨(R (R Z1093 u81 81) u93 93),Z5621,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2177,(R Z6562 u92 92),Z2177,Z2177⟩,⟨Z2990,Z7810,Z2990,Z2990⟩⟩,⟨⟨Z341,(R (R Z4911 u14 14) u78 78),Z341,Z341⟩,⟨(R Z1358 u94 94),Z6034,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2363 109),Z6803,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z5125 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1616 87),Z6214,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2616 113),(R Z7293 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z934 u81 81),Z5347,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1986,Z6430,Z1986,Z1986⟩,⟨(R u87 Z2833 87),(R Z7507 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z195 1),Z4708,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1191 87),Z5775,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2232 107),Z6638,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u40 Z369 40),Z5015,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1408 u92 92),Z6076,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2490 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3308 124)⟩,⟨⟨Z602,(R (R Z5153 u14 14) u78 78),Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6252 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2668 124),(R (R Z7322 u16 16) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4131 u14 14) u22 22) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,Z5392,Z991,Z991⟩,⟨(R Z2046 u104 104),(R Z6468 u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2877,(R (R Z7644 u88 88) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4764 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1225 u22 22) u23 23),Z5911,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u45 Z2298 45),(R Z6706 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z440 65),(R (R Z5072 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1435 u60 60),Z6118,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2522,(R (R Z6931 u16 16) u64 64),Z2522,Z2522⟩,Z3376⟩,⟨⟨Z751,(R (R Z5172 u14 14) u78 78),Z751,Z751⟩,⟨Z1775,Z6306,Z1775,Z1775⟩,⟨(R u113 Z2719 113),(R Z7346 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4204,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1007,(R Z5449 u22 22),Z1007,Z1007⟩,⟨(R u40 Z2063 40),Z6514,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R Z2968 u60 60),(R (R Z7696 u64 64) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z300,Z4868,Z300,Z300⟩,⟨(R u30 Z1312 30),(R Z5990 u92 92),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2325 109),(R Z6768 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3210 u94 94)⟩,⟨⟨Z500,(R (R (R Z5093 u14 14) u22 22) u78 78),Z500,Z500⟩,⟨(R u29 Z1575 29),(R Z6168 u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2556 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩,⟨⟨Z813,Z5198,Z813,Z813⟩,⟨(R u40 Z1849 40),(R Z6346 u64 64),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2771,(R Z7379 u16 16),Z2771,Z2771⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z908 u22 22),Z5270,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 Z1931 109),(R Z6398 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2816,Z7436,Z2816,Z2816⟩⟩,⟨⟨Z182,Z4572,Z182,Z182⟩,⟨Z1140,Z5670,Z1140,Z1140⟩,⟨Z2201,Z6602,Z2201,Z2201⟩,⟨Z2999,(R Z7847 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4915 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1362,Z6048,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6813,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u107 Z558 107),(R (R Z5130 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1625,Z6222,Z1625,Z1625⟩,⟨Z2647,(R (R Z7297 u16 16) u92 92),Z2647,Z2647⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),Z5362,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1990 u104 104),Z6438,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u40 Z2843 40),(R Z7526 u92 92),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4735,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5792,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2236 107),(R Z6652 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z384,(R (R Z5057 u14 14) u78 78),Z384,Z384⟩,⟨Z1412,Z6088,Z1412,Z1412⟩,⟨(R u49 Z2505 49),(R Z6868 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3318⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z5158 u14 14) u78 78),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6264 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2673,(R Z7329 u16 16),Z2673,Z2673⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4152 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z5398,Z995,Z995⟩,⟨(R u40 Z2051 40),(R Z6480 u88 88),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7651 u64 64) u88 88) u92 92),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z276,Z4791,Z276,Z276⟩,⟨Z1278,Z5964,Z1278,Z1278⟩,⟨(R u45 Z2312 45),(R Z6719 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u30 Z3176 30)⟩,⟨⟨Z455,(R (R Z5078 u14 14) u78 78),Z455,Z455⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z6130 u92 92),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u49 Z2528 49),(R Z7055 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3415⟩,⟨⟨Z756,(R (R Z5178 u14 14) u78 78),Z756,Z756⟩,⟨Z1781,Z6318,Z1781,Z1781⟩,⟨Z2731,(R Z7351 u16 16),Z2731,Z2731⟩,Z3741⟩⟩,⟨⟨⟨Z158,Z4232,Z158,Z158⟩,⟨Z1019,(R Z5487 u22 22),Z1019,Z1019⟩,⟨(R u40 Z2067 40),Z6524,(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨(R u124 Z2975 124),(R Z7743 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z323 u23 23),Z4876,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1319 30),Z6002,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2329,(R Z6774 u16 16),Z2329,Z2329⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5097 u14 14) u22 22) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1582,Z6180,Z1582,Z1582⟩,⟨Z2575,Z7191,Z2575,Z2575⟩,Z3495⟩,⟨⟨Z823,Z5203,Z823,Z823⟩,⟨Z1866,(R Z6356 u88 88),Z1866,Z1866⟩,⟨Z2775,(R (R Z7391 u16 16) u64 64),Z2775,Z2775⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5275,Z923,Z923⟩,⟨(R u40 Z1955 40),Z6406,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u87 Z2820 87),(R Z7445 u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z187,Z4596,Z187,Z187⟩,⟨(R (R Z1145 u88 88) u94 94),Z5703,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2205 u108 108),Z6614,(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z354,(R (R Z4920 u14 14) u78 78),Z354,Z354⟩,⟨Z1386,(R Z6056 u88 88),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6822 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3300⟩,⟨⟨(R Z586 u16 16),(R (R Z5134 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6236 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u124 Z2659 124),(R (R Z7308 u16 16) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z5376,Z971,Z971⟩,⟨Z1994,(R Z6446 u64 64),Z1994,Z1994⟩,⟨(R u40 Z2850 40),Z7542,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4755 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5818,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2240 107),Z6680,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5063 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1418,Z6096,Z1418,Z1418⟩,⟨(R u113 Z2509 113),Z6893,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3326⟩,⟨⟨(R u109 Z659 109),(R (R Z5163 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R Z6284 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2682 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4168 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z5404,Z999,Z999⟩,⟨(R u40 Z2055 40),(R (R Z6490 u64 64) u88 88),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u113 Z2924 113),(R Z7678 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z286,Z4797,Z286,Z286⟩,⟨Z1296,Z5972,Z1296,Z1296⟩,⟨(R u109 Z2316 109),(R Z6736 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3186⟩,⟨⟨Z475,(R (R Z5082 u14 14) u78 78),Z475,Z475⟩,⟨(R u29 Z1492 29),Z6142,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u49 Z2532 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3433⟩,⟨⟨Z774,(R (R Z5183 u14 14) u78 78),Z774,Z774⟩,⟨Z1807,Z6330,Z1807,Z1807⟩,⟨(R Z2757 u22 22),(R (R Z7359 u16 16) u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3760⟩⟩,⟨⟨⟨Z162,Z4252,Z162,Z162⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5494 u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6542 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2982,(R Z7750 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z330,Z4885,Z330,Z330⟩,⟨(R u30 Z1326 30),Z6016,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2334 45),(R Z6783 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3246⟩,⟨⟨Z512,(R (R Z5115 u14 14) u78 78),Z512,Z512⟩,⟨Z1591,(R Z6188 u88 88),Z1591,Z1591⟩,⟨(R u49 Z2591 49),(R Z7201 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3501⟩,⟨⟨(R Z827 u78 78),(R Z5214 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1884 u104 104) u108 108),Z6370,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨Z2779,(R (R Z7396 u16 16) u64 64),Z2779,Z2779⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3980 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z930 u81 81),Z5312,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨(R u87 Z2828 87),(R (R Z7452 u64 64) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z191,Z4648,Z191,Z191⟩,⟨(R u87 Z1187 87),Z5763,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2217 43),Z6622,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u40 Z360 40),Z4942,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1401,(R Z6064 u92 92),Z1401,Z1401⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6828 u64 64) u88 88),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3304⟩,⟨⟨(R Z591 u16 16),(R (R Z5149 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z6244 u16 16),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u124 Z2663 124),(R Z7317 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z5382,Z982,Z982⟩,⟨(R u40 Z2006 40),(R (R Z6454 u88 88) u92 92),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u40 Z2859 40),(R Z7593 u92 92),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z244,(R (R Z4760 u14 14) u78 78),Z244,Z244⟩,⟨Z1221,Z5838,Z1221,Z1221⟩,⟨(R u43 Z2246 43),Z6690,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z406,(R (R Z5067 u14 14) u78 78),Z406,Z406⟩,⟨Z1425,(R Z6108 u16 16),Z1425,Z1425⟩,⟨(R u113 Z2515 113),(R Z6921 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3357⟩,⟨⟨(R Z747 u16 16),(R (R Z5167 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,Z6296,Z1770,Z1770⟩,⟨(R u113 Z2712 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4176 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z5411,Z1003,Z1003⟩,⟨(R u40 Z2059 40),Z6502,(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨(R u113 Z2937 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4811 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1305 u81 81) u93 93),Z5980,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u109 Z2321 109),(R Z6764 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3206 u94 94)⟩,⟨⟨Z488,(R (R Z5087 u14 14) u78 78),Z488,Z488⟩,⟨(R u30 Z1532 30),Z6156,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u113 Z2552 113),(R Z7129 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨Z809,(R (R Z5189 u14 14) u78 78),Z809,Z809⟩,⟨(R u107 Z1827 107),Z6338,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2764,(R Z7372 u16 16),Z2764,Z2764⟩,Z3767⟩⟩,⟨⟨⟨Z174,Z4424,Z174,Z174⟩,⟨Z1042,Z5608,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6554 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2986 124),(R (R Z7768 u64 64) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4905 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1353,Z6024,Z1353,Z1353⟩,⟨(R u109 Z2357 109),(R Z6794 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3260⟩,⟨⟨(R u107 Z542 107),(R (R Z5120 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1606 87),Z6202,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2605 113),(R Z7247 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5221 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1889 u104 104) u108 108),Z6382,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨Z2784,Z7406,Z2784,Z2784⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30967 ok30967)
