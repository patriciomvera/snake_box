import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675216444) (lf 6494019600652427411464) (lf 57349)) (node (lf 1384489) (lf 819744752982736926) (lf 8781505964177399201848) (lf 1384489)) (node (lf 12953575613) (lf 112160387203096) (lf 12953575613) (lf 12953575613)) (node (lf 778271) (lf 139651399532616) (lf 778271) (lf 778271))) (node (node (lf 110511187370119) (lf 3260685) (lf 855780690384781324) (lf 110511187370119)) (node (lf 12685025453) (lf 954868685058244672) (lf 12685025453) (lf 12685025453)) (node (lf 99135754527527676485861384) (lf 954849988058660894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 1008908579166224442) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3440961) (lf 1153049057485979662) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1134993977180651550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8781650092016033906830) (lf 139649252048936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063198040268) (lf 9372081019704308629600) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 1548443) (lf 3375481) (lf 1153024869840420902) (lf 1548443)) (node (lf 9224227824150620029098) (lf 1080969473349779520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974919) (lf 102262634922030) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 950367286131720252) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1204363) (lf 141304358985919) (lf 6936804508817045258248) (lf 1204363)) (node (lf 57727112224777) (lf 1409091) (lf 7674728343549600366652) (lf 57727112224777)) (node (lf 565315) (lf 9297996766251510611992) (lf 565315) (lf 565315)) (node (lf 876645) (lf 14228062292) (lf 876645) (lf 876645))) (node (node (lf 2885787659) (lf 3359007) (lf 936856480001851404) (lf 2885787659)) (node (lf 34637770743823) (lf 954875284275494988) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560226109437932765320) (lf 139648580960286) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820872) (lf 8265060184905422045248) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1677910023) (lf 3440975) (lf 1153012775078117412) (lf 1677910023)) (node (lf 100617327796375) (lf 109962706681928) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085573325) (lf 9372026945722454507560) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 116009617113100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 3473791) (lf 8560118005998136262698) (lf 1302673)) (node (lf 12953559213) (lf 112159850692684) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002143725928598) (lf 1008919572671741998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135041812513980628) (lf 140753059340392) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630814725) (lf 141304358904033) (lf 8560145008904202862600) (lf 4630814725)) (node (lf 97318121808009) (lf 12214362166) (lf 8781587032269226901566) (lf 97318121808009)) (node (lf 117111478853765) (lf 9298077831044803428376) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 9297996782744185028662) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750411) (lf 3162411) (lf 7231862345302922264590) (lf 25840603750411)) (node (lf 1369155863667154984) (lf 1135039060579942512) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 42336231399437) (lf 7527172388865490616350) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 9372026958916594040896) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 31337759285257) (lf 3375457) (lf 1153022670682914852) (lf 31337759285257)) (node (lf 11511308769138242404392) (lf 139647641436206) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 132505178546321) (lf 954873083708735560) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913457) (lf 950352991003951142) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 417827) (lf 112161125957708) (lf 7674674293757002055728) (lf 417827)) (node (lf 69823216705591) (lf 6198817661073102192664) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272217) (lf 109963377180726) (lf 15101272217) (lf 15101272217)) (node (lf 17114783927) (lf 6051171642093026263048) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134610055) (lf 3227907) (lf 936826793187459084) (lf 10134610055)) (node (lf 58827831861259) (lf 16107724912) (lf 1153055658985029712) (lf 58827831861259)) (node (lf 13893165191) (lf 9372080980121890029592) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 7527136375461634375738) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015049) (lf 3309875) (lf 1153022669206519822) (lf 97316511015049)) (node (lf 11289920815357227327522) (lf 83572548370456) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929465358) (lf 864783491727212584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517099) (lf 8855392031758801862734) (lf 16980517099) (lf 16980517099))) (node (node (lf 14564139161) (lf 3260777) (lf 1153052357497307172) (lf 14564139161)) (node (lf 33539064487963) (lf 954863186225037366) (lf 33539064487963) (lf 33539064487963)) (node (lf 64327135043605) (lf 14227767342) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 950362887279837232) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1026915284114751620) (lf 864780748853870616) (lf 8560172052492199690288) (lf 1026915284114751620)) (node (lf 9371810785588751548574) (lf 11543969816) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1728715) (lf 12483231802) (lf 1728715) (lf 1728715)) (node (lf 8523833459) (lf 6789140484234552836104) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 155655) (lf 16980599029) (lf 7674611221371986198536) (lf 155655)) (node (lf 57727112241189) (lf 954870333990141982) (lf 1153029269094957112) (lf 57727112241189)) (node (lf 12953575601) (lf 131951596797976) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 131955086458956) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3211535) (lf 140749299908620) (lf 110511187435657)) (node (lf 34637904994347) (lf 105561169854499) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035271) (lf 1144001175226794014) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 9372026955618059157562) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074117) (lf 3547567) (lf 7674638249566820237332) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 864783497096069160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843434573) (lf 8265006128515753967656) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039062795190444) (lf 950356287525617672) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 34636696870927) (lf 3506553) (lf 1153029267886997542) (lf 34636696870927)) (node (lf 1548349) (lf 918844284810657864) (lf 1548349) (lf 1548349)) (node (lf 1777875) (lf 918839882200645678) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 140751649865788) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 140204578889967) (lf 8560117987306438590472) (lf 1597587)) (node (lf 57728185999369) (lf 548910) (lf 8560226102284798001212) (lf 57728185999369)) (node (lf 1663171) (lf 7600923333064909127704) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 15033368672) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3490079) (lf 1044949469739221004) (lf 11476787339)) (node (lf 61027123585063) (lf 1008919579315667022) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663051) (lf 7527109338470707314718) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 8265069192104676802624) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3691241495) (lf 3342673) (lf 6789194542823244169252) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 11543904376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178595529) (lf 12483657786) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 17181696012) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253521) (lf 89620802043934) (lf 7674701312056231444522) (lf 1253521)) (node (lf 1564735) (lf 1080977169931173966) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 1135023662652096558) (lf 8120901717) (lf 8120901717)) (node (lf 1135041812513980628) (lf 140753863868499) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074183301) (lf 141304224555201) (lf 1153029265873731592) (lf 11074183301)) (node (lf 128104447385737) (lf 12885426211) (lf 1153055657777070142) (lf 128104447385737)) (node (lf 7822338331541218279556) (lf 8855364980474223640600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 7822284278442500816950) (lf 1990819) (lf 1990819))) (node (node (lf 9961593105863866925062) (lf 3326251) (lf 6936723447322287325198) (lf 9961593105863866925062)) (node (lf 132504104607917) (lf 1144052854756982908) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344237589254090412032012) (lf 927828392710619166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255266859) (lf 8855355999663247949896) (lf 8255266859) (lf 8255266859))) (node (node (lf 10330573028832560988168) (lf 3490145) (lf 7231979450987862016036) (lf 10330573028832560988168)) (node (lf 864792845495894168) (lf 13422952520) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8855446076609906966672) (lf 1008918478260535372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662138928) (lf 950360687853895722) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1466531) (lf 131952335257712) (lf 1153022671488221232) (lf 1466531)) (node (lf 34638307647519) (lf 7822131139562495524888) (lf 34638307647519) (lf 34638307647519)) (node (lf 761931) (lf 123157516910646) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 6936615357632695353352) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 855774093314916364) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 16912769148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259987013) (lf 7084306415907579953182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 864793391090106426) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 3178809) (lf 1153024868229808142) (lf 114910844559503)) (node (lf 133603213631667) (lf 94568604368926) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967755) (lf 1080956277062221864) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980467885) (lf 9298167932724164952142) (lf 16980467885) (lf 16980467885))) (node (node (lf 2080595979) (lf 3285391) (lf 6789194543922755797030) (lf 2080595979)) (node (lf 34638576115755) (lf 900822189719748666) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311307415701) (lf 16912449582) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248952529) (lf 950373882396278832) (lf 17248952529) (lf 17248952529))) (node (node (lf 88859811120685952419553314) (lf 1080953530968047640) (lf 8781587024572645507120) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 1135001674298916888) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 112163071557696) (lf 1663131) (lf 1663131)) (node (lf 16980599027) (lf 7674584199774221926408) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1138821) (lf 16980549821) (lf 7010555456314998652936) (lf 1138821)) (node (lf 31338833174537) (lf 1135014319085289502) (lf 8781695115361749106744) (lf 31338833174537)) (node (lf 12953559217) (lf 7527091320773662916632) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348696) (lf 116562057658446) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379382255801213173892) (lf 3277077) (lf 882808885621522444) (lf 7379382255801213173892)) (node (lf 26941189316623) (lf 918844288233209928) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 109961766567966) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 7600959383852160712768) (lf 1908841) (lf 1908841))) (node (node (lf 10268876947) (lf 3293509) (lf 6272640672762163413028) (lf 10268876947)) (node (lf 135802102669491) (lf 954855489643642920) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750395977) (lf 8265069178910537269288) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574823) (lf 828737104602660872) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10551960982613777367054) (lf 3375485) (lf 1153049059096592422) (lf 10551960982613777367054)) (node (lf 173731159187514) (lf 1080973871396290632) (lf 173731159187514) (lf 173731159187514)) (node (lf 1777815) (lf 1080969471201902638) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 1044951124778221630) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1409359877) (lf 9445881521099734106334) (lf 7010609499510527197192) (lf 1409359877)) (node (lf 128104447402149) (lf 112163272884270) (lf 1153049060572987452) (lf 128104447402149)) (node (lf 97926090784102505085681668) (lf 864774699392434200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 138554572243056) (lf 1925349) (lf 1925349))) (node (node (lf 909820593553129611) (lf 3227941) (lf 140753058463756) (lf 909820593553129611)) (node (lf 1450033) (lf 116561319755860) (lf 1450033) (lf 1450033)) (node (lf 7181262859) (lf 9371783745845017919518) (lf 7181262859) (lf 7181262859)) (node (lf 132506789388457) (lf 8265096213702441074752) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282175639) (lf 3359063) (lf 7674638258362913259556) (lf 12282175639)) (node (lf 35737953558569) (lf 109960827043886) (lf 35737953558569) (lf 35737953558569)) (node (lf 132505178595473) (lf 14228488276) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 936826794194632718) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1843345) (lf 13087408174) (lf 8560226092389193351210) (lf 1843345)) (node (lf 69823350956091) (lf 1080987065535823968) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288921) (lf 1135030259721961518) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 792708304429219848) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1006706695) (lf 1157564759124213952) (lf 1153035862943596552) (lf 1006706695)) (node (lf 128105521160329) (lf 13691543628) (lf 8781695121958818873412) (lf 128105521160329)) (node (lf 1630279) (lf 954846691940007960) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 9298059833138968330294) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431687) (lf 3211569) (lf 6936741461720796839950) (lf 113809185431687)) (node (lf 132503030800529) (lf 83572547764248) (lf 132503030800529) (lf 132503030800529)) (node (lf 13758980293) (lf 1008893186003435550) (lf 13758980293) (lf 13758980293)) (node (lf 2056427) (lf 8265096218100487585864) (lf 2056427) (lf 2056427))) (node (node (lf 12416393367) (lf 3195235) (lf 7674728330355460833316) (lf 12416393367)) (node (lf 864792845495894168) (lf 15033565280) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 696403) (lf 123156846018656) (lf 696403) (lf 696403)) (node (lf 16175194345) (lf 936842186552115242) (lf 16175194345) (lf 16175194345))) (node (node (lf 10773348921001831055364) (lf 139651064135806) (lf 8560136023695180660784) (lf 10773348921001831055364)) (node (lf 106115691405495) (lf 756688303369289752) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 139650191573046) (lf 679963) (lf 679963)) (node (lf 113643491687329514818043960) (lf 8781289765007005958152) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 9740061028098481635332) (lf 3178761) (lf 1071946878649925644) (lf 9740061028098481635332)) (node (lf 1053944578930204834) (lf 17046986878) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874309) (lf 8855193846986918133790) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9371846811632964010042) (lf 7449944167) (lf 7449944167))) (node (node (lf 14027202705) (lf 3178813) (lf 7674728318260832927758) (lf 14027202705)) (node (lf 1089973376620322978) (lf 837756401773658142) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967695) (lf 100066832859176) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175112365) (lf 1008922872817385556) (lf 16175112365) (lf 16175112365))) (node (node (lf 1269899) (lf 3457393) (lf 8560081975002093977638) (lf 1269899)) (node (lf 103916399648939) (lf 102264246042682) (lf 103916399648939) (lf 103916399648939)) (node (lf 972894631594852500) (lf 918834384642424878) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132506789224625) (lf 140752455073840) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 127005875314855) (lf 1135014318682636312) (lf 1153052358302613552) (lf 127005875314855)) (node (lf 35738222010417) (lf 1008889885857529880) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510321741) (lf 131954281152576) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 6272640657369000624136) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 8781442887394336833544) (lf 1138823)) (node (lf 26940786647049) (lf 864783498371137576) (lf 1153055657374416952) (lf 26940786647049)) (node (lf 17248559289) (lf 7600896311467144855576) (lf 17248559289) (lf 17248559289)) (node (lf 17248821465) (lf 138552290541646) (lf 17248821465) (lf 17248821465))) (node (node (lf 7379454317793767399556) (lf 3424537) (lf 882809985133166604) (lf 7379454317793767399556)) (node (lf 61026184060943) (lf 109964249989192) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 123155906297886) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 900825486644019264) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295408773) (lf 3457353) (lf 7010510435711887654948) (lf 14295408773)) (node (lf 101717107859607) (lf 11543904302) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396644407632502292552) (lf 9298113868637915480104) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129856700463) (lf 950373879711924232) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12819095695) (lf 3539325) (lf 6936768498711723900970) (lf 12819095695)) (node (lf 139101174472891) (lf 927853683088670796) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827015) (lf 1144024264971190318) (lf 1827015) (lf 1827015)) (node (lf 13724936101522781798484) (lf 1044951125986181200) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 8781496930589865377800) (lf 2483134469)) (node (lf 101716168335497) (lf 138551552344110) (lf 8560172060188781084734) (lf 101716168335497)) (node (lf 117111747322053) (lf 9298059816646293913624) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 139654889193596) (lf 1925351) (lf 1925351))) (node (node (lf 147339658502154) (lf 3162407) (lf 6125057700878335901710) (lf 147339658502154)) (node (lf 62126769446953) (lf 123158389522528) (lf 62126769446953) (lf 62126769446953)) (node (lf 15772278987) (lf 8265006123018195828766) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461608) (lf 8855446067257749012544) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12282224791) (lf 3391835) (lf 1153018272636338212) (lf 12282224791)) (node (lf 35737953443865) (lf 123154966773806) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709085556881) (lf 16912842876) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788341966) (lf 950356289404665892) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1008911880251703440) (lf 1597584) (lf 1153052357899960362) (lf 1008911880251703440)) (node (lf 69823350956079) (lf 1135039057157390448) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272277) (lf 139646433427502) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 882780298318807048) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 738668406630367244) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 15033172003) (lf 1153055658179723332) (lf 8560118005452542083208)) (node (lf 13893181639) (lf 1008889887468552216) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 9298086854736732602422) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394321764490) (lf 3162419) (lf 7674638246268285353998) (lf 927828394321764490)) (node (lf 1080969475564863632) (lf 900803498022076440) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535523106831) (lf 1144001175227400222) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 9372081006510169096264) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 3342691) (lf 8781587017975575740452) (lf 101715094446217)) (node (lf 34638710399019) (lf 17046831230) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728707) (lf 12885426222) (lf 1728707) (lf 1728707)) (node (lf 141303419363561) (lf 1098994318964588586) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 774711505958748292) (lf 10939990040) (lf 7674701315354766327856) (lf 774711505958748292)) (node (lf 140200551866551) (lf 8264898033328603856920) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 113262180548666) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 7674512142180183867400) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9740205152083657170950) (lf 3326217) (lf 936839987327189004) (lf 9740205152083657170950)) (node (lf 11879686315) (lf 1135014320695902262) (lf 11879686315) (lf 11879686315)) (node (lf 57729796874249) (lf 10603577374) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 8855364999165921312826) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 3309885) (lf 8781587005880947834894) (lf 3422724115)) (node (lf 1499191) (lf 927828394321231902) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297862) (lf 116559507521576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980418765) (lf 9372081013107238862932) (lf 16980418765) (lf 16980418765))) (node (node (lf 12550660251) (lf 3228021) (lf 1153022670817132582) (lf 12550660251)) (node (lf 138001528610987) (lf 918839886764146752) (lf 138001528610987) (lf 138001528610987)) (node (lf 974937) (lf 864793387331960878) (lf 974937) (lf 974937)) (node (lf 7986913395) (lf 950373882933149752) (lf 7986913395) (lf 7986913395))) (node (node (lf 1035927981128999074) (lf 107213927727134) (lf 1153035865762168882) (lf 1035927981128999074)) (node (lf 1441187619047702576) (lf 100065759117336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 113263120072776) (lf 8389369933) (lf 8389369933)) (node (lf 9372081034555501134010) (lf 7010510420318724866056) (lf 9372081034555501134010) (lf 9372081034555501134010)))))) (node (node (node (node (node (lf 90117) (lf 1711436586065559612) (lf 6789167505832317108232) (lf 90117)) (node (lf 26940786663461) (lf 878301993499017246) (lf 1153025970560024632) (lf 26940786663461)) (node (lf 106115691389105) (lf 113259898847256) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 113263388508236) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111943) (lf 3293453) (lf 882802288551657484) (lf 110512261111943)) (node (lf 12684992677) (lf 954870336271843392) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 1008893184392413214) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 9298167921729048674362) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 3473729) (lf 1153052356020912142) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1144001176435408926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712209) (lf 7084369471799921393704) (lf 1712209) (lf 1712209)) (node (lf 1135039063198040236) (lf 9372081028500401651824) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1548437) (lf 3408249) (lf 7674701309857208188966) (lf 1548437)) (node (lf 9224227824150620029082) (lf 105562780926016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 581655) (lf 1135009369000722478) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 950373883201585212) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 141304358953199) (lf 7010591485112017682440) (lf 1335435)) (node (lf 31339370061833) (lf 123158389948512) (lf 8560172059089269456956) (lf 31339370061833)) (node (lf 581699) (lf 9371783742546483036184) (lf 581699) (lf 581699)) (node (lf 876647) (lf 138552693194836) (lf 876647) (lf 876647))) (node (node (lf 5033271307) (lf 3408159) (lf 1071964470836232204) (lf 5033271307)) (node (lf 61027123585067) (lf 1008918479804039244) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262138234951729288) (lf 6863008537417445982238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 9298077853035035983936) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3691192343) (lf 3457359) (lf 6789167521225479897124) (lf 3691192343)) (node (lf 105015642742935) (lf 112161729937484) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595533) (lf 1134999473396580392) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 116009885581324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1581215) (lf 3506559) (lf 7010609518202224869418) (lf 1581215)) (node (lf 16980123837) (lf 1135019265948090444) (lf 16980123837) (lf 16980123837)) (node (lf 1777753) (lf 1135020364117164078) (lf 1777753) (lf 1777753)) (node (lf 138554908754148) (lf 140753059438696) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 10000343173) (lf 141304358904001) (lf 8781505937789120135176) (lf 10000343173)) (node (lf 128104984289445) (lf 13087719478) (lf 1153035866567475262) (lf 128104984289445)) (node (lf 125908377247941) (lf 9371864807339775852568) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 7379562420672666271798) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750407) (lf 3195179) (lf 7674584203072756809742) (lf 25840603750407)) (node (lf 106114751766697) (lf 1144046259834699888) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388872717) (lf 8855337962174994251806) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1144019866925072448) (lf 1925227) (lf 1925227))) (node (node (lf 10330428896601853558792) (lf 3408225) (lf 7674692301558441803812) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 12214992950) (lf 106115288719529) (lf 106115288719529)) (node (lf 8855446076609906966728) (lf 1080973873275338824) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 140751649685542) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351843) (lf 112163273441356) (lf 8560118009296671146032) (lf 1351843)) (node (lf 34638576082975) (lf 86871619387416) (lf 34638576082975) (lf 34638576082975)) (node (lf 14564270233) (lf 112162400469046) (lf 14564270233) (lf 14564270233)) (node (lf 16577781943) (lf 6124958618387998687240) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1071934784021839884) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 1335416) (lf 1153052362060709992) (lf 10994520702000933650442)) (node (lf 15503777927) (lf 756691601904173086) (lf 15503777927) (lf 15503777927)) (node (lf 2007269) (lf 7600923351756606799930) (lf 2007269) (lf 2007269))) (node (node (lf 114908697059465) (lf 3359031) (lf 7010609502809062080526) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 1134990678645768216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644900102929432590) (lf 927833887449923624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175161549) (lf 9298113889528636407886) (lf 16175161549) (lf 16175161549))) (node (node (lf 7969822186296669536392) (lf 3309929) (lf 6936741474914936373286) (lf 7969822186296669536392)) (node (lf 67624059232307) (lf 1080963975791640630) (lf 67624059232307) (lf 67624059232307)) (node (lf 102762974726248130400632900) (lf 15033172014) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 950367285326413872) (lf 17248952553) (lf 17248952553))) (node (node (lf 1368103) (lf 878307490654584856) (lf 8781532981377116962864) (lf 1368103)) (node (lf 1144019871287689374) (lf 819749700382408728) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056403) (lf 138550948364346) (lf 2056403) (lf 2056403)) (node (lf 8523833451) (lf 6936714436824497684488) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 155659) (lf 17249050869) (lf 8560054936911655288840) (lf 155659)) (node (lf 31339370061863) (lf 1008913529518686238) (lf 8560226100085774745656) (lf 31339370061863)) (node (lf 141300197744817) (lf 10201530392) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 13691191372) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 3293455) (lf 1044936275599491084) (lf 110512261177481)) (node (lf 26941189349391) (lf 105561169879104) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 100066161770526) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1144016568390189114) (lf 16577781927) (lf 16577781927))) (node (node (lf 1243006692703223812) (lf 3178821) (lf 1153018271562596372) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 900812294115098664) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750412361) (lf 9298023796645367906344) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1004399483054063624) (lf 1957999) (lf 1957999))) (node (node (lf 10551960965571011592206) (lf 3539321) (lf 8560226090190170095654) (lf 10551960965571011592206)) (node (lf 68723839311931) (lf 927851484065415240) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827033) (lf 927847081589604398) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 140750105600060) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 140204578889919) (lf 8781478916191355863048) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 1597486) (lf 8781587031169715273788) (lf 97318121824421)) (node (lf 1613893) (lf 7822284261949826400280) (lf 1613893) (lf 1613893)) (node (lf 942115) (lf 138553498501216) (lf 942115) (lf 942115))) (node (node (lf 13624270987) (lf 3522847) (lf 1071971067906097164) (lf 13624270987)) (node (lf 61026049777679) (lf 1144027565989544014) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 8264979101420431556638) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 8855365002464456196160) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268893331) (lf 3391829) (lf 6936768495413189017636) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 1179694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912858284177) (lf 12886310976) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 950352989393338382) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1581209) (lf 107212988088350) (lf 1153025969620500522) (lf 1581209)) (node (lf 35738356244535) (lf 113259362320462) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385241) (lf 1144030862041055278) (lf 5973385241) (lf 5973385241)) (node (lf 138554908639444) (lf 140753864646772) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 13221666949) (lf 141303419248833) (lf 8560226073697495678984) (lf 13221666949)) (node (lf 101716705222793) (lf 12886237248) (lf 8560226106682844512324) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 9298086838244058185752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 864791192066850870) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961593105864873598986) (lf 3359023) (lf 7674593210272011567118) (lf 9961593105864873598986)) (node (lf 132503030833297) (lf 1144052856904466556) (lf 132503030833297) (lf 132503030833297)) (node (lf 12249052440094493458444) (lf 8265096195010743402526) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7181262891) (lf 918844283200045128) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330573028832560971784) (lf 3514795) (lf 7674701308757696561188) (lf 10330573028832560971784)) (node (lf 105565532897448) (lf 13691387980) (lf 105565532897448) (lf 105565532897448)) (node (lf 8855446076609906933904) (lf 1135020367338766414) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792661942320) (lf 950362886877184042) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1351717) (lf 131954482741360) (lf 7010609521500759752752) (lf 1351717)) (node (lf 69823216672815) (lf 8264852997332330070040) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007709) (lf 131953610063926) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164312) (lf 7010402333927667777544) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 882795691481792524) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 16912449603) (lf 102815948431499) (lf 102815948431499)) (node (lf 40136939708425) (lf 7600815249972386922526) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 9371810782835944980538) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879456905) (lf 3211577) (lf 7231979438893234110478) (lf 11879456905)) (node (lf 133602945163411) (lf 86871082647582) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858300559) (lf 92367030173736) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772262573) (lf 9371954909019137376334) (lf 15772262573) (lf 15772262573))) (node (node (lf 3959676955) (lf 3342703) (lf 6936768496512700645414) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 918836588229263418) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704738771093) (lf 17046683694) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248952497) (lf 1044951123838697520) (lf 17248952497) (lf 17248952497))) (node (node (lf 88859811084653856798556166) (lf 1080971123154092056) (lf 9002947953457562779696) (lf 88859811084653856798556166)) (node (lf 35738356260921) (lf 10200924184) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056347) (lf 113262583201856) (lf 2056347) (lf 2056347)) (node (lf 16980599019) (lf 8560027915313891016712) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204357) (lf 1153060609606975676) (lf 7231916385199915925512) (lf 1204357)) (node (lf 57728185999399) (lf 1144021518340046878) (lf 9003056044246666379320) (lf 57728185999399)) (node (lf 17248559293) (lf 7822239225953552613400) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457348688) (lf 123159127523406) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379454313395251101828) (lf 3293461) (lf 936852081955274764) (lf 7379454313395251101828)) (node (lf 61026184060967) (lf 954873085252239432) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 112160789856286) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 7822320312737077985344) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295408787) (lf 3342661) (lf 6494001601647080685604) (lf 14295408787)) (node (lf 105015777091751) (lf 1008898685172187176) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843418185) (lf 8855364989270316662824) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 1004403881100640264) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86441664369572064459407374) (lf 3391869) (lf 1153052357631524902) (lf 86441664369572064459407374)) (node (lf 173731159212093) (lf 109960827437128) (lf 173731159212093) (lf 173731159212093)) (node (lf 1728711) (lf 105561169854510) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 140752455188542) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2483101701) (lf 9445881521099733975230) (lf 7231970428395444469768) (lf 2483101701)) (node (lf 101716705222823) (lf 116561319460910) (lf 1153052359107919932) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 9298023787849274884120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 139654083887216) (lf 1990885) (lf 1990885))) (node (node (lf 147335430619140) (lf 3260709) (lf 140753461166092) (lf 147335430619140)) (node (lf 35737416622121) (lf 1135023667417153620) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893214411) (lf 7379562407478526738462) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 8855392024062220468288) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546515) (lf 3424599) (lf 8560081973902582349860) (lf 10671546515)) (node (lf 35737953558553) (lf 112159850332206) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085556937) (lf 15033794656) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 140752454795278) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1843393) (lf 1179683) (lf 8781587021274110623786) (lf 1843393)) (node (lf 35738356211759) (lf 123154966970464) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901705) (lf 1144037459110920238) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 828737101985054728) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2617319431) (lf 9482770506746634698944) (lf 1153049057083326472) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 13691805772) (lf 9003056050843736145988) (lf 6789194545579406164104)) (node (lf 5302198343) (lf 9298113859841822457880) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 7600977392753112088630) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124972175) (lf 3244337) (lf 6789194530728616263694) (lf 113810124972175)) (node (lf 864788446778294416) (lf 10201727000) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027432133) (lf 9298167906335885885470) (lf 14027432133) (lf 14027432133)) (node (lf 1925323) (lf 8855446071655795523656) (lf 1925323) (lf 1925323))) (node (node (lf 10268876937) (lf 3228003) (lf 8781532974780047196196) (lf 10268876937)) (node (lf 105565532782744) (lf 16107307120) (lf 105565532782744) (lf 105565532782744)) (node (lf 942163) (lf 1144052855360962684) (lf 942163) (lf 942163)) (node (lf 17248952559) (lf 950373881993625642) (lf 17248952559) (lf 17248952559))) (node (node (lf 1315106069256880132) (lf 878288798956634136) (lf 8781496952580097933360) (lf 1315106069256880132)) (node (lf 140200686117051) (lf 92369177608216) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007691) (lf 105565599039546) (lf 1007691) (lf 1007691)) (node (lf 13872496543862660726840) (lf 9002650693891923230728) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 9740205143286557491204) (lf 3211529) (lf 846767993437601804) (lf 9740205143286557491204)) (node (lf 1053936882281627786) (lf 17047249022) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 9297915704756752678942) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 8265060181606887161914) (lf 7986815079) (lf 7986815079))) (node (node (lf 936845489248256136) (lf 3195197) (lf 8781532962685419290638) (lf 936845489248256136)) (node (lf 1089971177395601554) (lf 864777999537930270) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813078204559) (lf 105564391079976) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517069) (lf 9298167936022699835476) (lf 16980517069) (lf 16980517069))) (node (node (lf 1532059) (lf 3482023) (lf 1153018272770555942) (lf 1532059)) (node (lf 105015911276715) (lf 1135009370343440442) (lf 105015911276715) (lf 105015911276715)) (node (lf 1098997070630109332) (lf 927841584031383598) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419117745) (lf 950360688390766642) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 127004935774343) (lf 1144021517937393688) (lf 1153055656837546032) (lf 127004935774343)) (node (lf 11806208975238779568176) (lf 83570937151512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389402717) (lf 12885884992) (lf 8389402717) (lf 8389402717)) (node (lf 17114816699) (lf 6494001586253917896712) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 1153018270757289992) (lf 1204359)) (node (lf 57727649128485) (lf 1134999476013858856) (lf 7231979464182001549372) (lf 57727649128485)) (node (lf 17248559281) (lf 7822257240352062128152) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 139651802185806) (lf 17248821457) (lf 17248821457))) (node (node (lf 1138699) (lf 3473689) (lf 936853181466918924) (lf 1138699)) (node (lf 34637770743847) (lf 1135017070347386952) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906121) (lf 131951999451166) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 9298059838636526469184) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 954846693886673028) (lf 3391821) (lf 7231871364596804927524) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1409168) (lf 105015642841255) (lf 105015642841255)) (node (lf 12396716473473078771784) (lf 8855446054063609479208) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 61029808201775) (lf 936823495659749384) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 105014032031887) (lf 3359103) (lf 7674638261661448142890) (lf 105014032031887)) (node (lf 12685107373) (lf 954875280852942924) (lf 12685107373) (lf 12685107373)) (node (lf 2023623) (lf 1008918473160097838) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250566740) (lf 140751447679056) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 4630618117) (lf 141304359002353) (lf 1153024867827154952) (lf 4630618117)) (node (lf 128105521160359) (lf 139651063988270) (lf 8781532989073698357310) (lf 128105521160359)) (node (lf 125907840344261) (lf 9371846792941266337816) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 7084387493895012302902) (lf 1990887) (lf 1990887))) (node (node (lf 1207006482449645572) (lf 3211559) (lf 6493992582353198022670) (lf 1207006482449645572)) (node (lf 1369129474381430824) (lf 1135030264486920288) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 13893197963) (lf 864777997927317534) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 1008911877701107776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282159239) (lf 3440987) (lf 7674674287159932289060) (lf 12282159239)) (node (lf 66524816023593) (lf 131951059927086) (lf 66524816023593) (lf 66524816023593)) (node (lf 132505178579089) (lf 17047060606) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144045712696983758) (lf 1004399484933111844) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 303139) (lf 100066498052150) (lf 1153055656434892842) (lf 303139)) (node (lf 69823350956063) (lf 1144046256412147824) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 1144052852273938478) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 936823494652559368) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 747675606019325964) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 15033720928) (lf 8781695128555888640080) (lf 8560118009301034123400)) (node (lf 15503794375) (lf 9298167903037351002136) (lf 15503794375) (lf 15503794375)) (node (lf 1908965) (lf 9298113876334496874550) (lf 1908965) (lf 1908965))) (node (node (lf 927828394321764486) (lf 3195187) (lf 8560081961807954444302) (lf 927828394321764486)) (node (lf 1080969475564830864) (lf 918817896531591192) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 61028331806735) (lf 11544100904) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 8855365009061525962828) (lf 16040943787) (lf 16040943787))) (node (node (lf 119309428007061) (lf 3178857) (lf 9002947946860493013028) (lf 119309428007061)) (node (lf 34638710399003) (lf 837769595913191478) (lf 34638710399003) (lf 34638710399003)) (node (lf 1990867) (lf 13422362670) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 140751649718314) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1026915284316102818) (lf 10201096216) (lf 8560145030894435418160) (lf 1026915284316102818)) (node (lf 140200551866527) (lf 756688308335345688) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827019) (lf 116560715481146) (lf 1827019) (lf 1827019)) (node (lf 8389615731) (lf 6125057697579801018376) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9740205152083657170948) (lf 3178765) (lf 140748628738060) (lf 9740205152083657170948)) (node (lf 11611234469) (lf 1144021519950659638) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485877828) (lf 819741997224280094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 9371873833230728282170) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 3350935) (lf 9002947934765865107470) (lf 10134659219)) (node (lf 34638441930803) (lf 1008893187614048286) (lf 34638441930803) (lf 34638441930803)) (node (lf 8191291231262545068174) (lf 123156577386536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980418733) (lf 1080987063925211232) (lf 16980418733) (lf 16980418733))) (node (node (lf 12550627475) (lf 3277173) (lf 7010609516003201613862) (lf 12550627475)) (node (lf 102816351084699) (lf 927847086018904128) (lf 102816351084699) (lf 102816351084699)) (node (lf 729111) (lf 918836583665713198) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 1044951124375568440) (lf 8255348851) (lf 8255348851))) (node (node (lf 1035920284480454790) (lf 107212987285534) (lf 7010609525898806263864) (lf 1035920284480454790)) (node (lf 1441187619047669808) (lf 102264782405656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 123158724870216) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 7674593206973476683784) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155653) (lf 1711436585662906428) (lf 7010528434717234380808) (lf 155653)) (node (lf 31338833174565) (lf 900827138461597726) (lf 7674728341350577111096) (lf 31338833174565)) (node (lf 12953575609) (lf 116558433779736) (lf 12953575609) (lf 12953575609)) (node (lf 1827023) (lf 116561923440716) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454789) (lf 3326221) (lf 936845484885409804) (lf 92918464454789)) (node (lf 846773498580123812) (lf 1080969474624847936) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128106595147973) (lf 86869472034846) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 9371954898024021098554) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3506497) (lf 1153055654555844622) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 92368640786472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535523156041) (lf 7084387486198430908456) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080992568731861164) (lf 116009886015530) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 12617728148) (lf 3424633) (lf 8560145025396877279270) (lf 12617728148)) (node (lf 9224227824150619963546) (lf 1135012668878323776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974871) (lf 1144016568389681198) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 1044951124644003900) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 141304358953151) (lf 7231952413996934955016) (lf 1597579)) (node (lf 57728186064937) (lf 138550009159804) (lf 8781532987974186729532) (lf 57728186064937)) (node (lf 1614019) (lf 7379562404179991855128) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 139652204838996) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3440927) (lf 1098986069003108364) (lf 2885804043)) (node (lf 61026049810447) (lf 1080976073842098252) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769480) (lf 7084369466302363254814) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 9371864829330008408128) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2080563219) (lf 3490127) (lf 8560054952304818077732) (lf 2080563219)) (node (lf 135802505322663) (lf 113261241565262) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912858316945) (lf 1409070) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192090831) (lf 116012436029452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1843359) (lf 3539327) (lf 7674692304856976687146) (lf 1843359)) (node (lf 16980091053) (lf 1144026465202847820) (lf 16980091053) (lf 16980091053)) (node (lf 6510288981) (lf 1080980466318344238) (lf 6510288981) (lf 6510288981)) (node (lf 138554908754132) (lf 140753461993582) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 11074084997) (lf 141304224686305) (lf 1153025967338799112) (lf 11074084997)) (node (lf 101716168319113) (lf 12483584058) (lf 1153049060707205182) (lf 101716168319113)) (node (lf 117111747289221) (lf 7822347312344609701912) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 7527136373262611120182) (lf 1925283) (lf 1925283))) (node (node (lf 43433863667727) (lf 3244331) (lf 8781388847497343172622) (lf 43433863667727)) (node (lf 97318390276241) (lf 138551552344184) (lf 97318390276241) (lf 97318390276241)) (node (lf 51132458639373) (lf 8265060166213724373022) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255299691) (lf 7600977402648716738632) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330573011789929414664) (lf 3440993) (lf 8560136017098110894116) (lf 10330573011789929414664)) (node (lf 101717107875993) (lf 12483428410) (lf 101717107875993) (lf 101717107875993)) (node (lf 8265082710607389065360) (lf 1135017068803883080) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 950356289807319082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1368227) (lf 123156242235488) (lf 8781478938181588418608) (lf 1368227)) (node (lf 69823216705583) (lf 6862900447727854010392) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008925627771322520) (lf 113261912113206) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 66528440393833) (lf 6493893499862860808200) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 747687700647411724) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 1597560) (lf 1153055660595642472) (lf 10994736874783047434250)) (node (lf 8486430125394151096454) (lf 92369580261406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 8265006138411358617658) (lf 1876165) (lf 1876165))) (node (node (lf 11879456911) (lf 3424567) (lf 7231970431693979353102) (lf 11879456911)) (node (lf 11289920815357025861650) (lf 1143997877900525592) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 100949364644899552838074382) (lf 954855485616799784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175161517) (lf 9371900865823608832078) (lf 16175161517) (lf 16175161517))) (node (node (lf 1269787) (lf 3342697) (lf 8560054953404329705510) (lf 1269787)) (node (lf 33539064422427) (lf 1135007171320184886) (lf 33539064422427) (lf 33539064422427)) (node (lf 102762089264516544363790356) (lf 16107044910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145169) (lf 1004410480854859824) (lf 16175145169) (lf 16175145169))) (node (node (lf 30239724216359) (lf 900827138058944536) (lf 1153029268558086192) (lf 30239724216359)) (node (lf 1144019871287656606) (lf 837764098891923480) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728667) (lf 139650460008506) (lf 1728667) (lf 1728667)) (node (lf 8523833403) (lf 7010501413119470108680) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224719037) (lf 6789194527430081380360) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1080971123556745246) (lf 8781587028970692018232) (lf 26940786663433)) (node (lf 17248559295) (lf 138548666662936) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600517712) (lf 138552156323916) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3178773) (lf 140749836845068) (lf 110512261243017)) (node (lf 61026184060971) (lf 1135012670153392192) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455598217) (lf 102265185058846) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 9372080998813587701818) (lf 15503777959) (lf 15503777959))) (node (node (lf 1243039678052057092) (lf 3195205) (lf 1153024868632461332) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 918826692624613416) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843434569) (lf 8855337967672552390696) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929871) (lf 828737103797354504) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10551960982613777399830) (lf 3187075) (lf 8781587019075087368230) (lf 10551960982613777399830)) (node (lf 173727132655674) (lf 954873081829687368) (lf 173727132655674) (lf 173727132655674)) (node (lf 1777863) (lf 954868679756480558) (lf 1777863) (lf 1777863)) (node (lf 68727597867123) (lf 140752455172156) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1089541) (lf 140204578824383) (lf 9002839845076273135624) (lf 1089541)) (node (lf 101716168335525) (lf 107215269134382) (lf 1153035866433257532) (lf 101716168335525)) (node (lf 46734412161093) (lf 8265006119719660945432) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 139653010145376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3178789) (lf 1098992666072973324) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1008922877850550356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7181295691) (lf 837756400163045406) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404841) (lf 9298086860234290741312) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671562903) (lf 3473749) (lf 7010555471708161441828) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 100065222246446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353743) (lf 13423181896) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 950363984509779982) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1843353) (lf 13087637648) (lf 7674728333653995716650) (lf 1843353)) (node (lf 35738356244527) (lf 1135020365459718222) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288969) (lf 1080987063388209198) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 639585914816921608) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 1157564759124345056) (lf 8781587002582412951560) (lf 13221798021)) (node (lf 128105521225897) (lf 13087801408) (lf 8781587035567761784900) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 8265096191712208519192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9298023804341949300790) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873598982) (lf 3506479) (lf 1153012773601722382) (lf 9961593105864873598982)) (node (lf 106114751733905) (lf 711652313672171544) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724082885) (lf 9298113863140357341214) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355992209000575352874) (lf 8855365006862502707272) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10268893333) (lf 3539297) (lf 8560145024297365651492) (lf 10268893333)) (node (lf 105565532897432) (lf 13825605710) (lf 105565532897432) (lf 105565532897432)) (node (lf 8855446076609772716176) (lf 1135023665873649748) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 950363986388828202) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1315073083908046852) (lf 13087408248) (lf 7231970450385677025328) (lf 1315073083908046852)) (node (lf 69823216672799) (lf 9297870665461944008728) (lf 69823216672799) (lf 69823216672799)) (node (lf 761883) (lf 12214796342) (lf 761883) (lf 761883)) (node (lf 13872496543863466164280) (lf 7231763262812585050120) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1122313) (lf 3514795) (lf 936838887815544844) (lf 1122313)) (node (lf 129205167038635) (lf 16913031292) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 7822176178857304195102) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 7600959380553625829434) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026940553) (lf 3277113) (lf 7674701296663068655630) (lf 14026940553)) (node (lf 133603213598867) (lf 10604380190) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967751) (lf 1134999473395974184) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517093) (lf 9298239990318203011150) (lf 16980517093) (lf 16980517093))) (node (node (lf 1302683) (lf 3375473) (lf 7231916401692590342182) (lf 1302683)) (node (lf 105016045559987) (lf 1008908580776837178) (lf 105016045559987) (lf 105016045559987)) (node (lf 134704470204565) (lf 837769590141796398) (lf 134704470204565) (lf 134704470204565)) (node (lf 16174948529) (lf 1044957720908464176) (lf 16174948529) (lf 16174948529))) (node (node (lf 88859811120682653817520134) (lf 107212585238552) (lf 1153035865627951152) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 837753097467314200) (lf 35738356260913) (lf 35738356260913)) (node (lf 1126021966727823514) (lf 116561118134336) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16980598971) (lf 8781388844198808289288) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 7674638242969750470664) (lf 1335429)) (node (lf 57727112241161) (lf 11275624488) (lf 1153049060304551992) (lf 57727112241161)) (node (lf 12953526449) (lf 9297978751853001097240) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 131955220676686) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454317793297612932) (lf 3375385) (lf 1071960072789655564) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 1008916280780783688) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668971721) (lf 113260301500446) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 8265042170506912530496) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268876933) (lf 3162439) (lf 6789149506826970382372) (lf 10268876933)) (node (lf 105015777091735) (lf 1080956279210246184) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192781) (lf 9371873823335123632168) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 950362884595482632) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671579279) (lf 3416479) (lf 1153055656166457382) (lf 10671579279)) (node (lf 106115557187757) (lf 1135017066924834888) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023635) (lf 1135012667535654958) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 950373883738456132) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 4630585349) (lf 9445881521099197104318) (lf 7674692286165279014920) (lf 4630585349)) (node (lf 97318121824393) (lf 13087211566) (lf 1153055657642852412) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 9371810764144247308312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 16912449656) (lf 1876163) (lf 1876163))) (node (node (lf 1207006482449645572) (lf 3309861) (lf 140753863868428) (lf 1207006482449645572)) (node (lf 62125695688745) (lf 1144030866671910996) (lf 62125695688745) (lf 62125695688745)) (node (lf 15772262603) (lf 7527136360068471586846) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 9298113881832055013440) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282159251) (lf 3490135) (lf 8781442902787499622436) (lf 12282159251)) (node (lf 66524816023607) (lf 113259361976366) (lf 66524816023607) (lf 66524816023607)) (node (lf 132505178579145) (lf 16107536496) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 950352989795991572) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12953264273) (lf 1335440) (lf 1153035865225297962) (lf 12953264273)) (node (lf 35738356211743) (lf 1135030261064368224) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973286937) (lf 1135039055815114798) (lf 5973286937) (lf 5973286937)) (node (lf 8121147447) (lf 846751500762972168) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4764803079) (lf 1157564758318907584) (lf 1153052355618258952) (lf 4764803079)) (node (lf 8560118009301034123428) (lf 13826023502) (lf 1153049061109858372) (lf 8560118009301034123428)) (node (lf 5302181895) (lf 9371900836136794882072) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 8265060179407863906358) (lf 7852564549) (lf 7852564549))) (node (node (lf 711647915559436422) (lf 3309873) (lf 6936768483318561112078) (lf 711647915559436422)) (node (lf 1080969475564863656) (lf 837753103238774808) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114362968260804) (lf 9371954882630858309662) (lf 114362968260804) (lf 114362968260804)) (node (lf 1925291) (lf 1080973869785677896) (lf 1925291) (lf 1925291))) (node (node (lf 12416393365) (lf 3260771) (lf 1153029267752779812) (lf 12416393365)) (node (lf 1531963) (lf 1179768) (lf 1531963) (lf 1531963)) (node (lf 679955) (lf 12214255662) (lf 679955) (lf 679955)) (node (lf 16175194321) (lf 1044951123436044330) (lf 16175194321) (lf 16175194321))) (node (node (lf 95119098552453) (lf 107213927677976) (lf 1153024870511509552) (lf 95119098552453)) (node (lf 140200686117047) (lf 7084306412609045069848) (lf 140200686117047) (lf 140200686117047)) (node (lf 614427) (lf 109963645616186) (lf 614427) (lf 614427)) (node (lf 13872496542763149099064) (lf 1152999579059339272) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 9740205152082650513412) (lf 3227913) (lf 855775192826560524) (lf 9740205152082650513412)) (node (lf 8633913990596238000266) (lf 954870335600754742) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333745221) (lf 11544018974) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 9298077849736501100602) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3244349) (lf 1153029266276384782) (lf 1543675923)) (node (lf 1089973376418857106) (lf 900806796556959774) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405532717199) (lf 109962437656616) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980517037) (lf 9372026969911710318676) (lf 16980517037) (lf 16980517037))) (node (node (lf 10671579283) (lf 3506545) (lf 8560118003799113007142) (lf 10671579283)) (node (lf 138001528610995) (lf 1144016569598197818) (lf 138001528610995) (lf 138001528610995)) (node (lf 1098995421161226388) (lf 954863182198259758) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464106941382832) (lf 950362887816708152) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 127005875298439) (lf 756694358199435294) (lf 1153024870645727282) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 1134990677302951960) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6241820749) (lf 138551351017536) (lf 6241820749) (lf 6241820749)) (node (lf 16846315707) (lf 6789149491433807593480) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335431) (lf 14093884494345342271550) (lf 6789203534629336137736) (lf 1335431)) (node (lf 31338833158153) (lf 13087637550) (lf 8560145037491505184828) (lf 31338833158153)) (node (lf 9445602264933595545776) (lf 8264979098121896673304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564909264) (lf 123159530176596) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1006739467) (lf 3490073) (lf 1044939574134423564) (lf 1006739467)) (node (lf 25841409253391) (lf 1144024269602144328) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 10604183582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 9371846814931498893376) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1237015) (lf 3457357) (lf 7674593222366639472676) (lf 1237015)) (node (lf 105015642841239) (lf 100067102031926) (lf 105015642841239) (lf 105015642841239)) (node (lf 12396716473473078755400) (lf 1008898683561574440) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438094895) (lf 140751649439752) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 8191210140077751713934) (lf 3383707) (lf 1153018273038991402) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 1008918476381487180) (lf 139100906021037) (lf 139100906021037)) (node (lf 1630359) (lf 1135019264605519918) (lf 1630359) (lf 1630359)) (node (lf 139104664576213) (lf 140751650029648) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483200005) (lf 141304359002337) (lf 7231979435594699227144) (lf 2483200005)) (node (lf 128104447402121) (lf 12214255651) (lf 1153029269497610302) (lf 128104447402121)) (node (lf 112713432342661) (lf 8265060162915189489688) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 7379535399074901999670) (lf 1892547) (lf 1892547))) (node (node (lf 147339658502148) (lf 3227943) (lf 6789140487533087719438) (lf 147339658502148)) (node (lf 11216124835161333678120) (lf 1144037463741677664) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8634004080183119200394) (lf 9298023791147809767454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1049465172316979368) (lf 9298167925027583557696) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 3539291) (lf 8560118002699601379364) (lf 6715326495144419672198)) (node (lf 66524816023577) (lf 9664659502) (lf 66524816023577) (lf 66524816023577)) (node (lf 132506252353737) (lf 900819992575541302) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 950373881590972452) (lf 1974385) (lf 1974385))) (node (node (lf 319523) (lf 107214598701110) (lf 7674647272159237783600) (lf 319523)) (node (lf 34638576148527) (lf 138548129792120) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564368537) (lf 102266795671606) (lf 14564368537) (lf 14564368537)) (node (lf 16577880247) (lf 1071931485486940168) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 792711602964119564) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 15033983072) (lf 1153049061915164752) (lf 8560118009301034107016)) (node (lf 13490512007) (lf 9298239960631389061144) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1008906380142968886) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394254614662) (lf 3227955) (lf 1153018271159943182) (lf 927828394254614662)) (node (lf 1466419) (lf 954846693550620696) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 11274666024) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 8855446073854818779212) (lf 16846250155) (lf 16846250155))) (node (node (lf 12416393353) (lf 3211625) (lf 1153035864822644772) (lf 12416393353)) (node (lf 67624193466427) (lf 918834389206007862) (lf 67624193466427) (lf 67624193466427)) (node (lf 1728659) (lf 13690830894) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 950357389721616432) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8412490009117514285188) (lf 13087473688) (lf 1153025970023153712) (lf 8412490009117514285188)) (node (lf 140200551833759) (lf 9297915701458217795608) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056415) (lf 123157785346106) (lf 2056415) (lf 2056415)) (node (lf 8389615723) (lf 6272631650169745866760) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 92918464454791) (lf 3195149) (lf 828759092217905164) (lf 92918464454791)) (node (lf 103915728511141) (lf 900825489529700416) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135164195684672269221896) (lf 837756396002197534) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 8855392020763685584954) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403094675) (lf 3375425) (lf 1153035863346249742) (lf 10403094675)) (node (lf 31339772796967) (lf 1080950781652107294) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125297806) (lf 11275272232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15369609389) (lf 1135030259722158176) (lf 15369609389) (lf 15369609389))) (node (node (lf 12550627467) (lf 3309941) (lf 7674692302657953431590) (lf 12550627467)) (node (lf 138001260109995) (lf 954868683783176256) (lf 138001260109995) (lf 138001260109995)) (node (lf 974931) (lf 954865381221548078) (lf 974931) (lf 974931)) (node (lf 7852679219) (lf 140751649833016) (lf 7852679219) (lf 7852679219))) (node (node (lf 8486322021408760414342) (lf 10940039198) (lf 7674692312553558081592) (lf 8486322021408760414342)) (node (lf 1441187618913452080) (lf 105563317338136) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778319) (lf 13422755912) (lf 778319) (lf 778319)) (node (lf 1711436586065756252) (lf 8560036922513145774088) (lf 1711436586065756252) (lf 1711436586065756252)))))) (node (node (node (node (node (lf 90119) (lf 17249050875) (lf 7231889363602151653384) (lf 90119)) (node (lf 22542605918217) (lf 918841536971112478) (lf 8781532985775163473976) (lf 22542605918217)) (node (lf 141300197744825) (lf 123155503644696) (lf 141300197744825) (lf 141300197744825)) (node (lf 2089183) (lf 123158993305676) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499205) (lf 3162383) (lf 1071953475719790604) (lf 110510650499205)) (node (lf 26941189349415) (lf 1080971125838446656) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 1134993975837835294) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 9298239979323086733370) (lf 16040911047) (lf 16040911047))) (node (node (lf 46730922074131) (lf 3522881) (lf 6493992585651732906004) (lf 46730922074131)) (node (lf 93696104703966975552176150) (lf 11275468840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750412365) (lf 7600923341861002149928) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063197843628) (lf 950352988990685192) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1302559) (lf 3449251) (lf 1153025969352065062) (lf 1302559)) (node (lf 9224218816401005428890) (lf 1144019868133081152) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103367511432038938879508502) (lf 900825483422728238) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 140750105501756) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 7674674271766769500168) (lf 1335443)) (node (lf 57727649128457) (lf 1335342) (lf 1153029269363392572) (lf 57727649128457)) (node (lf 1630403) (lf 7527136356769936703512) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 131956428636256) (lf 843843) (lf 843843))) (node (node (lf 10403045515) (lf 3473695) (lf 140750642249740) (lf 10403045515)) (node (lf 34637770711055) (lf 1144026468625399884) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 7084387480700872769566) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 7822347334334842257472) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2080563207) (lf 3293521) (lf 6567833613938326896676) (lf 2080563207)) (node (lf 9076653869361651925142) (lf 123156846215264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085573321) (lf 12215222326) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 17181597708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15100797081) (lf 107212585435160) (lf 1153024870108856362) (lf 15100797081)) (node (lf 1135012671898730668) (lf 1008919575893114958) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 5973385289) (lf 116556286296110) (lf 5973385289) (lf 5973385289)) (node (lf 134706416615636) (lf 140753462091886) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221568645) (lf 141304224686273) (lf 7674728314962298044424) (lf 13221568645)) (node (lf 128105521160357) (lf 13087752250) (lf 1153052359242137662) (lf 128105521160357)) (node (lf 8412670172896167502018) (lf 8265069170114444247064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 7600923349557583544374) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879698046982) (lf 3309867) (lf 1153011674090078222) (lf 9961448981879698046982)) (node (lf 132503030833321) (lf 139651063988344) (lf 132503030833321) (lf 132503030833321)) (node (lf 12249052440094493458500) (lf 8265069173412979130398) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449960491) (lf 7822338331533634011208) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988180) (lf 3473761) (lf 1153024869706203172) (lf 10330573028832560988180)) (node (lf 106115288604825) (lf 12886081600) (lf 106115288604825) (lf 106115288604825)) (node (lf 8855378520966094717072) (lf 1144024268058640456) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792662138960) (lf 950357389318963242) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1400995) (lf 123158389719136) (lf 9002839867066505691184) (lf 1400995)) (node (lf 69823216705567) (lf 7526983234382605828120) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 116560447045686) (lf 761939) (lf 761939)) (node (lf 66528440393785) (lf 6789041405042750504968) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11208417415) (lf 3293443) (lf 792723697592205324) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 16912449571) (lf 1153055660998295662) (lf 10994736881380117200906)) (node (lf 1646665) (lf 6862945487022662680606) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 8855301948771138011194) (lf 1876133) (lf 1876133))) (node (node (lf 14026940559) (lf 3506487) (lf 7674692289463813898254) (lf 14026940559)) (node (lf 102816619585683) (lf 756691608480841758) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300615) (lf 1008898681950552104) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980467917) (lf 1008919574282502222) (lf 16980467917) (lf 16980467917))) (node (node (lf 2080595987) (lf 3359083) (lf 1153014974235623462) (lf 2080595987)) (node (lf 67624059232299) (lf 864793392700719162) (lf 67624059232299) (lf 67624059232299)) (node (lf 102762974726248130400632852) (lf 983086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175145137) (lf 936845485086998576) (lf 16175145137) (lf 16175145137))) (node (node (lf 88858040197222780681601030) (lf 954870333587488792) (lf 8560226095687728234544) (lf 88858040197222780681601030)) (node (lf 1144019321196298398) (lf 900814493675225112) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056395) (lf 109964048269376) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 7231862342004387381256) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1106053) (lf 17249050813) (lf 6936768480020026228744) (lf 1106053)) (node (lf 57727649128487) (lf 107212987891742) (lf 1153035866164822072) (lf 57727649128487)) (node (lf 12953559225) (lf 139648178307096) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 139651667968076) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 6198790635083801870468) (lf 3227925) (lf 855787287454646284) (lf 6198790635083801870468)) (node (lf 34637904994343) (lf 1135014321366990912) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906181) (lf 105563719991326) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 7527172407557188288576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1243039678253408260) (lf 3227973) (lf 8781587009179482718228) (lf 1243039678253408260)) (node (lf 101717107957911) (lf 927833891879370792) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192783) (lf 8265060171711282511912) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929839) (lf 950360685572194312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10551960982613777399822) (lf 3219847) (lf 1153035864956862502) (lf 10551960982613777399822)) (node (lf 1423205656265465914) (lf 1008916277358231624) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2023641) (lf 1008911876090232878) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 950373883335802942) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 872488965) (lf 140204310388927) (lf 1153022668803866632) (lf 872488965)) (node (lf 92919941079177) (lf 109964249595950) (lf 8781695117560772362300) (lf 92919941079177)) (node (lf 42336097181701) (lf 8855301930079440338968) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892581) (lf 16107110512) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3195173) (lf 140751447654412) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1080980471888609364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214667) (lf 9297996769550045495326) (lf 5302214667) (lf 5302214667)) (node (lf 128108608430249) (lf 9371873836529263165504) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893319) (lf 3490133) (lf 7231916400593078714404) (lf 10268893319)) (node (lf 1515577) (lf 105562780467246) (lf 1515577) (lf 1515577)) (node (lf 123709085573265) (lf 13691617356) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 936826793389326350) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1581201) (lf 10939924526) (lf 8560172049193664806954) (lf 1581201)) (node (lf 35738356244511) (lf 1135023663994601556) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120967257) (lf 123153356161070) (lf 8120967257) (lf 8120967257)) (node (lf 8121147507) (lf 738665108095467528) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1105927) (lf 1157564759124345024) (lf 9002947931467330224136) (lf 1105927)) (node (lf 128104984289417) (lf 13423370312) (lf 1153035866970128452) (lf 128104984289417)) (node (lf 8412670172895966150788) (lf 8855392002071987912728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 9371810780636921724982) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431691) (lf 3178801) (lf 6494019603950962294798) (lf 113809185431691)) (node (lf 132504104607913) (lf 94568201715736) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027432139) (lf 8855446048566051340318) (lf 14027432139) (lf 14027432139)) (node (lf 1958123) (lf 9298086864632337252424) (lf 1958123) (lf 1958123))) (node (node (lf 84122774184073) (lf 3162467) (lf 1153025969217847332) (lf 84122774184073)) (node (lf 101717040758936) (lf 14228258900) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728595) (lf 1144030865128407124) (lf 1728595) (lf 1728595)) (node (lf 1657386792259289136) (lf 950367284923760682) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1315106069458231330) (lf 138551552508028) (lf 7674692308155511570480) (lf 1315106069458231330)) (node (lf 69823216607263) (lf 9371657641756916432920) (lf 69823216607263) (lf 69823216607263)) (node (lf 680011) (lf 138550679928886) (lf 680011) (lf 680011)) (node (lf 13872496543863466033208) (lf 7674485120582419595272) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 1044925280483049484) (lf 40134926082057)) (node (lf 837764100167843978) (lf 17046683683) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259986953) (lf 8264898036627138740254) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8855337977568157040698) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559497) (lf 3391803) (lf 1153025967741452302) (lf 114910844559497)) (node (lf 837769598262853778) (lf 819742003264143390) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858267791) (lf 1144006672784932904) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175112397) (lf 9372081009808703979598) (lf 16175112397) (lf 16175112397))) (node (node (lf 1269907) (lf 3441009) (lf 7674638259462424887334) (lf 1269907)) (node (lf 138001528627387) (lf 1080966174814896186) (lf 138001528627387) (lf 138001528627387)) (node (lf 1098997070630109380) (lf 864791188308672558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419314353) (lf 140751649767472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 100616656707719) (lf 1134996726496591896) (lf 1153049059767681072) (lf 100616656707719)) (node (lf 35738356228145) (lf 864774695634190360) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321749) (lf 123158187999296) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 1153011673687425032) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529118) (lf 8560081958509419560968) (lf 1597573)) (node (lf 31339370061861) (lf 837761900606865448) (lf 1153052358839484472) (lf 31339370061861)) (node (lf 141300197695665) (lf 7379535382582227583000) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101272273) (lf 13825409102) (lf 15101272273) (lf 15101272273))) (node (node (lf 7379454317793767399558) (lf 3408153) (lf 140750105313292) (lf 7379454317793767399558)) (node (lf 61027123601455) (lf 1080973874818842696) (lf 61027123601455) (lf 61027123601455)) (node (lf 119311039013001) (lf 116558836432926) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227529) (lf 8855337980866691924032) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14295441557) (lf 3424585) (lf 6936723459416915230756) (lf 14295441557)) (node (lf 135802505339063) (lf 1144006673993547816) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192777) (lf 954855488033030184) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 936823494854443016) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546511) (lf 3506557) (lf 6789194546121779052586) (lf 10671546511)) (node (lf 12953559227) (lf 1144024266179592264) (lf 12953559227) (lf 12953559227)) (node (lf 1728663) (lf 1144019866924613678) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316500) (lf 140751649931332) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1409392645) (lf 9445881518900173848766) (lf 8560136001704948105224) (lf 1409392645)) (node (lf 128104984289447) (lf 138549404860462) (lf 7674728344649111994430) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 7822320290746845429784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 17046683768) (lf 1876131) (lf 1876131))) (node (node (lf 1207006482449645572) (lf 3326245) (lf 7674512145478718750734) (lf 1207006482449645572)) (node (lf 62126769446959) (lf 1080987068958376032) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980235) (lf 7822284265248361283614) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 9371900858127027437632) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546503) (lf 3359067) (lf 9002803831672416895012) (lf 10671546503)) (node (lf 66524279136281) (lf 116557896908846) (lf 66524279136281) (lf 66524279136281)) (node (lf 114912724066449) (lf 1409144) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374734) (lf 950352990869733412) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 15100747921) (lf 1179715) (lf 1153049059365027882) (lf 15100747921)) (node (lf 35738356146207) (lf 131951059992688) (lf 35738356146207) (lf 35738356146207)) (node (lf 8120901657) (lf 1144046255204073518) (lf 8120901657) (lf 8120901657)) (node (lf 8523800691) (lf 855758700151930888) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2617368583) (lf 1157563658807279808) (lf 1153055654153191432) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 14228676692) (lf 1153052359644790852) (lf 8560081976655523119240)) (node (lf 98531217785703672605851654) (lf 8855446045267516456984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 8855355989767643299894) (lf 7852564517) (lf 7852564517))) (node (node (lf 927820697673220230) (lf 3326257) (lf 7231916388498450808846) (lf 927820697673220230)) (node (lf 1080961228892078224) (lf 864774701003046936) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1695823) (lf 1134993975838441502) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 9372026963314640552008) (lf 16846282987) (lf 16846282987))) (node (node (lf 14563877013) (lf 3309923) (lf 8560226089090658467876) (lf 14563877013)) (node (lf 34638710399027) (lf 16912613500) (lf 34638710399027) (lf 34638710399027)) (node (lf 1745107) (lf 12482723886) (lf 1745107) (lf 1745107)) (node (lf 16175194289) (lf 1071972721200316458) (lf 16175194289) (lf 16175194289))) (node (node (lf 125905692598437) (lf 10200834072) (lf 7231979457584931782704) (lf 125905692598437)) (node (lf 105015911309471) (lf 7822176175558769311768) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 112162668904506) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 6789068426640514777096) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760605869319544422404) (lf 3293449) (lf 882796790993436684) (lf 79791760605869319544422404)) (node (lf 1053944578863022218) (lf 1135007172595253302) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259970569) (lf 1008900885134966814) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 9371864826031473524794) (lf 7047274535) (lf 7047274535))) (node (node (lf 1812111379) (lf 3277117) (lf 8560226076996030562318) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 918821195066474526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532684431) (lf 112161460944936) (lf 131405532684431) (lf 131405532684431)) (node (lf 16174915757) (lf 1135023662652391508) (lf 16174915757) (lf 16174915757))) (node (node (lf 10671579275) (lf 3195253) (lf 9002839861568947552294) (lf 10671579275)) (node (lf 105015911211163) (lf 900825488254632000) (lf 105015911211163) (lf 105015911211163)) (node (lf 729159) (lf 1135007169977434158) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 936849883133509688) (lf 1990771) (lf 1990771))) (node (node (lf 819747502366670982) (lf 878294296917508126) (lf 1153025970157371442) (lf 819747502366670982)) (node (lf 1441187619047702584) (lf 1143997876691910680) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 139650862661696) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 6936723444023752441864) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597575) (lf 141304358985967) (lf 7674647250169005228040) (lf 1597575)) (node (lf 57728185999397) (lf 1409187) (lf 1153025970828460092) (lf 57728185999397)) (node (lf 1597507) (lf 8855274908481676066840) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 131955623329876) (lf 843877) (lf 843877))) (node (node (lf 1812045835) (lf 3522841) (lf 140750239547404) (lf 1812045835)) (node (lf 61026049810471) (lf 954875282128011340) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 138549069316126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 7822338327135587500096) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2080579607) (lf 3359055) (lf 8560036937906308562980) (lf 2080579607)) (node (lf 135802505322675) (lf 102266125287482) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912858317001) (lf 9298167911833444024360) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361578709332567834670) (lf 140752454746120) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302681) (lf 3441023) (lf 1153019372550635562) (lf 1302681)) (node (lf 16980091067) (lf 1080976070419546188) (lf 16980091067) (lf 16980091067)) (node (lf 2023575) (lf 954876376337989678) (lf 2023575) (lf 2023575)) (node (lf 139104664461525) (lf 140752455336016) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630683653) (lf 141304359002305) (lf 7674701293364533772296) (lf 4630683653)) (node (lf 101716705222821) (lf 12215148598) (lf 8560226103384309628990) (lf 101716705222821)) (node (lf 125908377215173) (lf 918817894920978456) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 7822257256844736544822) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3309863) (lf 7010501416418004992014) (lf 1171471)) (node (lf 1369155862660497448) (lf 131954482544752) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1679437) (lf 9371810767442782191646) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 9298239982621621616704) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1253401) (lf 3318163) (lf 9002839860469435924516) (lf 1253401)) (node (lf 66524279021593) (lf 138548129792046) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709085524113) (lf 1135009372222488634) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 140752454975524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 109964250185800) (lf 7231952435987167510576) (lf 352291)) (node (lf 34638576148511) (lf 1144052853481914492) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272265) (lf 105565330604086) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 140746615259144) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 882783596853706764) (lf 13355786375)) (node (lf 1400875) (lf 16107462768) (lf 1153052360450097232) (lf 1400875)) (node (lf 15503843527) (lf 9372026936926361485336) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 7379562422871689527354) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956873) (lf 3277107) (lf 7674647253467540111374) (lf 9731956873)) (node (lf 11289668611578869858322) (lf 1080947483117223960) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100948774286038799349235726) (lf 837761893560336424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 9371954907919625748556) (lf 15772246187) (lf 15772246187))) (node (node (lf 14563877001) (lf 3228009) (lf 1153049058962374692) (lf 14563877001)) (node (lf 33539064487979) (lf 927841588460765238) (lf 33539064487979) (lf 33539064487979)) (node (lf 1744981) (lf 13825065006) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 950360688256548912) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1026913085091496068) (lf 878301993096364056) (lf 7674728336952530599984) (lf 1026913085091496068)) (node (lf 864796144299327646) (lf 9371702677753190219800) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826971) (lf 131953878499386) (lf 1826971) (lf 1826971)) (node (lf 8389615675) (lf 6493992579054663139336) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 110510650499207) (lf 3244301) (lf 846773490995822604) (lf 110510650499207)) (node (lf 11879686309) (lf 900827140743299136) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877768) (lf 864777994169073694) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 9371900854828492554298) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 3408193) (lf 8781695092272004923406) (lf 12013707411)) (node (lf 34638441930791) (lf 86871083253790) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125265038) (lf 138549740404776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980222125) (lf 1144037459111116896) (lf 16980222125) (lf 16980222125))) (node (node (lf 1269909) (lf 3252619) (lf 8560136018197622521894) (lf 1269909)) (node (lf 7010609527555859234970) (lf 1008911879311720512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778263) (lf 1008908577555300398) (lf 778263) (lf 778263)) (node (lf 16577896691) (lf 140752455139384) (lf 16577896691) (lf 16577896691))) (node (node (lf 1035927981061849222) (lf 13087522846) (lf 1153024871048380472) (lf 1035927981061849222)) (node (lf 106115691421881) (lf 109961363914776) (lf 106115691421881) (lf 106115691421881)) (node (lf 1040479) (lf 138551887888456) (lf 1040479) (lf 1040479)) (node (lf 1711436586065756220) (lf 1153012773199069192) (lf 1711436586065756220) (lf 1711436586065756220)))))))
set_option maxRecDepth 524288 in
private def p35137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108447a8863111e243c4bc810d021e10d421b879901ea03dc2da84c509821dec2ec893d113f0524437c86f113d25f63cc810d25fe25f20efc1c30cc2077a99cd31d209e09bc80a90512672412c3b18f1904de405498e904f266a01247ec804d208e158499c904b0cce4cec10593311ff54cee024804d0aea33e299cc225266f1f2467e53358cce4cce0e181dea6631a0c35c4865814206fc47888f710b62194460888104ca02ec36186c7097e41343a98700889f1094227532f80d21682996c8270e6525ee4b4897aa657199c0e1828303b54ca603181faa64f21f4992c98f11a14c7698e827b26414c8e5a581af1bd14c86335931f8386076a98ec66b0386076c804866b03860a0c81a931d06aa0d7c80f92e10026077a98dd00904de405495c828b2636018c7e7531da01219ac0e181df001e4c6498dd00904de40540e192b9051a07ec344904ca6333eec01680a1037e21a498bc8c110b621ec05952d583864b5298ac98d11714c4e0e1804d0cda077a988c67d0d714bbe3a99050917b218c45e495983864bba435c62d10d62562987c30b207d4c3639e8733104e4142985c70126131b4436985eca60f1b3c3995303a012405495c8289063640fa97ac8b9131a233a979c13b065507860e1866b0f06078400982f290d33eec1b8c0a104c50b5e45d82a9931e230a137c26f045609fc96e426fa5e63f6413f92df204e070c7fd81bd05ae413c3358869207e0bfc97a903503b6078410082430022004c8258fbb0cee09bc15481e91176217c46188db260640249828371203d4c1607c82dea607028413486c30d8e41343ab88110e050aa614d82a9201109be1aa92e1203e0da413752f584fe4bd4804930304fe0b5c827866b038600440f048df90ca237a981c1c326031b5413952d182e60e0a154c2a9054e4b4297ac27f25be409c434903f07d63fec0de829b06b23eec952c0a112170e3413192f711e123b60e181e090d33fec16b904f20a219ac0de827f0386102c3b5880b0e061b0c36786d5209a402433c829f25ea3f3c05282651186217c45d92cf0402076a16bcffb04fe4b7c81382d705fe40fc434904b04861d9c828840b05a9224e97b887a90d309fc96f902705fe40fc0de8677042621a43fd90510cce102c3b587030d861b3c36a904d20120a7c97a8fcf014a4b3c45d885f11860992434c27f25be409c3e4864f25e63f64109867711da1a9c23392a50f3625f4434889312f2218c43f878b1e32242c97e85751a614bf6212804d0cda112a485c4bf25e63f647dd80371216043297dc82710a94a962af8561208e2586212804d0cda1132476c27f25be409c3e4864f25e63f640e1895d10be25dc476879a9217002c05a48ed8ac223b216bc2d71ff523b6823804d25490b5e16b8243209609fc96f90270f9234da16bd2f31fb209fc96f902725b2411c2108655007e158497d904b0f9219dc10992fd0f361fec16b88b910b6242c4ad84370d46129e25f873d0e0d0b5e81382130cee06f425380571f9e0b5c39e86a312c22194476834107d2039416942d781ca0b5a97fc86911254bf6109867712ee217c475895d06821a8c1f4873d05a94bee13f92f9838619840ed52f7931a230297ac0e505b14bce13f92f183860124977c66703c14bb645d898f11b54bae94e8184a5d324fc44152e78b7615ca972c87f25c725fc48752e18f060bd296fc23f25bb070c33381da84df09bc80452db814202ea0ecc1c303b14b660e1804d0cda077296bc97f11610dc63c1837105e94b56335878305ea004c0f052d390c6254c31652d19f9e413405487098db609ca383c7070c621c22967c1bf00ae0a740f540db933a228206cc0d90032036a966c7830f4d2e2e5c592cd0a2614145d44b8ba59a2e442848b8aa59b2e645cf850d17114016029867703d540069668ff120020a3c80252cda59a3fe41448ff2a59b0a6c1439010a597196c35b52c982e24b1e05785eca58b162c2c480a7015617b2961c0a90daa09da960c6cf0e754afe1fd92bd930a261c48052bb8c06186430b88310bce13e248cc97312314ae67fd9015050e4022360cc91193a1a6464d46bf8d8218bc35f52b78ee60b6a95ac6030aae16e42d052b3841e080c7f552b18c06148425984faa52718149494485891e12142d04f658db61cd27b1cf651ec61682957d2a10e614ab61c392ab8fee1fd432544a78cee07b2250c4a70b1a1282954c4250ada19a422752a783864a9633681e0a547209442a52a18db21b5c2f6529f8b86058a94ec16f02e200aa94dc9430d57265449546a98d56187c354417782ee02c294cc99512854a5e25d8500924b181c2d0882b0bd921b643689248aff16142bf8818a52b181422c84b30a3e13ea949c45909fd4a463f98834a51f180c299861ca51b1fcc3c382f4a5173fcc8068213202d1ce636d82768e6f1ce431c8736a51322844ce8894a50f1f041f1528590324a0e454894b13454a063e1864a870309bc13981730dba1b7c2f6437f870217ac1bf47218ce21b1c3904175826605d40ce527f8dce1be4325527d8dd21bec325527b94ca298c3254a3f8f3e290c51f864aa4f316dc19b87cea4ef0ed493852758bf616942f78610a4e7302c6f983331b9949c6094818ca4df16c4306526d80920782935c0ff05e549a60dd81d09f7349a401c80331f7149a6835802f1fcd) (ReplayFast.packedGroup 6 0x1ddc460885b119e0af43a0893c8eef0e3c42f82611e2e40240df81c3145221a480f835506360bbc178801b0c7607fa203c28310bd0e3e42f8f17201209bc2039303203e254c515826f1e2e101c981901f20120be442f81bf071e18a417088d90506216c99d9034871f28ac1378f17080e4c0c80f82f901ea217c0eb82610462412c1169027201206fc1008283206a3eec05082671182231442d886311d223c446e8341071e0b843e487fb0eee242a515c26f202a03d442f8261045a4d0c813485f81ea0984116902704de4054515903f07de217c81a93391a5528ae78b900904de4054692828d145641349778d3492bf25fc4af440784c23c5c804826f202a070c2034a2b84c23c5c804826f202a0a3449ed04d0d121b3c98648db82fa05ec015485f84de405407a8261045a409c1f883891e2e40240e18d2b10be407c1af8d2906fe0f442038d2490bf09bc80a8f172012217c81f82891a49217e1308f17201209bc80a81c31a4a0c6c203c28d051641347e78689072b018c0ff426184de405407a82011e2e40247fd92b904c2091c8258677080e4c3c42d88cf072a41343a082be872b0e54141931c880f3c5c13792b91a4a3c5c80486c7209a0a0c1cacfbb206a3c5c13792b9201206fc80a8395207e0d641f692a4872b3fec1308395127a0c2c2034395a63a03d40ea81d71e2e09bc95c9009037e3fec1008261048e412c33b901f11b6230c42f88bb03d6013c00488c510c623741ca81c3050628ac81a802b06be0b946ab87770efa05ec82783870fda1e8a46dcf1704de4ae45148d2484c33c5c13792b91ff640240df80f50402409c12d8661268a098480f82fd03d222ec42f88c311b628a478b9009037e076c7ec80f905c618a499e4261a68a409c78b826f25723fec80481bf01ea0804130903f05fe07a445d885f11864c74434835926590986130931ca61f06fc45c88c103d6001c1324261a68a409c78b826f25723fec80481bf01ea080480a8261209a1b1c98781eb000e4cfc132530f9e2e402482686c7037e22ec42f88c32679098607a934504de096c78b92b91ff640240df82010cfa098417c81e9117222ec42d885f119e230c4348355127a0be407a81d51e2e09bc95c8201202a070c98c931b1ab2006c15e83d505ea1cf4995426184de3c5c95c9009037e4c3c434934704c24d029a3c1c301ea3c5c13792b9201206fc987886906aa0bbc07f8fd9204e080480a8283206a3eec01b83f105764c9c059487d931e21f2987c0f504de096c8138f172572080480a88c110b6233c987903507e20aea987c1c306da4c3c178534584de409c78b92b9202a188c98e9341267f230442d88cf267e4d0e1f8932ca6833c5c80481bf267b4cf4132533f81ea3c5c13792b904020aec80a533d81423eea98cc3951e2e09bc95c80f5040240540e18a2b1aaa00ac173931b05754c3e320931894533c5c80481bf10d2254e1af932c872b4c74996933d072a409c0108f1704de4ae480481bf0386254c434835506b24c3c177495387124cf47fd80f5072a409c123904b0cee3c5c13792b91452008480481bf0402070c46188c510be218c45d895303d24b3c17c8fcf05de0bcc053863b0c821ddc3fa8783070a413c327862d0d8e4134977930d1ac94cf67fd80f5072a409c123904b0cee4c740eb809b004a3c5c13792b9201206fc10081c3203e0a0c81a835f1aae098c0be92ad118623141c3863b10be218c3f688bb11ba07ac00482e50efa242e3d1904e872b4c7478b826f25723fec8049015072a407c17e8d5512164cb6141903492170e241af83f11aae35641e8837e872b03d498e81d70136008478b826f25723fec80481bf040240540e18395050640d41f8890b05de0bd417c863b03d222e445d885b10be233c461932d04ca1b1c826490ba06a026c78b826f257240240df835512154cee478838c872b03d498e81d701363c5c13792b91ff640240df90150c4619bc33c8265209a230442d88cf265a40d449e933b072a0db46ac83ef207d4cee137901526760fbc98d903ea677356499cc41320a14cb60108f17201203d4100826f202a070c1c483f11ab20af439e932d1aae0bbc17a83590c8240fc1ea8732a65b0094010817d25560e141e883d305e64cae3208732a63b3c5c13792b91a49216642c800ca6370fa48288199104e0f8a78bc27b03864c0413d8f16a6334144936c67d0eb24cb2823c1bd05fa0b8278dc98d119e0aea78bc01112b1217642e800c92ef070c054827b04e524f613790151f9e03cc1488b2a880f101c828488f92fe23d2203c407104e06641f2486587d20d323bdc977131e257221bc4210caa158421b41db838649b207bc4d10bd903d6333932b206a4c748279339266a004c0168fbb009a411c0248fd901ea41443fd902704de40540e1877b0eee1df407b901f207e0bd41f681db06aa09ec1c69009263621923bdd32b206a4c748279339266a004c0168fbb009a411c0248fd901ea41443fd856104de40540e181db04f6402498d81bf10ca223c81f877b203e03e41af810d05ca2234487c98d11b1223e1f6835907191dee99c9335002609ec98d9009204e070c18582ef06aa4c6207ac5610caa409c137901503863c6c78b80f507260e441f68355207e03dc4be80f9203e0c2c17740f783861ddc3be901f06160bca07ac5610caa)) (q (ReplayFast.packedGroup 6 0x9de0e3827684e3071c1384275838e09d2139c1c704e513f630284fc89f3181427c44ff8c0a13fa280c6050a0120e630388389063181c41848358c0e20d27f4c0f51fd10bd60e482f485ef072417b42f383920bca177c1c905dd0bc60e482f0a4d7072493548338c0e20ca41bc607106d0f5e1eb93d0a78f0f549e353878f764e1a78dc1c51e354a3e2df928e82eb18240ba5411808e13520cec6090339503e22d85a0a81b062c2ea84dea817116429584a4a813006c08d526f8b6217ec0a4939724dd227e2d89275113e2532a03c123061115be2ab879f0add50163cf879d26e1500e3f3932c8dc31b849dc535d8c0a11642d0496f91de228a48bc96f122d252633086ba913317ec9ae8949128a252c4c3898911324fb62db833f00de1a7c9f646118bf61842a00c99310014f2e08f93caa7ff180408f818c87eb4af41fa53fd820a15ca3f5c7eb0fd2192a9fdc987122d050e9cb8142a7f316d40a453eda7da05229e0c5ff0fca4f029fbc7d31302266e4ce85ff1336206246ec97f11b94fd69a587d2a6a34d442bd857925094fce303872b106220d43e083dea7e316bc3f283c726a14fbe3da87d2a65b18241ee932c81a7182439580d31062166c9c845658aa215929dfc601277d4fb62c287d2a7d71b3c9dc53e988a611fa4b7c98712dd2286450899d13021f4a433c00d127e219a9cdc60127351c260e38708a7cf047c0a352718c020f3493853398c0e4ce29f2c2291fdd4f8e30083c924e124be4a5892e923f267448f53018cfa1cc20a5c1c72601050e0a5857b02854f8642293aea7bf238c47e53858aae4e129a0c55726814f761598b1892e325cc4b853db840e40322b7c43f0add4a2e8b8822925154f662949292a7971f7c3d893d2a69318049a44993a796264a9ebc3af023e0fdc9a39352a7ab4d5447f53d3878e4a162ff9284a64b16dc992535b8bfe4d6a9e8c609027205e40ce53cf896617b29e6c69908f54e9e2fd85f30fb24e9a992c147264a1f3a9e5c99513054f2608f8896a50b4a140c653c78f824eae303883f27554f162a887930acd4f0e1c583f6a6730f6499c53c18f620ec49ad53bf831a4d1c1fd53bd89e203629a7c5fb0b5e17cc9a752e78aae4b9a477c99511dd238e4ce88e2a777260c3e74931933a24c42c353b98f761efc32553b790261b3c3318704a76b4d9c1fd53b38bae4d7a9d8c78b0f9d4ebe301853d0b7e1872484c7410fa5241e4848906a6cb25241c59364a75b2684491c97312454eae3f38832a75317ec3da87e507824e9e40c93630c214e962d993a38d321f4a9b7c5ff079e4dba306c5ad0a2e18329d0c55b0bd94e7e34186baa73b15742ab811aa72314c427f439987324e429bcc8fd120a26744a588a112924de40c6539ba6ba047c4a6818d1157242445548e5930e23929ccc147272f25149cac98711314e4e3f6839f10254d269a4818ca6cb4d941fb53918fda204a9c7c8fd120a26744a588a1129206342e68610a68b4d144cd497992fe25e29c6c123077e4e329b5c5fb02d6183c4a0899d023e0f0c9b5536da6da22829c6c5b10bf605ac9be818ca71713c439a53898fe21fbc32553878ab61fbc3c448a991524d941fc45738aae15ca9c2c4390add4e0e29284b309a94e062ab856ea6ff252c4a4537da512051a04cc11f26a5025e04b800f01314dee19983fa857b19f432d82bca6f315ec3085377856e47529bac2b707f54dce3ef838b10014dc639187270c954dbe38b881aa6a317fc9a8536d933a25029b5c8a103194d463088941133a22844cd9350912f16ac2a88896a6d349d41fb936792924d964a58904a6c725049b0c99d13354d7e2ff87b9079a20629aec5b10c214d6e40c899b133a23f41fb4115822a0444015535988b212929abd29910014d564ca8992a6a718041d7816b031924ae2a885a50ace4a6c93a48978ace051c4958995112d4d460c6858510314d3e400861125334a644c9534d929622a29a5c949129626229a4c3f7268f22849a2c99d11f9074602081d0a68716ec2b85341887215c299fc33d0b6e052245cc07511722634438533d8d1a1a2c2d0533b8db61cca99cc7f3265b1f0441941038c82191408182f4a64b262444ec94b11394c7648788ac83a7196c35c400583760b7c00281d2a6374c9445743958d060e5298cc6890e6522c605685ec911f223c458530f8daa09c2986c7670cb64c0e34182370d714bbe1aa838ca5771b1c15280a504c93c6e34182372651230e02b829d0376230c0f5861f0c46073c78d904e918706ec45c88bb131a263c45688c3039e188482752b980c21682954c58d0b1e4aea47bc96911ed4a9633e8732a09f029414e8264a03f1d7c20582da9ff706641ef4fd9815209ca7e7c1550235220e49f888301653c6e97b88ac9a4b07243c182f2945707243c382f2922324fc4884a29a62a22b24a9c1bb03a524f6458897f11ea0e42485c45b094923c61048ffa91d319dc35348d9878e323a460c67f0c95100e20182da90d310842b0843490c7072400d82f290bf06ec32b81ce90b70274059477787da0e32203c73d0e010e3e2dd85a0857b1d4435d426f8376194c0e9426180964aa207ac26f202a03d41008f17201206fc130822d204e0e3c203903507e20af481f835910d23c6c46042bd84de405407a8261045a409c203903507e20e3c118904b0402) (ReplayFast.packedGroup 6 0x54269a59274aa0f17bc3075505a6da49d2941d28310394ede3f38405081e4edc41a55038b3e0672a80c3c528fd53fe9c48830a9fb49d4a7dc3bf02d6250406d9416a9f31b7c0578272a9ef05ac1e1818ea9eb05ac1e387e526a11ace35786b30c9553ce33193ab27d620d2a78c83f0fce0e8c40954ef8cc61e9aa76c6cf0c9553ae00892eaa9d31fcc1c1489d913a0522a73d2e50865539619f869b0fa9538e0b28184a9af535c69554e187aa4e24419549782d6525aa6fc4b509a953760ee800f03f5536e219895329b3244c45b54d7835e2c6aa6ac72f0e5a192aa69c6650895119623285a0a9a31c643a554cf8fbe24caa66c669088d532e455898aa9932624a63d37f0c2153163c087a2a9871fcc41c54c18b361292a5fc45909f150362b985710f1610aca0654bd927e4feca0654bb932e4dfc30946e18dda1b82a5cc4ab126552de334844ca6f3114c9bc54b58bde1694288842d289552ce068802aa963199422654af80c607faa56c3d9107152ae9b6860ea9530ba43c454a78cda113aa52c923128d528e2839378a94302fc15880f2a93f0efc0b59416a93b1c5427184e10b0617540c5549b8d9e1c12a01c83d2805526633e8734a92f0f1c9ff546d8f0e49aa9d6c4dd275a205a240c5b50f1615d4215848128da11f2a4ac1f10f861a3aa49c047012152463e083dd1071523e9d88572a90305cc1cf87ed2901523602c8090a9170f6ca44c7f31065521e419883107521c2c0c884e1290b248c45354838fd617b2a40c8130bda198c3698704a8ff1c5c40d547d8b0a1f3aa3dc91f26c21374a3cc5d3102d51de2eb85fea767036c9b09271a76649c2a3ac5b90c3951ce25c872509f151c6392864a86fb0df42f6546f82f20672384c0a90e1151b62c187c9029151ae3f294698f6217fa9fec78b27f9519e95084f509794fbe19b93eea8cb116427d5463885a514aa30c4b709a9517e0918337029151763d893a6926b24d44ae545b808e1122a2cc6630e0504d609d8134a8af4d340c8545590164e12a29c5ef0f2649d494dd29b0ac551469b18610a89f159435589430c2121ae43582ba925b10b42b284c7123a24b2a26c1e304ad512e2b286ab1286183a436c86d12e95126099802aa88f1ec43ec85fea88b16c430a5443816200aaa20c66908954eee25984f88f571c6427147a58f5618cc3d248978b561e4c2fb8567112e1aac2c293baa87f1f941df9284a87b12ac26f543b8ca649a2a1cc60f2536159aa1bc68903fd50d69508734a8670d8c49954318fce20d249bc867126d508641e9420a85f20f499c542d88de24c2a15c65f08954bce0f792f2a81b50343e554298f1649e29e5c93f2796501421594278f1615d2a12c8572671508e42c888c91af1e4c93c486b90d6235a953c04d254d4fce9ca93f2a8431f04a0fc7e7106550769a58614a81b160423d54058d321f529f9c9450c294fc606d89410c294f2e9fd893f0d3211ec2c087d2a7531cac9c8c7e710614e3ea028830a6f312ac26e536b8096112a987c4b309f54c1626785eca5671f649b7504f801a21fa802c8b525d202f251fc031020e01d442ec85d10e5267622c849c932b010c0238570931f04ec02fc05f0b4104d609a802a931b17f4a0640d381a64fca4c3c5fb271d26162fd937892ff1e7451f4381838e0e024b9c16b279525ae0b593f092d316c49b5492b8bde24aa4b3c5af27512596302939083a319640e84957838a4c3a4aac1c7261d25460de904e929f0834959494b83824c1240cc21520090dc60df8370831f18040c741e7837a079a30ac5fb0c290b8e0e082e285c3070417042e583820b9216fc1c105bd07ae0de81ea83d306f40f44265837e0992131c1bf04c5099e0df826684d306fc1344433884210ca21ac421086910c62108430839f06ec0e744df8bfa137a2b3c5510acd158e2a885628c2717ec30945ff8bfe20620c9c6010325062e300818a832318040c8481b8bfe206a40bc5ff102d13962fe84e489c717f427144dd8bfa1372270c5fd09c107360dd81cc90c3252c430400d92fe003243ac97f10e924d64c7893490bb263c42e490d931e2432479c98f11e522be4c788ae923b25cc48e4587930e161a49fc987130924564ca89149237265448d46cd933a1b32499c99d1265232e4ce88ca91f723ec4b5493b91f62592494c8fb1251244e47d8912924f24fc493488b927e222a43bc93f10ed22464b488909273263449c4457931a115a42cc98d10b1221e4c688868d9b259c366462d92aa18b249cc94f0c5924de4ab862c926b254431645d992761762499c9370bb1245649c85d88b0f24cc2c34861926a161a22bc91508ad0036430800ca8371ec49e9c7e502d64f4aa0cc67703db06f40f6460d8bf61832a0bc129031b18040c654158b62183e2fd860ea70b16ec9c2481d8bfe207293cc7b524f149de3009276a687155c9a14437807e10da1cac1c507294aee0df92ba9fb3071c7ec5329838a4ca2961c1c72585504e33592cca5c3072497053d18d123d92948c60725214a5e3029296a51b07249464739838e1ce2223c425088d1136212844c8f13156c3c441dd838607720fec1c503f907fe0e281fe8c3b180c30e41fb838a07ea0fcc1c503f107de0e281f68aeb155c2ba45718aae15c225ec4290979112621284488897109422544fb8c0a13ea232c42708c9))) (q (q (ReplayFast.packedGroup 6 0x103c1d483c910661fcc6ab42cd8a460b321ccc3990fa306bc5ab4399873206cc386845106861ac43d7c1af16b11ac609487b50b5e0f34a938423a76618421ffc3c91ad50e661a18129083206cc38684510b5e04241ff85f1073218443588944881f00c49ff81910ba205a40b380510b0e04342119422873306cc38685f10686106422885af068e27644ee83992a162fea1ffc1090686106422881b30e1a0d1c19783ff13b2277460083990de62fec60487b50b5e527c9a088a517fe24fc9d8938487ff0d0c09484510f6a10640d9870d0b5e042419783ff2682103c35888a5128a18442e693e31aba2904a888dd48d630cbc49f8a6724f2163c3c5954e881f0cbc1df949f0f5e22942c7893f2852553a1ffc41907fe382452f8a610dfe103a1ffc6f308320ffc16781b30e1a1f9c084845106861ed42d7832f14a2294c1cc8dd7271a0efca4f8105114a24fca2686910d621f44a0e878b2aa55136a2692fd096215d21ffc7e7021216ec2b786f314a2294ca0e83ff0962204aa0ec7e7275620d439193b886870d0c4ad4a67927e4e5453353418b5e145ca0e93a2948316ec9c293410f1604145204307837a0704183548f92e21d2aa36cdd10f624e9c1e78d54a7fb17cc307538f91220432938c1c9038e0dfc5224a6b8b6e051a533c5b724f24ff40a34a418f6a549251ec783113f198c3d1488f8f4619a42b847af8f6a16dca4f816b114a4df449f8105291d1c360d78b508dc312ec01546ad8b764d02264c6d3097912c63f386e1271d115e1c2946d06fd04260d981091c3a0d0c6e48e29111e38ac0d187a5080a106464c879324920f246b14109821211460d78b54859b1cac259877509f21ab4358859b29fd042651e888f065e54243d783431b9e048c3da8a6714d617bc2a884510b6217ec100956524ea227c3c787951282250c4a2806d123e24c448d893f272a01549f793a3028e1a4c6ff81090ac22d5c03a8a3f059a21c449c845709621c3428784e1017e0274a8f84c91c1928f63d7950906861e4cab2895b835e2d0a3d9c5b10c21114622887af835e2d3a2e7c5110be616c42fd926f08de11dc49885cf098d1146a8485b106860cbc10085ef24ea250c4a286ab26aa24fc228879311ae1f3c2b187d5147a29042c287af0f66256c238847724dd256e32886a512b624e43ee87fc88a349d44a2893f12824d8406d85512a1216c42fd888f06860cbc6e78e310f6a048c9f789312ada11442c781a3193e527c9388de31c7255a63f983d3108620ca228c4510d2217bcab48dff08da55aaab6ce310bde55b46ff854116ad55b6281956b88de49baab4c4a500da227aab1c6a5127622daa84c88f03660d1c1a1832f1816301c6028bf9181a12543da87932a121f3aa8ad3e317d553f628185070a22300c5ff872b0d6a1dd2447c3470366223c1a18bf9180e54545fd81a3178653f460249678fca266a447c1b3068e0d0c4b395150346377420294ef111d259e1a189671b9a3884a8a81a31bc253f464e5505aa0a505a4b3c34312ce371cab1878b0346325c93c898101b65454a4f8ddaaac7068c4b38c9712ce0d0c6e381232a2a53c46ed941b1c49259e1a185ef2ac61e2c4b39515034653c46de8c8b12d637424b3d5630f1653c44b3556788c2034427d4967aace17bc4b392751282036c9b092712a2a068c6465567aa2a068c6f294fd1941558eab19565aa1249e2a26c123272a23940a4830900da5132ab1c5ef068654540d18dbd191625ac0b58dd129de0ea4a8293feaac31a44a26555f8ca649a451481eaaa7f022ca9f54d9a9b210caa8ac397080a10640b987ed2a29557643b8962aab713c42a4555989561382aabc78b26495556091811f1915512609b9448aa9f1f9caa7555387fe204a772cee50e3236aaaa8c70b1061553e40983ff275555363ef8802aa971904382554982de12f42f65517818a359a0c9d5170325551e0b583bf26fb04a49be9416aa8b1a6460447f18fe220e2aa1d2d710fd55069618284aa7f1ad42a084a0aa7b1e4c70e540981f604f26b6c00f28110f2e024866b11d90f06a9e83c107960f3c1e28ca2879731ec1e38d6c87830f2c1e083cd18f954f66e88d6b07970f241de83cb196154ee0088021023553bea7893ab0efe53ba9e4c5ef2791223e64c816b111d12562d78494aa73047c9be93feaa6f012c2274c198e2a3062626c5cb0c2112562d485b71899122624a84890b4154d6340867f0b4150fe2f7856698a331442d88ef0911f32647168ddd1c523724603811f0f6250fa1c9c88f0725266e4cd860eaa67048c0a3553181fe046aa97c7cf2a5b4d2c307552b8b6e24fc9ca87d30b0a051a3c2c7f32a3a20cc3c2926aaa531e0c9354263814a0a2c13155278b9a172c942426d84da192aa92c12326490aa615488d0aa47116429484a4aa430ed4094898707ed547e29b80f2aa3b05cca744441888204649a154f3a5ee09924cdc99b1281521e25580c5290d4ede3c987cea5070f3c38b928327fd0e663f383d329e60e62207c7e7080a103c9db93ab10261b9c33193b8925b4d5445145a78b4e24b2a8dc0a9005554663b6861caa2f52142715515a7260e0c966c66325994ece9d98940aa27148c27e5511a9e20e8c41f87e70cc6181c0b983d325220e149d586cf038e16549dc950f885217b2a86c343059e1072a85d4fb0c21) (ReplayFast.packedGroup 6 0x267606784bb09f514a6294899c900b15b422646d78cfa1b5c32547ff8ffe172c4024b19964a031458c56018b96175c9cd55ff90aa204a51cc00f0022037251bca371472192aa6ec68304561984a6e55fd8392071c1c3557980ae55e240cc1bd103157ee1fd9345103957e64c383faabef17c4a7a55f584a6336aaf9c0e501b157c618983e4abdf1a0c0fc55d78072575aaf6c683062607e2af5c16b27fd57a63308249008a0772ae9c23d2ba5579e45a92e910b5579645a887700e1578e03a95e190ee22d2aefc76b05a9577630386030ed6214a0fec68903f9576e47a88dd05c1576601c809d2baf56dc4a955d58076216a7bfcf7f1f19574e341805d03f939ae3048cb11cd60f3c1e28ca69cd7181c3048cbf078639aa98ec2df263a254a6d1c7151b453bb638e8eecaba31a240fc54f38d8e0a7ca7955cd80c607da658ccb10c0e1824ae68d852b9f0eec63e55cd8c0e18241d783b119111c8626d8720ab9701740fd55c980ba07daae3c05d0d0607eaaddc6050c0e571467786050c0e56eaae2c7170e2a338aae1c6050c0e3484674cce90e3a344aaddc7192b7557060288074ab7f4b5cac755bd88ce150aa19c361286556ee38b8d14ab73243c17055b7910622d27bfcf7f07e23dc2adac6070c1235e463f83c71b2d56ce029959cab6308d4ad7c05d2b5b1a240fd55ab8c0e18241f14cb18c0e18241dc83b7075a32c2ad4c05303d9569e30286070e6d56963638264aac7194c3a086712ac6073aad1c7410ce21a92ad0c0570556567297ac00725e9567e45e81eaab3b19e40f5559b8e7a55c2accc6eb0c95565e96782d7257556560548738aa0f1694a8354ab8be252aaac9c6050c0e1cf439b55918d124ca2ac7c03903990c0e054806301b90c0618185850601563610d82212019562e01d843325ca02d2ac4c03324d1561e034806309f5561636a82791fb156063389580ab07028415455818ca6558cabf538b8d9e1a243aa938aaaff00e493442a98d8e0a3415f82a904c955ee02b957aaafb0afc99380b6aaf719dcabcc291057e4bd697a81eaaaef01d4abac91310f155ce050828704c93b6e38e881a9543114c28584de953f2a8454f802a9d9b167c41888330d120c8c0ff4ec99d9a3b242858eda8203040418e82f29d8b145428785171d893b3628385111d9955c63678700a757038c2a6414f80b6053c9d547298e52117c27c556f8926197c023844caadb16b4285860e81fb03f4053802aa7fb16b49fe556b8b5a1852a3dc5ad08a6142c38e861528f62502ab2cc25270a309aa80c7e52a01554e0318342a6db15dc2c1860f26da0632a5ec5b30d3252f240bc50f0e2a553c40b85790b02183ca5284dcaa9f26844d1892326fe13742bb860eaa5b011c32f84930895549e36a866704f61c1296ec27b25b9549608b8570aa4709dc142550baa1644f488f82111fd5542ea858205043a3ff2a85d029040e45d2a47c5af291e1852a77c971128d523ea478946a873119c35b53eba7d6086c10782271fb54fae9f5822104123fca9f5d50b1fbd4eae0218094a4e308240e74aa98b5e1454a9741d38ea2074a0cac195014e0352513cab90d322a5250ac01d003e4ee24bfc17f0bd920fe96b8952906b0d7c8d543a3874620d454b8515152120d628b851115490e8e55b8a950a1a2aa2161c5a52871079641f87e7106a0e8c367881329de4eac3df85950b1e4f1c30381a32a464fac4bf8a1f24e227f437a83bf03ca10740d582cc83cb297c53181c50586289c0e98a1503ca1a6c8c25523885210942f6817f0ae1547e290861c869f04241a753eba756163c41f87e7106a53bca8f93ea859b0b341a7541d877e5072a8fc79f0cca4e02a8ad52d0fa5542e10a9112a7eb16bc34d93f50c21542612081d8a9fb355419b8beaa95f1a24a57544d8b5e1842270c4e10b92183aa14c1050d59508e41a88370f7e4e22a0ec3bd18f14e3635a952294df17c43074a518be2145430742cd859a068c49ac1af15d9114649a86a487ff01240268570873318f43218734868f18c439a434383fe1efc3448838859b06cc38685fb0212157c19784510b5e0d0c3da8129073217cc16683470d6218445378941128a036c9ca8a6b02920ffc2074347859a06cc386845106860d1c3bac6b1181d0b3616683470eea30240d9870d073217cc22883430f6a16bc084832f0c224d044a08943128a2ffc06d891b127e16ec3e7878b270a300428a95150baa131c21593808eeb1064084855f03661c342fd84510b5e0d0c3da8129065e0e642f98611128a4e540a4894101b6238c1838a6b081e0ea4166949f14ce163c2dd88330fe6377c9a08dd4859b06cc38683990be611441a184190b5e04242af8347065e0b3c16687750c1e2944197845103661c341cc85af068617cc1a381090abe106416782cd0eea183c4a080db0252527c5fd83d30fe620d43958beb18060f2406281908eeb1dd4a7e8c008eeb140c09487b50b5e17ec3088941128a036c471893f272a0c1c3e98a6b02921a44207877507921cac6ae85071abd0b362d7938d059a294430842cd93b227741668c030a162ffc56993b3887254fa9c6c1290f6a16bc2fd860f128a24fc3e7878b270a29444ec89dd17fe0b3460184530b0e3e6c29d8ad294a31ed4094894111c60c1c4a2939501b616bc2fd855f14ce29ac0a4949f0b1e)) (q (ReplayFast.packedGroup 6 0x11641c745cf911e15ca2aac3c31ac5154e1e18db2831324d40c4967f087e3e6c0d785af066e59944a2939527ce517c018893f24f21e2c9f7864f0f6a04a44a080db0be2108c2fd85cf11ae11bc49885510aa615544be48d7a93e235c73896871db1235ea788b948b9f59944a2893f27de0cdc3da81291282036ca4f8943123617c42d7842311ae299c2c785cf1baa55a47004f9bacca251449f92790f164b9c0d785af2cca251449f92791282036ca4f85f10846235c3c58f9b1c725a1c6f24f9b8f1653c45ab48d7927e235c5a74ad587a64a424adc5f10c2122662d785f10c22250406d949f15a9062649a8189087f06bc5694189835e59fc4ad96651282036c4a1843f0be206247cd969d072e0f445a48899160e5a6c5ab4f9b823e53f45a2941b16b10626b3985f10bf612fc1ea88430f8220cc41b87d70e56151406c8f9b248643f40c4891509562d32b39c511169153f6b4985af16b253863d89249a4924e9a572d4fd1ba110fe49a81af087d25ae1e3968a887f17c45a18ae525ce4d0c212843f2ce65a04a7085f112d553863fd87a329c216bc308894126c2303ca7a9447079e2fb2b40d6651282036cb4e96651282036c3c587fb0f465384b3c966512864d542f89698acf33794af583c31ad553863de86490c76210ca705673872e3ea60b9818495cb2d0c7d496732cf25a024b5cad515c625ac9e38ae4ad0317c46068bfb278e25ac607567995c60f440b983972d0e1fb41c186ed05d21e9ab39d67917f659cc6025679ad26303cb408c049f5359944a080db16863ea4b3c969dad3a525c5a2569d96b24f1c5ab569b908e5432b3cd66512824d84b4b87b12cce49261e78b2aa20b25049b087b12cce0f3c6b44fa9acca250406d969b1f521e4c6ed95eb078635827d4c7fb0f4a59944a193550be23ea4b4c8b589f5359944a189410be217ec1ea88430f823ea49248833106e1f5c39580d9220a535c0c482c92cf224cc8f984ab052a367ab4dd6952cca250c9aa85f12d2e5a663ec87fcad2f5a4c5ac56958f262d3ab49c843267153f62d787b12cce1f3c1e794fcad231e4c6e346e58dca192ab47c60710860f4c3f992912cea17b4b46c7230e5612f2b45c7b128d2511cb3387e5184151ae1e3946aa7630cbc9d8568987a65222b43c84727255a1642183d308395a0e9b6847aad031f642d785f10c2259e44a1567facbe37c2b3ec6652a6d59ee22c899cacf34d542fc87930ff94a6e288842d2536183ab3bc4fd0a0211642a656758c0e1fcc96383849c3f1e4c70f56738bf216bc308879312864d542fc87df0ff959c619b93e6acdf01740ff566da5fa15d2b35c5111721570e2de95c2acd316dc0a487d300da1a4412d5667ac0217fab32c5f10f65259e1e38966acc74f9cb30d3970f65597e0d78b529327264c2bc565d867a2ffa9e9c11f27a5596e1c593d690db1c64b2c886d0e9557ee15b87b10e2e0ee4afd56598e3255629ead3d507f1595e007801101a959562df852726b155464808903127e25c43e7874b0f5a5542b29d48509bd4f7e9ef8304ac97036c9b0964aa6fb0eec9a485d726b54d7e091814726fa22542eb936126bd59460b583af277d593e17a832cac9b044c08c802aac970eecb24d4690bae4ffab23c3af023e57ac944933eac8b036c9b0818f0bae51a2b21c5b7067a1f4ab20c83d283d4eb625584532759393e3da87b11c9d58fe6fa87931bd958f6499896caa9300842ae9548ac7754942de94412b8541f683e84c3238158e6097806aac6f482484684c3241d533e0b884bb01612e9e0e481c50651237e2ca855b05ea0ca23eac45d00d51f361dd83b1191918b628a8509174d01ee46f862c80f301e4000807a8af31f342bc87d4940705aca674a019402280c0155603875e0ed45ad55c3822e15caa32c52b28c94eb63d887e50e2a4eb2addc7c10f760bcaab1c21b2ac555ee107957aaa9b17e4aa654638b5a518aa72c5b729c94e8e2d693a2a80b16b4a0255b58daa580a764d5bb2b8539ae73595b49d8b3b1476456358cba4c42ac6c21f2b190b0e2f782c2a4e3194c9384c51892a3142a29c5a528a54fbe2db93eea8bf16dca2f48058cd220120e9c67d03a53b360338eccaa130114a8441d1837607424abc27912ad512e2d285ef289558ce2dc85708adf16ec2b756318fca0ec4a344909912a4e5443793611202262c40e890907f54d463ec83bb26a158be454818e8dc313fc27e84610dc158b63068517128e25c43a7438f8aae0e3a26ec50b08a61372b15c5ed28cf02aca33561b884a191c31a961aac5312ac55056218716553248bc06f122d29b621284270c7a18d42dd962094af295c3c98a6cac4f1094214853b09a958962dc9380ac471094213863d0c6a16fc29f9621893a127c04586b8ac3f1e4c932561d884a191c31a85bd2c371e8c9c0527b8c6a191c321863d24f5586629b84d4ac2f09040ee4aa98be22aa2513ca27156d582e2f7899aac131504b05494fa7d658244a7911f04323ff2b0ac58503190dde1bb85ecac27181c2ac84272c0f1f04b03561188521564b07c1730fda17b2a92c5bd2a4958363f38607085215640b685ec923b24744a3560b884a109c04485c3093d58269f590172266081c8b8560782621682b02c1390655580e13c8704954f2a9c54e842d15694fa619e8a6a922f14349f489170e9d) (q (ReplayFast.packedGroup 6 0x4384a4382b71655521eaa883faa1c32ceca438ba89efb0e6c0c244b1894e5b74484883d27261fcc1cf81732bfa180cb08942f2d9a12fc870873d2dfa06c441e86630dd24ee4b2083a910621e2c19e85b70c0612fc1a68b2b1efa0adc2f683fb09625544b4e85032c6d438625396dd12124384b6656fd907a4e4c3f986630c061c14a4086cf0b2a20c2870d42f21c15bce34c93eead7b1b6c96382730aae54ec0c244a7ad9a0cf4b6e8173023e5bcc253839b03622cac1db82b707f624049ca96bcad2b5a545ab56fb83622d22b7cc30f0b415bd63c98d60ade72424b6696f321c30d34b61833d030e2104b6c81b12dea5b9406290e0adef16e42b956f5adb206c45a656f392125bccb6e4e1f9c3e38c2b79d33910825b0e0d88b5292135bd4b6e96c3073e5b3419e8173023e16dcb7987b107762424b5e56f5ad865b34b6e96f328ee1e2c9c981b1108a2d4ab61d6c32d995bce0d88b58ad8706c45ab8b5913665b0ab78c3b71ad55bbe19b8dbeaddb5bb46fb44b1907a12c4a3a84e90a8d5bb6b2496eb879e3562b5bc7eb2d6d5b76b6e81b116895b9e3d8937cadbb5b34b7396dcadd31e2ca6556e7823e0cf4b2882b72dcb06c459556ddadba06c458d86f516a55b8e332865b0939438606c90e0adc321f443956ddadba5b7e0d88b56a8ef0cf42db87b1077651da6c2c3bb076e3612b6ed6cd03625b6e19e965b16895b66420872b0a5a5b5e954861cadab1f044184915922a228ab69c3c31b2d5b4638c8d8cad9f21049d756cd83622d1ab65cdd32d9357acb63cdd32d830f0c6ac52c7a58e0e02b5dc7b5066a1f3a45cc33d127e4e5447293ef24f24fa499f830506121df407c96ba9033206402988b89b5b21dc03a4d1b9a3636b415c8ce69a370acc15b8d1aad770b9497688189b931e4c4004a5987765aea501c5e9030915566038a59140615546e481732d82358c3da831f1bde047cb6396bdad7a4fa2b63c3b5112a4e5406d88e312020644184829107f55b061cd8d32ad7f20ec258939294b3301c2aa8173063e16dc6f7833d14b20e7cb5f96ad1c4e047c6b183b7056e5b041fd56bf8aaa0e7c18f8def067a047c2db81731c5a0eecb2488952d7d296618f8def14b238acb618e2d2d8b0f643e0933929861d4c42b56c3867a047c2db86010f620eec3ec85ff2c92267c4d18981112a4d343e7933f028e1e4c20756c192024e54b5fc1472d7b04140c256bb876e36cab24c0db26c25922b56c83b267115566ee85552d5a0c7c0b58def180e0cf408f93bf1a661bd4b5cce27056e358ab2cc509018a5962b5bc8130f3a49f2b5ac1710bd95ace04584a4ad5b0c7cb564f9b8e563e6ab58c5eb03095abe1e18d8eacf304d4b3c56ad9bde38ac6038ddd2d570cf4b2d56a98bc21402b53c1ff08be1a2428054e18c5e538235bc6350c7a1adab52c7931c491c1e13c8706ad47016406a56a1a6c22072a53c04d294d5a7e224844725fa011c32f825c8bb3161c2ec569d8cca111ab4dc3371b9d5a663d887e5078e4fdab4bc049266551de3e7898101b64d84a3b93fead1f03fc17a568b8f861ef493e56878e824832033c1f703f2019c99e54418b7215cca209632ad0302bc13b567988ba0e3aaa5c6332a9559b67648fa6a99749e4a65949eabef54f433285ed0fee1c02a15c48b2855076e33681daaa9f16a49e2554782e61fcc1c2553d8cca1b4c380550daa3a59d40e4802aa9fb1b5438054e18c721c02a59c6d504ed51b6024811a8f031e043fc53d395ca227a9afc7810ff218c4a62532580b2023a320c6310c821e82944c27f0e0d280e5018c06a20b0954b37825c863f06cc386431d863e0c742d04f01a392485c3a092149da3162c2f64ae58c6619043804a03866e372244cc6011405211e2d485b31da11e1625585070e3a553c40e42cf88ba12920c4c1892cfe0b3c423878503120b3c42381af020a2b9444c4e858a0e29ba3c2c10515ca0be43c2877495cb04a4b328337272e29aa423cc072cfe0624167884702521ed408285b7066e2b9478091051d093c0617c87849d0b4f4c7804785872e210c1e9878495cb0b3c19b85b72cfe062442381051d0a44145724e85866e04a43da8a6b264a22543c580db29e2527c7414ae5866e04a4742949f251229aa423cc07020a12fc4238ae502e60e5c19b85b72a7a155cb478e2d220b0f349af4ae58f6a0cdc0949324908f041419b85b72a8e3772167d67f03120b3c38643d1abee2fea167c2cf087d0e8606794b2859f59944a0894526c224fc1d082cf07a2373cb4395110f162b921e8c5af020a59944a2939527ce0cfc1cb83d1035e59944a093612d2e1ec4b3383cf220a211ca868cdca20b59948829696859f0e842d781052cca25149ca93e7067e0cbca7083970b5e33c4167968528d95386a7e81af0b5e5382a7ec1af2d2d0e862d781052cca25149ca93e7067e0cbc4a080db023e53f41d09569a83636f21d0cdbd19e23744af582cf10860ea469383a1083953f6b32811f12824d84a7e87b12cce506c1e78d56a9fb16bc0829665128a4e549f3833f29fa210c1ea81832a1a06bc58354fdacca250406d9678a7a74c943c596869aff19ac99945538aa60f1c1e78d7e8aa7154c74245558aaa37727cdc53109f9235e973966c8cf7198c3d0407b860a0c24172867b00f506260c4870c911f1ec49e945fb8c0a) (ReplayFast.packedGroup 6 0x527c58fc51529552c76be081af10d61f749e38b73174617c428a8969167d21ae5b78bb9278e53c4b748b628fbb06bc3ee886b163e53c43c586ff29962c7258fc5af163e53ec5b2486b8fba06bc2d793c710d62c7a5d7c33f27e92c7e93a86152f3a2ebc281850f172a2eb4259976c90d74f1c0b5894101b64ffc1e18b3e8fbb06bc5b986ff163d1a560c48b9e8d270f543e085150b5e5cd44a38971128a24fc4a193551282036c2f9811f07d253943fe85d70fae1f74b0087db031620e438587470e961a4c34a829510d55f06be197c0af8b4e5449f8b07169e4fb49c28b48af8716bcb9a894101b657ac1e181af16555f060d78b44af7f50440c257bd87864e6abddc4b30a3e52fabdcc6050e525edaaa8c6ef2aa151ce29184b30e52181422c94730dde5ede32592ab27415ed62e6860e89c3229c06d892312821382bd9d3932c2257f437a97b30dda18ec2ad8783258e4ab2bd9c8130dda1e9aa71c5630ace10ac0828a03940613525f6c10529c5259e2d787b1103a259c38b8becaf63292c526929caf5f1a646f857a78a2e5e9a8c5d04b22ae081c8c55281826216f422185a10f7a4a02b68c6992c5955967598ea70d325b443a34d918e3a3642554c45f0b411e162f8878493c71e2c55449e193c2278c25f8c252aca5eac3c597a30f9d5b76b6e8812a83703145f74eb79d6e3acc3d892831b19398e757941b1cc5034e3f380d2af5b5bac6fb57ab8a6e022c9c284390f3a1284357927eaf533a74a0d8e5e9b0f397c1e18d86950f589c54357a78a163aaabd2c1732bf93a7e9f39395128a5df493a8e9e9d8330bc760888f1ccd5e8e5fe833f19e552b63e094ac900b012c40257a183de01aabbed6650aa9308ebbe8c22af3f250406d93531bc921761d7816b13ae276c10085172ad625044a280db27f64d4c0c78583024e049423f847b17d600d4060885d00e1598628b9660af3b145c30a4c4d8f9e26264c08c4d13115e6e70794b51c491dd6b258774acc32504ab554c9aa724f9c2e696609a1f155468754c7a98e24129fbc7b127ee1f4c2e594c8a7ef1ec49fb41d980920762bccc33b067a2f4abcac5af2f295e5e09483b503215e5647e8905189b4d849bf8c4caf27155470357919bbe5dd46ab578f85660feabc6cd552eea372abc5c5cd298d5e266ab8ddb1bbe49d49b39774af0f53bc3a657858f3a52a2bc1c20d2b650fd615c869b07e91dd63ba8bf8af03036c9a9577fac9a4b9abbec94126c258c460747d583de1f52bbdc69b05721d32bbcc1c9038e0dfa227c665089d5dde0248d7eaebb49dcbae88a4aeeb0edc9ba57738fbe17dc9aa87fc986b197c35c44b1896230d2b33c6650cc64e02987c525261d4dc63d883cf2ccd39e628380c52ab139be3e083d91cdd36269f18d889cdf4dc4a614e6d9cda145c2858e789cdb39b42878e6ea82317a4a08929c8f57114c3d557718bd24a7422284d4aedf14dcbb6c43909a95b2e4a080db2d954ae603292b8a73717cc9cd576b8ede215abb4d32f0651598e2f99662aecf3984a0d8ea492df25bc1b553b78b524eda626cc4d28d15d9626d8c4aa96352c426a5763967e0adc5dc5271a4e228a4a0c53bf876a04a49df4799856e0ae4676477b8f321dec3524c15875e05ac93b95eb18295d862fb975f8f264dca976d75b0b5e5cd44a68907128a24fc4a088e301b61ed419a83b50252239cb9e927706121f4c1fd81910f1a059c02b8677041e0a4417292ed03d55d7608f87b5076a22e2badc5af2eb35cd471fc94326aa17ccb104e3d9c7e1ab471e97578a2e4f2abaac1052a555d4e05f818eaea319644a9574f80c60352454c8a903194de63eb88028a0b14149bc4adf87f22b4656882b715bd592e2d783bb0f62047cb2596012e732504b9c9284ae9b16bcb9a574b88725492ba4c5930bd90fd61fa8578ae8f10e4356946108815d162fb9372ae873034ba0c33d2a714f5e19e93d6ae7f0314701573b856e2d4ab3cc1730bd9110622096792c99239e3da8129060a239c9bf934d2e755cf6b5d89811312036c9bf973ba4ee5ce62e68610a98b198ca6257378dee0e9ab9ac5f30c2154be2d7952eae1f4ce4b8788569aef0edc1da8d76ae67093435f5731876e0adc9df547d8af651f2b97c3af2e5b0edc6c1572b8f6a0cd41da812906121f4c1fd957b03215ca61db8d54ae4f1f649ad56f187765bc2b92cc0d0132378ab91c3352e430cf45fc571f866a0cf460a56a5a1c25a92a1ec50728795c762d783352a415c06395970c8aab15540d69700ae370ebc1da8dbcae2f10b4b8b571987162d12b8bc5a90bea158ab8ad6cd0bd95c4e08b8184a71b02349c6540f8f86503ab88c5bd2c7626540b1570f90a21d74b86c7c107b2530ab85c5bd022e58ec4ca970982620d140b140d39076034aa86c3d925e65432b83ce1d0f2638aab82c131011a0d1494f570382e60e7c0c257018aaa5bfe0d48b50921316cc2fa842d0ac61f2423d4555863e24242aa56fd917a21fab6ec78b0f955b3e2df85270c394afe95f87ce97ef0eec5fb56cd8fe659d41c296378dbe12f2aa8d2ab0bd9521e06d9276a1c30eeca234bf7876e2fda484c4a703622b4a258d447079e2fba253c603097e5b740b996cd12121fcc25881b10b7e5b3c253839f2c2220f4b7e95fd272618743c586630dd2140c29393b92c820ea419e811f0b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x49e45fe48e78b5e2284472c1052ce22ff2450c6ad1bcd1dee34c93ef17f9062e0c581891be1171e19a85af02520ed44c383fb2e3a4bb43da97750572171c30886150b9a1d1445092768b8f1ed40948941128a036c471893f293e064418487d30722015c33b959f11e911b62d7973d066a0ed4473877d0252261c1fd92ed0f6a1804520861124ea18542e685c724ee229449f88e50b0e1f4c184846d0c9e19d4107877a948325044a280db11c624fcb9549e3af3a3a6a3e8c6b309410f4e0c58189168606a41e981051b7e372c3e889e3128a4e5444c8bf88fa32d0c0d48bf90312062c5a181a907a604146df8dcb2e4216bc3ee889929924e541db89450c2a143c6e0890d1ae50f4e0c48b4303520d340c5860b1b7e5c843e88dcb07a61bfc56a43d394ee1bfc356855f2e4216bc52083d31b9e2514b558e3c94ef05cc7be47d19b7e5c841a6860b1b9629dc4f187d115aa5c0c6de4ad590ae1e94237921894ef1ab45fc833d0fba34f2520d7352f3a39424f1c5af0c2249d42e68c13023e0cf4b988d749133047c9f447d19282036c1d795eb17c515f63ef84818be65cd494c880288df5a446e7418b8de606240c5846f035230345fe92ed17f111be5ab82c9067f4bb45a142c983122d1a0c5c1890c16061c09f81b9067e1ed46e7833f0f6a0b244b5810503165aac6de418b8b5e5cd44a187b50316120219fc2c90a761cf42d7833f2d3637d46e783b52e3a53241c4810508de061493a85e914ee5dbc711433f823e12fc2d786012e6a0cfc4a08945127e4e542be96ab25da36f22bed6ef1b7e37b452089e28903392471d87932ee5062e35685af2e6a25149ca93fb127e250c9aa894101b617cc3da857d0a76047c7278e431c764fb40b587df1132340c0c584a905a202fc0798f9b00da391c3fe850b090111be09f8941128a036c9ca846f17da1f4253bc13f2e3e047c2d781650dee11bc45280db127e4e544a087d30292185423c8d4488df49dc60a8e408593589c29d811f0b5e05cc16487b508de5a6c7268d77130e53241fb8843820a13661c4818488df14ecb1382c90f6a05cc2d7973512d625340828907030a0e246df833d2e520fda164c73d02e60d542d7846f0592210cb4d8dcf020a06141c495211be90b2608f84bf0c020b2419f8105030a0e246f6971d1b8d11be0b9811f0b5e11bcb4d886b15aa184430a85cd0b8e13641c48b1d2e3a29dc728843f0a16396258eca8d1d3610fc2858eac89b3047c43581730c02061408293e72a72225443783a901b624c44c5977903161f4c21f84d908da3b3a56ac11f02e611bcb4d886b0b5e18044a08945129a24fc9ca89070fa204140c2838913c635dc1fb446f827e0d3408f85af0c025cd44a08945127e4e544b58105030a1ab41c489e32e3a0cf4b21933f08de37024f1c13f069a5bbc6f387d3029211be23c846f1eee24c24b5c5af2e6a25149ca811f2cc64fa4b7748438b5e1f4444a939501b6251430892750b9a3ad472d93e32eb91f4608f93e927ce0cdc72642c9823e16bc300833f2cc60cf419b8e4883cb16ec24e418983ca06bc0d582c90c160fa40c3873d03122d2a164c2c90de607923e5c6b509390b260d782c90f6216bc92487d08d2b12cca89433f8b5e5cd44a2893f12861aac4a087930f961f3c19f8694887f155c30284b30a461ca4aa842c9859210fa391c605279d0f4e2d78c0d2e6a250406d8bfb293e2fe21cbd4291ce10b260d782c916b10d3e1e183bf1aa90b264b581e50c1606ac1f481870e7a06240d78b1d1086278c0b983970fe60f4cb448ad52a3a0e142c787bb0e460bcc93580210b9e09cc1a782c92d09278e5ab8b4502d6278c9cd4b1d8de61bd459149e387860efc596496b83ca210c0d796930f820f549e388370e562d140c380d902d62cac1e1939b21de03145d641e583ca597a486c4b30a3e5db20f2c1e5087f06ac21f47af96b21ac45a141e583ca06bc3d78b2b0f6216bc9b892832f16268a435c6ad270a0414aab47dd8b5e1a64bce8517128a5d549e547c78daa09cca9d970288d731844b58c2080ab1e542a8811f0b5e18049f3814528960cfc3e38035126211ac02a957708651a562f985af0aa24f14a298931007e194433a84690d4a10cc349c90d12b907960d781ab15a61f740f281ab035e0fa430581870d26278c34a81af0fba1a4c2d79735128a24fc58e81af03ca1f74349811f0b5e5cd44a2893f1282238c1cb83d32a3a0b743c9886b16861ed419b8a67274a16ec5a449e396a616bcb9a8945127e0e5c1e9951d05ba278c58ed2791685278e2d79735128a24fc4a088e30f161e4c435938516925bcc5a1486b823e2d843da8337060a0f2459b46938b5e1f74b9a89430d5625142f981e507a60e5c0d581af07d2182c0c39339083221ac34a85af072e0f4c2f99735128a250c355886b128e25c44f189b713661a4c5a549e38fe652b438587c102e657f4303878b0f262d3c4dc8b4b0aae1454b3a87470d322d2422092e690d724fc4358b5329ca1fcc3e081732bfa26e458392f31f5204149e28b4f0aae59d4b26486b8f821fcc0b995fd0f161e4c5a789b92f8a155c97996752c9a06123eec1e52a221f420f2c1ab035e2b4c0d797c110d61f7458e81e516e62dac5ad94f10f6a0cdc4f141e58b5e2d8ca7881e50f160ea4a6595eb163e2d725b1cb651746) (ReplayFast.packedGroup 6 0x2fec1cf89efaa8a239a4f1cbfb073e4e4c59b878b0a6e5974a3e47d193c6303c4f1846d00aa16bc19e89ef2e6a1854781850f0fba3bbc48687d093df015419e811f13c611b42d78941128a253406d9395120e4d4c44c81050d5a27bc0b98a77030a0e241fb83b71a8e5d5c6db49ef9d121f7473849e388da01542d7964b0f620eec9d38c5d131a20744d1937f0c2a5e7428787d1121a312a4c6c71717e91ffe629964b1df111b637985af08da5cd402a8a850dee354a236c6f308da25149ca894126c2250c0c3860b031206e429d80550b8e29f44c68e3926c2592c3d883bb2c8a207405f870b0d2a312ca3d8bf48b8f4d8423590e10b8e1ffcb558e7e931b062402a81870c1606e429d89e308da25149ca894126c2250cb138173131a29f471c93612c961ec41dd964513de2074a39976494fb43842e387ff1132041453b8d4e931b182c0c4885126c201543d292612d4a2a1471c47ffa1c2171c62a446d8de625149ca8941030e182c0c481b92c4e01543ff846d08d605cc4c687d10a1629f4b258ac9087e3bba53ec9ef087e312a4c6c6ad020a1bdc44c8be888db1ffc4a09361030e182c0c481b92c4e01540c585af0be643844c6846d0a1629f461196ab1bc929f60b98a71087e386a4c6c945272a24fc4a193552c4e14ec9d986ad270a5db4082818302fe1e2ca6285db11325e649b987cf17f657f43d697468fff182c0c48851129a241c4a293951282247c06d81870372589c29d805514fa278c3ff846b02e62a041c48a851592318421f811f067a4cfc77783fd00da114ca50898c950b592c6064a81a72a06140828899181911ae9b080db08d6047cb2593531d191ffe0c3860b031206e429d8f9f0aae25149ca894326aa25049b080550be6438454083890306060454285e70aae03dca1387fe950b4de42f64a818a7648b41c58de514ff303c69d8899020a29da53ec53b27660d4cbcc920e93c711b43e8ced92c9630e2236c94126c243847004055831216bc02a973524ea18543e88b1d0c0e16bc02a86150a0649d4b9a818b0312182c0c381b9163e11b475a8a8115063acc3f3979d0a1e3a4c75393830966559ca5f843d08764a749d094d488db1f0430388150c2a140cb9a855713c61f9c472846d2f3a5e9c5438a85270612ccab38445253a17b2472c7e70f82181ca2a8439121a29b441894df2e8e18fc39a446d8aae140c53f8a7d1d2e143c748846d11c9278e30a85032e6a2a3c5468ebf2e8e278a58fc1870c1606240dc818b163a16bc02a861524ea5cd46f696270f82181c28185570de62a34ba38e9b0a163ab49c184b30e521bbcab3844527124a7407b4b1d8b5e015430a92752e6a062458e87d183522e1437987d12e962df258ec055031216bc58e8b6117022d8c1cf8b1e970316bc30885cd24ea3adc6154b638312015458e8b610c1621542d786150a06062c59b8b1f963e5e747604b3782e62d8a58fcb1d0b5e015430a8189163e243459b850f1d812d8e0c281190226155c3f693932bfa1e742b6856b09aa51842ed8429005604d493f87c308c616825b0c5af2e6a37d258ec1890b5e0154b9a8b1c966f30a408f8e62963f309408f97a8963b1bcc6fa47d18fa22dda550c6870e69292e31a86470f4d1f4628b8b808f8f156c3d34055831201541e9c1a9168d01560c581890c16061c0dc8b1d0f8e0f4c6fa87d100aa0b9eb658bfc80ab1bcc3f38607128e25c44a2939512861aac4a084bf02e60e7cb8183d92c2257f4a8e81052a7635b4173802b00964e0cbd3956500aa2ff23e8c7c70312062c0c3860b03722c741e98df50fce181c4a0891f0aae1bcc3e88dd32d9630bc525817f0bda12a42598c2928362a82525c5170d3205ac4a293fb127e250406d85af281a16345f783c3031e02fc062930f18511f462ab860702e652b42f6870b095212cc5b043d38f8e181c58e81870c1606240dc8945272a062c2d78df50fce0f4c5fe811f149605cc1cf970307b252b4b0895fd070a547408286db05d20b9c6f393e7028a046c29b97a300da012c3e84a4b83125b2a4f0c94101b65b04af543d38f8e062458e8df50fce062c3e086070aae0f4c0bf85ed085212dc6f38a4b08810f4e4a080db0d5a5c0c1e98b1e8f8f06246fb8b1d030e182c0c481b9128a24fc4a09361031616bca3587c71bea374c1cf87ed0de65ebc47347c792824d84a3587b1128a182c6fa86f310aa27846e98173073e1fb49c986f92bfa1e9c37f863b0c8e0ba43e392ac93c34e5449f85af13c22c7c08293e72f46292c52697ab1bcd2c7e35697031cbd2c760c4894101b62c741aa96c917f92c7659b87fb0c1606240c58df7163e1cf442b8b1c963f182c0c4818b0ff62cdc6fb8b1f16c52ee699c87f316df1d4ca564b63a84a399a5b0c4dd1bd52cde0c485af0f625bac9d34b1f8dee34aa58ed3391ba52b569fd893f0b7a5032520c081253d01562d785ef00aa159a473c8150f622154b6e48a18a4a1dee25984fc8b8f17bc9aa86ab0b5e1e4ca7183890ffd11b625995672ee10f4e6128d872bd5062e1e9818b0593171c236418b87a606240c582c903521dec93a8ded031616bc0c483d3059206a43bd86150a1e5e74b9a86b10aae22840bf88e5121a37aa472ce9d1d363a4430387e7279d1dee2d78941128a036c49f9395293e1dec4738a412c7e374c47297029483)) (q (ReplayFast.packedGroup 6 0x4e54b7781490c0229246df87b5081d1ab625887f30b5e062402a818b1282247c30586ad0df21e0699c94ad10ae1c2c3958d591cf237aa37ccd59079236fa356c18900aa37a2258c5af031201540c5894126c20cfc0d496ed09611a7e1e18e3a867f01540c4860b030e06e45ab8b470b5e5cd44a6890716560edc19f866916962c1cb828b492e16518c5a7466986765e3a222d5c327625c42221c335076a0fea1cbd36d1211062eb9a86110be23a8a02ac5af00aa062c0b58445020a0ebcba084430d3e06a437c418b872e110c22286f3020a1a7c0d48055031616bc3ff86ad0f0219a2356c1a902fe060c35647ff872e110c22281830de605fc08287e70d3e06a43038055031616bc2ab85ed09661ab43c086150a0623947364781928a4e5444c8bfa8d5b1f9c30383d9295a0e1437f96bc888b015434f81a908865c0c37984450f021ab43ff86ff24ea34c23c0c7810dfe16bc69a979d1a591e061d7878088871a7c0d4818b072e01540c485af0c16110c08296c508da05ac1d7975b2e8511b62d78bfb067a5324b31972c88871a7c0d4839700aa110cbad846d10d649d44b386ad1c45259ebad886b0b5e38c4bce8dfe90d70d54373c94101b65c92236d75b08da06141c493d71819110e34f81a9072e01540c484430bd61fcc0c29737088b11145fd833d2f11111635686e688871a7c0d4818b072e1f0402a81890b5e182c2218857267220cc1d48d57088a05942e681850c220e244a6890707f20adc6ef44459bc64e6c5fd44438d3e06a41cb818b0312110cb9b8b6f2671110e3e0818502e6110c37b83a908891ffe34f8055075e06a43c0c94101b657ac37cc6ff17c11b9e6ef8bfb1baa0cf43ee469f8d3e1bfc58d46e3896e02c234fc0550d3e5d6c5ab469f8c1606240c583970d3e215c99c8b448d3f062c1cb86f7177234a234ac99d005519a630892750b9a306c73e8d7d023e0cf4b9845ff8ab2543a2e5c11f067a594223ecc4b018a2fd2236d6270a760ebc2d785e90dee11b406d89410c2a49d42f48d4d144a1ab4bb88d452ace142c6a5446d82d657ac0c78bf5017e03147cd8c4a888b059469f939b17c9110e2f588390ea620ca21fc72b0d290e5e21f8445072d10fe221843f072e06a40c4860b08da215423e8b4f0bde171ea7a8b4488fb05cc3f6839f27261be437386ff0f4e156c3c1838704e64b1c054860516323cca236c6f3088511ae93a8b4e888710fc1cb81a900aa16bc221846b12861aac71c846d0be63894aa7810514ee34ea236d75b16e911aeb9a92751df111160d48b58887f0e5c0d4843f2a4a10acae1878b0b5e11ac222979d16a511164a28b530a2e52f221fc397035201540c5843f16b2570c3ce952508561094334878b2e96045c2de81310b5e1ec41dd84450c2218542e685cb0a0617fc4d1934d031e02fc235850b169a26d4259872928e21a52235d74b169111161dd87b10b5e25044a280db26c2591449f93fb28d2207405f87cf0bae1c2c197818d0d2a058c2c1806d169211f42858b4c887f0e5c0d480550b5e110c21f9735177d10fe02a83970352045cba595c32a4a10940c58443172e11142de8557087e11ac236860509661b8c3c085ed02e205bc2e7864900561184940446baa4a10ac08b846a88db39ecbad8eee887f01541cb81a9022e5d2ca9284250316110c5cb842b0b7a05cc2e78649087e386c235c94527f616f42d7850b08a62b5423e869f00da5c2458b44438b5e1ec41dd93a716ad0e5e02a81890b5e182c0c381b908da21541cb844308d6171c62a927512861aac3e88c228b8f16bc2e387ff24ea5e7462747ff877625044a1894526c21aac49f94692c62172c3eb87ff183e145c4b347ff8b5e182c1cf87d111ce1a6462745c787761ec42d785c70c2249d430a85cd0b96313c61b850f0bfe31144d184b328ca4d34ba945c787761ec42d7894112864d84b2286ab2c62207405f85c70fa2305c60f929518311f46b819393020a1e2ca1f45c7989e30dc38a9295188911ae0c48055030e182c0dc846d072e110cb25833d023e16bc235861124ea173477a97311b5511ae305885508d6592c08f979e88d7592c19e9703272604143c593c91c49110e2218c0f0fa225149ca893f12824d8406d8443023e0cf42e39353113204143ff846b1cfe3a243c994048fff0cf453b8e33280a5a946a947d18b5e5cd493a87fe8b8f047c22189411286036c9a987d10b8e14dc73847d1928a4e5444c810512824d844a1844314ee351c29b8a7d1c71110e2d7964b0f620eec9d387ff18ba49d44c696a112810e5e0c4860b08da21543e88443181e11b40c4860b10aa1f442218055067a0e5c3ee8e32872f062c02a81870c1606240dc846d10aa1f444f1833d023e110c2d783970c2218542e6850313d22434bb68a6d10d638cc2ed87ad0a1e2aacba349e9867a047c76b97311b310e5e08f8941128a036c9ca9353072e22624f1c5af2e060e7c0828b371132140c9f944438aae061c3058189037201540c585af2c961ec41dd89e30c2218542e685cb0a0617fc4d1934d031e02fc540979d0a1627ac4f48c490c0a4e0c25995670886111427d929d08be520a540c0550b5e06240c581870c1606e44f186152c962a044868c090a1e300a540c6ff17cd278e1dd964b0b5e182c4a0894501b64d8449f94692c62175c3eb818d13c6) (q (ReplayFast.packedGroup 6 0x1b9c1dd85d32f2a1ec4092814900aa06242d7860b031a1f3c1fb878b07120e5c0d495c3067e17c4308894126c251a43eb87752bfd0e5eb2583d11801063637383bb0ba61ec409280550b5e06340d48565088a0cfc2f896730c2253d44cd8943128a37546ed85d70d564fec1cb4445822e11122b2c6b1023a04c4ab4418dac960f4443541258dce052402a81890b5e182c3768125031a21542b286f91c1e17c430889430d561f4471245658b5e182c42a93930f161fb41cf86630b8605ccafe81870f620eec2e987cf065e1be452587a70ab61dfc3c1954b070e0e0cada826b07ca3dfcb818131065216840348114831b04940d48b59024a06a437681490dce16bc1dd9795031a4fdc1fd86910dea0ac43d78565068a023412e92f12e0915969ee8b06831b16bc02a81490dce04940d486ed0df22d2c2f886111282036c1dd936128d2175c0c6811d12861aac197833b160e023435a929f020a2d3c3e8856508561da425046f9822e5c0a2e9c5af1311049e19d8dc32e0a33da092c149073e1fb437380550312182c093885527261e2c09289671c1d049e37386ed00aa16bc09388e51c1d049e2d7964b0f620eec37c85f10c2225049b09645103a02fc38593d90f621e12092c5af0f620eec62683bb0f62592c2d7860b10d6275c4ed8c090be21454308899b1282250c4a285d70ba61f843f180db26c2591448d893f031a131c265881d11ce049c092865100760274388893690d70cf460046ed82e605241cf87ed2bfa1b9c02a81890c16061c37681a92e261dd442a93931496198c3d3855b0efe1e0caa58387070609acada83e52e0604c40aa8157022a3dfcbb447758dea2c6a376c149073e1fb40b986e700aa06242d7860b0dda1dd4435885527261e2c33187a70f06552c1c18a7707520414a64898d0be218444a189450d5624fc3e887cf0f6231524c6c6f9188521ae02a86e70dda05244358e012f3625ae082970290d7592c37a8be08eeb16bc19e965d0ffe30145fb8c010a221ec42f79275085a4a6c4cd89450f92175c9fd96828ddb182c0c48149073e1fb437385af10d617c43088945127e4e54376885527261e2c3ba85790f9e1ec4b818105113230ec34c8c5e8eeb0cf4b2e89ef0ffd1bb6373886b0eea1bb44b3c5af11cb17c43088945272a29fa3ffc33d181d1bb60a487ed073e1bb42d785f10c2225049b081870c1606240dc81732bfa592c3d883bb2c8a207405f870b0f6227743ff878597d61e1460147758dce0b243ba8dd090d701543738e0f0df3592c60046e783120f4c0c486e70df22ff23ffc7ed0a62259427e859b08be12e4bc2864a8df337dcb00811f0b5e1ec4b2497388dcf0624bd644b1a41211dc90a446d876e0ebc6bd440f974a0cfe5cd85ef29ea2daa173c52b2cf5062e045852b01e505260c58149020a01540c48df505ce06a45ab42e7981a16bc08f833d27d253249ca83b7128a1ffa0c5c149020a16bc2f9973512861aac9e2818b05ce5d6c23681171bb50b9e0c585f30b5e0524082973512861aac9e28189067e16bc1739734831717cc2d78149020a5cd44a186ab278a25149ca894126c205fc0c180550312182c0c592ed21c222642078bf9180a303c2ab84b0881f05240c592ed0be616bc082973512861aac9e2894126c2247c02a81890c16045c6e3840f0fe64ce4a5688570e161cac7028d611cf23842207d0e11c49062e0a481890316103c0d48bfc8963181c3f9933907b252b42f688570e565b32207c189029217cc2d781052e6a250c35593c50c16061c0dc833f822e37b20c5c5f30b5e0414b9a89430d564f144a0936102fe060c0c4813f2cc60cbc4b597a3149a37b42ab8113023235649b88df70f8254320a4c0550b5e0cfc0d481490316103c2588c41184217c4435861089633834373977c881f062c0a4833f035201540c48c0d0c16103c3f984b1267252b442b872b0df11ffeb328d9c8df3103c3f984b1295a1c2c706977d1282247c37c4781876e064237ccd691cf23862258c2c91b9d103eb258e388317052419f81a90b5e5cd4bad8941128a253406d9395120e062c5fd811f067a4cfc0368d57076e5dd40c883fb1bbe02fc06282b101e614c46ec418b8b5e5cd44a0891f02924bb419f81a900aa062430584b10fe6103c0c58bf917d64ce4a5688570e161cac356ce791805062e0c48055067e06a40a484b1081e16bcb9a894d120e25149ca894101b64bb4305811f067a4cfc03686ad076e5dd40c883fb017e0314158818b2e1e03ca0c5cdcb03163712356c7f30b5e5cd44a0891f0c16355499c94ad10ae1c2c39586ad0f165bd49738d5f0a0a356a356c33d0b5e5cd44a2893f1282247c3e785812946357a207c7f30b5e5cd44a68907128a4e544a080db25da182c2079339295a215c3958c010b5e5cd44a080db023e35741db973f032112c62d7973512824d848708c0f0b5e5cd44a0936121c225344838945272a036c08f833d267e01b46b583b72eea06441fd8e33017e031415880f30a62386a207cc111ae2047c19e83b7267e0644bba83fb00da02fc0628e570562394c0c5c53101e505260c48df50b5e062402a818b1282036c19f81a902925b1c5fe95eb1ba5052625885af031201540c58941123e036c4a2833f0352182c3f986ad1bd21e0449f85af17fa25ac0a4963f24f236fa0a4c55f023e) (ReplayFast.packedGroup 6 0x46a19fc0db26c2206c40e85d72c290abe34e962c855b4cd4142419381fe51b20a2c36d065504462ae855b05e503060a281870c160cfc1f481b900aa044460581730c0e1fcc2ff8355097e047c2d885c7032638bc6e687c107b252b43858d67076e0adc1cb898707f60fe4466832f06720e240c29779070a097cb5e826b055a0abc0f180c107220cac47a88f9026a4b5c974802d0092073405a9068832705cc2e385b1023e181c3f983e90c161fecb9a894101b6064c21194251aaa37141db8525096606442f680bf0b2613ea211cd670b62047c21f41938fe6297c6b28dcb076e52b40c880c51c2a1494259872d0e5e181c3f985ff09aa1994bdb4111828a061c305833f07d206e40b9805508465bc40888c0f13ba27646068c0917d61fb4b8181931806181429293830966559c02585ed0b26157434a41938e2e031428781931342268c491934d2939064e40d881d0bae16142c0819282235bc40b9811f2c020e5c4d18e3710361c2c2b2936f0e2a35a46af87ed022115966b28e310aca1fb470a81118c0a14942598110884705140c3860b067e0fa40dc85f32de2108c6078c0917d615bc9598c0313464dfc93a860d180a24345ff4423ade217cc08f85b10f66250406d93610cd258049cd81910baa02fc3588d6b0846386c29284b309f634ec27e845f0dd61cca358d36f1036205c38588a11abd19a62f987b312824d8406d811f1c6635941dd87d9103615bc0c8870b1c2a02fc45045c78b8e210c334433186620fea334c5b106660ed4a64443f876e108a0a2c33f00aa051421f818b1c6910fe2f98c0b0cd2047c3d9894101b6064405f843f0d5b545c70b4669876e359a164c0c50f010516379833f030e182c1f481b92c4e14ec0b98145181e27646068bf717d615bc1648c028adf1f6476d8565134615ec9bf9734828b589c29d8173023e051471c8a691ad20eecb008565059238622b2c56f1db505162d8811f2c4e14ec0b997351282036c0a28a711ad60edc0c880c51c360b269c184b305921994bdc41458b625cd44a2939512864d544a080db0be6047c29d83bb032202fc2e68389030a0414b318145067201b407982d10ac9174ea30964c8b9b1f6440145c78b620ccca90456f93460314a2b4565832202fc07982cb19b5137ea5284de888b117c27d44238a1e031438c84e10321103e67080c51a0d0f462f985ef1ded0cfe02a833f035e37ca1e6c3cf0e2e580440d89a3072f4dfc9a687b30b9a4ffa1c0c5b1023e0f343dc84232c021734942433f80aa2d52164c7f70e4a0452161c01f004a109c06a84fa824f047c0c841258b625cd208ac6050966148c088d7492775015606981a9024e052409280550b5e0b2416187c102620e045a585f10c2225044a18945129a036c46586ab127e4fec4838b4502d60ebc9a9818f0b06161405f8b2b2e76031433483fb137226d45a98b4d160e0cbc28a833f169e24245a485c32e0a116404687d526ba044408a88df299e4a5c0f1825f0e160ab21c0c7c10fce20ec418870b0e562d2c2f886111282247c5958e7916990cfe2fd84448593034c0d48127029204943f380550b5e05cc1cf82c30f8204c4b5683d9295a0e14385825f169617c43088941129a232c4838b5316560edcb9d9775055a0cbc0f1832a85870b245a1418b82e60e7c3f395fd0c0e584441d96bf2f65034e0938125029201540c4860b030e06e4161833f0f8216bc0698381181230045f58bfb0a2a17c41db816b0c2a26144a0977501b6247cbcc8be1031e596416280bf18060e5c0c58bfe872f16bc34c885c8703047c19e83812cca25044a680db120e4d4cbc843819bae38246ae816b2e61034e3f385af1076034c41888330e160ea41c086f51a5d0e062f886111282036c48f83810d5a2faa1c0c11f2bd606446ec80c51aad0cfe1618127029204943f3860700aa05cc1cf96ad07b252b41c083850e165af453b81050b5e0cfc2f88611128625144a689470d564e544838971113230245f58c05056e1454bba943f0f921d3219fc5af10d630046ae83b729910b0e09382c92e42052402a85af1b8617c4308894d120e5e3437a8d26824f06241e98127031201546e98de917fa2784b3241278586062402a8149024a049c2d78bfd12d63a7a161c18900aa0524092812702e60e7c3f395fd0c0e58442d796bf2cfe0b0c2f88611128a0e0419f85bb17fa36fc08f8a668703181c0b987e70aae17b41cf95fd2c220f643e094ad070a59d4b66978529aa1bec1c0433f8312052402a8125024e181cb088173073e1f9cafe96bf2cfe2ff43ee8de68587181c3f385570bda57f461387dd1d1e15bc1618e4507b21f04a5696cd2f0a5352161c7dd1d1e16ec08f85af14ce22944a286110b9a3622093c7e70b5e0cbcbd18de90be218444a38971031a5ab4a5681272cfe1c2cb8181051bda145416187c90e8d0636b778bfc824f155c0b9839f0fce57f4303961107b21f0497996752c9a5c0a092c1250352049c5ac4125824e049437380550b5e1ffc70785f10c2225044a2894d1846036c9ca8907113204140c685af0be218444a080db1846047c9a98d84831b4ffc1fb816509b1049e09286e700aa0e5c0d4833f00aa1b9c09283970f6216bc1dd85d3031a06a409387cf0f16570c2074127824e0cfe2f885c6824f1ac40938dd7022e53d42f78e04831b)))) (q (q (ReplayFast.packedGroup 6 0x39065298e410dee26b2720d62714a538f6047849e951b0f745464e338b72586a3e5c425084e16fc29e87ca9c63109421496189c470ec47114e25884a5492711c7e50e2a206a70fca5d1c2306c44dc4e09875a27ea6fbc16b2a0937a61ee8025003e04e46f44b9b973628ca6f8c60302e617fa6f6c7ed1bad37a60d080d714f9377e0b983e093074edc3c989831bb74d54ba24dd78c1205e42ff4937849224da6cbc5e30bba1682378ceaf0e32365a372c6f10dc9375647d88c89ba3193c23b803e9b9f0664b514dcb84fe2e924cac7e528d24d8ca2648a1866622824c7c98f132a023a6e2c2052385370e0d88b1a9b6f0cf4afd4dab820a22626cec1230f6a4fbca16945e9b33413c0594d898ce2565a3cad62b298511463ca878f08a11196997846496432c8c2888b209b0f08f4ae34d85a01a3fd41018fe0908700d44214d7da2ea086c8b44d7980de4fe26bbd16b21aa0a748cc4d7382d654e26b8c3132ba135be021811a9ad701b4b234d69a72e2a126b0c65b0ea21c0a6aec29d00ae4b3c063888b117d066e36787570e09029e0cd80a712b2036256ac5ed0fce4aba134c0a5054a136c56a826890d316f49c0403f807e21a24f0c0f913c1355e11b939e9aab180c30388549aa70114b0b4d4f808e534a6a6c02f0986210a6a5c6a72aba01da6a3c7c9181525f62618b888f0f1e1c17a47ff81f21df44be41498ff605222d4c5a90f261ffc95e96ba8e23048c3884d45a09a11dc9264d3fac76112269ed4490b4134960b5838b1151341e08b85bd02c5340e2f78b8c99ef0cd43ff4cb1aada1c744a0891f26c251e426e437d86f60df20bdc37f070a05ec6924ca3927e4eda36cc6d9097931ee2bd973498c305ac9cd48438ca2210a62fc1790fe60f6c1c24c5d8016001c17e82e318ab18940f64aab8cf21b1c14f8aaa92a34c5497b92cf0c462542627c24d0d7531368d9829d23193126624911d042a462a624c1cb0442462a622d0ff21e611dc7e84c43a0aa498c23b9256988346b423b9008987700d47dc4c3980aa155261bc65b0e0130be91991a7053e4602614c38b17353096088926b0f0e17b20a1c1430c21308e2a493850a95308641085ec983f0e2c71a4c1b82d658ba60ccc9f0716323260bc89304c930562ad82f498270adc59e446f88de37325facbf5193d3046579855516f1295e52b8a64981f5c6c6078ca3075a31ea607c3ab076631f2604c6072c0d1906320945898075a545aa4bf58f26325a5f7ce1f1c5d2fb66bc8c7f077e35ba550c5a125422a825f5c131025a0f7a5f4c52d05b12f9e0b98379258d121633f84850d7d2f9691a87c924612f8e02094da974b090c97c48dd833257ca349c0310c9e11dc2b084350d261a9a0b0c16102a21682002c005118a099c001800b2639001696b88dd00092d8601995a9145249a245cc23f16c1184e28a861290c305acbde47918fb251fa3c6c5af28b91c3ea6383f88d9b0e2c1d683f680f7047c2db833d0c020ed43da8443277e4afc47e8901120a17442ea85d702ce22e43c8878d01b6238c430807b03220c24387829d0d9901a603481fa950f17cc2d894c7150d2e6e15b83ad07f12e5e2ad94d4971b16bca289630970316b428b874f12ea4dfcbce4b7d8f620cf49ad4a6f829a03ec08d48cd8a0e29bc466894096df209c39b4b118d064ca256ecadd162201bc5c64b638cbe11325b0c27d263d2cee6f287cd1ba52cde33c82032af12c7e13d95e8963b0064008808e963319544a98561271e22ca58bc657007a49a24f7c03513de01d256ac0c91116231a4f0c2fd13c12b261029268955707ac0038264951b04e443585eb03392a1e19987fe950b0ccca994a818252064253fc5bf0c3929f60b6819c94e303141db818f26da594a085c0f9021529b6103821922e529a681d8477244d299e22d84a294bf2cec15c8b2e9497006c01080d6944b00445124a498fe62132512c0a9055927beaf081d093d316bca8a49e3a6264ccc33084a293c34c5448795a90c4a0b8a4edc65108ee01e4aba843293b327648f7873f23d927663a1874124b9275e3f3883b26592686028899d805e01d24cdc24b131b05740474989815209da4c3c7f30c0e5c5223fd62b2a050d0e2bd858308fd04de1a19553026e06724c2c96b26c658c24b5c5af0c29259e3c994768f9f16dc19e87ce92b313e427e846101a924de02281de806f00dc059490d843655fa484c09d016d23e602b829103d523d6894913d041e4452232d33d08c9239e3f3883d102523961f4972324e523362fe85f12971232e2ab855b0f5122861d99374859b0b341a6486b8f8220e242ed3390f8209dc36e8830908f1fcc418484388ee10ca40ec3730e71205e18d94ae85e309ec4ac415b80c201942d0815b06990bbe17782f1003618ec0ff47ff87564f0a3fbc6d51fb11f8e02e823503f51f860b583af031d15be1dd936101b615ba271c191031e15ecbda44e1914e1384491857709c51f461e18d928f730edc6c047b3a7e257aa3d7c5e928cd1e163de94a88f0316bc423477f89a254f23baccb11cd51c963ac96348dbf1b7cb404711866e299a37cc5f326a11bb62fc96208dcf1e0c3d446b18d124cea34ac39b1635045639581148cd308dc16d45c780aa38d2060c055018215fe0d48b548adf063c0c885d70afd15960d583d2887f4e6430a44238aba) (ReplayFast.packedGroup 6 0x1094213855506c616fcb1189c30a6606b424f8d6b134d0d8e4e38e3115450d860d089b0860f079493d8399149a29542d7836106c60e8c183819f0c2a25041d589aa883f0cd41fd43ab81b6527c4de4307874616bc30a894101b60c1c04c949f13bd0c1e2d783070c290d8e1b0927b0b5e29340f2839914aa01547188363060e25ac742850f15490c1e2338425128225149b0893f272a58c418384510b764d0c9c0961b020a1e2c3fd88e528fa4fa43e5430792824d84b18894326aa107c00b8029004a007c2f7975f0f960c1c5008a7b2c1a29e2183c33d0bde15444a68907128a4e5449f894111c616bc2fe87b507564fbc091945f150a24c49b483fb060e0c141138455286612bc51f445194ea28244f38ab52c1a2a1c5594363833e27fa1b0c1e524f60e645268a5506c2170cb0981a9074626144e8436186c6269c93d85af149a29540f283a30c2a250406d8985067a02641b043a38a1e272a1b0c36103ca0e8c5068ac32c1a2b021d1d27b0b5e293452a850f0c2a253448383a313f6293493d85af14aa143c30a894d120e0e8c6f48a3a86c70d8493d85af149a07941cc8a5500aa0d8c19e8e31034228345038a51129a241c4fd83a3875a4dd21b1c9eb0f96143c4c24361a4f629341cc814907161f7c212934f0f161e4c3c08a09061306845a741e5a4f60e645268a550ab2109c0f2830906c60d842e18c09084a54945a78d0313a10d8652a8a4d073249ec0f2830906c610941d18361139e1f7c1c5934f0f161e4c3c08b4e86c3275c379836113a10e8e526927b061229541cc83630c1606e21b1c4252c4e5824a9f81a100aa274c50385af1d0a38244a689071282036c19e809907f627dc15989fa86c326142838a5286130e641848361073107961cc81e506120d860d69609138d0c2652e81b10d6d079693d8399149a29542358a430e7a119c0f283a304020c2428389a713862a1c37989ce86130eac19a87b50b5e17f420f8615130a25044a2894d01b6238c49f9395120e527cb5d87d319ee0fdc32787cb0246517c542830706120c14018867706c60d843ff84510aa217bc25689328f97274c4f8960d13e51e062dd9380874707942128017084e007c04783a30b76127c3b284a283cb0cd43da85af084a005c0148427004a007cb1385410f022404482893f26fe1f4c93a8e850d22079454f47818a82589c2d787811d0a294a3c0c33519ee1ed42128945127e4e543e98691094201b4a2f89f10dea2752235d27b0732293421295252c1226f41d1c3a3120a4dfc23543a3969e33dc2f783a3171a27444d5960d139d1ade2128017084e007c2df87cb0a7a38f21d1c3ab1bed0e665268a55142222944e6839907461adc55c8a990b5a38944f6979d1282036c9b080991c46283cb068ac68d6f0e647128a4d142222944e683990f02284435b88a5144e28d44e6960d149e282c2aa8aa28f0329541d185af0a1e185452a83a31282036c9b0963113ba0cf404c87dd13f228121d1ca97157e2adc2d9850b1c4a27ac4c286151586250406d80992c1a28321ccca1114c2229450887810746150c52689cd13ca1adc52a8a1307321c6451784250d32492c518842d14650e661d185430d6e287434c839924b528761d18543152a2a4c54895071282247c52a955906aa190c012863d003e09dc5178735075a59646269241140a0f740ff4a138746150c52a84250c8618f4398885524be493c38a8aa68f03293450888a5139a279435b8a550c8618f43c08a93155e1a6450e873110aa284c55a4a1d949a22944e68a1113ca1e04b068aad00aa28223c0c9cd149a284445289e514aa1e0454a8a970a1e287402a8a04943b541c4a093612c6227e6b068a9c8f0322945268a11139a27943c08a55149e17bc285860f12824d84b1889f9143a58345614a1d8d321bfcb1682b7143927e65268a11114a27344f28a4f00aa1bfc4fc4a4f939a229437f8a22946b190c31e8ab714aa2af4398885514271c5493149e594aa2ae455f8ab10a1e541c4a080db26c2388c563960d141e1f840628a34939b29943238635114a29345088857139a1e8435b89e5144e2aecb0f8aac93cb191c31a88a514aa29345088857139a27943d086b714262a6c34c8a5724c9284e52a8a4d142222944e689e50a1e1e041c585f30c1e250c4a69355120e4dcc3c98b9a93cb2a5c55f8ab715822abc28595070f26376c4a149cd94c229544e68ab915322b142878e3f27f927364e6961d13b9273619e8a5d0fba293a452c1a5114a284452689cd141a2afc561963113464d34a4b89eb036e272a4e6c8a5149a29544f28ac7141e388c4d1934d292e27b40db89cc93cb190c508863d114a1cc435b8a5513ca2814509850d0d321c549d6925b140e14e44d549e5949a22944f285b30d3206c4538833d2d322742538c1ad134d279654e963113464d34a4b81ad13c922965278a11149a06c40d281ad14aa29c430184290ab21f9c2f68165134e114c21285b513560ebc04c88a5127e4fec4e689cb067a5d0434c850d020a11ec2bc96330ac22d3a508ce11142129c64d389cd139e5aac4d54a11949e29747208a550be212ac2858a4d1372284453881a1141d29c60b58a71146928460d085ad1d0a25049b09631123e14143859629017e25344838c3914262a3450886f513f12a3667b8a43151a27fa721c13914f9)) (q (ReplayFast.packedGroup 6 0x4c414080e52cae23742f3836f138e045c0a9935913cb52c43d28d3f13b6277e4ea89d293b71e94601925893ab10ac25089db0986483c828926113aa49724eec4771bf9276e84690b1216a3efc4eac4770f9237f24e3d65702c62734b5149c38262066407296570b1e055c194974f258a0dbc4e642c7833210241f283e301ca0b1c0dc834502aa29dc16942c7833210241f2830b07c6187445285bf058d22960b987ed073e0fceac28386858f10240728199035a0f8c0b994750bfe595c16382d907360792163c40901ca06640d6861d0b1a1624a3a88dd07c605cc1f2830b065e18141d48353058e2f9c158875709f24eec2f3838707120fcc47f86ab16aa34b46978b4f114a2d5a140c767050126f664c89b1987238a2492c3df2daa0f8a396ce1d1c42015464b45ff8036008406a4489924a12ec06a42818812039416c8281091112be0cc840913360f8c1ef80e505b2237430285e10bce17a425d84f309ea5b5406a8061124a16840dc83a5095d122620480e505b6093478d88dd0c0a0664244817f0e5a17fc1ef83e30cb626f42f085e7096612ecb6a930b01aa20f403081b902ae26c24dec65b13360f8c1ef817f0c0a26f40dc92a91386164c2f189c6938718142f689bf1042547a4dec17f02ae05342fa9613174e17b4a9a93888bff102407282d904f2066420485ff07ca1cb4244817f01ca0b6c126824f1e36595c46e86050cb6270c4ea81b9029a276c2f689bf06ea26f42cd832893b7276c42a8f5b01423c9a4edc20110aa3c747d28f5b05ae3d0a4eac17f035a4e74204865b0c0a17b44df8521137a0b0c4ac845f00464aaa4e1c19908120f940bf80e52cae237430285e10852179c25d84b909e65e941c38135118203fc18e815703724ad408d45ff891205fc20480e511ba18140cc83d90fe617fcbd289d5070e196ca9489db0bc212cc25d84b909e630dc06a93b9272620f403089c30b41276e0bf86051849275620480e504f20b624e1c15703712496030806525522492396c48902fe039446e860503324ef427a867d0586270c983882d0e5a5e9432d97b6938703940cc93bd0586237427a848902fe102416d824d0c0a0f7c1f1899b138620b45d385ed0cb62e5a244c48913a317940c244898332102407289d103720b6c126824f05b2122494f8a7717d5274e6498e0d1c0e0524705448993aa06142f4848893a310240cc88dd13a216fc4e983e32552275633e92ca93a703942048a7705b127460cc80e52cae273406a806100ca102416c88dd0c0a168453b899a939f30045e185551815249630285a1104a2494275861c939b0064011802525d5271e27c861b2da926c63e0860526ba26c24e1c5910b3a04c427c81b9104e18724dfc5ed26161fb43f383e2937b5eec204860509f214840dc8157029a26c6a9a92ca8913102407282d911ba18140cc85eb032a029c0b9806107be0f8c3e096d50912186c2a686ff2ed526b69c982612e0526ae3108266934f119ca69499ba50e0f7a16bc6c7053e0b5a4b5c6c7053e028416bd5b305ae09921bbc37906ed23063de88c085df0c6c17748f585020b6246fc17929d122963c9971687270e4c4a947618ec2556a436cc0f17d9212601e8b188fab00d44ed4533808214ca3e5c0a91b9d1ebe075899a8beb15742fa46b7804a1ada3d0c6cf1ac11e460368c3a807f195401f4785847657b23c0c83b27510b0e21482c28c6b04ec31a43f58bc21eba057c0af2c6d0cee19d83f48e771424436473182fa59d22fac59711bd169e2fa85a68d6f008ca7542c385860622321c5ad2f3918f6bcc97a28c6b020c3ea45fd847a572a2a8c7f50f0901de0a080768a671964a6c81d0895f170442b44ada27a085488a420b841a082c6c2446b88d612b4945822504463ff2256c46b1fea45a4113917488d711ac256820d041e40a2256c46b201a08548e1446b8416084c108901688ab11ac22a88f50416084c899446b88d635f410b821f22e111ae88a9113044a447a22ac20304123712228d02f040e45021d1c50717510d86934861f11f10c261dc8790860f03141db818e83130c2452e81ad03620c1c0c48e33135a0e6c0b980170052079608d818483130c1c3f68df10312079453283090aaa2a8c37b8a2283130c1c22a8309060e1fb40c48df1156d0626321863d0e620c240c487fb060e29541b08715157a180c228436187463554b08430983ca0154532418994ca07940c483090c8618f418395110e6211ac1b081b3157911ae0d98ab686c30c1c2358a54861307945328849031206bc4e341e58612079452e4309834a27fa0f2c9ff034627fc0f28a4706121824b08961b0b7612b41b081a113a10d86304961114ca29543d884af0be60d8465881a1137d12be32186470c7a18d454d947b146d0c266f68533095e0c240d089ce86130c246eb87d70aa112be53285330c8e18d46f687a10c1612b44288a83151e1e4c2578a2c8aa329943c985f30f6216bc308878d269e25141f58ca28a6712b453944af94aa190c31e871d0e76499a256c7f31bad11ae38a83a288ab181cb084451ac222b2a1d5c5b111424d9c52843a39f4e58421ccc225043e3f7a1b1c3b326f50c1e52381e5a4f60c1c0f28a5c860f015418341e583660792183c9ff0346079618381e524f60e6452683630746282c0d089c68747588c0d289aa86c7) (q (ReplayFast.packedGroup 6 0x102418e860b037258ec00e88dd0c0a0ac441288271042148c3b98781014e17842f484bb09e6035403085a10b46055c26c83a907a201540c783f9120a4dfcba692751999063e02a860b0586063a1e8c3d10c22253448383f91705148e00e8821104e20940cc840901ca0e9c18e860b0372237430282d910ae15341d280a70bc217a425d84f301aa01842d081570309029e27c80a713e50e9e00e80e511ba10241d385230bea0b6437f88568beb208441384b30ee6029c08a452390aa1bcc42843a791ba12cc00e840901ca14841d3876b09df0b6437f884e874f00740728827014e0e9a244c66311950c762048199063a0f941ef8173074e38a40cc840901ca0c741f283df02e60e9c5ce8c3919310e9e46e801d104227cc41380e50332186c27c85e109110c7618e83a701ca0664b2b81ad003a0f642ff840909de0b644278a770236534c405962489df1dac00e44af867233f21f9c62f0c621cca1d3c19901ca057a1a2cf9508ee3e6218ec01d033203941d382812cae102446e83e31336209c41084af07e606e4098831d0f020b6416d854d074a0d142778ba704fe279c12c431d833210241f184af07e6039418e8bb4895f0074410882703320394b2b88dd0c0a10242ab963b037251040bf848906dd0c760cc840901ca0ac41d480bf063a0fce00e819908120f8c41380e50bfe595c46e861b035a0fcc08d89cd030a17a44ac43f3803a186c0cc840907c62104410882711ba060425783f289df0394031974f032a02ac1f9c9f309f10c7657d8b7f16da0e2c60d415f973a2bec048cc39176500760cc840901220f94072801d277a0f7c42385950fe6237427586052cf1024604888dd0c0a0074275815f0332102407293bd124a14b416c817307e606b41cd831d03090fce2ab967882bf066420480e5003a4ef4048892511ba13ac302817306de057c9c992cd11490dbe2ab85ec82bf06641f9836f081203940cc801d277a0244492817311ba13ac30285ed0f4a3eaa048c01d01ca1024048876d05b502460cc80e50bfe024411f822b02be163c2c8832906ea1e1a0afc09103860a040cc80e5003a4ef446e84ef292a178c1d3840902be0f8c60493890372075c5f4415f812208ac11f824103860a040cc80e5003a4ef446e84ef292a08042f183f309d60e9c302840906ee1fb495581d705b214b40dc813102bd0e9e00f802501a9057e0dc8d070f4a057c1b7d70700aa2fd20afd0b524ce46ec8ca896b20ad024646e801d09de0a04048815f074e096419183251b2d057e04882810332039400e88dd2cae102430b81b9068a170c0ab82592e9e27340af852311e9057e3b6854c812300740cc80e52cae102446e80590122057c0cc80e511ba1024b2b801d00b202440a981310f5e178c2778c0907c60dbc4e340918372149c04843f381ca2d521d3c315062e365a18ec19901ca17fcb2b811a803b1024072801d168d0b1e61c8ea0858732d465b94631979063e74a8e9900aa32ca011c023297d0076140840911ba03940cc82c7031e5b5c0dc801d297e170c011d35909765a8a00ec19901ca1024163818f0bfe2374011859b13361f0441595bb277605cc452801d05b20e6c3a4401d8332039446e82c700460c7425d80d5003a10244cd85ff2b762294140818f2cae166c9dd963b09722854ba796a302e620ac3dd87bf035a0b0cac286e50cce0e1c169838904b20cbc1d4872d13a64da44de4023835a0664072840905020b1c0c782c30bfe595c46e93911062211c2f387ef251a0f7c5f584f912b2117c011938907e61b9437786650cc60b4c1d383452d62054c4e989bd2ce61b021f9c1ad05b60d1419482351a0e27920c7c2c70502102446e80e503321cac16d818f03720fcc27bc5c3011a4d621f9c199081203940c781b911ba0b1c39582d909ee0fcc2ab81170b7a29dc60483de87e70b1c2fa83d90812039446e872b05b220b427a860507e51d26ac28ae505e60e1a1f9c39b02e617b408883f28beb066407288dd09ea595ca5885f48d83277c92745f583321024072818f0372595c69f82c711ba13dc397882d07be1cac16d83450bea0b6427a82810c0a09fc360825900c606547ce85ec8beb057c3f185f518111b0636087491f4242c4604815f0fa91d2623c84711f2e41240af8c088d831b047698ed500aa330a360cb890a2a2e3a0c7c40901ca2374163872b05b60b6441684f50e1606641408605017e187496285890b7e5a8cba785ed02ca063c13f8258831f0ac41d4832f16a60fec47e890301b625c40c786c10e910c762cd882f09f10b1e072819908120f8c1f282c7063a06e4a3a861d0b22163c0b985ff2cae046c4be92c52e9e0ca41b6818492fb595c1ba836f06522734ba747d5a0a6495492e872988e625f218ec19908120f940988281027e0b1c1f180e50586595c46e860502e6270c0e4831b06da0ba41ba89eb1a0e27b40ab935913e60c742f08729296234fa394c1c90e52080412c94132726276c7d08f1d13aa1f52394c5e105a60b6c39486e493e718142c984f30bd927c62f084f893db066420483e313860db47d449eb81ca0b0cb2b89e780b2054c97549c3833210241f1817307ca04c416388dd0c0a03944e189e713d65a8c0a980ab14ee17b41698595046a0ca24f5c1730262058c0c183f293cf066420483e307ca0b1c4e188a5035a) (ReplayFast.packedGroup 6 0x370c3a9885483770bec7aa821b0ca63d2c2ab80011e92336c0848d2b07da073c45b893b115a06ec3a086712ac61a8c2d986711eb6155c6988a211a6a0e9c7ac87930f1e1f1469c8dc3127220ec3798d330d8a34ec69785112c150e9e2ab880b0f490bee7a58f5b00023d242ad855705f63d041018cdb04a204247838d2b00660fb47a683a71eae0a4cbc188bb115e49a442f864d0f4e3d621d3c759104e370c42a42c391f20b0a17dcf4b00023d242f285e30476336c10c8f072ba60c4c1868f4d070a3d1c1ab8d288333156c2ac865b29d900060008f4503323d2c1f881cb050a535a0cac28519b500060ca80011e820bec7ab868903323d2c1d383eb1e9a3d6c3af8827260d0e9e0008f4105f63d5cad88f070d1207142ad85590b261624367864b0cb6198c3328f551eb23d3c25187c908ee3a621b6c757064f1b3c39a42fb80023d042f085930e160bec0c38f5b032a0e9c1938f1b26523d54337821f07a23d4c27c873f01b203841b643d181d24ada193c3a7032a3d6c0008f41064e3d54341876f2b9607ec3348f07001e013c019821d039a22d443b807501e2119c7a9818f08e63d3a193c5930bc21c2c2808f2b074e06547ad83d1256e0b6c7a9873d09b60c9a1e8c671043e03ac078836d0e7e3d4a1d3c1951eb61c2c0008f410bc2164c1008235046e3d54338836d0e7a1cfc7a983d10a020e9a1e8c5e30b2a007430d883910a90bee7ad85930bc21c2c17d85010bc616541e8801d10710f4620d83f885f70bec1e88f5b08023c1c10e840b1a2a33bc38d87191a420db43b78f5488171004783821d07a23d6c38580011e82178c2ca8839081611247aa876f2bde52446318c6b0e3231c2224c4011e0e08741e8867106da1cf439f82db082303c47a9440185f60f447ad870b00023d042f195cb2b921a0c7aa821f0802524463244019a2a33bc38c876b1a410f467ad80011e8208dc7aa8201046a19c41b6873d0e7e3d4c1d3c5930b12186c07885490a96134c251431d8d4a1dcc23c8f5285f71c2c0cc8f4b00023d0440a819505f63d341f58f5b07f20c741d38f551b16087c338871519c208d41e843f98bc2164c27c87730c36215217dc70b0bc2164c17d8f5b00023d0418e8f55043e19c41d38d5f0e2a0f4411a8cdc87a3087c1b6c6530aae0db21d3c31d1eaa19c410f865300023d042ab871d0e2e0c9c11a836d9e0e00cca1d88b712761a8c35287c908ce11e423b8f591ea63d3c26994cc864f087c6898cdb05962c3a18ec0011e821a0c11b876f2b963c1c10e95c519d10bee00e850085ef3d341f5832f0b2a165c7a3832706ae0bec71d42e38ed63d6a0ccc0011e8207142ac85570aba060c79a803d03323c1c02e82e31e8a085c17b8f55287622d497480d51eb21f2471085611e9e011c791802b013602ec25f844e85ef155c11e956f19f23d3c2b080d51eb10b8e0cc8f0700023d042ab823505023d5410f82e3022304443d242e39eaa4cdc7ac4281846a571a0ccc1831e6a00047a081c5065e156c2ac85570b2e1624036821d0282058c5e98c0501aa3d6458b8561116a3d3c43b81990d0608dc32f864b00f22f8423386eb2d3d06667ac8d471ea904464068f5a81ab20442444001840a155c08888b510ee000432c86570ca63d3c7ac8f552ade3c8c783803900a601d403884670282201479a40019e4608140008111115a4c5448788b503323d3c02080d503760a041c482e18bca155c2ae818500860b7e0a9811a85033d2c210840103063cd414081e3065e16542cb83291e8e0bf462e80f91296219c1aa805705873fec79542818ab615741b682f481ab04440cc8f4f008222d443b92e9000208140f1832f1e0e014c06a80751e6a060c78384731ea601040e58557050203c400e8b4f1e5610b44844281850a57d20ccc8b7127622d443b92e9040a155c791803903320a04783805300ea119c22484bf01790a062ad85572ade3d5433b8281031e119c35387c91eb63d64405867a831f17842ab818e8503155c24684d308910666023804b1e0e3cd402980d4831f52c42244111840a0442000c205000222ec4578111ab1e3c8a000cf4d05fe08142ab8111121e22b4000941903da3d5430f8ac9008200cc7a7956f1e0d000610285570002014c564943b1e0e19647aa956f1e9d04467a682ff040a04440f4828f031e3d12088c1991e963d3417f8595065e165c0f1832b040a18940888f4705c6411c00481e7051e0eb47a284111b7d04462ca832f0b2e078c1958110831f06647a584111e9a0bfc2ca832f0b2e078c19582050ab615740f481ed0012063c7a682ff0b2a0cbc2cb81e306560b7c1d68dbe83333d3417f8595065e165c0f1832b040a17942f1855b0aba0e241c282f71e8e0d5c16f82e1001231520cac41b1eb5063e1798f4682af162476840d5840e00cc0a095e51591029e45f888b0191008e23c9580803b007446e840901ca029c01197bb0ebe209c277402391ba029c22c801d050206640728605081203540dc85272caa186424e802300b213d43af8827032a0b641f18a772dc659f42ab89be81ab23740538459003a0a040cc80e52cae181420481ad0b86055c2758773256e035404684a325460e3c22741578b8613dc80f802281ab165c0988beb07ca05cc61040a7874e102418e860b003a029c3b58854814f06640729657074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247a480011e6e09042ab8d532bd24b64317866b1eaa3d3c7ac85610f92345c10995cb1e8100260008f372a12000479b80090bca005613e8184801301142ab855d02b2046a000c5570aba00047a480150012102c79a4009836e00f405b8f550ca600540008f4902ba002412580eb082a025c233808f1e82082433b82e3116e24ec352873d05b5023e00a80eb00023d240ae824b012e105405b85e50b26165c2c4808f008e127416d853d2b9206e4189819c801300247ac81110396043a11dc67711f106de0048f590222072c0db810f00023d2400a815d0396044411d8059016e16241258415163a025c06b852905b506de0008f49002a00247ac8059007a155c02394b708ce1ebc05b8f550ca600540008f491e8a086c17188b7036e24ec7a095a30472104211dc0e1021f03541424009802a002406f810e8243011c227410f801200f405b8f550ca6254c45a8911002a043c0908f4f007e11c40768f52824300542f285e10ab2157402381b71e82071402e9442821f00240758014801300f405b8f550ca6254c4569315002a00047a480091e9e043c7a081b7049604820dbc0b71eaa005402388b71276155c7a28665089a119c24680f90e8a3d4a090c0b71eaa19dc10481211e56015cad088f903d63d5c7a282a71e9a407c7ad4121802a011c00081211e91043e00a804700023d2411c805d131903e632982090cee1a92004c03d016e3d543298953116a24444598891115a4c5400a80011e92156c2ae8561007e119c087820104723d04086800901f250647a382f905e502de00a80011e92155c128956f1e9e010432c80b7036e3cd40dd8f590ac2254c45a891125fe00fc233810f812e04fc08741b7802a155c00084491e9104860ae9324816f00542ab956f1e9e072c0008f49022200542448f351e46010407680eb01be3d4c1428f2b0986035404e8f59016e4b9421b40158242196c0908f07036e081c7a08683002a3d140008f49049a1d9c35c41b785aa08ec7a98f0705f63cac02885930bc213ec00a8f4500023d24090824d036e00cc1718b0f162622d42858dac85ab3c1c17d8f2b00a200cc18e846705aa578c17142d5824208ec08880151e8a0b2c0008f49049a0b5218ec111002a3d1416580011e925ccc09042fb802a3d140728121002a3d1417d80011e9209343b382da85f700541e88f44847700547a280011e92105409080151e8a1dc40008f49049a0b6c00a80f11e8904860908f54833303c42a6412180023d247838033002a3d14329822105c622d443b88b7127604847a9831d02423d4c03a805100a63cac7a08f5b01d208cc20b92b6824311e403a805100a63cac7a08233265256443378f570e7e1a9200acf07006600047a4821905c622b445b88af262a24ec468823b1ea600547ab874309b20afc7a082971e9a1e147aa865308f2568a00acf0704763d4c019821905c622bc46888b7127622d4493887700023d24782854f002a3d54329874508f20bec35286a90582570403a80790b6219dc33a86731e5604847a08931295e260444a8941061a1f3c535973524ea1ffc7a340159e0e08ec7a9803304320b8c45a88770aae19f40cc81c5002a3d04029807508ce11cc5b18f4e84773c1c019821905c622bc46888b510ee22b498a823b08ce0c747aa83f909de3cac028807109ea13cc7a044f5827e00047a4829103ce0aec17c886489df3c1c11d831d1eaa0fe43ad8467036e13c4073854a87f33c1c11d831d1eaa119c2778f5684773c1c019821905c622d443b82b100023d24ae08f2b00ea014c7a083f91eaa196c3b2823b26610fe67a28f2327163d5c3a09580836f06dc1fc8f06882356447ab43f99e8a0fe420844f38eb600047a4823b0d7d13be019821905c622b498a80011e9213647a0823b0d06139632d87650d7513661499782882300cc10c82e3116e24ec45a892710ee4ba445693150c163c142a785570b123d4c30e82fb1eaa104423384731e9e197c22384bf1e461d8c96580b70cde1a0c33e80071e823d5c14981ea882300047a4803304320b8c45a88772b8201d479580531e8208ec58842fb843200cc329874508f2570435286a90a3601d403c851d0ce219d433985b7095604842c3892109c906de783803300023d2417d8415036e0804126823305c63d547a088b500a621dc1fc8f5308f2267479143f98c363d6a18ec55708ce11dc7a784d32d3906de0db82da85c749a432b86531eb206ec7aa41b780023d240db835285ab3c1c2c985890442081c7aa8f410d7e1a0c61a849e82233d6c1fc82e30cae04440008f4909b213bc783803309e609347aa82d524d222dc49d831d00023d2408884f304663d041268f5509de3c1c17186570066136493488b510ee014c1fc82d900ea11e420844f389b2336a18ec73d063913be26c811100023d241258cda89b33d6c1fc81110402577a047c5590aba071402e802b0bca178404780e1016112262ab84498aba102e0ac8d6e880301743d742d58cee19c47a08f5704661d7c16a43f982220f4600084151e910b8e08882e31eb2155c7ad880b0c810bee2c4876b2a3106ee2ad85570cba1e9a088c5571e8a06ec17d81111eb10e9e2b08f3485f73d147ad81bb05f6203c69c42fb8aae34dc3c98d3083773d2c2ab80011e920bec7aa821b19b6042469583ed1e9a3d6c0dd8f57104e) (ReplayFast.packedGroup 6 0x1c3a3b7c72b27b11dae59e8aff176e2104b6c80d91756031487447638dfa5662198c3b305660cc23a9cc13176d0fbe90f83ef23fd19ce28686728e9b1f043f983d9082d1d263e083dd2c091a7e41b869f10711cb69c886e927711c7e2d98cda8e374d5cb9a46ef856e0ae463146e58af65e02362c69d0e99137638c84dc8d8314543a542c3856e0b0a351c7b107725c9a34fc7e710ad1a4e34f86931dc21c5c6cf469f9dca3bd2349c71d0e2a369233dc63f0c8a1cd233cc5e71025106e39f91d08813106c8ea8409243d106e206841a8b9b0e2c2e646758bce135220dc41b239519ce06287aa8cbb4d2cb5d464980ca03721e7c7b5066e59a219fc3cf0e2e0cfa320c3db0fe605e42ce859b0b261e54a37447f8fe611fa31ed1e508ee406a23fc1790c120f6ca45847f252117362f985b12e6a250c9aa85cc8c6308247fa4627815e0dda232c323064a1192312c6251dde1c646dd46258e2e368a30fc1c7050a287a307c45508d617fe02293348beb1444ab545b3a076451c11092308b0f41f48df41438b62050a2b2c63d24e512be31e8c0b095e37ca2a9c58d0b1e1a3a214c7ed070d0a2621491870512459a214c287051e46aa213c427085213e40c442698d8e09a2294c5290aa6320c1e28cd48ab30a448b1454f843247ba175c6490f7a00ac17587888a7b18ec3e1964e8a53154c655438187023402293c5af0c1d148e3678751254914760b5896f293d146e33086b889ef05cc1c244f58c764caa279c37f14560e12277c12f148112563da96428447125410e8223226512568e18219227912262f986ed0a2a52ea139c5f70fb20cf43d8879328024eda138c27329f209c40be85ec877b303c4368489077a0f2465344898d3e329223fc59508fd0676b15819c88930f6c46f443780b213c407180d78152035a20bc8390ebe20ca1fcc66704fe354c26983f8882321cc43e80b487f309fc4b092d9048612921e8c653044249a21d3c87f25ae09ba1b4d6e113390d3e029820700e90c7610a829f05f50bf6050820705ad0bee017881885ef0c542d042f584625642171cc51092a16942d58c5885c350741a78c8a85bf487c8fa8369234d076e0ed8ff685ab599c38042c3a7aa200a141c3ad165509f61db83ad191908eeb9d8b2a83b7076c8bf41ed995a0eb464241e98b72173a0f0d4af2301077e02481de83b7088488b403180621ffa0ecc55d1829072e1aa92c281ab0a4c06a41bba64e0afa0dbc20f047506d602b81bd262a216431388f882bb08b46b84155841e5bf411d414580321ce2088c95110f5043e2ab85930b12113cb4e80470949042632b895281ab19e40f4408f8d8e00243a08671119223ec38f403da62e002614695a48003002400086671e6d00260008f37007a0024022828311d900260008f37007a00247a480d5048e023a06ac0011e6e00f41418f5500023cdc01e85930b124a9c25180d525e23d6479a8f0700023cdc9538f4f08ee155c2b08d408013000479b803d00120a0c95340099e0e00247aa803d065e060c79a81410b12165c0b185931e9e128c23b8bfe80133c1c0008f37007a060c79a8f23001208c401e80011e6e023e14192f880133d04029802f00123d14111832f007a05040388871011e27847a3408f8ab615742ca859705ea0514179403d8bca178c2ad855d007a0e141c382f30616023a03bc5570aba011416f403d807a156c2ae82f51e96000479b855713a2012408d81ab02aa0bdc7a4403d80023cdc2f2803d05f204247a483131e8201dc024818480ef3c8c0008f37266a02dc1228f551e0e00bc03b4109865e023a01ec03d1e4502de12381de807b00f41708f06807b00240008f37007a3d04047822d13a2012415681d8811f00247a28f4b00023cdc2f28f4907e206142ab855d0092159408d403d805e3d2c2ad855d05ea3d1c01e82fd1e9200247a2820d00da000479b85570b26162404780b70212043ca53896109a61292087cf550cee00247a2820d00a63d3c23b807510e24c5416140b79eaa01b40008f370b2616249898f4f094611dc67a408f80023cdc2ab8661011e091c0dd96971e9e33e41d38f58807b00247a2820d00023cdc03b8f5519e200f41238f48811f000479b81c30ab615642ab94a712c24a9c98986eb0d6501de0048f45041a014c0008f370aae506445f887700ea119c23b89611e9d00f60048f4500023cdc2ab855d07e2349c5a18dbf03aa06d408d8bf902823cd2004c0011e6e09fc0044015aeee0612004c0011e6e005499080091e0e000479b801507963cd40188201045608fc1218f411e923d540298677007a3d3c23b807710e24c540f682f905fa07847a3403d80024a9c79b40158012000479b8f59002a00f411f82431e923d543e481db1eaa3c1c2c985891e9e128c4ee403d8002076479b401580023cdc2f280151e9200f47aa86611172061201ecf3500023cdc00a8f49047e4b647a78561007a155c0d48b4e807b164c2c480090d22128c7838f4f08ee17842ab8add01e23c8c7a984d509863b1a00ac0091e0e3cd401880011e6e155c2cb8589065e05040b18015040208ac1218f411eaa014c33b864f0f921a4c7a7896108ce352a00ac0091e0e05040008f370aae4b647a7856117ae08441148f4129ba3d52004c0011e6e090400481d9000209fc79b400980023cdc2f280151e6a)) (q (ReplayFast.packedGroup 6 0xc8c916861709ce1682121c65f26d60612120c2d90402489c12091470b8246043348235067509061208243067517060e888ad262a1702386d65d1bf9170602b85c103cd1b8617c8201009e04ec0f78461230201ac1278241246249c48a342c781b20b1c87446dd83c206b41a691ff0dc249ca2e0c29d04f2469a294c3e9069a23948ff41e1878e078228ec24b047e0934119903b228e48c48c086530cee22920f0c0910e1a07821ead2f706e10cd6261895883c3078499c8c9916a21f440d488b107aa38a20f0cc9916a207843e8851d23fe0ccc19a81a918b114765a881a906991416ac290e8881b09ec0a5440989e23d92202cd1b1a123ae415a8d8e812302440d28091078f06845a843c5aaf646020a2c145286d0dae1499180867729a491841ab8dba26220afc15f0e2e10320afceeb0e3236ca048c0910356057c19d836b078e0f121eac11f0aaa0cf4b738e0e878f0f8c90f83c707760edc2aa8db8878b06c40d688ff023e1ee45c1436b836206b43a983c486771f8c0af93af036206b439e96d901b243a4163836b06750efe598806f16090dae46f89310ed50cee06c90e9159a2bdc57c8aff15e22bd4575833d075a47fc90f83f7062623f48c0891f05561412163caf3165e03145bd415f82be06a464c88dd11620b1c714431f9a1e34720f0ce550aaa39720d5c1b303c214a464c88dd02d606ac20488b10b8257ac77f8daf114622ac3f288ef134a0daa0f0c1b303c10b0e2168c8083c302440f082c30dea35442aa8d4885871bd463b41e1835623d445888dd063e0b0c77e8e5d0fbe0efc28e840903c236ba18fc3d5243e06bc1e18b388587155420240918586024418f833b0e2a1ebc45481b111762d52407c16b101d22ee2aa8e0f0f62237c08f833d26f922a647f811f1be61ee62aa97668f5f0f140d887538ea633643d789388ea71d4c19e8ca127822bc23a9cbc5179e0ec4b1893450f710f1665f8ca707c631fc1e2921e8e2b0b0c048831f06761c54488811f125a06c445d893116e205ac3a988a892634f5c61c8b6a925b0b0c048831f06761c540d88b8318722de2488c33b0e2a06c446f48ff984e155461848df95c2155456d47158e2a06c457987e70fc65084b6a870b15fa0ea4473878b0f722404481893f12e22bfc47d833d0af21d2c46f850314fd237e57a8aff0d322bf238ac1b115990cee38a833b1162047c46e816b058e3aec77d83af11520adc6d748dd9ce6155474042c7a7ae0b1a458c91118790cee3f388130cc61e2c0dc8cb9199e33443f187c12daa20cca4d83a90676320c46f8c6e8b8330e476f8e73111e30f20f0c28705160a340f044ed8daa1b7c4588276812306b404881ab0e2902460d582c30fce02442e0861d1f121f8cb6a8c090d0e13b23f1c3bd11b9024604881a915f50b0e16187e3035a32623f1c2c3035a02460d4809089db1b3c27642c38fc60b0c0d988f5835e2bea3f1c2c3036606bc048c0911739101672a83bf066e1012236c79313250b0e16188ff08da06c46698cab199e24c44cc89071852320a161c8ff08da06c447a87e3183a316c62b83af0fbe17e41618bf08fc7389c08f892d1d0605ac3f1492d8aaa24b474048f59ce630f40b583af023e23d4454492d8dda24b404c48ff88da23fc0d88cb891ff11b40d887d19d42155475d446d8fa211b447f8af1075a2baa47fcaf716021ee447f93550dda2bc23dcc3f715fe0cf4566446d88da155423687b92e5e2dcc0b58ae3023e5d8c45447b992d60ebc3dc496b96e21bb44c8899901b6241caf58ade88db2e7c2368ba316d62b6c08f8d25056e2cca3e8caf316f215544b587d11cd1151e5c58547245925ae5c28e692a9a264406d95eb15ad2566b4e9226921b025c81d890d15ad252e11b9180878f0f1c75283af1ced24e61f1921e878f0eec1e38e609263334caa68cc4807b549c33391a72ae2028401e92329127224c0044921987a2f2c488c55518b11c561f1891088330834890440d8e2a3682202c40d080a1062206d1ff081a47ea48ecc0324692446294921e921b2c240378b769213242438b87151b1524266c88eaa8833106490f426da55609b238ec71d1aca1c546af471d8e2e1c7470a45fb826a17ea47dcaeb056e2bf23ffd6f10ffe32823caca590f2a33520cec609033923d676e82b71b35078691981e121d123b615c8c7291bf0b149bb44ed89da1cd246ec3df243d232e374927d0d66299a3c3c787177523263da8335257d22fe578976116010ace1598a5e91770ea4a10960284db09b41c248b98ea62e0a452c20716c120965fa8c9c8dc320945a34427884e1b82320c6070c81187e0e1861e8ec303a43b042a58e7e0a921e8c03307a11f2e06f87ca911709fc96f486d8ca6243235bc0190d6d0fd62ed83f490cf16dc6ce407bad5601ea253c13f094d219610889e08e4302946ae42a5854a1c82428c06d189120de19e8bc2905f05f425b97b690570cd46454825866a2d0a40cc1790fe60f5cb15970c902b18143e18aa890231c8ca1a480f875e22a2406c91d098d200e2d686108fff0ee463c47e3875e22a415b8db08fab155c4c747cf9dda36d20baca4b02e91f162878e028f7b1baca9147af87620eec656436b86d60a3440d47ab8b864e323cac3b90776320a034c5a1267a01a23c3c2b716811e066cb83868ee7196c6ab4771856e) (q (ReplayFast.packedGroup 6 0x9fc2158ba50941024681d9097007601cc23391470cb2036404880a7245903bea408954814f0364002860b014e48c41e888ad116a4bdc974885b21d21d84ac29233234e0074363921f05460992053c0d9016621fc96b9589040e4c348c040918986562a039d09700e647540778091244e4bf4a2d80472a5a451cb1d9231007221b445a92e910b60924874922d01c65232048c0ef00e6475484b810701220962049c09d036e015c0534091808a1cf4048922d0eca1d549189233058e21ec97492f711aa0b44874805905a6038c04942d3840208bc1b582be85a3199c95d8299234e0afc13d820103b90b1e33880450076216c874805901c6024c100822f23020a4c05992f5057d024601d8091049221fc43d92e325ee0b1c918865108e210ca163c751163e48cc159d1a70142002212cc1070e7a425c01d80ef00e64754002860b1f123e348a38243116a22bc97488d110b60924874922d01c61d943aa8545246248cc275821b057e560c14b91a725860ddc90f4243a28e196401d8952820f425c077807323aa001430582432a4e469c083922d01da1532083c0a100760924083887b24624bdc0ca80092465090e84b803b23aa00143059147048622d4974885b21d209249d5922c8493024405e424383a221b410082032462460432d939e83c308bcad741958cfa09244a440ef80e6475484b903b005e03bc0f0922d032a489c97e91470432039c87495e7048506560f0922d207601cc8ea909704b21cf43b28755246206549194259a12e01cc8ea903b03c248b4077802f000a182c2a184d704b2549c8d380a1016621ec97b8887001248cc27890e900a20a2c0644259a12e40ec01791d5228e086432c9269116a4ba442d80e721d107860779097207600bc03991d5000a06840d481e1244e4bf48a38219048622d49748877017a02cc28880071339090eac7914683c311cc2618cc101a63b2a077c07323aa425c81d80050c163e247c680ef245a15343b287550e7a48c491982272b06469c0ca92270cca4dacb58818502e613b20cac2272b06469c36a84770ca2568c4ae8963115e21dc43689a1228e25dc87440efa12e3e247c68729244e4bf4332936b164229dcb5884ed0509025e04b85152cd501ce84b807301de1d9c3b680d9246248b46a79227020f11c40f040ef80e6425c002860b01de48b4048810681df03bc2a6410781d6025a039d097207601cc3b3876d01b248c49168479032a0b2c168810703c3130c0ccc6512b15065681d876d245a1d9c91884790eae48cc39e8b890986489c97e91470b665602083d22725fa1c7a039c0050c1601cc0cc922c80e7425c06c8073246240ec00285031d8a11e4083851509862e4491392fd0cca4dac0c280150bd2343407284fd058a526a083c02f016a21fc96b92e31a9a489c97e83d1228d0366050809d0a0a469a039d03b005e0014305865b2b6a355c8d391810142014c039922d0a9a150c07484d721d20a74064888910fa216a039c00500e6145428884c31722489c97e80151a1a0b146a14073a076196c6ab918100a656d48d380a1037e00bc00280b510fe21ec9718875012e01cc91392fd002a254407290e880e740ec210847308622164219807500e6041c32a8015221a48d413f83ca812f2e7c28b8b888123130c6a7922680470f5443d4015a076451c2d982070cb6355c8c0400583c206c40f081ad000a024406c93af012e40ec00a802323aa065466d402383660b4a00ac1e1035a001404880d9275e025c81d8173004647540ca8243050a005497e9625244e2b74586842d1615090e9d781ad012e40ec0ca81a503662c145848ae705b20edc90f4195843208341139147230248c434186610d79008e0d693af012e40ec39e876d0eae1d9c13f922d246648c484b91470b66008a06cc1ad02e609648ea8243234e0364163809720760acc9c98015228e08640ca42b3a0763e247c69309186e57dc9188a69044e2c2a06cc1ad05660c94b6781a501b243a41458b04864b0acc5688097064a40ea159c3e90565090e12c91d5035a549c8a381b304860b1c4864243835a2b44121809720760864192cb15056e0efa163c1b32d9e0694163424382e63e247c696cf034a189c47d921f04860eec3c3425983660b6a002c1e10122001412c81a515d22c8c2aa8b2884b30c9437a81a503660b1c2968258864b06940b98f891f1a0c9490f87ff2db2090a192c3e90dea4ebc0d282011f123e3416c91a7064a0f9412c86170a5a1d543b2846501b248cc91891811b1243a212cd47504b10c960d693390a510b6637a93af035a3e247c686272db214b484b9475245a0cd45a78af71c1e2e8456d8967174509663d2891c84871fccb8a4241906e3272002c1e1036600148ea81e1034a06b4120823b23a9090657988b911fe129c5bc4005800a07840d98b46800b02440f081b305b21b7499c81a502e600142df96cf0c3a1cdc06c923321d209041008f891f1a189c8d3827f2576451c46292d7117a0744ad092272302120c18d832506461e02002d339034a0014120c7ff243d00160d982d905f208040b983551f123e3412085ed06ee1fb41ba91a723ea09fc8a380052bee489a002c65903a2001445686292b71090617c851d23fe06b43868547003a1b8487482f90a3a06b47c48f8d04824bf41219231292640ec12c8479064a) (ReplayFast.packedGroup 6 0x6d413a9233021648c43338045000a425c26992270076475413d843703ba43a4117885b02aa460213ac1b50cce01c40228005212e134c913803b099e475425f8f891f1a090c8d386d5163e09ec91881dd0e820804117824523020aa4149837704ea026cabe42438142224c05d41b5800a425c2699227036a21fc96b8242836b06d49198005212e134c913803b00e212fc42d80bb21d2028421b91a6836b00148a3909709a6489c01d91d5097e0b1c0da9230858f00148a3909709a6489c01d807123aa12fc12188ad116a4c54974885b017643a400380a1234e1f2c90f8297047a4604101959c847b08f458842c1a5d202e2146c93700e1042e24c810a84b348c40f5d097007206d6802886c820f361c03840c7805e027420889a080e30a3481d91d5000a12fc038922d212e00bc05e887f10f64ba44af887525ee235406381072462089c23c87450d520b044ce825900f20cf402990e923fe46041169590820f001414691d5207601c484b802f097e02f443f88bd10f64bdc06381b5234e041c31182c72302014c106828703d50b1e3a8867d0d9e0bd411882bd05674a5439a41b5800a0a348ea903b00e2425c01784bf245a02f443d92f7018e1d44443827b0e1243a407982c700a202748c08dc3041a0a4459382590a160322063d09723aa48cc1599233245a09ec3fb90e901e61dec26d8b2480e3001425f84d3244e425c01a80bd10fe21ec97488bd25c621d497b88d5108648c4063918100a6083426c923300e2469c08382870c4607aa063d09709a6489c25f86830462139423384330c42041c96e91a680e3221c017875b0cfa10248748051013a0b1c8c0820d0522079c0da80710576031c091816706660ed49a442c78cfa19849e88231252a1aea154d1d507de1074695428da076475400284bf228e00cc10c9097033702f4adf887e832b00ccadb83d08283122c97e410b8eb60652048d4ef14a1023e189921e80e70e8c5cf4005a12e01cc2338005244e1994047848d008e54b4916923101220bc48d380a1033647543a282d3055248cc07c82bf11a6233c4af92f704ca188431186a481f30a2c14390e9230208bcac84091a28e0014913808f2a5a48c43299097007201cc246922d008e199421284671f1a02448ea821b0e8a21b4ac088b5116e48cc974893b0d9e216c05980f90d4a43a404d80a1230219bc02c83f5234e071439c929d2f6d0246329909700720364059887f25ae49a410f820923fe10048c0408fa12e01cc00292270122013417891a7014240ec08591d505a6070c017842508ce023c916848b246202cc43f8875028201d4327804f246a0984975408fa07602440029227009a529c08591d505a6425c03985bb038600bc21284670a06023c163896324621294146874508ba21fc35492eb10ea09844ce8be5266a014c8ff822d23010b4e1009334858f40ec84b8005244e0244026802f00e6119c146887f10ea2674029933504624602146c0b30136028420691a682170014913809104fe4a9a048d097207600bc002922700e6119c8a3810b23aa086404891472b1e425a047c02f011d096601781bf90b65b84ae0410ba0761994233909701b2451c01780b310fe21ec96b887525ee0f44918810b21d23c6c1a7918082171d9cada91a7212e268495d8201262248ca048c8b5011f4ba443b80b3007b001c03a400580e600f4233809104b2425c8ea82c7093248c4328850300761084002860b05a2469c0df80a12b1617c416990e901c6042c9198741051a1b1c3388009011e23144af92e325a6568c35084350f6e08943c7952e85a7028401d885b10fe21ec45e92f7036e00248c081e124650b4602282f0858f475484b922d098600ec07780bd0c42194443d923125ee2c7c08391a684b3024401e82498cce066e13f8d52812300f484b803b00e6119c002860b228e196404891d501de48b424c923110da086c45a88b725d224ec42d95a321d248cc071810b8eaa556a077c03b014f130ca7380bc8123425c039803d01b2451c32c8467000a182c7c48f8d2b16130c916876d0932125c9188091234e029c91980ef1f123e3402c810b0402087c10491ff23024ca40fb83192679042e3638f891f1a0744456931525ee2aac1329181054608d499495cd243e0c8c99e40efa466196484b803b21d24aec41f88c4814f1d84ad890e9230208244a888ad03a1024613c80ef0e0d00f684b807308ce02448ea903b014e00ec085803d2462089c328814110fe216c05990e9000e028403a91a710f209ec384893b2b4648ca0a0c22712be21d4ad180752b8248cc02990e92716460201ed09700e602448ea84672076029c08585030cce070c01d80051f123e1c7c58f8d0d221d94a93803d234e0284059887f10f64b8c97b81070012188436486cb246610cc21a867d0be21694a8389411286251c49986ab12e205943a38185020a159c3c588130bce1fac56a852b1395042e233803b085648b425084c3017a21fc43d92e325ee10cc3108107234e549c35a92dc820f0284ab9826523020a2c3418231265243a2053d09723aa00ec8a3821903a227bc45a80071105024681d9097007601cc002860b1f123e34048827f0cce066c053876d25121c14a4086d10da603c498488130a9205c40bf816d11164b54b3b910d2e9e47fc8fa918102822194446810a814f)))) (q (q (ReplayFast.packedGroup 6 0x240467b42a98f6a501a153d775268e0b22152c3ad191109660d881ad15a609640d2869516aa0a8e5a296ab15d90a860d28b5515da30e45a5429b862e0bda146c28d1601096612c883d2dbd09661f48259109e0a061d28dc284eb047c407425984ea212c6f981ad03620694140839b04ea2104425884504b10a0613a884b1a5509d61408274851b2b8c9eb8b72850306b40d281b110820e24140828d07362b4c14d8ca127ae379214dc33d07121ec43ec86a32782573c9ad428d850206c4420828d16b20cf40d883890fb21a8c5be83bb15d50a360d88ace8503210442281b107122b8c13dc33d16022efc08f96e684eb06c45aa42718bee3722134cb0304e62c0212ccb85170e2bcc56b897316cd093e23c8477240909260288268847b00cc11084792bc60f42115c6cf09e252620edc1db045508de367931880e701cc5d84235813a06520b7c16f0bd908ae914903508ee4882112c7eb0f1249f20ffc045266507f60b68dde831f1b540e393b9108e4b0a0a7c493008e1aec0c7814f0909023e9dc808e83d71bec39641e7830a05b40dc41e184621984998405f9baa0a9201ac2210069016e02d805e81b303646bb41dd80a626720edc1dd244611e481941bb83b606ea0eec47108e640da0edc1db21920a6c86841db854e0a848b141bba1c645ec14e91a2836b076c0da8209042a3f8a0dad145206e081c8bf41998fd2196c36b41898db652620a5ca29036d042e3309310820f1adc53b827681f3182469e40d981b2434414390c881b30a2c2ac40c784aa1a2488240bd88ee570205dc135065102e604e8188800702e400180bc816b16542f18830811f1a3ca7f4071a5ee2aaa02bc2932b3900d623b8532802b119c225400580e2015c00a824904fe199c81d8ba524620014100821503ba460400795ac800b01c402b801504fe2e9491882492076001425f909701b200bc01a918100a6023c269922d08f202d4b708074811f001425f8071002a09fc1248ba5018e48c200ac05700e2001425f9147011e080400a903b2b6246041049231057a119c24992270176010432c8433234e244c4428106802b451c367875700da081c2d98015230219f478d82b2811f451c02b8071000a12fc047903b0176469c84b803901f221fc96b926903a2194c9139231049e124c15e40bb80ae01c47c48f8d0d9e1d5c13c895504e21fb43f983f30e05023e8a3805700e21d5c00284bf00da06648c08053011e469c84b80f9021621fc43d9231117a21d44a8865b0cfa267487484670176313c8ff408f80ae01c47c48f8d038e09e4ac2814b29f243a484b8025015a023c32d867d29061e820d3d5432b1106668a3806d00ae1b3c0388757000a1a241b6873309660664ac381fb03fe08dc99c923112ae042c8d3419980e2015c344836d0eae00149c5851f212e43a43b9808e806b01b4344822b03f64b64027922714d2210c01a957682bb093420a82da8177014c00e921f05360bfc0f3405780e2001425f923300ae092481d80bb246205748c08215212e0364017818921d2561461781a72b65062601781b482bb02ec918807100ae092413f8005097e08ac96c80c7a12e489c53480d9033102ee0388dcb00ad023e9188005097e40ec2d980c708f229a4269922c80af451c00284bf00ae48c432980bb234e023c8c08209212e038607c95432afd023e085903b24661b1c0708071000a12fc11a8cdb043e47fc84b80d901f221ec97b92bb04ca43a4151808f2b99042e00284bf07a2042c45a40bba28e015c07091472462001425f814b212e026c01c83a70175015e8a3923300e2001425f8057234e1b1c0ae8c2f212e036460b80f882bb01c49198005097e3c6c87492bb118e042e974810680af01c48a39233000a12fcac290e902160a048c080570556425c06c8039017621fc43d888702ba489c269922d09b603220aed2d72ea1042e002914701c201c43b386d52b0a43a40e3865b24663e3481d8033212e216c43f88bd0216081c00a91812f76255c3418189105e052a085ccdb2b42252a070d23300e2001425f82790dee425c8d380d90d8e03e443f887b25ae4bdc13292bb185e0a8c874921f1e3648c432983d12afe40ec100821f01c2100c8ff4107a12e03e601c92da80e34754085922d03c248c43a281bb020e01c400284bf212e07ac8d380f9014202e443d92e925ee23541b882bf0402083c112918123fe01740fe815d061a0b7a0f5c667008a09ec38481dd21d208bc1e241e1851a06ee8a391d5037648c400284bf03d506ee8a391d5000a01c408381e12302080c25f81bb234e425c01c80bd10fe21ec96b92f724d21884ab941bb820e01c48ea8005097e425c01c80bd10fe4b5c45e81bb21d207848c0820306c1078633e85fc8377071c7c48f8d00b2565411e852323021fcc10181d1244e109402388db01ed041e8ea9233000a12fc08391a7212e02840dd8008820f041c168807083770b044634107a3aa001425f914704b2451c085922d23aa48cc3a181bb21d2041c59b91808377042c91691d524661d0c00284bf03c246041018293212e00e40dd80bc83c308f403841b5ab42069eb7e80b4821706d40388045000a425c26992270076475425f827524661d5408592310ca20aa48d380a10176562c43f8467117a07848c081b721d2038c278948d0a96069c9de42a980e2) (ReplayFast.packedGroup 6 0x34a17ec281050706cc6e94281804a0e941418e350be61b0406983891bc20ebc3ef8c6118161b2471095c30f160a0417e88008d9316942be46c581164cca360c28303422d52141c6c10342009436285af168a1b2414184848d930e945ab46c5867a1b040cf81a115a51b0602a80d284fb16942d88c0481a709f406946bd8f16570c41240d3874a24d40c08c9901a632721f7cbc304fb06a457640d384fa034c64f427d87de09f40698c8e84fb0094069974d129a241c1c4833d07ee09f463c4615993e38e4606964b1c6906263a88188873f1fb41cf84f688db1d3ca77861482fb05f42364017802e11b235dc7bd08d907e60fc846c8d6755042364133826611b2112c22508d9041e083846c8c1f183c236460d8c1a11b20f5c1eb08d91aae512846c855b0ab423646a994ee11b22dec5bd08d914b6296846c8d4b1bac23646a38dd211b213fc27f08d907560ea846c873b0e74236427984f211b2165c2cb08d91a8637b846c8d2b1bf423646718df611b20ebc1d708d90a16142846c84d709ac23646698272503a32ec5b30ae5192e37f846c8c8f06b442b441f8766107a316ccfb19fa01546324071a62a01c2314c6db0a51005e00b96b683f3005c0fc4133802e04ca15ec0170579089600b8224831f005c0c74199802e0662047c017011d189600b97be8c2f005ca1140bb802e02ea307c0171195183600b876283d7005c0f545fd802e23021d0c017074117ee00b94488bef005cbbf45d3802e5eda2e7c0172821170600b8e6e8883005c22045bd802e5a2a2d9c0172c9904d600b813481fb005c07e4575802e236a2b6c0170d65159e00b94d48ac7005c3f54559802e4ee22a6c0172711152e00b92ea8a8f005c94e4545802e4aaa2a1c017255914b600b927c8a53005c325402b802e00aa28fc01709ce1e942b685d28807100c28f821f044240ba28fd3e52281147641383f285b3332c2aa8ef0832f119c35d417785b25b4c65f40f9802e168407c819702ed114633186e685db215c94842118d120db2102c2ed08a20844102450588ee0bea039c0730c5a14142878b9c8a0b18b45cc44f38dea11b2278c4191489139e53184e713fa06844da44e780aa139a20cc39f083113ae3e081c503920f7409c832c89cf296c0d889b488331fb4bd2439ba2b6202c8ae4337866e5b0c713433796a6068419b8c9a868f18bc1a3433780aa38ba018c8fd120a036c9bf8c7b032100a600b81c72a3500961cd846c803f048c19b8030802f387c53280170052009400f89b900aa068420c44e58f4615d226dc3b9288d024604886c0899b0ea441987c107790b16162846c893311c482043a5874a11b2152c3af0549125e2d7865d2e9912169b29734838304140a141bd837a0704180446d890a31d423680551a6d12160d08b1a88db370c6994465871609d2229d649112a22621f3c35507cd112e229850d279910de8709477133e1e2c9ca8dab2ded10d673296af197110c682982072321109679f8fa304423c7a20ec9d923e2498c3a2925e841f21448c588f11fd1080e8bb91c704060834107913f205a24dc909441993fa27fc0154415879a36020bec17d04d610a2209c2b50d89104619f96608027004c01480ff017510366fe94b51c4106ce0d781b2812f025c5a842cf8b7a4c4c1ff8d7f10d106ce0d982ce85db45e47ff821d22410b3e5aa81a307a909b604182ce83f307e495588db00560e0c176826c881310243a44205840a3fba204d70d2b220f5a201d15f242a087482944018aaa2e7a1fccc992f2638a21f7c05517850f565a8805515d90f3e41a91f6879717a426a43b187960ec4536841887970ec47f782031ffd0ec680d8a6d227107e60be8021076107de0fc81f70c76218a18fc31f18dd0f16577855516b90efe6cb883886c3183428b869d2f0d078e2c787bb0b9d05e61b081e3055104cebbc8179026651241d8c26b09e50e9e2ab87228747145c34c89e886eb1c6470d436ba16242343e490b486c3048c1e742d18e7a0b42154c33705510636472818c82df15740b7434f805e216a19ac13b2f41082e158820a864b060447343178c122062175c64705d50bfe100860e85f7085417d42f187f2529a105c1e304150b9e31287cf1e05060e0628182806329aca2f927500610b661d888d8851b0edc3b842818be61c6a13dc3dd1c8509ce5a582d916a909c68f691e509864222134c1ad15a509661048ffe830306c40c08b5483d3182c1734181834a060430581b105cd06060d681b103662d1c5698281034a060412c928f071207a41348325169e2d542d582ff0f260cf42fb8af515e222fc3ef82f1132e09c449784770ac509a61468bbc83d3096499c81e90f4a300c18b4181834a0a041c4827b066a06041c4827b169e09a45aa93d704e62dd2134c26915fd0cd61c481e9169e2d541398b5884f709ec5de41838ce65214a7b41818302060c9af96f683d306040c187f503d10c960c081830fde07a20c0c2590c0651d42dc818103060dbc266857086334ac4b2b94b0862f0d34472921885ff4f5c5a242fd8dca264217bc1a515d90bc62db833d2ec2260c4cb858511390b9e5a582d98aaa2bb20c6c18d24e509660d8825885a740a4908908b234244f417e917484b3104c12c8b4684e311b413842d192121bc2163cc1117050b0646a82ba857b0b9c2fd42b38e22)) (q (ReplayFast.packedGroup 6 0x76408d86a887af4c4c03b43978b26162429b96b28653155c03b94a70bca178c1cb864b09a63c5c3508001070e0ee41948f7b1eea3dcc7bc835f0e8a3a1a194c5930b1201dc2ab94a709a60ca41dc84a5262606cc046818c8773155c03b94a70386156c352856d26250ca62ab8077294e1a8478b81c30ab61834269864b03660e5c02685e50aba164c2ca85970b120ca40fa86830056129437180df07335d8c5c2439780ee155ca5385e50bc6192c1cb8f611eba3c5c000838706be378a1cbc5570b26162417843818eca549a182c0b1005501de2f281750386156c2ab855d0b261624024811b00ee128c4f186b50cc21e9c0d981a90c1e0c062ab864718063eaa170c5091c0d0b761148398854303fc015427d8a1a145c70942038b2e164c2ae86e683f316342c8806a835f05cc2f6960f149105e609382e1191a0f246de413399f633c4632838117a500c60bc8133006206bc0d88dee835f00c40bc81af191e01546f941af834204ca0bcc1af026700c406bc1b3168d00c606b8b5501ae00c45ac84f316ae04cc0bc878c83c738641c58dd883af0fac8ec401f82460fec46488fd12022414471893f272a4dfc18287d32e6a193c00f418b8b6235a409241798772049a099c0d705422d4206bc0d702661aa20bac025030904ce01881331c6e068464e82a11c5206a460580d70182382cb3289410ade02fc1dd9601072e268c40d870b09ce041435685312526259427e8461097616cc20641338352035c0b98031004a05d409981b1180e38b41dd9649030a22546d54133834204ca0bac1a100aa00c465084f3193e1ffc3c640d7835200c406b8175036238b20bac0d70062068465080551c6d035e0d082a101ae05d46038c99111e38a20bac0d703421f340ba8bc30342173464f8c9d132a17c43798c9282eb035c0d0803102d60154a7a86f90be218543798e0a82670a8464c4115867235e206bc1a1191a0a846ee80551bc100c60bc81a1026600c406b87f302e638a40ba8c07004a32641fc811f022a0614709810527d2225406d82c9024d035e01881331c5205d4603833d09e638ac06b81a102f300c40998b5082eb04cc01896fe826700c40d686a1034a273c0d881a515da06c435083e916aa129c5a540d7980e3264b2d8ddc806300c40cf8133059a04cc018819f02f20fa401284e702720f7453e817518be112499c970d2e021d341748353061a1d6406b85c100b2075c12b41758062275c0bc8b57006204cc197819f02ea062c0f1848482eb05e45a2413382f204cc5a2817503c70eb4093417582ea05e4099971902ea00c40cf818b2e6a253448383f703c60cf40bc8b5483c700c40cf817915a5062e2d885af181505d6279817916ad04de19993b4826700c40cf817903162d5c0c587f302e605e43038025006211241ed81330aae0dbc398813702ea530c350968c82eb1eec93581e2826f0f6c62f87c12e0204da099c02500620f6c62f85f3031605e413e8611129a241c20b82dd2916530c39587270eb205d4099813787ae102497980d68267049c1ed802508921fcc0b983e909ce063409b82f3040618cc58380c704b6011409981f900b251ba16ec945127e009422482dd07b6317c1f4859f0f5a1f04add946f031a006c20f80d7129a241c4a088e30e56049c1d9830107f60a4c900441f9b9a4edc6e342038f4a0cc42378202882f00941ed84490fe605cc3a684170f7649ac0c24179834200c2093c1272dca358a093cb2b024e068463c412780aa359a018c4f30a0e05e424b812709e6141c0bc8031076e05246f08c61083d0b2e08286a8806305246e681290be60fa40608e0b0956385c01880bf0ede2d546fe82cb0a62144407981a900da302c0c6926e806305242558e17076e5e5c01880db0662250467e81250bea302c3d58dfc824f13cc2838179024e125e0a48d66824f0524093841f8afe302a093c3b702923184092894101b6049c6f097010d5905e664e84f30a0e15dc63c8bb92e9a25344838945272a24fc4a088e319160ecc20f849706620ac435e8c65059a05e45e1457789e6141cba6894d120e250c9aa85f3191a4dcc35e88370d9a31e2283c5c7193d12ae2558507076e03142bb819109c6160c26f40218be2184a009c02100250a463a1958281270a44049462980825d421cec1c70c5105f61ce817c8def07243c185288deb151c2f646f1ab4e2042112c67104491bae1f691ec854306c435082a088af0f9422b46e984123fe2373c06b00551b962ba83868dc33c2c78485ec8db33dac7b685ec8c5319f4314465f89d21b620a7c65f029d15de06d8941114e248c742857728791b7639c885c8637008400d80dd0342292a0fbc31b03ed025623380948daf454c23b8fec8da71564423434b8a9a20e20acc34b069a056412b4455840211544a78159069119a630486688d93479423891ec842f085c80b46c18ad61e921e9c7751f250f1eadb9268874b569cb3643898a9a17b2140c2230502088489442fd86260d2216cc0e703710a061138222830305840dc40d385b23812012c0d3030238a41c48c07050200946ee428181a606040d98def05fa3264b5582808713034c0c096fe85fb060406983c685030e9471540d3804a034a0d1c5b10f65034e14081b31ab20e9417e80d3078606cc1408df518c20f4c5fe40d381a606841408b470346) (q (ReplayFast.packedGroup 6 0x36323e9c1b31b1d1f460d98cba8f5306cc65c4723836632da380c1b3197918460d98c8e87cb06cc1f243e183660f822e4c1b31d8516a60d98e4a8b0706cc1c3838505d20f921a6c1b306a60d3412b830d06261ea2271c5b30a95019e0e28067026a01a2270c55700ee258211dc0310475022604481bc89bf12840de430795de16a45784191876e0314287871909c2064418384e30b06175426f450b89661376a5f81bc8827184433943cd8366364a070c69d0d2e03821b0c2850633199c38042698e32142c209836112da172448f84dc837b06f42114137826e51120decb490fa609a46e087d9037a1f8c1da87c9056e356a0dec3cd1bf606b43f183b50252061c3e883330e465dd415b82a711fa37e447181bd03622e4c4db855500f62e2418c8b948fa337ec0d88ad88e4737ec0d88b3084d309a41e6c3cd1c0109a61348dfd0fca05243914521875e068a134cdff04d214846fd87d11bf909a6a01942f03622bd46fe826916621f8c15b85cb16d11f962908c90837306cc0dc43cd824e0f343ecc7d917fd0f36290842319220f34391d6fb1bf514860d08b48803b148439185931f1e3da400e92b0863312cc29081b1107a547ca3a858d06311f8e0d98de68fb306a45a447d3834232423e8c05519211d860d993392e02215a229c6cd083e130c3b043bb8776114a375c6eb24851f3e0d988570009079e0d981e68f9706cc6f947c9825216c419995f8881306cc20447c7856e5342204c35308110d4647b839083eb06cc0f981f506a1150e37b85428d57464423b91888c931aac32447bd8366337c676838b19c11eee0b98542869306cc6f7413183660d22095c13102560bca3dcc445260e1dea3dbd1db202211dc8eb414d829a05d205ac607016a20c498485588f67139c00c80112a76152a3d7c5e902e90f7e0d983de8ae300c442642e38b4615c4171441b9c3a030464b4025804a106a0edc02503b51eae0128a02873b00941ce4185804a06121f4c02507d106d601281b487ef00941fb47a9804a4b4222bc02508ad1b9601286e48677009419d44f7804a13da30fc0250c3d005e01280168d77009435d47a3804a551a359c0250d6505ee012817a8cf3009433c41bb804a06ea0f3c02503cd189601286248f4300944c34107804a041a214c02508510b7e01282de8893009422440d9804a03623cfc02518bd1aae01286aa855b0094156478f804a5ac23c6c0252ef11e1e01295fc8f070094a8e46b7804a1ada2a5c0250a95150e01285428f0300948394773804a3e123b8c02510251dbe012921c8edb0094847476b804a42423b3c02521c91d8e012921a8ec30094913475f804a47323aec0251f011d6e01290e68eaf00949124753804a48aa3a6c02520711d26012922e8e63009484a472d804a48ca395c025228d1ca60128fe28e4f00947c1471f804a3c521c2c02507090e0e01283828e3700948184715804a48a2388c02523a11c36012912a8e1300948e74707804a45f2382c02521251c0e0128fb48dff00948a146fd804a40d237dc02523f91be6012907e8de700948074387804a0e1a1bfc02506fd1ba601291a48dcf00947e446e3804a4082366c02524591af601292308d5b00948c0464f804a43a2323c15f066d191625b96b4803f1ed400f44458966111231bd62510a90a1601282848c6705c437146318ebe2dba30ac653041223a2309d5db07190ace57882b315dd0016012800483571fcc0d54611a90a0b22307c75d2ab5066e01c819a81ab22f406a45e58e7e108a298c46710090ece3a2842286c71d0c211412382460adc1b183b327bd136651484d8895b139c294420b8432082c88a4213842612b2140c2810a6112b6a8584ad0c623f82256c2210959173632c83c6892f028424b45c788ce4daa2e0c0f7089d017e02f92ba83ff09140ff459f813a0f1e01c83c6820702b4081457f9f4a54d22bbc049016d106e8e7841b23a515be31b86450e0112662c794c0819b033481f923708ee48fa066c0cd207a11e491c40cd88e61262065c0cb000e033229ec79d0f3e14a229ac2770e721fc221fcd0517aa342c670886118d1087e2d8843e8427542c10f82128a6340a4ac68fe08a23155c3e34507924230fc02a8bc685d702ac03282ea8207040c13b44a78ab220e224bc02f01650e761ec970d0aa20e74aa34485824e11be15b842380620cda20fc025212d105e8df91c308ee4032206c7c30d1e167429e432d826a0cb21fbc3e52a524b421f5c6d10ff10ef61d4886b07790fa6276828487b7001c4f743978cae19649294329872e0ca21ebc2b7024d07f63678558830b07f40c24215842a44421dcc3b922ca081c80543b9844208247f84397872e46141039040872f08843744329a29a446410a8fe48453457c89082151fdd084e10982291fb50c0689493db22d10bc6569811f02462bba0f2c02523a9007e19e85af0766007a0ecc5570aba51b2046c02513a101de03b808d004a0ca2046c077262601dc2ab85930b120bc401281d900ee01342ab94a7038617942ad855d0d4a15b412d808d03c907660d9855700ee529c2c98589046208bc2528535072e07643fd866d0772156c2ab87a906010ee62f281750aae01dc026842283b3009403b81d9065301342ab85e50aba3f3c0c241d98b2616241dc80770aae529c26984a5065201342ae83d7011a) (ReplayFast.packedGroup 6 0x440c859919311f20e66b7e800286d312bc1aec4b1205d0d6e8ef847723cd0c96844901b06d2000a121d1b523da463c1438126841b1e948579089216242d43a28bee83bb00bc001887f10ea07748b382432325077610681dc862f1b34356864f03ca1af43a2957a831731cc5e0818b10350c2630d87ea860f0d54b4742f7894606f2178c1b100010ba6073800085b71c7c3ae84770ee50b1e3f98173260909ee40f87f082bb1bcc0ae871081cb039400042738cc6020a11dc5670a0108ce1d0800083fb1da43f840bb87be215c05d41e985a2491a0edd0b32206167c8b041a58cee0824aaf419d8ab215c20aec4770ebd05367f9847722d904be3a6875708ee1d22092c4a103b606f2091c5410379007623b81bc80032d5400e864b000206940f4400187aa067c00040d7a726025e27987ea80032b4c2db8001037a035c19e8b510846190c3ee86990a2e4d044a28b4f2a56160449f93fb08f61584a02400195a6000406b8b59084601de6db812680030bc4569801d0002035c5a8833d0f3e11243f684190c8211fc0ae827b2922102417483171696108c36d860f0ada162428a823b094a3de41258f6880030004569812516aa067c1ea4073825e151c0a6400184e601cc17882c702da0074091812503fa20ec5a287e707ba04e413d9491033a56543078077012e0002039c2f1058e05b400e81230fce01cc119827307ba04e4a48819d0e5e156c2964273824a035c178815c84670bc41638125003a048c0fe883b01ae13ac139415d96962d445a184230756049a039c2f7050a0074091812503fa20ec178854900e60bdc163816d030e2d5406b833d0fce181c16d8201060e1ba437f86fb02ba092c11987150dfa1c1c1e886770e4222b43ad80710ea61c9cb154307803a048c09281fd10760ac4178807316aa035c19e830705662d42183c01d024604940fe883b05e2152403982f716aa035c2db8b45075a0d6c1ae835916662ce459a8f51119900060008f8f06b21c9a17bc1230c0e00743f382c702da1b7c1b7813f0d461ecc13b42f18c960072163c13f037204965aa8123003a182c0d281251352192c2aa89c084e727144dd89c9135e0eac4e041fd96aa035c00e812309ce2d44211864b03d62d2c38585150476523a092c2c703f9048e5aa8b4502462d6406b801d0c9604920d6c0310fd504965c685f11695048e5a88b5905ee00c419b80d7168a06b4569809911562694a808126810753f4142407b810606f200ecb55024a007456981ad07a90076092813f03722d5406b833d16ae2bb40918173003a0bc45a7401d824a04fc0dc8aed01ae2d5c0918b55086e2d6403d801d0f0628f4139412581ae06945a88b57033e2b4c1838423024a253448388a1024d0c1e5a180d716ae0c240cf8ad3024a2534483830716aa0cf411d83fc860f049c5ab838b0612067c0d28307168a2d64018883726710c1e569812512824d841834309834a2d42183c30908450ace9da9444854f047c2d883392bf10a8e22c81bc82cb00c441b407b8f160c94601816509ce01ea139c60b0aaa06b4569833d2dee041444c886f131615e42118b4b0d324e140de4165834a2d540d68ad30b6e182c3c596f72c4a035c2118aed020a05fc215816504e622643f983a7270a226c5a681bd1232112a0b2c2f702472d540d696db15a501ee00e81fd16ad00765aa81ad15a616dc018860b07520b1c06b833d034a108c03d8b010c02047c2aa8ba302ca2dcc0b987f307b22d941cc8b3f0f6a110c9df88c9054e048c47e89010ba2059c3be8bad05ca24fc9ca8867003a2384493851882cb12142e5407b81ae2d540d2807b07b22d540d682a315a501ee21181ad15a601ecb6d81ad15a605945a785b90565059619e83070f260cf4b55889716b6041493c817513020594a43407b8fe601ec5a78173035a2b4c19e82f1912e04140ba407b82e606b41788ad3067a182c03d8aef165a0f1415383a716bd01ee0d68ad3024e0adc57689b7136601ea200c5bf03790b1e0d284010c16192c1634401907a069401888fb107a2d54305803110d2192c20048698c160adc2aa864b166520f606b83a9084606b45698b55067a16dc3d6c3250f1620f495f83fb0f5a24044819391127e25c438585790e961a642818a7f037907f61928663107a59040fe94308047008c24b41b3836656aa31bc1b30c6d10fe0d9843e877b06cc1de4185836606121ccc1b307310fde0d983f68acb06cc2b244af836612ba0acc1b302b111560d9845488af06cc22b43d383660f4a16cc1b305b10bb60d982ec85fb06cc17e4181836606020bbc1b302ed13360d984cc90cb06cc59d4435836610d20c6c1b303190b460d982d0858f06cc1634863836657c2202c1b308091a7e0d9869e90bb06cc97d48598366249242bc1b31335103e0d9840e90ab06cc6aa415b8366056a429c1b32f6121460d995dc8eeb06cc3ba484f83663422426c1b31515212e0d98a88908f06cc50c42db83660b6a422c1b31bd5210e0d98ea8908306cc615483f83663ac241bc1b310ad20d60d98eac906306cc75e482f83663ad2412c1b319e5206e0d98c68903306cc6854813836630c2408c1b3186520160d98c2c900306cc5ea435383660d4a3fcc1b317f91fde0d9884e8fe306cc42947eb836621521f1c1b307c51f960d98d948fc706cc67047d98366))))) (q (q (q (ReplayFast.packedGroup 6 0x2fea04bc7b1257e0fec3c588fd26c251a43eb80970ee110c615184fe803f0bc46ee8423024e0adc00f81a1056a3272154c941128a238c49f82a92ac21252125c2a309f500061258000847f08fc0004087810e0002091c1230001022e045800080ff01fc000408981120002204c53b00010f8629c800087a7149400043b58a5e0002078c0f1000103a6074800081d703ac00040e381c60002076c0ed000102160428000858b0b14000407d80fa0002067c0cf0001037e06f80008343068400043978812206a1c7c44b10090ad61da87c884d30ad4134437b8fea160a0f1c1e310890cdeb5c834883db07b43e84321a6721b7218ac5a5086d0c460b880b0804f13340bb4013804e004a081c37b02050c3e3298396861306cc1e942fb88ce1712175c467088d0b86233844c85af119c35f41bd894a06f2167c49d03790af624f81bc8513122c0de426d891a06f2130c4390379096621e81bc849714dc0de423f8a5606f2114c48f0379021e04381bc83cf1ad40de408b811606f20dcc6af037906c621d81bc8353126c0de419f892606f20c0c491037901fe03f81bc82f716ec0de416388ba06f20b0c45b0379054ead3943482a306a4000412d8f460a941ec926a824312c4828411d845210c4110825881f3179c2f480af0709039e2b3970c816f1cf441b40818b265aa2039c1bd0a7e000200bc0f900e60b34a53804d0cda4c4c11f822d016e4bf427081c3008e10ac00b81210906020413081e70a96039c25140819e2e13cc16681c311ae04742ed85dd0bbe020208ec1050a0616f4279832f071e110408e813902e20b6405884a907f2087c19b85070be2203401041218d4616ec0e1890b094a09b407985630a5a14f42cc82eb0de903f609d854a802f180c07c94a7009a19b4989823f016e4bf42dd84e10386011c00b890b04da03cc2b1854b01fa16ca00bc61b0c06529c97e85bb01f201cc16684e10906011c026866d016e59549f093130386005ca4a87c3281e0c54a0f873681f3529c09092fd01f24c4c0e186af0f3a14b2090c0f9028209fc33692fd294e070c02388d726261ad435780170ac62154079812102fe0dba090c6a3015612f409080d181a20002090c0ab0bed03f605586f481f309fc03994a70cda070c02380fd002e04843b886791e2e1774a5388d725fa116c2dd84e1009a070c989825b03e21a2c0f9933d01f25022090c66d294e070c07e8017009a09fc02382612626096c0f9854a81fb202c33692fd008e03f424c81c30d4613cc2ac830881fb529c02688d725fa09fc02384f3100e2154090861b008e0134a5392fd04fe235c40384f310aa03f4090c5bb0386242c252822508ba03fc015817106de02ac079c0f3000103f627994a7009a235c0e192fd09060e3c07d812100c203f40154121a94e4bf4241838f1e2e13cc02681c300e6048402394a725fa16eca0588d704fe01cc0e1817f06de4c4c264825b003215e419081f10449048661181b9299e17ea039c047009a1384a5392fd024201ca095c5df02e901ce46b879d038614b422d82cf0d4615b44058f1704fe16ec09581c31ee2467484480a1025a01cc99e412d9ee2406c100825b22e6058416b868523e104ae46b879d038614b42dd82cf0d4615b422d880910163c5c279827f025608b40a88153033e04b20a9c6070f7e1682096c5bb0f3a202c40486a30ada5c24233812d07ca05ea096c3e107824114922909f05120bec8c3412bae12058c277825b025a04ac3728ecd0d120f841e08337248a1d0492340fd81fa02ac0404121822e529a040c77110aa0dba023c12102a604840238d3f0102139c2a5417d86225be2090cd4f090e123402381210d461524a9684e702fa202c130853d28ea06040d8818d241e48542118745239203ac0f341b1a8ea139c2dd85570b7a19a40d8808b057a12bc170920e836351d40dc4181901651d435184e70a7a16ec2ab8353059a022c33481b882fb06c40be808b06a505f627382cd0b7a16ec2ab854f0faa0e3c125830f027204d40be81810ac20fa20d8c1b1000216ec0c6807f0ae6139c2ab84f30b6611ec075880710aa4b2414245798ae60684a04447ba42a483c211874501d647220d8c6710b7615cc27385570b7a000404582bd095e06c42bc8017241e19a423d83f88af3139c03f808b0aae13cc40388550b6603ac96482ac8ac3201ca3a454f8c12180c0dc4549a5fa011c33686c500011286620847108f2401a239d1b1235e11cc805435b894206f42a4854f06b640522a7c47108f2404a2a4c4a1037a479c80b847323c11506269844e8963497423b924e85c312c4211847b05c113ae34f87ea896311ec709401da1423eec85484a10039128e22e86352c720b321dec3bd02ed11fe8379059036e419223dc4230a2a1f1222cc33710861c643e9444b98b60e2c60e42e785ce0e2c38e8de48893170c0de44438fa225a44094387908e285c1c58a1a85bb1a74140d0530a9e457a02fd19721a6470c8e2805f2381085e14082dd0446085c7f543018d0219f427f420b84160c02152c173070d033606684de82ef0a940bb8864854b1f341528864886f17bca274419871633fa204cc730716319a1fec28306921fe40d1861087bb047cb2842c78c0e0b1a1eac0c10c210f1623b904287573f5487a847722010e9e3558ffe86d30d4c1b443a1a3e2) (ReplayFast.packedGroup 6 0x1d0c813902f028240b432b95d905d23f1a0a0c65b1016020c052c3e1106d00b6004827920050026052825f005a002414281c31e1e1b3c33381a102821a24294825b003e1eec2a284f70aa2205c1f280f3104e0b1c3aa93932ae1096e371835506b20d7c81182ef2039050612f802d1f6600241158285205240342358ff508461d14813848d05d240947e381112ba9029612f802d001208ac14281c30dc619ac052825b0d121b3c37b82fb203903a63dd801e814b198c00486cf005a08ac814900d2eee3ecc7eb80a1006e21ec97492f711aa02942358ff512a20a1c0d0815105e23f1c15f82d90e8a409a052c6e32b221a247e386f704ca098a016c2c5001209fc7d98fe1014200e4059887f25ae0424816802d04de40a2016c725205d002681580a5204e0024211873f205209fc1454009814a409c815825f201a3ecc14880a10402002446392e9016600b415640a5a0560294806825f1f660a140508009118e4ba40598003007612fc8128141090e40a2052c25f01d23f1c1ae8fb3014a231c97480b3007209fc7f0428b85ea0a2c0188fb30142196c059930310f653cc7fa42f59fc200e47d9428b86c64032132c35f203908ae132822b1f8d099617a87510d9e19f413283d30e6909968068fb306ca000c43d92f710fe4b8c45e92d7013a0bd43a8865b0cfa0dc480182850516050413290250c42188c01d8433032e080411888f91fe90dc632d875106e255c21b2c2f50ea2108c32d8fb30e1612fcab8822b1f8e0dfc43f92d706ca0dc61c08fe100720424816880b205d0d968068fb3097e0dfc43d92f7013a140c37186911e1a3c44801828505160dc40a0826506ca0d9c81286cb098a116a115c75104560bd21bfd5d510b64094016942a85eb1d4432d8fb3204e40bc17a8003097e55c4405837e85eb40343718fb301e640bc367926d20460fb443d888125ee23dc24590230dc60bd478b900320020d641b8437f8cfa196c3a885031f6603cc816837f2ae20fd42f583991e2e005c80190250142130c32a94392b150e667898f0f2c1e0fa21bfc37f0eb240ba1bfcf0f1e264a8433e84e70cb64c2c29487e92c5603ca1aecfc720064aec815432189be0c4409280cd09ee1132188c4a108e50bee3dd844685bf1c6c23b876284ab0b7c06ac0d506fd081e01287150e821d4a0fac7f9071630320bed3870fd505660188ae481ab03541e7413d840e14ca09cc693062a191a08bc5e3011e1512058c1c9038e1e3400f82df016203561ac8357233d02c60e481c70f1a007c1e782de811f06e417d953480b7192c2518423018e15a413084bf0c3a016c34186890d1a10749dd827f04f209f492e90af22ba03848da405b818e15a430e842304c2045c0898557097e023c340867f0cfa0b5c9dd8467040209f48c7925f1f3e1684058805b257203ca058d1ed215e0684001813d10fe0be406a408f818e15a4211826109a2129408b81190aae139c04785470b6602c420e827901ca0c42058c61d08461a1c0588353059a04e428b850d1c26033c222413985f249843668f9f053605f492191f906ae1df430982c50dd502c634386850c3a108c3258159016249743668f9f241e1a642d087cb1c5204e41208c1f0182007a058c1f5095e0b1412d825501be3c5c05841f58a2e485434e87450d32347416291c882b3063490a920f0d32145c714408f8c3a108c08284e70032118c04786852b4e016c2d08135031a0b3490a902f08f2483a047c6390c5e139c34793bb011e1f0c1dd818d059a483a063c4a5022e04642ab864b09ce1354b1294610cea4e042ed84b30b66163c0bd839903ea154c1ae86a1106e1cdc07584b11e2e13b4190948b02b21154063862c896301f4156435d8c961a84211883704fa04820fac1f303ea01742578031106e0d721ccc4e728c216cc02784a5270205ecb1284d5096617a433a8117020a18bc32584bf0d0619f4350805788ce108c41b82d7016a08041dd91ed231e42bc92f839900ad0eee28b850d0342331c4218eeb1dce0eec623446788ce108a252c63b0c96227a251c2f1106d127e31d862f0c96139224ec16103720bda24dc16300d512663b28683032d125632c8be2892743b48a591a91186460a248c1610379123e1aa86b2891b1d5433384d3002e55c2245d2ef0d65121e3a08422890711241a9447b8cfa065a233c73d058a0b5a22ec3a906b21e8c00f445bac7a1d1a226c359003d112e018885c888f0d7c00f4441ae1a007a1bfc37f003d10e63b2865b032d045608a842287f70a8c11f82bc85070ae421140778a2a108a00fc3fb0506007c6de8de108460fec141833d0b6e10e403b8441088e182ca1083a9089615543d682b71af5112e03b8441088e50841d4828307f60cf42db81a118fa0adc3d6444787f60a0c6ee84390342111c654851500ee11043f3833d18fa0adc15983bd0e16523a223c0551bb91106141844107f60cf42db8439034239d4657855512b62534483844a887310e4223444baeea360a21cc1a10c9610e2223c2f11bb910561678047037901de21182831bca105403b83fa882b3a2c1fd81a105e232b420a8ddc888306843fd82f1087237721a1c56709f1045603786430a2e1a744a293fb272a0d0c08a443d8966092a21dd1c30e86482a21ccde1191a05246f14437854608fc27f423387a608cc07943fb82a2)) (q (ReplayFast.packedGroup 6 0x3c00d804f04a601f4079823306060194030943900ae19fc33a8d970ad2045a129c15b00520b5c031422989aa178433a82f102b6108c121816d00c6192c0a8861f0a3e023c31d87892872163c2cd808b0579023e047852882db05d435b87ab02e6013435d415386aa099202fc15302da017a0d5c09d0b99067e0938423056e0f5419b418fa4a2478c3a2924c82b70bc4325816481f70b842ab814e80530bc40d580310846142c30f82430cb61a9412f8f17020e04140bf80fb0856096413084d1033e08a4079818f063600a4359813900c215fc2e940fb835600c4211865b0d4a097c08382430a16187c26a94610bc2056c07d82528353108c20280c10ddd03ee03f8087035200ac07d95350d71094e0a881a101e628e418d8649023605ec15e415b84be135436f85e128c206ac21186a5020e3c5c121864b0a16187c0d0808b05e606e406e83030c1a058c12982bd0d82163c2a8815a84bf06ac01884230cb6192c285861f034212fc142804d07961eac33a80b50092078499a89370372001412f860d05a20dec173420d84d6007a0d5c64b05e2018c350883682db1d14b434153887648420a7c64b00620bc441b804b0062108c33281510342054c1708d6d2a76009c28580dd0486018c07982f3029d054e0268285009605fc018864b09a21994178861f04c205b40d5826b0056054c0f3c46101a213ea0d5c04b0c3e0984026828502fe192c018866502a2068435d86b30612006407980f7012a06ac15381e7088a15343dc41e788464f4413783168357037c268861f0c4a010c045866505c200c42ab864b0b9e0bc427e81528303134433280d582fe012c01880272b4e079a013c2f102a2000425f80270f561354325867502fe178425986f1068e058433e8689059e137c0bd804301d6022c41b84832666083425782ff03364502013c15104b20984013855d02360232013c6cf0362098412c95a70002035401385c1054e060439b8733087a037c248418184c2569c12c80270b8206c40ba80d5060a1fbc414856714de2a82099c01f0f7a0f0c1cb402781aa192c12c83052b4e0bc40d085eb02e6151c192817902c604ec01340d58c960bc40d0883701aa17ac0b98027064903560c0864b05e21f3c41b82290b1e0134268826104b20c14ad3800102ea170409980e504f20c4421e86330752084406a81f9054104cead385c105e220dc026815103420a1407986b3015206ac1bb837d046e0bd419683b102650c9618295a70002096419285470bd601fc02683e901ca10f419382110cfa07e42484325ab4e06c413082590b820a9c13d804d04c2054418887b30d750c4600080e501d610f411a882d0e6d0c16000861f0cf6039421e42a78a4619f440f882d0162153214dcda91de633344178c53056e0a9a102c30901620e1c1ef829b0409048e0a8864b05e2013411488370f9e0d4c201812285f715d418242f5809a037c12b42f3811603ca177c55906950b566788bd306662092144c66505110b2e0b987a0857f1ffc168413b827616843e087f68523202c9e9428b8fe205dc8a7421587723f7410a912484db3e9c2128ec88317007c091c419104901ee0c58c6e802b0054091823f009a03c4142800100f609b44038665015e0a2442a960f09d90a262ab9537011909b600a8001009a048c03d89ad034208fc0788285015e0ba4144826d29660c2400881710a820dbc3f383e302ee08d2143c41f07da422213bd13907da1caa00ac0f1009a134c14286650daa0054008804b0d5209da11ad14f213e43bc92282352089081e35486650b8d079e1b782e083c71c5c1ba407b81e219940414025840e00943a287430e91018e20e8422809b19b40268063002a005c989827f05e201ec0f38289106e108cab881e304873e7c7b887431f4d01ee178827f002e018c78b81c3009a19b4a53816d002a05ec0a8931309c200c457282d50efe1b44143828b02c601ec19a82f3054a068400f83df04850a2e2a38304850f55c421182870a8e4c2c30482d9106e1072143c17b02c601ec17481bc848720dc12a41e38cda013400a94a7002e4c4c27081e727a64c2c0bf88d683bb181c057817306ee1e820b6c01b0226152a031d31303ba01f4031827f09a603ca031c1dd00c60a1c0ba816d0d5200c4211804f003612fc00b9313040201340e182f1058a08cc1748f170f9e20dc13781e30486143c19b8324850f07740a88d6d04c200c400d866d009a005c98984e1038605fc17882c500fa08cc269815283bb00c4026866d0386152c0ee82e10b66151c00b84e109a60bc478b863304fe033c0a9c423106e016c0a99439083909be00f812703c6060c132cc190c2107760008031097e005c989827f1e2e1a94132826f0b16180c30385990c0a1fc40de8f291ee23c7c118930103b909be02681c30a9609840a88547006209fc13280f30342046c0c98105002e138421580f706360bc413f8f17097e135c15193bb106e001406a882d09ea0fac29182370486083400188851252146418a841a84cb022c9894263859604e212fd1f120aa0774859425b87b2007a115c87f10f64b5c97b89ab12a5005e32580168283583c00f402d8622137a004c00920063ecc211802d201a3c5c7f081412052085c3a28653078e409c174809d1f8d05067d9800920063c5c7f0802d201a00c4211822b2056) (q (ReplayFast.packedGroup 6 0x70c07f92e10326030401540b9803e02ec12a819d09d502260088409014a3c5c17480890342108c1e9800103c205cc03240a5802203c400882850daa0f4c0c481a1002a108c00082e9014a001405c8201018e035432d861f0da609ba06ac6910022108c1f083d30002057c16883d71701031e8b081db0cb2495a05cc01101da029400282e907a60a140c4865b000212fc21c84990cde0ec41d080c701723f5480d82ab0169031e8b990cd053202d205cc0b921ba0a4c05a40b9897e0aac05c80b5211102960088409014902d60d0801108120f843de81a90fc50226078801080b70ddc27640278cfa0c9a00dc44901120af2008c011058a006c013802f80620b5a00dc64b004e004421182b1034200bc02d85e709a212cc092815105e20b1413c83210752006c014c0b50a1a145c01488428037016c268802f002217a434a803104f2179c190827f058a1ebc07282f102a212d425b864b004e006c3c382a5018e1144152832103ee035429485510262084c16a8009049e0b4a06ac63b025a1fc41b440c7818e16cc0fb8543018307e49c0405b805e1a5432580270036004401884230562068425f84d502a20bc4072877b0d4a0b1402682790c660354298804b02fe0b842ab81130ad2139c32e80c100b62144136405b89ce016c2e940c189ce108c13e80c107521dd40bb817905de185c09d868d0819035632584bf0f1e1aa400f83bd0182143428b8c471086331c0148274818302d438a86e90dfe038438240b5803e02d41c580c110861ea40c187d2818317cc157843e816b007c05880290c8616b423689410d3a036c1cb95eb17b902c63f28831106a09a440c402f81d60042013c011004e06c432d802d81d6137a013c2f10036004401881a1097e192c01384d50cea12d407582c504fe137c998802d106e0ef442c80b1094e48f41459187027a4112016c01105e2009c26a85e9058a03ac13c827f01ca054433a864b0036068425f83550f0e0e141528165016a0f9418584af242e48240048495224644ec12490bc804f0044018801b0a16192c12c8261004e05cc075817502a210ac25f804d04f204140169531054900b641b83550fe604e4859905522c246e400180a1005e08aa013c01101d6009c00f8031058a048a013c01101d603940a8801f04c2192c00d850b0846068401381050f1e0ef401680c110221c0441888350a1e068a060c01f0062108c15882c50f9e00a403392751282036c027815280cf0a6c68c404fabd611f43f0402d8022006c285815101ca03ac0138105003e098432582b103421f7c016804f090215ec2d285b11792203c420404f803606843c783bd0256023435b8175003e0964285801100620e2c35282c5009a015c02781c50ab2019a027c04f0b36156441b820480af108c3f883e303d1013e41c83df09ce214c07e849a805b007c325802d07160d22016c0310f9d009e130842b0c9600c415881a1058a01343e7801f0846009c1c58029062a36a47718191199900a600f838b1a3e0e3c669833907b9009e00f80270052210c427883f071e10d43d487d308b203142d58d731fa208748624029862a1c8c3ec88611081009e4188315105d006e01880270022006c01480e5088900a60088031003612cc26a86650d9e0b1423d81e72b5a09e402682f10c96569c15881a1097e4c1c256855b0fde03dc0758173003e05440728029104e030400f818b0376015a014c423023a001402785171a3e0e2c427401b80220bc400d867d06d9006e0188737068e006c014881f005a05d426880d4805b004401480e502a200c439b80eb0c62108c15881a102e605c4325873904fe0844162802d018306d4194845d042900b600f802d00af1f8c6318bd108ca33b2016c01f03760e5c09981830926145c6884029802203ac00d8423097e00a4828925d215e1a5c34e804d0006069c8ae40298036004401884230a1a145c35282c5009a1cd468886890239006e00884230cea09fc13c821101ca03ac1628321005a18c409083a7023a0eac286829d19c5004617880110062108c325801b0f56135433a817f0bc212cc01386f10cfa00a406f835b01b220dc09040298342006c3d584d50966004401885e102fe19d437886890cfa009c1788423097e00a478b80c116de015c02780d98a1a145c42182b71b41030678b84d50bc219d437886890966192c211838500cb09bc06c81268053006c3d584d50966004401885e102fe19d437886850e6e0bc43258029106e20ca030ccf100f604a40608ce7109e104c688402980521aec0088031003613542f087ab02fe19d4378867d0966009c17881a116de067c02bc6c923dd013e92e918f215e46d487e869d0222000a00dc0110d9e013414281070022006c0c0402980221a54a3084b70d6e035400dc5e3029d00460ad816d0d42006c00894610d2a03ec014401b8d4a1a5400d804d1e2e013c026815b0d2a05b403181511ada031ca1c8028809f05b402481510c3e16cc156819314de08a200dc15b0d2a05b4031815103421aec014801b009e065c34093bb01ba03cc0218094809f080430f82f102b605b435d801b0b6600a421186950d4a1b4c082806302a2068425f94390cde1a0434193bb01ba0eec1d090fd215e45740d582628037056c142802905e2108c34a824302da05fc08280630c96054430f81a1097e) (ReplayFast.packedGroup 6 0x442137c0012cf903f600080fd084503ee07d8422815f0004057426d8002197a135d6d1084509a6bbd842281bb108c00080dc84cb596421140d581aa108a0acc00102b1030621180010181098e780842284c31cec211425f8002552212cd62d08450956000962a84a7108c000959a849f4e942114249a746108a121c00107e902c60588422846f1c4c21142358d36108a119c717084508c60008407084508ae28484228453144c211421d8e96108a10cc69d0845085e34c8422842b1a5c21142138e32108a108c0011925082e0008e06840f1d3c21142058002382a101c0012645066633c8771033213720fbc001036601ac05a9529035107c600089a683df0f2454041ed81a216ca0f4c30f2bb1078610694ce83bf123c07941dd841600220edc1db03ba06840a883e70262480a0eec1510ac9076e0d0813880b7209c02d40b78c3202da0e2c401059d058e0b182f6806b1cf401a406786aa019a013c73d004d070e39e847a803f0b2c00f41bb8e7a0a420dac207003d06ce0ee801e83631cf4275417d8e7a05f20cbc73d032d06be39e95bc81f303e400f40e781ce007a0d5c73d287106a6152801e834f1cf413940d781ae007a0d1c3552965020e39e8082833f1cf41b0419d8a86007a0c8c37b003d062e1a6801e83071cf418c41818ec2007a0bcc73d0c6d05de1aa853482e70e7400f41718e7a15ba0b6c35507d1057e1fb801e82bb007c39e81ae82b713dc00f41538e7a0c9a0a7c39f003d051639e851c827b1cf428d413b8e7a08da09cc355078104d639e86b082670d540a2412f8e7a1012085c73d021504b61aa81ec825710a400f41238c4e007a08ec73d2621045e1aa959482231cf4985410786ee007a07ec73d186d03ee39e8b6e81ef1aa400f40e18ba6007a06ec73d29c10366b81801e81ab1cf43bf40c786aa1b7a060c73d27a502eea61801e81734e4c00f40b5a672007a058c73d27a102961aa873881131fb400f406b8fe6007a034c383003d01960b9801e80c30dcc00f405b8e7a1fc202bc35507c500d6a9a819680633f1486b847721b500a61e18126802711dc7df40118c3607f2007c03107e500063258029002203c400786950d4a0a1405d80150c3e0ba407680130812108c1f08001006a08d43db81fd033a0bb429a809b00ae016c820909d229a08642e6405b8e820f1202bd2390e8248ea01ac01101e2003c3528285020e05fc34a84cf002a068430f80ed002610241f084bf00ae095c12e831310c60f7c2ac82c70fe6067c2c985970b123d8c37086d9006a3ce202bc01101e2003c0a880ed0026015c10b82fd129d015e00880f1001e02ec00a8151034203b4009842307a600041f0850300b6007c35d83e30366015c044838b06760b6c410864480b70044078800f0d4a0a14083810500c200a42678015034203b4009840908460f841e9800107b20de43f883a51886016c16881a91edd01860a881a10022108c1e9800107c20182014c01101e2003c352828502a2068407680130812108c1e9800107c24f4412b894f020e01a4014810500c301841ef4029802203c4009800f01da0f4c142840927a2253c12b80bb002a05440d082e908460f84000873700ca01a41ec88270f7a0e5c01483ab056e103a034c01107c2000400980ed002a02ec20483d30e6e0194078800f0d4a0a14083817f2b4e4f444a78257099e06841748423046a1edc13d80b50bda0adc796840f1035019e00f80b907f9015e035869d00ae2f72032c33b104e019202bc0a518e5003e0088151001e1aa402b81d9058d015e008801501e203b4009840907c200043f8805723ca406c23b91ee80af0684008840907c2067a007c0bb0342004407883e107a6102400787370fe20f8c02b848523b9003e05d8011002a0684076801308460f4c000800f04de019616f876e801f004478b81a101e20ba421183d3000201940d083df0cce0044078861f0d4a156430384cf017600540a880ed0026102421183d300020f842818323001e030402481d5011a07ec034849f0b46019c202802902b9019e00f80d500ce02c42f780b90f321c3a060c00f0c0e4ccc2a5854703e207641c4400f801e07bc99940bb802200540d080ed00260f4c204800107c2140c05d864b018e0ea42118f170f46007c06084352ad6250448f80d50fca20d4339870081ab16b400f826f0af903061d783ad1906030464340c788461cdc3f882bf188503062d697588177004400a8151034203c4076801307a6102400083e1097e192c14286a50d2a030406a894f0176181c06380d90e7204cc19d82db04f6191206cc01107c21024078861f0ab20ea441b9488818f0ea417680c681771cdc05d40d58c3e108c9e880d50fe20b7405d40d58752156434f40c7803e04cc0ae812f080a0a5c2d6843f2eb233b2060c3a90c3e080412b93d1017620dc30b40bb88461fc462182d104ee066c14340b98716054c60681a31c5502960d18d1e8113206c4278c61100101ae0358d1f1062316c77482b90b6a245a035d56b1702250406d806b2bd623b4380406b97ba0ae440840138c96004417480ed02a202940d083d308120f8478b86a50c6602240ba80b903be05d42bb80490c661a942678661038608c410182c706f6115c30685fd002604d4340806b05f502e6013857700923c5c33081c3002a077c11880b90092)))) (q (q (ReplayFast.packedGroup 6 0x46001800704f20ba400a80310d220eac30d8f170282085c24380510436002c3298fad1f9a1b9c7e9886d078e22cc04d819b11ee25ec216879b0ff6004402d882302ee1ddc7e540078062121c028821b00060054174800b0ca608fc058801d1f5a1b9c7e1886d00720f1c459809b000e23dc0d2846f014a0e3200ec65307a200cc45a8877007a01d4029905a80171a447e890f3188a418c1ed8194800700c4028821b0ca6121c36a8279001e1a4400180f3003a21b401c88b510ee002c01e84df1e3201ac826400b80620144243827901e6007443688b311ee1b540078691001604940908d45022e01740538231028a1ddc066405d868a3c62005c03100a2121c13c80f3003a21b445988910ca6086c1e3800b00721b540078691021e19940f882a70462012c2af80a7021a443a00ec6d5001e1a4479290ab00d60072001c03100a23c5c36a8279001e071c15b805d00fa022c04280df042e086c329906121fa43c443683c7028222cc45a809b0016028c87d897b25d200ac4248003216e169c07f87970efa437a02ec6d5056e00c4028821b0ca6121c78b8279001e037c0d082f102a243e4798906121fa3cbc878886d078e050445688b3116a22dc003800b0146027c87d931512f64ba449d8849000642dc26280430126085c04a846908ea169c02e87970f36432c3ed87790ff650642ec812900f5024e0d080df001e01fcad690cb18ca30e430a40519e2e003c028809301da037c861409380a2024c03f808b0daa0adc01880ed090e3c5c007915920da4544ad695d502aa4472049c6d500a20adc01884871e2e003c10c8217012645748ac906d22a2032488e80e30152430a071c0df00a1032636a82b71e2e4544836803b04f21bfc02e8135286e56b441382f90472452c89d83ed068223ac479887d071a216c24790c2812703b40284059885a1e5a028c031090e3c5c02c821901c6005436b82e9012602c409a84d701de11dc3c8915520d6430442d8827013a014443d9149110e0a5406440ef9f821ca47f78fe71f5e209caea8fe525d20fb414a82c081270bc40d784d701de11dc7e08faf01263f6a077d11b20d6024c86040e380b200c42438f170daa09e40078fe901e63cf48ac8477014e0abc8a840598062121c78b86d504f2003c348805901e63cf48ac84df00d7029c157405980623c5c13c8015047e0ba402c80b127d601ac7e08fe71f5e3f6c054c03b02aa216a035c6910f2201ac8639059217202a428290c081530a3c07d90be80d757044388873262a21f442d847e80b3121c8a98fed218a41c401d8227037d00c678b8279001e00c48988015225e01647ef8477047e02bc1748015225e3f7c23b80732272050489b90671e723cec85d834f10fe4b8c6e8910712fe44e4386880702b207f40358821060e44b41ab912680b309e40188f17001e03b48984031806209e4007908500b203b47d8405984f200c40079085002a420c23b822113de0144174905c80633c5c36a8279001e1a4402c80310e120d6c80a866507a208c445987fb11ee077c1c84031815209e402c8015013a038c01882e921ad038e13c822101c500c604e80070d2209e402c801501de0ba401840ef84f227bc071c2e91f89016678b827900b205040f28f1704f201640d387fb0daa0adc00780a9013602740778629116623dc0d183908153194caeb40598ca6576400782790daa0adc077865300b203b486c405980723c5c13c81c701c602a48f581092bae22b4005890f00b1050640581a680b301644249109008600ac07f91bd0efa123c17240efa3be038c86b400f8766003c13c86d51e2e03bc15b9083225e194caec80df21ad03be78b86d504f20ecc2f285030d220d6c0878665046203cc0539087226a40640ca80070479029e121811704ea0502007c4710ca20ecc2f2827901de421c1d98f1704f2194423880ef20ce010437c80a70856140c348800f0ff60ae4840862917c60e4c45688b3045623dc4438391022e0eb41d780cb20b9029e84491390072029a007cf170daa09e4348842b0a0611c426f83b30462037415e800f02a60a8c0e2818102ca59bc8b99089227208242618532857b03742388503022e054c063824a8573209c15c81c508950ae60b082a325810ade02382af8cca08c201ec03d078d035633280d504a61372156c17b0a7a4e020ebd1c103ae1c2202dc05b084502de05b8422806b00d42114027804e108a144cb810845070e0e1842280bf017c211418f831e108a000c0010511007e000801e8377108c00081ba836b00040da41e383c6108a0d9c001036506c60d8842282fb05f42114197832e108a0d7c423000206ba012c02508450a9e00082ea854b000420a40f9800203e20d5c1ab0845011e0008046834f108c00081a685431044211408388460004041419f8002067c211429d8f8e108a0c1c4230002060a0bcc179084505c6211800102e10a6e000844e81a7000406940218042108a0aec15d08450a6600084c8852f11b4211415382a6108a0a2c145084502460488422851b0a34211429380020fe209ec13d08450a46000831e85170abc21142878746108a09dc13b084504d609a8422825f04bc211410b8216108a13ec33f084509ee3778422824700040914277975e108a08ec11d084509d6ac9842284e71224211410f8002043a088c4230002) (ReplayFast.packedGroup 6 0x69c1cd86cd23da42bc92e86eb05060fc401c800f241e497c3c2802f231e094482884d9039901ae01f803b0c3e0bc4000806b086e03cc125807f010e12ec3d7802b01fe01cc242805880e7187c0a081650ce205f42b381ac80d7004401d800105e230e40a882850daa187c0c3860501be123c1fd84df00ca16242c7859102f6196c07e81750112041412a806b0332035c0d8806102e64e1c0c682cd072a023c0ee862c80d7004401f878b0282114c02c846f07e236bc5f993c91b4d0166138801080030a1436a861f0c0a000415b80d501e6033c06880590b6609ba01dc04d0076187c302808d0f1e1ebc0f3806b003a092c06f84df0216075437a406b807e00441788c3900761ebc0f3878f011a187c302822900d601cc06c86f5008a03d407980bf0fc2229c06d89711282008409791df08ee081a039c03f001a01cc1418d2280e70044114816523d901ae01d87af03ce187c0ea854a80cf004401f8229050608648f340638602065a02ec587002100ee00882f1007601dc4d8403b802200fc333803b23da114c1f8920f0aee07fc005403b807e05fc0a88605090a00ea02dc59313e100ee008803f1e2e199c0c391df0e123da47b39085233600ec26284c102220284403880b016621ec97b805b23d2095407981ff03ae209c02e405b8d8e4aec02d826680bb015c0bc81930255016e01f860102d61f841b3891480b31e3c0b680d8801b0bc40064055890a00fa029cc830426331a028c42d1c39006628096a70b1a0062006c00d0021012e010801080870a7c15590ce808300440628260805b03c4016403f85e20d240d087cb00aa184201ec96d043900de0de801505ed00460d0801104220154102401185e2082a006c00d03420a4a006c00d04e6003400880770bf200dc0c3815108860f32006c011187200343fd8165007a16a405a85c9002200844a0827d079900f6006884d1096004403b85f9079a0f2401089411286036c48d941703de17540b481670186131c265803b1b3100360938037002200844a087fb02ca09f40068dcd016a38da006c0770042251c4b8846f043a08dc10383b7129a241c4a193551236250406d85f9282e07bc19885d50bae05a40b380c3098e132c3fe842100761954059887f12be25e400686a70c56016201bc1490023049c00881a1193900460d085f900ee149c4a1935500221fec0b286110dda17e403b8527128e25c44a093610b5e11bc26d829d04d60244103870b0d2208d401b882b016a328201bc263241e0b1411f8c6a80231fec008401982c611840d7401180220bc40b240138096010c26f401180260b1400840138032004c01b8083050a1934001915f2162576406f9100806f004c00c8083050a1934332800324aa457c14090b103365764261910105d2497200cc01304fe00648f786671e2e094c0ff90b1236e498c82980a11126125a00cc0c1002609fc02686671e2e060c12981ff0d86018c01b803d23e647c480d919d2112006418e9697045a45ca01ec503090e42cc39691b920aa028424b822710fe21ec0d0807310ea4bdc03c8267027e0d6403340378c7a121c6214013800a03f436a80dd0d22004c1c5820305e20d2403b8021128e25c41038037048e04f201bc2b10509004e06e84e70cb603f436a80e90da2056c185801302a204c2019c18f090e492a00ec23f09b90066844919d22164794050803f25ca00da009c247049a0a12008c15106a5003e32d867d0355002e09084de800f000c142866703fd000e0078031090e0144329821b0006167c005801d000e42bc8598015214e074445688af262a23440db801120f6427c05881350d12096c11f966f0025001e00180510062003c0038019002a00ca00cc00f04f23c5c0188051000600740a080070ca6086c2cf90ad10be22b4457931511a206dc0088018806709e478b8141003a002c10680510ca600c410d80030b3e09b413a8033007a074445688af262a23440db80111e42041c83a403d8436429483b814b10bd00ce13c8f170282007402886530062086c001859f016204d411f88270066426485280112636217a019c6530436167c0e88477115e234400880ed1f6d007602886530062086c001859f090e003c3988705002a1dac0e888ad262a06dc3c080b1047e11dc07687028017014432980310436000c2cf8487001e00cc00587310e0a107c00a876b03a222b44579315110e23440db8781003a02c43b684d7052a032c1d782ba8067014432980310436000c2cf8f1704f2069c40481411e4e3ca40b6400b80a2194c018821b0006167c3488033065e0fc4005836b0f9500ce01980510ca600c410d80030b3e003c42f8007001622b4457908d262a23440db801120f6427c18981328067014432980310436000c2cf90b50017000c01880510436194c00786912bb2073c45688af262a23440db80070022006400e907501620ed4076800a803b03ec41380a504ea031c1da813b0ae202b479088070bd9006683c909b104e04d2008c3ed052a0aea005c2791e2e05040e381350d12208c0528019286e56b412e830d044a0592003c21b0ca6073c45a88772bb2121c85580152146010407680bd1f79000e00180ed0006005401880510436194c243869105d2002c00383ab0c36004423b83d120be22cc1e388f7013602943b38391071a1fec1f6805b21d5)) (q (ReplayFast.packedGroup 6 0x4c00e8019015e06cc001836f01c23da47cc800f00ce00ec0dc4019800e03dc03287e70c0e06a400c8c2501560a6200ec15100160ac41628565026201e4029920c803305440d0828501e601bc166893700bd004e0a880070d4603dc27881a10fce181c00a81af01e203b4009812303520a1493581930c760ab2009c00702a216242ad852d093a159409880671ebd002e00581a107dd003665080591939002e0a8805d1815001e09381a105e2001c178800b001e01040068001002a0074017804d100609644a38691006225c410e870b002603c40a882d901da067c02184b900320532009c00f003a0bc402688031282036c12c800b0b5a01c4020800d001e00c4000801502b2002c178801d01e205440768171050a18f4333857101ce016c0fa400d81ba004c007801d0056054c02688030542250401280db02a200342208020803b0bc400e4021809e00ac0108077006900760d0803f024e001c00580110039013e0168033005500fe11f8000801b00fc006804e80ff025c01f407d822a00fa03dc2a9007d01e6159803e80ef04dc01f40758a4200fa039c29d007d004600884ab007d01c6146803e80df090401f406b8f2a00fa033c27b007d018e164803e80bb30e4008405b813200fa02cc985007d015e132801080a3169c008404d8be20042023c3f1007d011619e803e80730fb401f4035801a3962019c22b002100be1148010805b01dc008402b801a3ba2012c00d1ddd00860068c4a803b003470c401b875a00fa009c3b7007d003e237803e800f0034715400180020394008803f001a068400382f1001e004c6698077000210dc3858021128e0b144b88c7304d2335a009c01b0002001c151801300d60a92009c00101ca004a00dc00101ca0004003802d00270004162800703a610da000c011001a00fc00382f10342003c00d801d19a601dc14280010106000c009865b0116479c1418c72803b00fc00d861f000e0bc40d0800f00020074045807f010e037c2a584370496041425d85b3005603fc03980590cf20a0c3c58c6f125631b200ec03f00360a14003815100020bc40d0800f0c0a03cc1fd81cb0b12163c032808904aa0904242805900ba06b40d8825b0599006e30f8007054606840078025002e006c01780f309be034433080330f5e152c00e81d5023900ce01f80170aee0904242805c805f001c04585fe804b0044006803f000e0bc415181a1001e334c2f8804d00362f34009806d0116037c639824b067207043d740138022003401f8007001e06841788cd300ee0fec05b848523d9002e0068c9e800f004401a800f034208a40098039000e011402382a7001600bc008806704523c5c01291e9210a477c8cd842f085a028463680b3045e21ec038916e804b00fc008802500ce08a41f88033085a037c636824500bd002e01f80110452003c1ad846f058600ca003c03f23da1b3492e83f10006483c1428007009a002a022c03f0026003c0d0803904a600d430f8605100e00bc0268051019e0344121816f005601140ea827b06b501460098039005e3c5c07994cf008a12c4028402f802200fc01a822900260a14001802e807319c4333803880a30044367800f034208a400980f3056e00d4178861f04a6202c028817d0a52159c22f817909f612a43d781050b4e325a028c15101e6187c02b8285008a138c0284057807e000c40e871523ce0fb491f4051808a064c2a540478c3e011c0898119084e033c0f6404780b6187c302878f0f5e05d407b81e709f2151c2c683ff02d900d601f8485006900ee0088c83296a320201ac01100260bc4114865b0d22187c0d0800f23da06b40d5803b0c76117c06780d106861ebc2d9801104520a9c8ef842d0512332a009c013006a0b1432d81c2806b0b14009800f0e160044158822903420bc40a880eb043a25d49bf85f518de011c5e54013802208a40d0800f0c0a016c07284ff09fa118422f84a9097609fc16287af03f6004c0758105041e169c4fa85b318d9004e2ce858d0cb600d2007c00f0026196c162805101ca018a028c013001e0b140e980e50861004e008800f00a2004c11480eb01ca414400590fd215e497404e804d032a4572009c05709be0a8c0de817b001e039412587af00260a6a028c00f00a20a8c02b81bd09be01ae0bd80e5049609bc3d7405781d6003a028c2f10022003c61c815100ae0ac4162805118b22f6c2f8828a80a3003400780eb008e33fc008803f001e03ac02380e5187208a41588187052233ac15a8521076e33c412d805080af003c1788571058a054407580e500ae011c035812705423402035ccfb008f00441148219008d015e008800d007e08a40c38bf700a2015c03582190e2a42a482590f7069e0d44440406b97b22f7c1508bd080a30044114923f2136033487682150432005c2cf914a808f01bc825403b860206aa007c03b00d600e4178800e8073004401f8229050a1b5400180fd005f12148f3400f807e004401d8285000601ac01782290c3e003c01c80cf01a2072c09381b501b211bc8ef85b30512014201cc0110ce208a4142800301e6011c0319157215207a487b400f802200fc006820100760a14001806b005e003c40382290c0a049c2378f6923d61c24898816d127a217a007c0110452497433c80b9001e123c27e402f802200fc114878b0282) (q (ReplayFast.packedGroup 5 0x6b4001813903b60b148ee4005834200040d68005008e00e40a8800b000206b400182cd05265554901821f020a0612001c1a10526002c016800300ea00040064003800206b4003800b0d4619c405c878b01b2041403284f10112000400880550012003c02585b1052e251c0018971029e06a40c8819d043a04043d38511024e15ac40a81e2801f000477f8daf19a208cc13e803c8013002c0038011000201142db805d001201ac03f8cd48013002c022804d2a5e161410f400183420a4c0a881a10012004400a800f0c7e18ec31780170f5e004c000845f05b208ea009c00b0096251c4b8801100ea004a00bc00700160544025894712e225149ca85b100ea013431c81a10fce181c082814702861614036801904be005ca95828704ee1a440018161006e05ec08d8049050a0b1463240198016012c4a2893f00ea00fc1248c9c802f33240398c84801f001c007800903421f9c27386710d4614b42ac8789037620cc1d4800b00220054149805500f100560a8800b008a01bc03a8e28801f00240d0800f058a002c1588011002a00a400d812d1906318c2db8235052d00560a8800b095e004403c8292801f0684149800b02a2001c0d08009001e00443518105039201d4025806f128a087c49f8585193a54ac1278003050a005c1568192801f002c00481a10022003c149804d282a01d44a389710342004464e8217007e004e64a8073024d00460168292801f001c0a88011050a005c149812705c6003c14b4011820605d2004c00702a206843f3860709e203dc0828011000200fc281801501e203b416c81e10032004c220808102ba12a425c8671101601442ac84a7003a08940d58061059a06340048417003e11dc2439206803f003c8d08023211500761d480f70c7649ac003800b0b6a03dc03284f1034204ac0018f17003a034c0269415052e01f40078ce51aea01ec6d3401d82a216cc9c082cd031a07e4004868303e6088c3164013800e000403284f10c0e004a00cc00700020194278860703d6004e33886a309d21cbc0704011800e03dc03284f1002202e40f580b503ee009ca948fa1000604aa008c01300ba002c08f8e17002236bc02b948500c5004600881268027068400c8013005a00cc6634019800e03dc03287e70c0e0ea4034814f01f2007c0ab836f0b2e16542c983bf01620624612800702a201943f3806901ee064c07f832b06a6102c16282568027001c0a880f70fce004c12d84410f82053c00f80b1031207642cb8f8f065603c4076818a8027001c27886710d461564009814f0176007c00181891f21004e00386a30ce203dc082806509e206843f38607104e) (ReplayFast.packedGroup 1 0x2f10002068400840018002000c0d0800507ca001c0d080030002002404480d702be0362004c1a10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35137 : (runProg 6 (evenMask 217) (s35137,get4 s35137 0) p35137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h90 h110 h118 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s35137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3181 u64 64),Z6806,(R u1 Z3 1)⟩,⟨Z989,Z4206,Z7745,Z989⟩,⟨(R u80 Z1654 80),(R (R Z4983 u26 26) u90 90),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5624 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z176,Z3376,(R Z6974 u70 70),Z176⟩,⟨(R u118 Z1136 118),Z4566,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1863,(R Z5229 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R Z5744 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3616,(R Z7166 u64 64),(R u65 Z446 65)⟩,⟨Z1381,(R Z4782 u8 8),Z1381,Z1381⟩,⟨Z2048,(R (R Z5351 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u118 Z2781 118),Z5868,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z3858,(R Z7538 u64 64),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1514,(R Z4864 u8 8),Z1514,Z1514⟩,⟨(R u43 Z2222 43),(R (R Z5539 u87 87) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),Z6574,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3241,Z6839,(R u65 Z28 65)⟩,⟨Z1005,(R (R (R Z4319 u22 22) u26 26) u90 90),Z7776,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5010,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,(R Z7016 u70 70),(R u1 Z200 1)⟩,⟨Z1162,Z4628,Z1162,Z1162⟩,⟨Z1886,(R (R Z5246 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2649,Z5763,Z2649,Z2649⟩⟩,⟨⟨(R u43 Z521 43),Z3683,(R Z7410 u64 64),(R u43 Z521 43)⟩,⟨Z1400,(R (R Z4804 u8 8) u22 22),Z1400,Z1400⟩,⟨Z2077,Z5414,Z2077,Z2077⟩,⟨Z2810,(R Z6046 u70 70),Z2810,Z2810⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3884,Z7592,(R u80 (R u78 Z805 78) 80)⟩,⟨(R u78 Z1559 78),(R (R Z4880 u8 8) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2241 107),(R Z5567 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u124 124),(R Z6686 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3298,Z6858,(R u1 Z45 1)⟩,⟨Z1027,(R (R Z4423 u26 26) u90 90),Z7805,Z1027⟩,⟨Z1772,Z5034,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z5661,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z314,Z3517,Z7075,Z314⟩,⟨(R (R Z1227 u8 8) u22 22),Z4716,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1950,Z5277,Z1950,Z1950⟩,⟨(R Z2680 u124 124),Z5785,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z579,Z3758,(R Z7452 u64 64),Z579⟩,⟨(R Z1435 u26 26),(R (R Z4825 u8 8) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2094,(R Z5475 u22 22),Z2094,Z2094⟩,⟨Z2847,Z6350,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4018 u8 8),Z7646,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1585,Z4921,Z1585,Z1585⟩,⟨(R u107 Z2275 107),(R (R Z5589 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3044 107),Z6733,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3321,(R Z6895 u70 70),(R u65 Z125 65)⟩,⟨Z1062,(R (R Z4456 u26 26) u90 90),(R Z7842 u64 64),Z1062⟩,⟨(R u107 Z1828 107),Z5056,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z5709,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z385,Z3560,(R Z7136 u64 64),Z385⟩,⟨(R Z1276 u26 26),(R (R Z4748 u8 8) u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2020,(R Z5330 u87 87),Z2020,Z2020⟩,⟨(R u118 Z2762 118),Z5839,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u80 Z610 80),Z3797,(R Z7487 u64 64),(R u80 Z610 80)⟩,⟨Z1472,(R Z4843 u8 8),Z1472,Z1472⟩,⟨Z2175,(R (R (R Z5515 u26 26) u87 87) u90 90),Z2175,Z2175⟩,⟨Z2876,Z6458,Z2876,Z2876⟩⟩,⟨⟨(R Z934 u90 90),Z4082,Z7668,(R Z934 u90 90)⟩,⟨Z1621,(R (R (R Z4953 u22 22) u26 26) u90 90),Z1621,Z1621⟩,⟨(R u109 Z2322 109),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3117 45),Z6783,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u118 Z3189 118),Z6812,(R u1 Z9 1)⟩,⟨Z993,Z4232,(R Z7753 u64 64),Z993⟩,⟨(R u80 Z1659 80),(R (R Z4987 u26 26) u90 90),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5628 u26 26) u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3384,(R (R Z6981 u64 64) u70 70),Z185⟩,⟨Z1150,(R Z4577 u124 124),Z1150,Z1150⟩,⟨Z1869,(R Z5234 u87 87),Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z5749,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z474,Z3620,Z7232,Z474⟩,⟨Z1385,(R Z4789 u8 8),Z1385,Z1385⟩,⟨Z2052,Z5377,Z2052,Z2052⟩,⟨(R u118 Z2786 118),Z5982,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z738,Z3863,(R Z7551 u64 64),Z738⟩,⟨Z1519,(R Z4868 u8 8),Z1519,Z1519⟩,⟨(R u107 Z2226 107),(R Z5543 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z6598 u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3248,Z6843,(R u65 Z32 65)⟩,⟨Z1009,(R (R (R Z4371 u26 26) u87 87) u90 90),Z7782,Z1009⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7022 u70 70),(R u65 Z232 65)⟩,⟨Z1166,Z4656,Z1166,Z1166⟩,⟨Z1890,Z5260,Z1890,Z1890⟩,⟨Z2653,Z5769,Z2653,Z2653⟩⟩,⟨⟨(R u43 Z531 43),Z3696,Z7424,(R u43 Z531 43)⟩,⟨Z1410,(R (R (R Z4810 u8 8) u22 22) u124 124),Z1410,Z1410⟩,⟨Z2081,(R (R (R Z5432 u22 22) u26 26) u90 90),Z2081,Z2081⟩,⟨Z2819,(R (R Z6100 u64 64) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z3982 u8 8),Z7606,(R u80 (R u78 Z814 78) 80)⟩,⟨Z1572,(R Z4885 u8 8),Z1572,Z1572⟩,⟨(R u43 Z2245 43),(R Z5575 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2997 u90 90),(R Z6709 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3306,(R Z6868 u64 64),(R u65 Z69 65)⟩,⟨Z1031,(R (R Z4429 u26 26) u90 90),(R Z7817 u64 64),Z1031⟩,⟨Z1779,Z5038,Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z5666,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3525,Z7086,(R Z323 u8 8)⟩,⟨Z1242,Z4730,Z1242,Z1242⟩,⟨Z1965,(R Z5295 u124 124),Z1965,Z1965⟩,⟨(R u49 Z2699 49),Z5792,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3762,Z7461,(R Z590 u16 16)⟩,⟨(R Z1460 u90 90),(R (R (R Z4829 u8 8) u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2099,(R Z5483 u22 22),Z2099,Z2099⟩,⟨(R (R Z2862 u54 54) u64 64),Z6410,(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4034 u8 8),(R Z7651 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1589,Z4931,Z1589,Z1589⟩,⟨(R u45 Z2299 45),(R (R Z5593 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,Z6739,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R Z6938 u70 70),(R u65 Z130 65)⟩,⟨Z1068,(R (R Z4462 u26 26) u90 90),Z1068,Z1068⟩,⟨Z1840,Z5198,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z5714 u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,Z3581,(R Z7144 u64 64),Z389⟩,⟨Z1293,(R (R Z4769 u8 8) u22 22),Z1293,Z1293⟩,⟨Z2025,(R Z5336 u87 87),Z2025,Z2025⟩,⟨(R u118 Z2769 118),Z5845,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u45 Z633 45),Z3823,Z7502,(R u45 Z633 45)⟩,⟨Z1477,(R Z4850 u8 8),Z1477,Z1477⟩,⟨Z2196,(R (R (R Z5519 u26 26) u87 87) u90 90),Z2196,Z2196⟩,⟨(R u118 Z2880 118),Z6470,(R u118 Z2880 118),(R u118 Z2880 118)⟩⟩,⟨⟨Z958,Z4106,Z7675,Z958⟩,⟨Z1625,(R Z4964 u22 22),Z1625,Z1625⟩,⟨(R u109 Z2326 109),(R (R Z5609 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3137 109),Z6787,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 Z3202 118),Z6821,(R u65 Z20 65)⟩,⟨Z997,Z4248,Z7760,Z997⟩,⟨(R u80 Z1665 80),Z4994,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5632 u26 26) u90 90),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3417,(R Z7002 u70 70),Z189⟩,⟨Z1154,Z4592,Z1154,Z1154⟩,⟨Z1878,(R (R Z5238 u26 26) u90 90),Z1878,Z1878⟩,⟨Z2628,Z5754,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z486 78),Z3639,Z7398,(R u78 Z486 78)⟩,⟨Z1390,(R Z4793 u8 8),Z1390,Z1390⟩,⟨Z2060,Z5398,Z2060,Z2060⟩,⟨Z2792,Z5991,Z2792,Z2792⟩⟩,⟨⟨(R Z749 u16 16),Z3873,(R Z7560 u64 64),(R Z749 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4872 u8 8),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2230 107),(R Z5547 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,Z6610,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3258,Z6848,(R u1 Z37 1)⟩,⟨Z1019,(R Z4392 u87 87),(R Z7790 u64 64),Z1019⟩,⟨Z1753,(R Z5018 u124 124),Z1753,Z1753⟩,⟨(R u113 Z2507 113),(R (R Z5648 u26 26) u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3491,(R (R Z7030 u64 64) u70 70),(R Z244 u70 70)⟩,⟨Z1201,(R Z4684 u124 124),Z1201,Z1201⟩,⟨(R u45 Z1910 45),Z5267,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2667,Z5774,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z548 107),Z3716,Z7428,(R u107 Z548 107)⟩,⟨Z1418,(R (R Z4817 u8 8) u87 87),Z1418,Z1418⟩,⟨Z2085,(R (R (R Z5437 u22 22) u26 26) u90 90),Z2085,Z2085⟩,⟨Z2834,Z6147,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z3996 u8 8) u87 87),Z7618,(R u80 (R u78 Z818 78) 80)⟩,⟨Z1576,(R Z4894 u8 8),Z1576,Z1576⟩,⟨(R u43 Z2249 43),(R Z5579 u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3005 43),(R Z6719 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3313 u124 124),(R Z6873 u64 64),(R u1 Z89 1)⟩,⟨Z1035,(R (R Z4438 u26 26) u90 90),Z7824,Z1035⟩,⟨Z1784,(R Z5044 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z5678,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z333,Z3546,Z7098,Z333⟩,⟨Z1246,(R (R Z4737 u8 8) u87 87),Z1246,Z1246⟩,⟨(R u118 Z1975 118),(R Z5304 u124 124),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z5802,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u80 Z597 80),Z3767,Z7468,(R u80 Z597 80)⟩,⟨(R Z1464 u124 124),(R (R (R Z4833 u8 8) u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5500 u22 22) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u118 Z2867 118),Z6425,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4048 u8 8),Z7655,(R Z906 u22 22)⟩,⟨Z1599,(R Z4938 u87 87),Z1599,Z1599⟩,⟨(R u45 Z2308 45),(R (R Z5597 u26 26) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3076,Z6745,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3351,(R Z6943 u70 70),(R Z162 u8 8)⟩,⟨(R Z1090 u87 87),(R (R Z4466 u26 26) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1849,Z5204,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z5724,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3598,Z7152,(R u80 Z399 80)⟩,⟨(R Z1302 u90 90),(R Z4773 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2032,(R (R Z5340 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u118 Z2773 118),(R Z5854 u124 124),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3829,Z7507,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1497,(R (R Z4856 u8 8) u124 124),Z1497,Z1497⟩,⟨(R Z2203 u110 110),(R Z5524 u87 87),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2885,(R Z6492 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z971,Z4116,(R Z7686 u64 64),Z971⟩,⟨Z1636,(R Z4974 u87 87),Z1636,Z1636⟩,⟨(R u45 Z2331 45),(R (R Z5613 u26 26) u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),Z6793,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),Z6826,(R u65 Z24 65)⟩,⟨Z1001,Z4274,(R Z7768 u64 64),Z1001⟩,⟨(R u80 Z1670 80),Z5005,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u80 Z2480 80),(R (R Z5636 u26 26) u90 90),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z193,Z3434,(R Z7009 u70 70),Z193⟩,⟨Z1158,(R Z4612 u124 124),Z1158,Z1158⟩,⟨Z1882,(R (R Z5242 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2645,(R Z5758 u124 124),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z503 78),Z3656,Z7403,(R u78 Z503 78)⟩,⟨Z1394,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1394,Z1394⟩,⟨(R Z2071 u8 8),Z5406,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2797,Z6006,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z758 80),Z3879,Z7569,(R u80 Z758 80)⟩,⟨Z1549,(R Z4876 u8 8),Z1549,Z1549⟩,⟨(R u107 Z2235 107),(R Z5558 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2971 u26 26),Z6654,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,Z6853,(R u1 Z41 1)⟩,⟨Z1023,(R Z4416 u87 87),Z7798,Z1023⟩,⟨Z1768,Z5027,Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R (R Z5652 u26 26) u90 90),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3498,Z7068,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1219,(R Z4700 u124 124),Z1219,Z1219⟩,⟨(R u109 Z1930 109),Z5272,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u124 124),Z5779,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3735,(R Z7433 u64 64),(R u107 Z557 107)⟩,⟨Z1430,(R (R Z4821 u8 8) u87 87),Z1430,Z1430⟩,⟨Z2090,(R (R (R Z5441 u22 22) u26 26) u90 90),Z2090,Z2090⟩,⟨(R Z2838 u87 87),Z6302,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u80 Z828 80),(R (R (R Z4000 u8 8) u26 26) u90 90),(R Z7631 u64 64),(R u80 Z828 80)⟩,⟨Z1581,(R Z4899 u8 8),Z1581,Z1581⟩,⟨(R u107 Z2269 107),(R (R Z5585 u87 87) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),(R Z6724 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,(R Z6886 u70 70),(R u65 Z115 65)⟩,⟨Z1039,(R (R Z4449 u26 26) u90 90),(R Z7832 u64 64),Z1039⟩,⟨(R u107 Z1815 107),(R Z5048 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z5691,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3553,Z7112,(R Z350 u87 87)⟩,⟨(R Z1251 u87 87),(R Z4742 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2003,(R Z5311 u124 124),Z2003,Z2003⟩,⟨(R u113 Z2719 113),Z5816,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,Z3774,Z7476,Z605⟩,⟨Z1468,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2871,Z6442,Z2871,Z2871⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4070 u26 26) u90 90),Z7661,(R Z930 u90 90)⟩,⟨Z1611,Z4947,Z1611,Z1611⟩,⟨(R u45 Z2312 45),(R (R Z5601 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),Z6758,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3359,(R Z6953 u70 70),(R Z166 u8 8)⟩,⟨(R u118 Z1125 118),Z4508,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1856,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z5734,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3603,Z7160,(R u1 Z414 1)⟩,⟨Z1360,(R Z4777 u8 8),Z1360,Z1360⟩,⟨Z2043,(R (R Z5346 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u118 Z2777 118),Z5862,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u109 Z660 109),Z3845,(R Z7530 u64 64),(R u109 Z660 109)⟩,⟨Z1507,(R Z4860 u8 8),Z1507,Z1507⟩,⟨(R u43 Z2213 43),(R Z5532 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2895 49),Z6546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4196 u22 22),(R Z7722 u64 64),(R Z984 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z4979 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z5618 u26 26) u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3153,Z6798,Z3153,Z3153⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3182 u54 54) u64 64),Z6808,(R u1 Z4 1)⟩,⟨Z990,Z4208,(R Z7747 u64 64),Z990⟩,⟨Z1656,(R (R Z4984 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5625 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z177,Z3378,(R Z6975 u70 70),Z177⟩,⟨(R u118 Z1139 118),Z4568,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1864,(R Z5230 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z5745,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3617,(R Z7171 u64 64),(R u65 Z449 65)⟩,⟨Z1382,(R Z4783 u8 8),Z1382,Z1382⟩,⟨Z2049,Z5353,Z2049,Z2049⟩,⟨(R u118 Z2782 118),Z5871,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3859,Z7540,(R u80 (R u78 Z709 78) 80)⟩,⟨Z1515,(R (R Z4865 u8 8) u124 124),Z1515,Z1515⟩,⟨(R u43 Z2223 43),(R Z5540 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),Z6578,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3242,Z6840,(R u65 Z29 65)⟩,⟨Z1006,(R Z4352 u22 22),Z7777,Z1006⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5011,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z5641 u26 26) u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3462,(R Z7019 u70 70),(R u1 Z201 1)⟩,⟨Z1163,Z4632,Z1163,Z1163⟩,⟨Z1887,Z5247,Z1887,Z1887⟩,⟨Z2650,Z5766,Z2650,Z2650⟩⟩,⟨⟨(R u43 Z522 43),Z3684,Z7413,(R u43 Z522 43)⟩,⟨Z1403,(R (R Z4805 u8 8) u22 22),Z1403,Z1403⟩,⟨Z2078,(R Z5415 u124 124),Z2078,Z2078⟩,⟨Z2815,(R Z6050 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3885,Z7597,(R u80 (R u78 Z806 78) 80)⟩,⟨(R u78 Z1561 78),(R Z4881 u8 8),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2242,(R Z5570 u87 87),Z2242,Z2242⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z6688 u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3299,Z6860,(R u65 Z63 65)⟩,⟨Z1028,(R (R Z4424 u26 26) u90 90),(R Z7807 u64 64),Z1028⟩,⟨Z1774,Z5035,Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z5663,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z317,Z3519,Z7076,Z317⟩,⟨Z1238,Z4720,Z1238,Z1238⟩,⟨Z1956,Z5281,Z1956,Z1956⟩,⟨Z2681,(R Z5787 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R Z586 u16 16),Z3759,Z7455,(R Z586 u16 16)⟩,⟨Z1444,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1444,Z1444⟩,⟨Z2096,(R Z5477 u22 22),Z2096,Z2096⟩,⟨Z2850,(R Z6398 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4020 u8 8),Z7647,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1586,(R (R Z4924 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u107 Z2277 107),(R (R Z5590 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3045 107),Z6734,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3322,(R Z6898 u70 70),(R u65 Z126 65)⟩,⟨(R Z1063 u22 22),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z7847 u64 64),(R Z1063 u22 22)⟩,⟨(R u107 Z1830 107),(R Z5194 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5710,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z386,Z3572,Z7137,Z386⟩,⟨(R Z1278 u26 26),(R Z4749 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2021,(R Z5333 u87 87),Z2021,Z2021⟩,⟨(R u118 Z2763 118),Z5841,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z615,Z3799,Z7492,Z615⟩,⟨Z1473,(R Z4845 u8 8),Z1473,Z1473⟩,⟨Z2176,(R (R (R Z5516 u26 26) u87 87) u90 90),Z2176,Z2176⟩,⟨(R u118 Z2877 118),Z6466,(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨Z936,Z4084,Z7670,Z936⟩,⟨(R Z1622 u87 87),(R Z4954 u22 22),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2323 109),(R (R Z5606 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3119 45),Z6784,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u118 Z3195 118),Z6813,(R u1 Z12 1)⟩,⟨Z994,Z4236,Z7754,Z994⟩,⟨Z1660,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1660,Z1660⟩,⟨Z2435,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2435,Z2435⟩⟩,⟨⟨Z186,Z3388,(R Z6996 u70 70),Z186⟩,⟨Z1151,(R Z4579 u124 124),Z1151,Z1151⟩,⟨Z1875,(R (R Z5235 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R Z5751 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3632,(R Z7237 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1387,(R Z4790 u8 8),Z1387,Z1387⟩,⟨Z2054,Z5380,Z2054,Z2054⟩,⟨Z2787,Z5984,Z2787,Z2787⟩⟩,⟨⟨(R Z746 u16 16),Z3864,Z7552,(R Z746 u16 16)⟩,⟨Z1523,(R Z4869 u8 8),Z1523,Z1523⟩,⟨(R u107 Z2227 107),(R Z5544 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z6599 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3250,Z6845,(R u65 Z34 65)⟩,⟨Z1016,(R (R (R Z4372 u26 26) u87 87) u90 90),Z7784,Z1016⟩,⟨Z1731,Z5015,Z1731,Z1731⟩,⟨(R u49 Z2503 49),(R (R Z5645 u26 26) u90 90),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3467,(R Z7024 u70 70),(R u65 Z233 65)⟩,⟨Z1167,Z4670,Z1167,Z1167⟩,⟨(R u45 Z1892 45),Z5263,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2654,Z5770,Z2654,Z2654⟩⟩,⟨⟨(R u107 Z542 107),Z3708,Z7425,(R u107 Z542 107)⟩,⟨Z1411,(R (R (R (R Z4813 u8 8) u26 26) u87 87) u90 90),Z1411,Z1411⟩,⟨Z2082,(R (R (R Z5433 u22 22) u26 26) u90 90),Z2082,Z2082⟩,⟨Z2821,Z6118,Z2821,Z2821⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z3984 u8 8),(R Z7611 u64 64),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1573,(R (R Z4886 u8 8) u124 124),Z1573,Z1573⟩,⟨(R u43 Z2246 43),(R Z5576 u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z6710 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3310,Z6869,(R u65 Z70 65)⟩,⟨Z1032,(R (R Z4430 u26 26) u90 90),Z7818,Z1032⟩,⟨Z1780,Z5040,Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z5669 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3536,Z7089,(R Z324 u8 8)⟩,⟨Z1243,Z4732,Z1243,Z1243⟩,⟨(R Z1967 u54 54),Z5298,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u49 Z2700 49),(R Z5793 u124 124),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3763,Z7462,(R Z591 u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z4830 u8 8) u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2100,(R Z5492 u22 22),Z2100,Z2100⟩,⟨(R (R Z2864 u54 54) u64 64),Z6414,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z883,(R Z4036 u8 8),Z7652,Z883⟩,⟨Z1590,Z4932,Z1590,Z1590⟩,⟨(R u45 Z2300 45),(R (R Z5594 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3073 u64 64),Z6740,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3328,(R Z6939 u70 70),Z139⟩,⟨Z1076,(R (R Z4463 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1841,Z5201,Z1841,Z1841⟩,⟨(R u113 Z2557 113),Z5716,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3582,Z7145,(R u80 Z396 80)⟩,⟨Z1296,(R (R Z4770 u8 8) u87 87),Z1296,Z1296⟩,⟨Z2026,(R (R Z5337 u87 87) u124 124),Z2026,Z2026⟩,⟨(R u118 Z2770 118),Z5846,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u45 Z634 45),Z3825,Z7503,(R u45 Z634 45)⟩,⟨Z1490,(R Z4851 u8 8),Z1490,Z1490⟩,⟨Z2197,(R (R (R Z5520 u26 26) u87 87) u90 90),Z2197,Z2197⟩,⟨(R u118 Z2881 118),Z6474,(R u118 Z2881 118),(R u118 Z2881 118)⟩⟩,⟨⟨Z959,Z4108,Z7676,Z959⟩,⟨Z1626,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1626,Z1626⟩,⟨(R u109 Z2327 109),(R (R Z5610 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3139 109),Z6788,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u110 110),Z6822,(R u65 Z21 65)⟩,⟨Z998,Z4252,Z7761,Z998⟩,⟨(R u80 Z1667 80),Z4996,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5633 u26 26) u90 90),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3418,(R Z7003 u70 70),Z190⟩,⟨Z1155,Z4600,Z1155,Z1155⟩,⟨Z1879,(R (R Z5239 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2633,Z5755,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z492 78),Z3641,Z7399,(R u78 Z492 78)⟩,⟨Z1391,(R Z4794 u8 8),Z1391,Z1391⟩,⟨Z2061,Z5399,Z2061,Z2061⟩,⟨Z2794,Z5992,Z2794,Z2794⟩⟩,⟨⟨Z750,Z3874,(R Z7565 u64 64),Z750⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4873 u8 8) u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2232 107),(R (R Z5548 u87 87) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R Z6628 u64 64),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3260,Z6849,(R u1 Z38 1)⟩,⟨Z1020,(R Z4400 u87 87),(R Z7795 u64 64),Z1020⟩,⟨Z1754,Z5019,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R (R Z5649 u26 26) u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3493,(R (R Z7035 u64 64) u70 70),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1206,Z4688,Z1206,Z1206⟩,⟨(R u109 Z1918 109),Z5268,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,Z5775,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z551 107),Z3719,Z7429,(R u107 Z551 107)⟩,⟨Z1419,(R (R Z4818 u8 8) u87 87),Z1419,Z1419⟩,⟨Z2086,(R (R (R Z5438 u22 22) u26 26) u90 90),Z2086,Z2086⟩,⟨(R Z2835 u87 87),(R Z6168 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z3997 u8 8) u26 26) u90 90),Z7620,(R u80 (R u78 Z819 78) 80)⟩,⟨Z1577,(R (R Z4895 u8 8) u124 124),Z1577,Z1577⟩,⟨(R u43 Z2250 43),(R Z5580 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3007 43),(R Z6721 u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3314,(R Z6877 u64 64),(R u1 Z91 1)⟩,⟨Z1036,(R (R Z4440 u26 26) u90 90),Z7825,Z1036⟩,⟨(R u43 Z1789 43),Z5045,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z5680,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z335,Z3547,Z7108,Z335⟩,⟨(R Z1248 u87 87),(R (R (R Z4738 u8 8) u26 26) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u118 Z1981 118),Z5305,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z5807,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u80 Z602 80),Z3769,Z7471,(R u80 Z602 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z4834 u8 8) u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5508 u22 22),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u118 Z2868 118),Z6426,(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4056,Z7657,(R (R Z908 u22 22) u26 26)⟩,⟨Z1602,(R (R Z4939 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u45 Z2309 45),(R (R Z5598 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3077 u64 64),Z6746,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3352,(R Z6950 u70 70),(R Z163 u8 8)⟩,⟨(R Z1091 u87 87),(R (R Z4468 u26 26) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1850,Z5206,Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z5727,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3599,Z7155,(R Z402 u70 70)⟩,⟨(R Z1304 u90 90),(R Z4774 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2035,(R (R Z5342 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u118 Z2774 118),Z5855,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3830,(R Z7511 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,(R Z4857 u8 8),Z1503,Z1503⟩,⟨(R Z2204 u110 110),(R Z5525 u87 87),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2886,Z6494,Z2886,Z2886⟩⟩,⟨⟨Z972,Z4120,(R Z7687 u64 64),Z972⟩,⟨(R Z1646 u16 16),(R (R Z4976 u87 87) u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 Z2332 45),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3147 109),Z6794,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),(R Z6828 u64 64),(R u65 Z25 65)⟩,⟨Z1002,Z4306,Z7769,Z1002⟩,⟨(R u80 Z1671 80),Z5006,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u80 Z2481 80),(R (R Z5637 u26 26) u90 90),(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨Z194,Z3436,(R Z7010 u70 70),Z194⟩,⟨Z1159,Z4616,Z1159,Z1159⟩,⟨Z1883,(R (R Z5243 u26 26) u90 90),Z1883,Z1883⟩,⟨Z2646,Z5759,Z2646,Z2646⟩⟩,⟨⟨(R Z509 u90 90),Z3672,Z7404,(R Z509 u90 90)⟩,⟨Z1397,(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),Z1397,Z1397⟩,⟨(R Z2074 u8 8),Z5408,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2806,Z6007,Z2806,Z2806⟩⟩,⟨⟨Z764,Z3880,Z7572,Z764⟩,⟨(R u78 Z1553 78),(R Z4877 u8 8),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2238 107),(R Z5561 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2972 u26 26),(R Z6669 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3292,(R Z6855 u64 64),(R u1 Z42 1)⟩,⟨Z1024,(R Z4420 u87 87),Z7800,Z1024⟩,⟨Z1769,Z5028,Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z5653,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3500,Z7070,(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4704,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u109 Z1931 109),(R Z5274 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R Z5780 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z558 107),Z3737,Z7447,(R u107 Z558 107)⟩,⟨Z1431,(R (R Z4822 u8 8) u87 87),Z1431,Z1431⟩,⟨Z2091,(R (R (R Z5442 u22 22) u26 26) u90 90),Z2091,Z2091⟩,⟨(R Z2839 u87 87),Z6304,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4002 u8 8),(R Z7632 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1582,(R Z4900 u8 8),Z1582,Z1582⟩,⟨(R u107 Z2270 107),(R Z5586 u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),(R Z6725 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,(R Z6887 u70 70),(R u65 Z116 65)⟩,⟨Z1040,(R (R Z4450 u26 26) u90 90),Z7834,Z1040⟩,⟨(R u107 Z1818 107),Z5049,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5696,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z351 u87 87),Z3555,Z7113,(R Z351 u87 87)⟩,⟨(R Z1252 u87 87),(R Z4743 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2006,(R (R (R Z5314 u22 22) u26 26) u90 90),Z2006,Z2006⟩,⟨(R u113 Z2720 113),Z5819,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z607,Z3793,Z7477,Z607⟩,⟨Z1469,(R Z4838 u8 8),Z1469,Z1469⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,(R Z6446 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4071 u26 26) u90 90),Z7662,(R Z931 u90 90)⟩,⟨Z1614,(R Z4949 u124 124),Z1614,Z1614⟩,⟨(R u109 Z2319 109),(R (R Z5602 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3111 45),Z6779,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3372,(R (R Z6958 u64 64) u70 70),(R Z167 u8 8)⟩,⟨(R u118 Z1128 118),Z4512,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1858,(R Z5223 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z5737,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z7161,(R u65 Z434 65)⟩,⟨Z1361,(R Z4779 u8 8),Z1361,Z1361⟩,⟨Z2044,(R (R Z5347 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u118 Z2778 118),(R Z5863 u124 124),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u109 Z663 109),Z3847,Z7531,(R u109 Z663 109)⟩,⟨Z1509,(R Z4861 u8 8),Z1509,Z1509⟩,⟨(R u43 Z2214 43),(R Z5534 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),Z6550,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4200 u87 87),Z7733,(R Z985 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z4980 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5620 u26 26) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3158,Z6800,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3184 u54 54) u64 64),Z6810,(R u1 Z5 1)⟩,⟨Z991,Z4220,Z7748,Z991⟩,⟨(R u80 Z1657 80),(R (R Z4985 u26 26) u90 90),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5626 u26 26) u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z179,Z3380,(R Z6976 u70 70),Z179⟩,⟨(R Z1142 u70 70),Z4574,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1866,(R (R Z5232 u87 87) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z5746,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3618,(R Z7172 u64 64),Z459⟩,⟨Z1383,(R (R Z4785 u8 8) u87 87),Z1383,Z1383⟩,⟨Z2050,Z5363,Z2050,Z2050⟩,⟨(R u118 Z2783 118),Z5903,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3860,Z7541,(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1516,(R Z4866 u8 8),Z1516,Z1516⟩,⟨(R u43 Z2224 43),(R Z5541 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),Z6582,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3244,Z6841,(R u65 Z30 65)⟩,⟨Z1007,(R Z4362 u22 22),Z7779,Z1007⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z5642 u26 26) u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,(R Z7020 u70 70),(R u1 Z206 1)⟩,⟨Z1164,Z4636,Z1164,Z1164⟩,⟨Z1888,Z5248,Z1888,Z1888⟩,⟨Z2651,Z5767,Z2651,Z2651⟩⟩,⟨⟨(R u43 Z525 43),Z3686,Z7418,(R u43 Z525 43)⟩,⟨Z1404,(R (R Z4806 u8 8) u22 22),Z1404,Z1404⟩,⟨Z2079,(R (R (R (R Z5418 u22 22) u26 26) u87 87) u90 90),Z2079,Z2079⟩,⟨Z2816,(R Z6078 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3886,Z7599,(R u80 (R u78 Z807 78) 80)⟩,⟨(R u78 Z1565 78),(R Z4882 u8 8),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u43 Z2243 43),(R Z5573 u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z6706 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3304,(R Z6862 u64 64),(R u65 Z64 65)⟩,⟨Z1029,(R (R Z4426 u26 26) u90 90),(R Z7811 u64 64),Z1029⟩,⟨Z1775,Z5036,Z1775,Z1775⟩,⟨(R u113 Z2517 113),Z5664,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z320,Z3521,Z7079,Z320⟩,⟨Z1239,(R Z4724 u124 124),Z1239,Z1239⟩,⟨Z1961,Z5287,Z1961,Z1961⟩,⟨(R u49 Z2692 49),Z5789,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3760,Z7456,(R Z587 u16 16)⟩,⟨Z1447,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1447,Z1447⟩,⟨Z2097,(R Z5479 u22 22),Z2097,Z2097⟩,⟨Z2859,Z6402,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4030 u8 8),Z7649,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1587,Z4926,Z1587,Z1587⟩,⟨(R Z2294 u124 124),(R (R Z5591 u26 26) u90 90),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3054,Z6736,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,(R Z6932 u70 70),(R u65 Z127 65)⟩,⟨(R Z1065 u22 22),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z7848 u64 64),(R Z1065 u22 22)⟩,⟨Z1833,(R (R Z5195 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5712,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u80 Z387 80),Z3575,Z7138,(R u80 Z387 80)⟩,⟨(R Z1279 u26 26),(R Z4750 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2022,(R Z5334 u87 87),Z2022,Z2022⟩,⟨(R u118 Z2764 118),Z5842,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z618,Z3800,Z7496,Z618⟩,⟨Z1474,(R Z4847 u8 8),Z1474,Z1474⟩,⟨Z2177,(R (R (R Z5517 u26 26) u87 87) u90 90),Z2177,Z2177⟩,⟨(R u118 Z2878 118),Z6468,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z941,Z4088,(R Z7672 u64 64),Z941⟩,⟨(R Z1623 u87 87),(R Z4955 u22 22),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2324 109),(R (R Z5607 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3121 45),Z6785,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3197,Z6819,(R u1 Z18 1)⟩,⟨Z995,Z4240,Z7756,Z995⟩,⟨(R u80 Z1661 80),(R (R Z4989 u26 26) u90 90),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R Z2456 u64 64),(R (R Z5630 u26 26) u90 90),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z187,Z3412,(R (R Z7000 u64 64) u70 70),Z187⟩,⟨Z1152,Z4582,Z1152,Z1152⟩,⟨Z1876,(R (R Z5236 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z5752,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3633,(R Z7264 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1388,(R Z4791 u8 8),Z1388,Z1388⟩,⟨Z2055,Z5386,Z2055,Z2055⟩,⟨Z2790,Z5989,Z2790,Z2790⟩⟩,⟨⟨(R Z747 u16 16),Z3866,Z7554,(R Z747 u16 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4870 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2228 107),(R Z5545 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2947,(R Z6600 u64 64),Z2947,Z2947⟩⟩⟩,⟨⟨⟨Z35,Z3252,Z6846,Z35⟩,⟨Z1017,(R Z4384 u87 87),(R Z7786 u64 64),Z1017⟩,⟨Z1742,Z5016,Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R Z5646 u26 26) u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R Z7025 u70 70),(R u65 Z237 65)⟩,⟨Z1170,Z4676,Z1170,Z1170⟩,⟨(R u45 Z1904 45),(R Z5265 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2661,Z5772,Z2661,Z2661⟩⟩,⟨⟨(R u107 Z545 107),Z3712,Z7426,(R u107 Z545 107)⟩,⟨Z1412,(R (R Z4814 u8 8) u87 87),Z1412,Z1412⟩,⟨Z2083,(R (R (R Z5434 u22 22) u26 26) u90 90),Z2083,Z2083⟩,⟨Z2827,Z6138,Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z3992 u8 8) u22 22),Z7612,(R u80 (R u78 Z816 78) 80)⟩,⟨Z1574,(R Z4887 u8 8),Z1574,Z1574⟩,⟨(R u43 Z2247 43),(R Z5577 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R Z6713 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3311 u124 124),Z6871,(R u65 Z71 65)⟩,⟨Z1033,(R (R Z4432 u26 26) u90 90),Z7820,Z1033⟩,⟨Z1781,Z5042,Z1781,Z1781⟩,⟨Z2522,Z5670,Z2522,Z2522⟩⟩,⟨⟨(R Z325 u8 8),Z3542,(R Z7094 u64 64),(R Z325 u8 8)⟩,⟨Z1244,(R Z4734 u8 8),Z1244,Z1244⟩,⟨Z1970,Z5301,Z1970,Z1970⟩,⟨(R Z2705 u54 54),Z5798,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u80 Z592 80),Z3764,Z7463,(R u80 Z592 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z4831 u8 8) u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2101,(R Z5497 u22 22),Z2101,Z2101⟩,⟨(R Z2865 u64 64),Z6418,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4040 u8 8) u124 124),Z7653,(R (R Z904 u22 22) u26 26)⟩,⟨Z1591,Z4935,Z1591,Z1591⟩,⟨(R u45 Z2301 45),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3074 u64 64),Z6741,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3337,(R Z6940 u70 70),Z141⟩,⟨Z1077,(R (R Z4464 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1843,Z5202,Z1843,Z1843⟩,⟨(R u113 Z2558 113),Z5718,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3585,Z7146,(R u80 Z397 80)⟩,⟨Z1299,(R (R (R Z4771 u8 8) u26 26) u90 90),Z1299,Z1299⟩,⟨Z2028,(R Z5338 u87 87),Z2028,Z2028⟩,⟨(R u118 Z2771 118),Z5848,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3826,Z7505,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1493,(R Z4854 u8 8),Z1493,Z1493⟩,⟨Z2201,(R Z5521 u87 87),Z2201,Z2201⟩,⟨(R u118 Z2882 118),Z6476,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z960,(R Z4112 u124 124),(R Z7677 u64 64),Z960⟩,⟨Z1627,(R Z4968 u87 87),Z1627,Z1627⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z5611 u26 26) u90 90),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 Z3141 109),Z6790,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z6823,(R u65 Z22 65)⟩,⟨Z999,(R (R Z4262 u26 26) u90 90),(R Z7762 u64 64),Z999⟩,⟨(R u80 Z1668 80),Z5000,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5634 u26 26) u90 90),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z191,Z3432,(R Z7006 u70 70),Z191⟩,⟨Z1156,Z4604,Z1156,Z1156⟩,⟨Z1880,(R (R Z5240 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2639,Z5756,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z496 78),Z3642,Z7401,(R u78 Z496 78)⟩,⟨Z1392,(R Z4795 u8 8),Z1392,Z1392⟩,⟨Z2063,Z5402,Z2063,Z2063⟩,⟨Z2795,Z5994,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z752 80),Z3875,(R Z7566 u64 64),(R u80 Z752 80)⟩,⟨Z1547,(R Z4874 u8 8),Z1547,Z1547⟩,⟨(R u107 Z2233 107),(R Z5549 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,Z6630,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3261,Z6850,(R u1 Z39 1)⟩,⟨Z1021,(R (R Z4412 u87 87) u124 124),(R Z7796 u64 64),Z1021⟩,⟨Z1755,Z5020,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R (R Z5650 u26 26) u90 90) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3495,(R (R Z7036 u64 64) u70 70),(R (R Z269 u8 8) u14 14)⟩,⟨Z1208,Z4692,Z1208,Z1208⟩,⟨(R u109 Z1924 109),Z5269,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2673,Z5777,Z2673,Z2673⟩⟩,⟨⟨(R u107 Z554 107),Z3722,Z7431,(R u107 Z554 107)⟩,⟨Z1420,(R (R Z4819 u8 8) u87 87),Z1420,Z1420⟩,⟨Z2087,(R (R (R Z5439 u22 22) u26 26) u90 90),Z2087,Z2087⟩,⟨(R Z2836 u87 87),Z6182,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 Z820 80),(R (R (R Z3998 u8 8) u26 26) u90 90),(R Z7622 u64 64),(R u80 Z820 80)⟩,⟨Z1578,(R Z4896 u8 8),Z1578,Z1578⟩,⟨(R u43 Z2251 43),(R Z5582 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3009 43),(R Z6722 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3315 u124 124),(R Z6882 u64 64),(R u1 Z92 1)⟩,⟨Z1037,(R (R Z4444 u26 26) u90 90),(R Z7826 u64 64),Z1037⟩,⟨(R u43 Z1802 43),Z5046,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),Z5682,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3550,Z7109,(R Z347 u87 87)⟩,⟨(R Z1249 u87 87),(R Z4740 u8 8),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5306,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z5811 u124 124),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u80 Z603 80),Z3771,(R Z7473 u64 64),(R u80 Z603 80)⟩,⟨Z1466,(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u118 Z2869 118),Z6430,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z921,(R Z4064 u22 22),(R Z7659 u64 64),Z921⟩,⟨Z1605,Z4942,Z1605,Z1605⟩,⟨(R u45 Z2310 45),(R (R Z5599 u26 26) u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3078 u64 64),(R Z6747 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3353,(R Z6951 u70 70),(R Z164 u8 8)⟩,⟨Z1093,Z4492,Z1093,Z1093⟩,⟨Z1851,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1851,Z1851⟩,⟨(R u49 Z2578 49),Z5730,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3601,(R Z7157 u64 64),(R u1 Z408 1)⟩,⟨(R Z1305 u90 90),(R Z4775 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2038,(R (R Z5343 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u118 Z2775 118),Z5859,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u109 Z657 109),Z3831,Z7526,(R u109 Z657 109)⟩,⟨Z1505,(R Z4858 u8 8),Z1505,Z1505⟩,⟨(R Z2206 u110 110),(R Z5526 u87 87),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2891,Z6534,Z2891,Z2891⟩⟩,⟨⟨Z982,Z4190,(R Z7704 u64 64),Z982⟩,⟨(R Z1647 u64 64),(R Z4977 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z5615 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3150 109),Z6796,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3236 u64 64),Z6829,(R u65 Z26 65)⟩,⟨Z1003,(R (R Z4316 u22 22) u87 87),Z7771,Z1003⟩,⟨Z1673,Z5007,Z1673,Z1673⟩,⟨(R Z2482 u110 110),(R (R Z5638 u26 26) u90 90),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R u1 Z195 1),Z3437,(R Z7011 u70 70),(R u1 Z195 1)⟩,⟨Z1160,Z4620,Z1160,Z1160⟩,⟨Z1884,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1884,Z1884⟩,⟨Z2647,Z5760,Z2647,Z2647⟩⟩,⟨⟨Z512,Z3675,Z7405,Z512⟩,⟨Z1398,(R (R Z4801 u8 8) u22 22),Z1398,Z1398⟩,⟨(R Z2075 u8 8),(R Z5409 u124 124),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2807,(R Z6026 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z776,Z3881,(R Z7577 u64 64),Z776⟩,⟨Z1554,(R Z4878 u8 8),Z1554,Z1554⟩,⟨(R u107 Z2239 107),(R Z5564 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2978,(R Z6670 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3293,Z6856,(R u1 Z43 1)⟩,⟨Z1025,(R (R Z4421 u26 26) u90 90),(R Z7802 u64 64),Z1025⟩,⟨Z1770,Z5031,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z5654,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3501,Z7072,(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R Z1223 u22 22),Z4708,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1939,Z5275,Z1939,Z1939⟩,⟨(R Z2678 u124 124),Z5781,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z559,Z3741,Z7448,Z559⟩,⟨Z1432,(R (R (R Z4823 u8 8) u87 87) u124 124),Z1432,Z1432⟩,⟨Z2092,(R Z5445 u22 22),Z2092,Z2092⟩,⟨Z2840,Z6326,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4004 u8 8),Z7637,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1583,(R (R Z4901 u8 8) u124 124),Z1583,Z1583⟩,⟨(R u107 Z2272 107),(R (R Z5587 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3041 107),(R Z6728 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,(R Z6889 u70 70),(R u65 Z117 65)⟩,⟨Z1041,(R (R Z4452 u26 26) u90 90),(R Z7836 u64 64),Z1041⟩,⟨(R u107 Z1819 107),Z5052,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z5699 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3557,(R Z7117 u64 64),(R Z352 u87 87)⟩,⟨Z1254,(R Z4745 u8 8),Z1254,Z1254⟩,⟨Z2017,(R (R (R Z5327 u26 26) u87 87) u90 90),Z2017,Z2017⟩,⟨(R u113 Z2725 113),Z5828,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z608 80),Z3794,(R Z7478 u64 64),(R u80 Z608 80)⟩,⟨Z1470,(R Z4841 u8 8),Z1470,Z1470⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5513 u26 26) u87 87) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,Z6450,Z2874,Z2874⟩⟩,⟨⟨Z932,(R (R Z4072 u26 26) u90 90),(R Z7666 u64 64),Z932⟩,⟨Z1617,Z4950,Z1617,Z1617⟩,⟨(R u109 Z2320 109),(R (R Z5603 u26 26) u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3113 45),Z6780,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z173,Z3373,(R Z6972 u70 70),Z173⟩,⟨Z1132,Z4554,Z1132,Z1132⟩,⟨Z1859,(R Z5224 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z5739,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3614,(R Z7162 u64 64),(R u65 Z437 65)⟩,⟨Z1362,(R Z4780 u8 8),Z1362,Z1362⟩,⟨Z2046,(R (R (R Z5349 u26 26) u90 90) u124 124),Z2046,Z2046⟩,⟨(R u118 Z2779 118),(R Z5866 u124 124),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u109 Z664 109),Z3848,Z7533,(R u109 Z664 109)⟩,⟨Z1510,(R Z4862 u8 8),Z1510,Z1510⟩,⟨(R u43 Z2217 43),(R Z5536 u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2902 49),(R Z6566 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z986,(R (R Z4202 u26 26) u90 90),Z7735,Z986⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z4981 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3179 u54 54) u64 64),Z6801,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u118 Z3186 118),Z6811,(R u1 Z8 1)⟩,⟨Z992,Z4224,Z7751,Z992⟩,⟨Z1658,(R (R Z4986 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5627 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z180,Z3382,(R Z6979 u70 70),Z180⟩,⟨Z1149,Z4576,Z1149,Z1149⟩,⟨Z1867,(R Z5233 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z5748,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z463,Z3619,Z7190,Z463⟩,⟨Z1384,(R (R (R Z4786 u8 8) u26 26) u90 90),Z1384,Z1384⟩,⟨Z2051,Z5375,Z2051,Z2051⟩,⟨(R u118 Z2784 118),Z5978,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z724,Z3861,(R Z7545 u64 64),Z724⟩,⟨Z1517,(R Z4867 u8 8),Z1517,Z1517⟩,⟨(R u43 Z2225 43),(R Z5542 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R Z6597 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,Z6842,(R u65 Z31 65)⟩,⟨Z1008,(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z7781 u64 64),Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5013,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z5643 u26 26) u90 90),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3464,(R (R Z7021 u64 64) u70 70),(R u65 Z231 65)⟩,⟨Z1165,Z4648,Z1165,Z1165⟩,⟨Z1889,Z5258,Z1889,Z1889⟩,⟨Z2652,Z5768,Z2652,Z2652⟩⟩,⟨⟨(R u43 Z530 43),Z3694,Z7423,(R u43 Z530 43)⟩,⟨Z1409,(R (R Z4808 u8 8) u22 22),Z1409,Z1409⟩,⟨Z2080,(R (R (R Z5431 u22 22) u26 26) u90 90),Z2080,Z2080⟩,⟨Z2818,(R (R Z6098 u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z810 80),(R Z3976 u8 8),(R Z7604 u64 64),(R u80 Z810 80)⟩,⟨(R Z1567 u90 90),(R Z4884 u8 8),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u43 Z2244 43),(R (R Z5574 u87 87) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6708 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3305,Z6863,(R u65 Z65 65)⟩,⟨Z1030,(R (R Z4428 u26 26) u90 90),(R Z7816 u64 64),Z1030⟩,⟨Z1778,Z5037,Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z5665,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3524,(R Z7081 u64 64),(R Z321 u8 8)⟩,⟨Z1240,(R Z4728 u124 124),Z1240,Z1240⟩,⟨(R Z1964 u54 54),Z5293,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u49 Z2694 49),Z5790,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3761,(R Z7460 u64 64),(R Z588 u16 16)⟩,⟨Z1456,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1456,Z1456⟩,⟨Z2098,(R Z5480 u22 22),Z2098,Z2098⟩,⟨(R (R Z2861 u54 54) u64 64),Z6406,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4032 u8 8),Z7650,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,Z4929,Z1588,Z1588⟩,⟨(R u45 Z2298 45),(R (R Z5592 u26 26) u90 90),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3056,Z6738,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,(R Z6934 u70 70),(R u65 Z128 65)⟩,⟨(R Z1067 u22 22),(R (R Z4461 u26 26) u90 90),(R Z7852 u64 64),(R Z1067 u22 22)⟩,⟨Z1837,Z5197,Z1837,Z1837⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5713,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u80 Z388 80),Z3578,Z7139,(R u80 Z388 80)⟩,⟨Z1292,(R Z4768 u8 8),Z1292,Z1292⟩,⟨Z2023,(R Z5335 u87 87),Z2023,Z2023⟩,⟨(R u118 Z2768 118),(R Z5844 u124 124),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u45 Z631 45),Z3801,(R Z7500 u64 64),(R u45 Z631 45)⟩,⟨Z1475,(R Z4849 u8 8),Z1475,Z1475⟩,⟨Z2178,(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),Z2178,Z2178⟩,⟨(R u118 Z2879 118),Z6469,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z957,Z4100,Z7673,Z957⟩,⟨(R Z1624 u87 87),(R Z4957 u22 22),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2325 109),(R (R Z5608 u26 26) u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),Z6786,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u118 Z3199 118),Z6820,(R u65 Z19 65)⟩,⟨Z996,(R Z4244 u124 124),(R Z7758 u64 64),Z996⟩,⟨(R u80 Z1663 80),(R (R Z4990 u26 26) u90 90),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R Z2457 u16 16),(R (R Z5631 u26 26) u90 90),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z188,Z3415,(R Z7001 u70 70),Z188⟩,⟨Z1153,Z4584,Z1153,Z1153⟩,⟨Z1877,(R (R Z5237 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2626,Z5753,Z2626,Z2626⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3635,Z7280,(R (R Z485 u14 14) u26 26)⟩,⟨Z1389,(R Z4792 u8 8),Z1389,Z1389⟩,⟨Z2057,Z5392,Z2057,Z2057⟩,⟨Z2791,Z5990,Z2791,Z2791⟩⟩,⟨⟨(R Z748 u16 16),Z3868,(R Z7556 u64 64),(R Z748 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4871 u8 8),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2229 107),(R Z5546 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,Z6606,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3255,(R Z6847 u64 64),(R u1 Z36 1)⟩,⟨Z1018,(R Z4388 u87 87),Z7788,Z1018⟩,⟨Z1744,Z5017,Z1744,Z1744⟩,⟨(R u113 Z2506 113),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3489,(R (R Z7026 u64 64) u70 70),(R u65 Z239 65)⟩,⟨Z1172,Z4680,Z1172,Z1172⟩,⟨(R u45 Z1905 45),Z5266,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2664,Z5773,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z547 107),Z3713,Z7427,(R u107 Z547 107)⟩,⟨Z1413,(R (R Z4816 u8 8) u87 87),Z1413,Z1413⟩,⟨Z2084,(R (R (R Z5435 u22 22) u26 26) u90 90),Z2084,Z2084⟩,⟨Z2830,Z6145,Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z3994 u8 8) u87 87),Z7613,(R u80 (R u78 Z817 78) 80)⟩,⟨Z1575,(R Z4892 u8 8),Z1575,Z1575⟩,⟨(R u43 Z2248 43),(R (R Z5578 u87 87) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3002 43),(R Z6716 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z88,(R Z3312 u124 124),Z6872,Z88⟩,⟨Z1034,(R (R Z4436 u26 26) u90 90),(R Z7822 u64 64),Z1034⟩,⟨Z1782,Z5043,Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z5671,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z330,Z3545,Z7095,Z330⟩,⟨Z1245,(R (R Z4736 u8 8) u22 22),Z1245,Z1245⟩,⟨(R u118 Z1972 118),Z5303,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z5800,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z593,Z3765,(R Z7467 u64 64),Z593⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z4832 u8 8) u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2102,(R Z5498 u22 22),Z2102,Z2102⟩,⟨(R (R Z2866 u54 54) u64 64),Z6422,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4044 u8 8),Z7654,(R (R Z905 u22 22) u26 26)⟩,⟨Z1592,Z4936,Z1592,Z1592⟩,⟨(R u45 Z2306 45),(R (R Z5596 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3075 u64 64),Z6742,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3339,(R Z6941 u70 70),Z161⟩,⟨(R Z1089 u87 87),(R (R Z4465 u26 26) u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1847,Z5203,Z1847,Z1847⟩,⟨Z2575,Z5721,Z2575,Z2575⟩⟩,⟨⟨Z398,Z3591,(R Z7151 u64 64),Z398⟩,⟨(R Z1301 u90 90),(R Z4772 u8 8),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2029,(R Z5339 u87 87),Z2029,Z2029⟩,⟨(R u118 Z2772 118),Z5852,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3828,Z7506,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1496,(R Z4855 u8 8),Z1496,Z1496⟩,⟨(R Z2202 u110 110),(R Z5522 u87 87),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2884,(R Z6490 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z970,Z4114,(R Z7681 u64 64),Z970⟩,⟨Z1630,(R Z4969 u87 87),Z1630,Z1630⟩,⟨(R u45 Z2330 45),(R (R Z5612 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R Z6792 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3232 u64 64),Z6824,(R u65 Z23 65)⟩,⟨Z1000,Z4270,(R Z7767 u64 64),Z1000⟩,⟨Z1669,Z5003,Z1669,Z1669⟩,⟨(R u80 Z2479 80),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z192,Z3433,(R (R Z7008 u64 64) u70 70),Z192⟩,⟨Z1157,Z4608,Z1157,Z1157⟩,⟨Z1881,(R (R Z5241 u26 26) u90 90),Z1881,Z1881⟩,⟨Z2640,Z5757,Z2640,Z2640⟩⟩,⟨⟨(R u78 Z498 78),Z3654,Z7402,(R u78 Z498 78)⟩,⟨Z1393,(R Z4798 u8 8),Z1393,Z1393⟩,⟨Z2066,(R Z5405 u124 124),Z2066,Z2066⟩,⟨Z2796,Z6005,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z755 80),Z3878,Z7568,(R u80 Z755 80)⟩,⟨(R u78 Z1548 78),(R Z4875 u8 8),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2234 107),(R Z5550 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2970 u26 26),(R Z6650 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3262,Z6851,(R u1 Z40 1)⟩,⟨Z1022,(R Z4414 u87 87),Z7797,Z1022⟩,⟨Z1756,Z5023,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3496,Z7047,(R (R Z270 u8 8) u22 22)⟩,⟨Z1210,Z4696,Z1210,Z1210⟩,⟨(R u109 Z1925 109),Z5271,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2675 u124 124),Z5778,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z3733,Z7432,(R u107 Z556 107)⟩,⟨Z1423,(R (R Z4820 u8 8) u87 87),Z1423,Z1423⟩,⟨Z2088,(R (R (R (R Z5440 u22 22) u26 26) u90 90) u124 124),Z2088,Z2088⟩,⟨(R Z2837 u87 87),Z6298,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u80 Z821 80),(R (R (R Z3999 u8 8) u26 26) u90 90),(R Z7626 u64 64),(R u80 Z821 80)⟩,⟨Z1580,(R (R Z4898 u8 8) u124 124),Z1580,Z1580⟩,⟨(R u43 Z2252 43),(R Z5583 u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3011 43),(R Z6723 u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3316 u124 124),(R Z6883 u64 64),(R u1 Z100 1)⟩,⟨Z1038,(R (R Z4448 u26 26) u90 90),(R Z7831 u64 64),Z1038⟩,⟨Z1807,Z5047,Z1807,Z1807⟩,⟨(R u49 Z2531 49),Z5683,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3551,Z7111,(R Z349 u87 87)⟩,⟨(R Z1250 u87 87),(R Z4741 u8 8),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z1996,(R Z5310 u124 124),Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z5813,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u80 Z604 80),Z3773,Z7474,(R u80 Z604 80)⟩,⟨Z1467,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u118 Z2870 118),Z6438,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z922,(R (R Z4069 u26 26) u90 90),Z7660,Z922⟩,⟨Z1610,Z4946,Z1610,Z1610⟩,⟨(R u45 Z2311 45),(R (R Z5600 u26 26) u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,Z6754,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z165,Z3357,(R Z6952 u70 70),Z165⟩,⟨(R Z1094 u87 87),Z4506,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1853,(R Z5217 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z5731,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3602,Z7158,(R u1 Z411 1)⟩,⟨Z1306,(R Z4776 u8 8),Z1306,Z1306⟩,⟨Z2041,(R (R Z5344 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u118 Z2776 118),(R Z5860 u124 124),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u109 Z659 109),Z3843,Z7529,(R u109 Z659 109)⟩,⟨Z1506,(R Z4859 u8 8),Z1506,Z1506⟩,⟨(R u43 Z2212 43),(R Z5530 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,Z6545,Z2893,Z2893⟩⟩,⟨⟨(R Z983 u87 87),Z4192,(R Z7711 u64 64),(R Z983 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4978 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z5616 u26 26) u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3151 109),Z6797,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3239,Z6833,(R u65 Z27 65)⟩,⟨Z1004,(R (R (R Z4318 u22 22) u26 26) u90 90),(R Z7775 u64 64),Z1004⟩,⟨Z1678,Z5008,Z1678,Z1678⟩,⟨(R u49 Z2490 49),(R (R Z5639 u26 26) u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3439,(R (R Z7015 u64 64) u70 70),(R u1 Z199 1)⟩,⟨Z1161,Z4626,Z1161,Z1161⟩,⟨Z1885,(R (R Z5245 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2648,Z5762,Z2648,Z2648⟩⟩,⟨⟨(R u43 Z519 43),Z3680,Z7406,(R u43 Z519 43)⟩,⟨Z1399,(R (R Z4802 u8 8) u22 22),Z1399,Z1399⟩,⟨Z2076,Z5410,Z2076,Z2076⟩,⟨Z2809,(R Z6028 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3883,(R Z7587 u64 64),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u78 Z1555 78),(R Z4879 u8 8),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2240 107),(R Z5566 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2989,(R Z6672 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3294,Z6857,(R u1 Z44 1)⟩,⟨Z1026,(R (R Z4422 u26 26) u90 90),Z7803,Z1026⟩,⟨Z1771,(R Z5033 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z5657,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3505,Z7074,Z300⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4712 u124 124),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z1943,Z5276,Z1943,Z1943⟩,⟨(R Z2679 u124 124),Z5784,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z565,Z3756,Z7451,Z565⟩,⟨Z1433,(R (R Z4824 u8 8) u87 87),Z1433,Z1433⟩,⟨Z2093,(R Z5462 u22 22),Z2093,Z2093⟩,⟨Z2846,(R Z6348 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4016 u8 8),Z7645,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,(R Z4903 u8 8),Z1584,Z1584⟩,⟨(R u107 Z2273 107),(R (R Z5588 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R (R Z6730 u64 64) u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,(R Z6894 u70 70),(R u65 Z118 65)⟩,⟨Z1042,(R (R Z4454 u26 26) u90 90),(R Z7841 u64 64),Z1042⟩,⟨(R u107 Z1827 107),Z5053,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z5708,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3559,Z7122,(R u80 Z384 80)⟩,⟨(R Z1275 u26 26),(R Z4747 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2018,(R Z5329 u87 87),Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z5831,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z609 80),Z3795,(R Z7482 u64 64),(R u80 Z609 80)⟩,⟨Z1471,(R Z4842 u8 8),Z1471,Z1471⟩,⟨Z2155,(R (R (R Z5514 u26 26) u87 87) u90 90),Z2155,Z2155⟩,⟨Z2875,Z6454,Z2875,Z2875⟩⟩,⟨⟨(R Z933 u90 90),Z4076,Z7667,(R Z933 u90 90)⟩,⟨(R Z1619 u87 87),Z4951,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2321 109),(R (R Z5604 u26 26) u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3115 45),Z6781,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z174,Z3375,(R Z6973 u70 70),Z174⟩,⟨(R u118 Z1134 118),Z4556,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1862,(R Z5225 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z5742,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3615,Z7164,(R u65 Z440 65)⟩,⟨Z1365,(R (R Z4781 u8 8) u124 124),Z1365,Z1365⟩,⟨Z2047,(R (R Z5350 u26 26) u90 90),Z2047,Z2047⟩,⟨(R u118 Z2780 118),(R Z5867 u124 124),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3854,Z7534,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1513,(R Z4863 u8 8),Z1513,Z1513⟩,⟨(R u43 Z2221 43),(R Z5537 u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2921 113),(R Z6568 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4204 u26 26) u90 90),(R Z7740 u64 64),(R Z988 u87 87)⟩,⟨Z1652,(R (R Z4982 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5623 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3180 u54 54) u64 64),(R Z6805 u64 64),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35137 ok35137)
