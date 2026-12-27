import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 1071984265401319528) (lf 57349)) (node (lf 31339370061863) (lf 1116985074618007580) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 8855392018564662329398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 6124958620587021942796) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325701) (lf 107215269904414) (lf 9003083054849314373668) (lf 92919001325701)) (node (lf 130304812884139) (lf 7822176178857304195102) (lf 130304812884139) (lf 130304812884139)) (node (lf 696403) (lf 9150666037728258162766) (lf 696403) (lf 696403)) (node (lf 132507124990160) (lf 855760899175546892) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7748434236364146507923) (lf 109964049014856) (lf 7674728333653995716650) (lf 7748434236364146507923)) (node (lf 7852040213) (lf 1080956277062221864) (lf 7852040213) (lf 7852040213)) (node (lf 680011) (lf 1062965521542905892) (lf 680011) (lf 680011)) (node (lf 991345) (lf 87970862727188) (lf 991345) (lf 991345))) (node (node (lf 1288063580369010702) (lf 864785696656031768) (lf 1098981670956531768) (lf 1288063580369010702)) (node (lf 12886466742) (lf 1116987273641558060) (lf 12886466742) (lf 12886466742)) (node (lf 7047258149) (lf 666607515399782408) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 8707718968091217477652) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3506553) (lf 7674611236765148987428) (lf 1597587)) (node (lf 92919941079177) (lf 5100650524) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 1117005965339246650) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177963) (lf 738678309214519308) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 1080971124227833896) (lf 936839987327336486) (lf 13624270987)) (node (lf 61026184060967) (lf 105563719843870) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002017000365523092) (lf 116007872364556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 9002866868873060663308) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691192343) (lf 954873085252239432) (lf 130849266139184) (lf 3691192343)) (node (lf 100617327796375) (lf 1008911880922333224) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056347) (lf 1071979318270083114) (lf 2056347) (lf 2056347)) (node (lf 3227913) (lf 7010501419716539875348) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954585) (lf 7822239225953552613400) (lf 8560226102284798001212) (lf 123705863954585)) (node (lf 46734412161093) (lf 1080963973643681838) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 8707601867903835865096) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 1098968479770247204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 107212584632344) (lf 6936777502612443775012) (lf 13221568645)) (node (lf 94569476931722) (lf 123151745237020) (lf 94569476931722) (lf 94569476931722)) (node (lf 131405666967695) (lf 131954281152588) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957436268774) (lf 8707601870102859120652) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1171471) (lf 12886237230) (lf 846770192460939306) (lf 1171471)) (node (lf 11216124826914795126824) (lf 954868684722700318) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1827015) (lf 87970863013908) (lf 1827015) (lf 1827015)) (node (lf 66528306077753) (lf 6272631653468280750094) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573011789929414664) (lf 1117015865977405536) (lf 1044949469739221040) (lf 10330573011789929414664)) (node (lf 8120639513) (lf 1080958476085477420) (lf 8120639513) (lf 8120639513)) (node (lf 6510321745) (lf 1004407182454145074) (lf 6510321745) (lf 6510321745)) (node (lf 3391773) (lf 6936741465019331723284) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 8855337958876459368472) (lf 9003083094431732973676) (lf 1400995)) (node (lf 15503794375) (lf 1008916274136809518) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 846751500763267080) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440975) (lf 103364830920752) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 10939219996) (lf 7010609514903689986084) (lf 11208417415)) (node (lf 33538393350181) (lf 131948912148508) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 8265096218100487585864) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194665) (lf 9002776796880513089548) (lf 7584194665) (lf 7584194665))) (node (node (lf 10805682313) (lf 105565331415094) (lf 1044928579018096682) (lf 10805682313)) (node (lf 7852204083) (lf 6715389554328785485864) (lf 7852204083) (lf 7852204083)) (node (lf 5973286937) (lf 104464342736958) (lf 5973286937) (lf 5973286937)) (node (lf 16846332093) (lf 8781451897892126474254) (lf 16846332093) (lf 16846332093))) (node (node (lf 3959660571) (lf 6346391613663047041048) (lf 7231970451485188653106) (lf 3959660571)) (node (lf 4094009373) (lf 1008900880973905964) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 6051162634893771505672) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 7010564470111323176980) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 819741997224149020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 105565330554934) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 1098953083654176776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539287) (lf 127554087092280) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 6567788577942053109796) (lf 1106053)) (node (lf 57728185999399) (lf 105564659351580) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 109964048269370) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261243017) (lf 1008913529518686238) (lf 91263223595046) (lf 110512261243017)) (node (lf 130303739076749) (lf 774706000413687838) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 9150666047623862812768) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1071933684510556172) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704458261) (lf 113262583898190) (lf 9003074050948594499626) (lf 5704458261)) (node (lf 11363716799950965997588) (lf 8264961092519480180776) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12765696388744587329562) (lf 1098994318561935396) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 211114286514272) (lf 855771900063236116) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 105014166282391) (lf 8264916047727113371672) (lf 1098986069003108408) (lf 105014166282391)) (node (lf 12819284126) (lf 8265096202707324796972) (lf 12819284126) (lf 12819284126)) (node (lf 7852564549) (lf 765699906710355976) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 8707800032884510294036) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 9002776810074652622884) (lf 1409359877)) (node (lf 92919873962120) (lf 131948911902748) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028331806795) (lf 1080987063388209210) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177901) (lf 846764700271607820) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 107213926907948) (lf 7231970444888118886438) (lf 1155085)) (node (lf 34637770743847) (lf 819741997492781086) (lf 34637770743847) (lf 34637770743847)) (node (lf 679959) (lf 950362884863918092) (lf 679959) (lf 679959)) (node (lf 974903) (lf 8707800028486463782924) (lf 974903) (lf 974903))) (node (node (lf 10671562903) (lf 113262784528460) (lf 936852081955274800) (lf 10671562903)) (node (lf 855784546461073558) (lf 8265042157312772997160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321741) (lf 14160429104) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 8781388850795878055956) (lf 3195149) (lf 3195149))) (node (node (lf 12953329817) (lf 105563317288984) (lf 8781695117560772362300) (lf 12953329817)) (node (lf 97926681115941660810297348) (lf 113254932627502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 6936723444023752441864) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 846768000148668454) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 927848735823216664) (lf 8560090981101837107236) (lf 11074183301)) (node (lf 128654337392778) (lf 12885524508) (lf 128654337392778) (lf 128654337392778)) (node (lf 8191291231262545068174) (lf 1080977173152399438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407344877774) (lf 747674507715854348) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671480971) (lf 10939367470) (lf 1044928579018031146) (lf 10671480971)) (node (lf 1369155862660481064) (lf 8265042151815214858270) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1630359) (lf 950352989795991572) (lf 1630359) (lf 1630359)) (node (lf 136905641238745) (lf 747675606690611214) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84122774184073) (lf 774702701744455704) (lf 1071984262045827120) (lf 84122774184073)) (node (lf 67624059232299) (lf 7379517379178834346028) (lf 67624059232299) (lf 67624059232299)) (node (lf 1013431976714764448) (lf 122608297689144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 9002776801278559600660) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 8265069170114444247064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 131948912148526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 1044909887320358920) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342673) (lf 129753110380592) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40133852209157) (lf 13086851100) (lf 8707709969688055742500) (lf 40133852209157)) (node (lf 59927477755949) (lf 1117005965339246620) (lf 59927477755949) (lf 59927477755949)) (node (lf 12396716473473078755400) (lf 9150666034429723279432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194609) (lf 855760899175481356) (lf 7584194609) (lf 7584194609))) (node (node (lf 87970460827784) (lf 1008913531129298998) (lf 7010609518202224869418) (lf 87970460827784)) (node (lf 3422855189) (lf 774711499985092648) (lf 3422855189) (lf 3422855189)) (node (lf 16711885013) (lf 1004396186398179364) (lf 16711885013) (lf 16711885013)) (node (lf 16443482301) (lf 7010609502809062080526) (lf 16443482301) (lf 16443482301))) (node (node (lf 86871821664394) (lf 7822131139562495524888) (lf 7231979458684443410482) (lf 86871821664394)) (node (lf 34638576148527) (lf 105564659613740) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 630578718380752904) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 855765297222058004) (lf 3326247) (lf 3326247))) (node (node (lf 100616656707719) (lf 1008893184392282140) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906181) (lf 105565330702390) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 8707709954294892953608) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473755) (lf 882808891795603516) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 7674593222366639472676) (lf 1597573)) (node (lf 57727649128485) (lf 954857684640038940) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 123158187999290) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 6567707499954620760076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 878296496611885096) (lf 1044926379994775590) (lf 2885787659)) (node (lf 1062944631225090188) (lf 7379472335485979164702) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 950373879711924232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 7674692288364302270476) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 123158188548192) (lf 1062947375842476080) (lf 83572884127876)) (node (lf 65424767508519) (lf 954855485616898088) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 122606687027238) (lf 2056413) (lf 2056413)) (node (lf 3252619) (lf 1062937482922655764) (lf 3252619) (lf 3252619))) (node (node (lf 105014031999119) (lf 83566776401944) (lf 1071986461069115448) (lf 105014031999119)) (node (lf 12953567392) (lf 9150593961442522431532) (lf 12953567392) (lf 12953567392)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477)) (node (lf 3227961) (lf 765702107344224292) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 855774093315014692) (lf 2483134469)) (node (lf 127554691580040) (lf 900819985864507420) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028197556239) (lf 927851487286640712) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211023) (lf 6125057699778824273932) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474035109892) (lf 954870334929666092) (lf 8781496947082539794470) (lf 9887797112474035109892)) (node (lf 61026049810447) (lf 9150404802561591132190) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777875) (lf 1098994316951322636) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 666610813934665742) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 1098981670956531760) (lf 12282159251)) (node (lf 1107989974220062870) (lf 8265096200508301541416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 122608163455024) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 747678905762365460) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453079192) (lf 1116976278525132824) (lf 7674728344649111994430) (lf 1008911880453079192)) (node (lf 1026937276696404162) (lf 109964048269358) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 6567806576947399835656) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 846770199171924010) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 107212987154460) (lf 846766893926121508) (lf 1105927)) (node (lf 26941055131661) (lf 131954281152540) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1117009268706312276) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 6567806579146423091212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892837519) (lf 116559171977262) (lf 801734195918815274) (lf 13892837519)) (node (lf 100067571941522) (lf 8265069173412979130398) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288981) (lf 1004406080929234964) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933528) (lf 8781397854696597929998) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969714099905612644488) (lf 105563317043224) (lf 846774590507515954) (lf 7969714099905612644488)) (node (lf 94905178124558541550665770) (lf 8264961094718503436332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 1062972120223285308) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 855765297221992468) (lf 3473695) (lf 3473695))) (node (node (lf 125905692565637) (lf 8855392002071987912728) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1080977167783411758) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 6936777487219280986120) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473749) (lf 846774597218435122) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205152082650513412) (lf 123158389325852) (lf 9002866882067200196644) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 1080987063388209180) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 1080980466318344268) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 1062926485121531916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114359947870344) (lf 12886237242) (lf 8707709972986590625834) (lf 114359947870344)) (node (lf 4094107669) (lf 9150359772062875484200) (lf 4094107669) (lf 4094107669)) (node (lf 15101272217) (lf 1004400584444756004) (lf 15101272217) (lf 15101272217)) (node (lf 137455329837244) (lf 8707709957593427836942) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10478164980977407000588) (lf 6346436649659320827928) (lf 9003056040948131495986) (lf 10478164980977407000588)) (node (lf 4228341807) (lf 1080969475228827692) (lf 4228341807) (lf 4228341807)) (node (lf 1990851) (lf 6124958618387998687240) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 1071938082557067284) (lf 3326251) (lf 3326251))) (node (node (lf 1035920284480454790) (lf 92362064068636) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 1080969475899916342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 8560145008904202862600) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375457) (lf 1071960076145508412) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 765702100364902436) (lf 1204363)) (node (lf 31339370061833) (lf 100059182383132) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 1117002666804314170) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 7231790286609372577804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476770955) (lf 1008913530189774888) (lf 7674647266661679644710) (lf 11476770955)) (node (lf 34637904994347) (lf 8855211861385427648542) (lf 34637904994347) (lf 34637904994347)) (node (lf 134704470204565) (lf 116009215295500) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 9002857861673805905932) (lf 16443662549) (lf 16443662549))) (node (node (lf 116558232961156) (lf 136352328081528) (lf 104457765847088) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 900825489865244712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1004400584847409194) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 738671705970737172) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843072142) (lf 1080947480969199640) (lf 7674728343549600366652) (lf 8191210140627843072142)) (node (lf 1614019) (lf 900819985864507438) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 738665109437841416) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 846766900637040676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 12886237251) (lf 1062939679261065252) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1080963973643681820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12322920481182758551566) (lf 1117002671636545608) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 110620845065368920025317422) (lf 738667308461096972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797121271134789636) (lf 100066497314862) (lf 8781587019075087368230) (lf 9887797121271134789636)) (node (lf 91277957943849737030778894) (lf 1116979577060016158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777815) (lf 78070896001038) (lf 1777815) (lf 1777815)) (node (lf 66528440393785) (lf 765699907113009166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1253401) (lf 1080980469741125716) (lf 1098982770468175920) (lf 1253401)) (node (lf 31339772715033) (lf 9150593959243499175976) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 129757338239024) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 8781397857995132813332) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 954868684320047128) (lf 9003056047545201262654) (lf 352291)) (node (lf 1026937276495052932) (lf 123158187999278) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 7674611221371986198536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391821) (lf 1071950180540858410) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597689991) (lf 10939121692) (lf 1044925280483213348) (lf 9597689991)) (node (lf 59926403964965) (lf 1080973869248479260) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 927851479636213832) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 7231889365801174908940) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026924173) (lf 131952334995502) (lf 8781451913285289263146) (lf 14026924173)) (node (lf 1089971177395601554) (lf 9150539910550412492830) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 14161281072) (lf 6510288969) (lf 6510288969)) (node (lf 1007675) (lf 846754799298150414) (lf 1007675) (lf 1007675))) (node (node (lf 972865490711117960) (lf 1008889885857382424) (lf 1044932977064607794) (lf 972865490711117960)) (node (lf 1548349) (lf 900814488306401324) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1071979319612260414) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 1071938082557001748) (lf 3195173) (lf 3195173))) (node (node (lf 1026913085091496068) (lf 9150666008041444212760) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135164195684672269221896) (lf 1117009263874179118) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803301) (lf 846751500763332616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408215) (lf 1098976176351641650) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11342520455) (lf 107212987285534) (lf 8707908128071660404772) (lf 11342520455)) (node (lf 103915460059301) (lf 6715371534432717832222) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206729) (lf 1117024657037197388) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 7010564465713276665868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 113262784528442) (lf 8560145027595900534826) (lf 10403094675)) (node (lf 7852204053) (lf 900812289283047464) (lf 7852204053) (lf 7852204053)) (node (lf 9150593986187708924056) (lf 1004406082002976804) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 974959) (lf 8781713106670514438158) (lf 974959) (lf 974959))) (node (node (lf 10478164998020038557708) (lf 8264898033328603856920) (lf 882808885621522488) (lf 10478164998020038557708)) (node (lf 4228309023) (lf 8855337969871575646252) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 8560136008302017871892) (lf 3211569) (lf 3211569))) (node (node (lf 26940786663461) (lf 92364077334556) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 1080963973643862070) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 8707800026287440527368) (lf 7315742763) (lf 7315742763)) (node (lf 3514795) (lf 1071964474192019524) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 1071986464424575084) (lf 90117)) (node (lf 26940786663433) (lf 94561087356956) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 8855446061760190873654) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 6936615359831718608908) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342651529) (lf 900827138461597726) (lf 765703199339659302) (lf 11342651529)) (node (lf 130303739125901) (lf 8264898036627138740254) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 8855446078252865290324) (lf 1745107) (lf 1745107)) (node (lf 132507124957392) (lf 882782497342423052) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1220629) (lf 109964250579016) (lf 8560172049193664806954) (lf 1220629)) (node (lf 11363464596172407341076) (lf 1116985074618056744) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1007699) (lf 1062972118612672548) (lf 1007699) (lf 1007699)) (node (lf 991329) (lf 801728704534691860) (lf 991329) (lf 991329))) (node (node (lf 1288063580368977934) (lf 7379472332187444281368) (lf 1044939574134423608) (lf 1288063580368977934)) (node (lf 105565935550622) (lf 8265069181109560524844) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852630117) (lf 6936642379230459625480) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 8781505944386189901844) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 8560054952304818077732) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 113254932529180) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 1008922871206674490) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 765699906978791436) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476885643) (lf 819749701120606252) (lf 1044926379994841126) (lf 11476885643)) (node (lf 34637904994319) (lf 1008893184392413214) (lf 34637904994319) (lf 34637904994319)) (node (lf 729159) (lf 122604942131212) (lf 729159) (lf 729159)) (node (lf 1117027414004498644) (lf 7674728317161321299980) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080563207) (lf 1008916280780783688) (lf 134148203675696) (lf 2080563207)) (node (lf 135801968418983) (lf 1080969474960392232) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 1099000916034355242) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449))) (node (node (lf 12953329823) (lf 8264961083723387158552) (lf 8707800054874742849596) (lf 12953329823)) (node (lf 55531042054213) (lf 1116992771199516718) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274535) (lf 9002749773083725561864) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 765703206855852070) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 7010564478907416199204) (lf 10000375941)) (node (lf 128654404575394) (lf 131948912001052) (lf 128654404575394) (lf 128654404575394)) (node (lf 131405532717199) (lf 136352327729228) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 8781388846397831544844) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43433863667727) (lf 13087801390) (lf 855777391849898026) (lf 43433863667727)) (node (lf 11216124826914795126824) (lf 1008911880251244574) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2023647) (lf 738671708319547412) (lf 2023647) (lf 2023647)) (node (lf 8121032761) (lf 738668407435853838) (lf 8121032761) (lf 8121032761))) (node (node (lf 10330573028832560988180) (lf 1117024662070427760) (lf 1062963868517138480) (lf 10330573028832560988180)) (node (lf 66524279021593) (lf 1116987273641312300) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401323098192) (lf 1062965522482430002) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440925) (lf 7010528441314304147476) (lf 3440925) (lf 3440925))) (node (node (lf 1466531) (lf 1008889885857775640) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 1080973869248479278) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 855758700152225800) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 107762877497392) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 13086703644) (lf 7231970443788607258660) (lf 13356032135)) (node (lf 26941055082509) (lf 136347495530524) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 8855392028460266979400) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 801717702841729036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026907785) (lf 107215270101046) (lf 1062942977796014122) (lf 14026907785)) (node (lf 4094058533) (lf 774711498777133096) (lf 4094058533) (lf 4094058533)) (node (lf 8120901657) (lf 130852622024787) (lf 8120901657) (lf 8120901657)) (node (lf 16846266557) (lf 9002812826777043746830) (lf 16846266557) (lf 16846266557))) (node (node (lf 3959676955) (lf 6715326495137909162008) (lf 8707709977384637136946) (lf 3959676955)) (node (lf 12953559213) (lf 1080958476085575724) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 6124949611188743929864) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 8707664924895688933396) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952419553314) (lf 86865311154204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 1008906378532044854) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 7231970428395444469768) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359067) (lf 129753110380600) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 747687701855387684) (lf 1138821)) (node (lf 57727112241161) (lf 900814488306286620) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 12885524538) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 6124985642184786214924) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454317793297612932) (lf 1080971123556745246) (lf 846767993437683750) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 6715389548831227346974) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 1004392885984198664) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1098955282677432332) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704491029) (lf 113262785462350) (lf 97860293378096) (lf 5704491029)) (node (lf 1499191) (lf 8855256902879259574312) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 1099000915631702052) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 882793497827508244) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282383) (lf 8855211858086892765208) (lf 1044949469739221048) (lf 105014166282383)) (node (lf 106115691421857) (lf 8855392013067104190508) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 87970057420808) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 9003056024455457079316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 801730896981262372) (lf 2483101701)) (node (lf 127554691580068) (lf 136347495284764) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535523139599) (lf 1117015860944044090) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676909) (lf 882793497290637324) (lf 15906676909) (lf 15906676909))) (node (node (lf 42333143932939) (lf 105564660326444) (lf 7674692302657953431590) (lf 42333143932939)) (node (lf 25841409253391) (lf 864791194616905758) (lf 25841409253391) (lf 25841409253391)) (node (lf 581655) (lf 1004406080392364044) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 8707908114877520871436) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 123158389325900) (lf 1044938474622779440) (lf 10268893319)) (node (lf 1107989974220161190) (lf 8855337967672552390696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321693) (lf 14965735472) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 9002749779680795328532) (lf 3244301) (lf 3244301))) (node (node (lf 15100813465) (lf 954846689523875864) (lf 8781713131959281877052) (lf 15100813465)) (node (lf 97926681115943859833552900) (lf 116553870164014) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 7674593206973476683784) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 1071947981517602854) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 1008913529116033048) (lf 8707664933691781955620) (lf 13221666949)) (node (lf 1417261) (lf 113262583201820) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 1117005970171428942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 6936723446222775697420) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 13086851118) (lf 1062942977795948586) (lf 13892706443)) (node (lf 1466419) (lf 1008893184392658974) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 122605479002132) (lf 2023575) (lf 2023575)) (node (lf 1121531563521933528) (lf 747675607227482126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954912905) (lf 83565970948120) (lf 1099005860212703280) (lf 88520954912905)) (node (lf 34638576115755) (lf 819749695282135084) (lf 34638576115755) (lf 34638576115755)) (node (lf 1013431976714698912) (lf 127558314950712) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359007) (lf 801722100888240148) (lf 3359007) (lf 3359007))) (node (node (lf 95119098552453) (lf 8855364980474223640600) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 136347495530542) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 1062924286098276360) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375445) (lf 130852622024752) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926082057) (lf 113262784528412) (lf 8781496945983028166692) (lf 40134926082057)) (node (lf 59926672416781) (lf 1008922871206674460) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 1080977167783411788) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 882782497342357516) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936836692953890952) (lf 1080963977066709046) (lf 7231970447087142141994) (lf 936836692953890952)) (node (lf 7852154917) (lf 7822194198753371848744) (lf 7852154917) (lf 7852154917)) (node (lf 14564368537) (lf 116009482977316) (lf 14564368537) (lf 14564368537)) (node (lf 15906611389) (lf 7231970431693979353102) (lf 15906611389) (lf 15906611389))) (node (node (lf 15944730714125) (lf 8264852997332330070040) (lf 8560145031993947045938) (lf 15944730714125)) (node (lf 34638576148511) (lf 927847087897952300) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 6936606350433440595976) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 882786895388934164) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 1080950779503951900) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595131529) (lf 927847088569040950) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 8781496930589865377800) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490139) (lf 936852087324147772) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 8560036937906308562980) (lf 1138823)) (node (lf 31338833158153) (lf 1008900880973791260) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 131954281152570) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 666609714423037964) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 92369915854888) (lf 1071947978161651750) (lf 2885804043)) (node (lf 1062952877763674252) (lf 774706002426953758) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632852) (lf 1004417075240370184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679253) (lf 8560136003903971360780) (lf 7852679253) (lf 7852679253))) (node (node (lf 954846693886673028) (lf 123158390112352) (lf 1071954575231434800) (lf 954846693886673028)) (node (lf 34638307680295) (lf 1008898681950650408) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810587) (lf 1004407181648838694) (lf 1810587) (lf 1810587)) (node (lf 3318163) (lf 1071944682177413140) (lf 3318163) (lf 3318163))) (node (node (lf 8191075032088930599054) (lf 83567984361496) (lf 1099008059235991608) (lf 8191075032088930599054)) (node (lf 12953551008) (lf 9150666019036560490540) (lf 12953551008) (lf 12953551008)) (node (lf 15638241445) (lf 6272631650169745866760) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 90170691289124) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 882795691481890852) (lf 4630618117)) (node (lf 127554691563656) (lf 100060658843676) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028197523471) (lf 954873085050912840) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210991) (lf 6272631652368769122316) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797121270128132100) (lf 1008900885470511148) (lf 9002857875967457067046) (lf 9887797121270128132100)) (node (lf 61027123585063) (lf 105563719942174) (lf 61027123585063) (lf 61027123585063)) (node (lf 1827033) (lf 122606285078542) (lf 1827033) (lf 1827033)) (node (lf 16577781943) (lf 6936642382528994508814) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546503) (lf 1080977173353726030) (lf 1044939574134423600) (lf 10671546503)) (node (lf 3825655849) (lf 8855392010868080934952) (lf 3825655849) (lf 3825655849)) (node (lf 15101305045) (lf 116011227922480) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 6936723450620822208532) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 900825488791502872) (lf 8560172060188781084734) (lf 1335331)) (node (lf 954873085387358340) (lf 12885524526) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 6936741458422261956616) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 882798996190953514) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 107213658325020) (lf 855774093315080228) (lf 1006706695)) (node (lf 59926672416811) (lf 136352327729180) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 1080987068757049440) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 765688906225369100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394254614662) (lf 116561319460910) (lf 6936777505910978658346) (lf 927828394254614662)) (node (lf 133053122240674) (lf 9150512888952648220702) (lf 133053122240674) (lf 133053122240674)) (node (lf 5973385289) (lf 1062965520469164052) (lf 5973385289) (lf 5973385289)) (node (lf 136905708339416) (lf 6936741461720796839950) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 972865490711134356) (lf 900803493189877784) (lf 855781789896474674) (lf 972865490711134356)) (node (lf 94905178124558541550665754) (lf 8855256905078282829868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 1071979319478042684) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 882786895388868628) (lf 3490079) (lf 3490079))) (node (node (lf 774711505958748292) (lf 9150539907251877609496) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729259970569) (lf 1117005965339246638) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 7010564463514253410312) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490133) (lf 855781796473192498) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205152083657170950) (lf 131952334995484) (lf 9002893903664964468772) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 1117015860944044060) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206735) (lf 1117009263874179148) (lf 15101206735) (lf 15101206735)) (node (lf 7583965233) (lf 1098955282677366796) (lf 7583965233) (lf 7583965233))) (node (node (lf 114359947853960) (lf 13087801402) (lf 8781496949281563050026) (lf 114359947853960)) (node (lf 7852236857) (lf 819747494782418984) (lf 7852236857) (lf 7852236857)) (node (lf 16711885001) (lf 116009483042852) (lf 16711885001) (lf 16711885001)) (node (lf 137454792966332) (lf 8781496933888400261134) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10478164998020038606868) (lf 756688304174596120) (lf 8781713126461723738162) (lf 10478164998020038606868)) (node (lf 4228341791) (lf 1116998272247857196) (lf 4228341791) (lf 4228341791)) (node (lf 1990819) (lf 639585917098639368) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 1098959680723943444) (lf 3457325) (lf 3457325))) (node (node (lf 8486322021408760414342) (lf 92362869375004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7969930299079227113608) (lf 1116998272918945846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 8781505937789120135176) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408225) (lf 1098981673909780540) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 6936741473815424745508) (lf 1335435)) (node (lf 57728186064937) (lf 3892690972) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 123151745384506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749316948012) (lf 8707529812508821061644) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 13624254603) (lf 1080956277062172707) (lf 8781451911086266007590) (lf 13624254603)) (node (lf 26941189349391) (lf 9150359766565317345310) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002018649834406084) (lf 950349690724188172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114405) (lf 7231979437793722482700) (lf 16712114405) (lf 16712114405))) (node (node (lf 116558434312324) (lf 136352529645688) (lf 114354578456624) (lf 116558434312324)) (node (lf 93696104730989123407757334) (lf 105564391178280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 116009885696042) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 6567779561946705330196) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140077751713934) (lf 1116976278525034520) (lf 8560172059089269456956) (lf 8191210140077751713934)) (node (lf 1630403) (lf 927841584031383598) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 6936714436824497684488) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 855774099891798052) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 878288798956634136) (lf 1071946878650023972) (lf 9463472261)) (node (lf 90068884532267570048622626) (lf 1116992771199516700) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12322920481182758518798) (lf 113262583201868) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192090831) (lf 6936714439023520940044) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11610988683) (lf 107214597963822) (lf 8781713119864653971494) (lf 11610988683)) (node (lf 62125695688749) (lf 900825489194156062) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728711) (lf 122605076348942) (lf 1728711) (lf 1728711)) (node (lf 8121147449) (lf 87970460073998) (lf 8121147449) (lf 8121147449))) (node (node (lf 31337759301641) (lf 1080980471888609364) (lf 936856480001851440) (lf 31337759301641)) (node (lf 66524279136281) (lf 9150666016837537234984) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 130856849883184) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 765693303735009300) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 1008911879848591384) (lf 9003074061943710777406) (lf 417827)) (node (lf 1630279) (lf 131954281152558) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8560054936911655288840) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 1098971778305130538) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208302727) (lf 13086605340) (lf 1062939679261130788) (lf 11208302727)) (node (lf 33538124898317) (lf 1117002666804314140) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434569) (lf 1080973869248512072) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 8560054939110678544396) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805698697) (lf 131954482479150) (lf 9002812842170206535722) (lf 10805698697)) (node (lf 4094107699) (lf 8855446048566051340318) (lf 4094107699) (lf 4094107699)) (node (lf 8120967257) (lf 14966587440) (lf 8120967257) (lf 8120967257)) (node (lf 2056435) (lf 855761998687109134) (lf 2056435) (lf 2056435))) (node (node (lf 2080612379) (lf 1080947480969052184) (lf 1062947375842525234) (lf 2080612379)) (node (lf 4094124077) (lf 94563100737580) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 1099000917376532542) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 1098959680723877908) (lf 3227941) (lf 3227941))) (node (node (lf 1026915284114751620) (lf 756691601501437980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527523827993837576) (lf 1080987063388209198) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388489) (lf 855758700152291336) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424599) (lf 103364830920760) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001325703) (lf 819744752982736926) (lf 9003056033251550101540) (lf 92919001325703)) (node (lf 95119232770189) (lf 756691602709479454) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 8265096221399022469198) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 8707664920497642422284) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 123158389325882) (lf 8707718980185845383210) (lf 12013707411)) (node (lf 4093943829) (lf 927833887449923624) (lf 4093943829) (lf 4093943829)) (node (lf 761931) (lf 950363985986175012) (lf 761931) (lf 761931)) (node (lf 974911) (lf 738678309751390228) (lf 974911) (lf 974911))) (node (node (lf 1302559) (lf 8855193843688383250456) (lf 1044938474622779448) (lf 1302559)) (node (lf 4228243487) (lf 9150485875051465343020) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 720657313366704136) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 8707709960891962720276) (lf 3244337) (lf 3244337))) (node (node (lf 31338833174565) (lf 954855485616750620) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 1116992771199696950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960523) (lf 8781587002582412951560) (lf 7449960523) (lf 7449960523)) (node (lf 3162467) (lf 1071971071261786192) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 6272640672762163413028) (lf 90119)) (node (lf 57727649128487) (lf 819749693805658140) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 9150593966940080570422) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 8781289767206029213708) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490135177) (lf 927848736225869854) (lf 6936741474914936373286) (lf 13490135177)) (node (lf 103915460010125) (lf 8855193846986918133790) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 132506990739664) (lf 936825693676175372) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1946361877) (lf 12886237260) (lf 8560226092389193351210) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 819747495050919976) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 614427) (lf 1071972720797663268) (lf 614427) (lf 614427)) (node (lf 925793) (lf 87970862792724) (lf 925793) (lf 925793))) (node (node (lf 10551816850382935736334) (lf 774702703892070424) (lf 1062953972912341048) (lf 10551816850382935736334)) (node (lf 12886466718) (lf 8855364991469339918380) (lf 12886466718) (lf 12886466718)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 9002866873271107174420) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8707628904894762926116) (lf 1089541)) (node (lf 128104447402121) (lf 116553870065692) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1080980466318344250) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 87970325856268) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624500363) (lf 878301994438541356) (lf 1062940778772758566) (lf 13624500363)) (node (lf 61027123601455) (lf 1080950779504082974) (lf 61027123601455) (lf 61027123601455)) (node (lf 729111) (lf 116007872430092) (lf 729111) (lf 729111)) (node (lf 991351) (lf 8707745985290935238668) (lf 991351) (lf 991351))) (node (node (lf 3691241495) (lf 1080973874818842696) (lf 855787287454646320) (lf 3691241495)) (node (lf 105015642742935) (lf 1116998271979421736) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 116010422517808) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 7674584206371291693076) (lf 3326217) (lf 3326217))) (node (node (lf 15100813471) (lf 8855256894083166552088) (lf 8781587031169715273788) (lf 15100813471)) (node (lf 46734143692805) (lf 12885377070) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927719) (lf 747672308155727880) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 91270202916902) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 105564056256536) (lf 7231925407792333471780) (lf 11074117765)) (node (lf 1053936882281627786) (lf 136347495383068) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 954876383585796174) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957436268750) (lf 9002749775282748817420) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 9961448981879698046982) (lf 109962102112302) (lf 882798990016774186) (lf 9961448981879698046982)) (node (lf 1369155862660497452) (lf 1080969474289303582) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1826967) (lf 950349691261059092) (lf 1826967) (lf 1826967)) (node (lf 113643491687329514818043960) (lf 6567779558648170446862) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028832560988168) (lf 711652306021744664) (lf 1071971067906097200) (lf 10330573028832560988168)) (node (lf 11511308765289750265880) (lf 819749694074175532) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1013431976714764496) (lf 1062972119552196658) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473693) (lf 7231889370199221420052) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 1080947480969445400) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 1117002666804314158) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 882780298319101960) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490127) (lf 114359947362352) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 12886237212) (lf 7674692301558441803812) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 1008919572671741980) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192777) (lf 9150539933640156676168) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 76969572433932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14027071629) (lf 900827140072210486) (lf 1071950177184972842) (lf 14027071629)) (node (lf 4094058517) (lf 864785697729773608) (lf 4094058517) (lf 4094058517)) (node (lf 15101272277) (lf 1004393987374891044) (lf 15101272277) (lf 15101272277)) (node (lf 16443613405) (lf 846754799298215950) (lf 16443613405) (lf 16443613405))) (node (node (lf 10671579283) (lf 711652307900809240) (lf 8781496953679609561138) (lf 10671579283)) (node (lf 12886450348) (lf 1116987273641410604) (lf 12886450348) (lf 12886450348)) (node (lf 1990887) (lf 6272523563778688778248) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 9002812830075578630164) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 105563719712796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1080963973643714614) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 7674692286165279014920) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391835) (lf 134151156957240) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 6936723459416915230756) (lf 1204357)) (node (lf 31339370061861) (lf 94563100622876) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710789) (lf 113262583201850) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 6272559594774731063308) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 1116999920575774750) (lf 855775192826642470) (lf 1138699)) (node (lf 846771849111306380) (lf 774706001218994206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 122604673695752) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 7010609501709550452748) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 116561118781524) (lf 846774590507466800) (lf 117108257235091)) (node (lf 31339772796967) (lf 105564391030824) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 1004396186532397094) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 936836693356052500) (lf 3187075) (lf 3187075))) (node (node (lf 105014032031895) (lf 9150359763266782461976) (lf 1071971067906097208) (lf 105014032031895)) (node (lf 12953567420) (lf 9150539918246993887276) (lf 12953567420) (lf 12953567420)) (node (lf 15906709733) (lf 846764700003172360) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 9003074038853966594068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 90163711967268) (lf 4630585349)) (node (lf 1044928033423917192) (lf 100059450884124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028331806735) (lf 1117024657037197370) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 1062937482385784844) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42334217805837) (lf 107215270019116) (lf 8560136018197622521894) (lf 42334217805837)) (node (lf 61026049810471) (lf 7822239229252087496734) (lf 61026049810471) (lf 61026049810471)) (node (lf 974871) (lf 950363984375562252) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 9003074034455920082956) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 136352529055820) (lf 1062952873400696880) (lf 12282175639)) (node (lf 1107989974220161174) (lf 1008898681950797864) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820749) (lf 103359663538224) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 747678905225494548) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454617) (lf 1008889885857628184) (lf 9003074060844199149628) (lf 123708011454617)) (node (lf 125908377215173) (lf 123151745237038) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831)) (node (lf 3375433) (lf 93469226172458) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221798021) (lf 1080971123154092056) (lf 8781451909986754379812) (lf 13221798021)) (node (lf 26941055131685) (lf 116561118134300) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 1008922877649223764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 8781397853597086302220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480967) (lf 113260637044782) (lf 1071950177184907306) (lf 10671480967)) (node (lf 3959873587) (lf 1080950779504328734) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002143725928598) (lf 116008409301012) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708437736) (lf 6936723447322287325198) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 119307280490633) (lf 819738698689249304) (lf 1071986461069115440) (lf 119307280490633)) (node (lf 67624193450027) (lf 7600878308063751618604) (lf 67624193450027) (lf 67624193450027)) (node (lf 1013431976446263456) (lf 129757338239032) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408159) (lf 81367618945044) (lf 3408159) (lf 3408159))) (node (node (lf 125905692598437) (lf 9150512885654113337368) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 954876376337989678) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 1071931485487235080) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391829) (lf 134151156957232) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740061028098481635332) (lf 116559171977244) (lf 9002857874867945439268) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 1080980466318344220) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595529) (lf 1117005965339246668) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584161873) (lf 936825693676109836) (lf 7584161873) (lf 7584161873))) (node (node (lf 114358739894408) (lf 1080971125167358006) (lf 7674692304856976687146) (lf 114358739894408)) (node (lf 7852154901) (lf 8264916056523206393896) (lf 7852154901) (lf 7852154901)) (node (lf 15101272265) (lf 122606552743972) (lf 15101272265) (lf 15101272265)) (node (lf 137455329968348) (lf 7674692289463813898254) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 33537050976269) (lf 8855148807692109463576) (lf 8707718984583891894322) (lf 33537050976269)) (node (lf 4228341815) (lf 954868685662224428) (lf 4228341815) (lf 4228341815)) (node (lf 1925315) (lf 7674476113383164837896) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 1044916484390191124) (lf 3195179) (lf 3195179))) (node (node (lf 819747502366670982) (lf 1116979577059786780) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107668971721) (lf 954868686333313078) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 7231979435594699227144) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539291) (lf 1044938478381236284) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 765702099828031524) (lf 1204359)) (node (lf 57728185999397) (lf 1080958476085461020) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 136352327729210) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 6936642381429482881036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 105564391890984) (lf 801731996895559718) (lf 9597722763)) (node (lf 1062952877763625100) (lf 7822194193255813709854) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726246480931749908) (lf 666609716234977292) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131093) (lf 8707709956493916209164) (lf 8121131093) (lf 8121131093))) (node (node (lf 116558434312338) (lf 131954281570416) (lf 1098976173398310960) (lf 116558434312338)) (node (lf 93694038668630720082395158) (lf 1080956277062320168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 122606955397162) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 1098966279941685268) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 954846689523777560) (lf 1099009158747635768) (lf 8191210140627843104918)) (node (lf 565315) (lf 100059450884142) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 738665108900970504) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 801730904363253796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 936838887815643172) (lf 2483200005)) (node (lf 1400875) (lf 954863182198259740) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551622) (lf 1008916280579457096) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856700463) (lf 738667307924226060) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797121271134789642) (lf 1008913530458210348) (lf 8781505954281794551846) (lf 9887797121271134789642)) (node (lf 61026049777679) (lf 1008893184392511518) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777863) (lf 765690007548936206) (lf 1777863) (lf 1777863)) (node (lf 1117028513516142774) (lf 8781316789903305113614) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12282224791) (lf 1117005970372755534) (lf 1062953972912341040) (lf 12282224791)) (node (lf 3825655833) (lf 9150539916047970631720) (lf 3825655833) (lf 3825655833)) (node (lf 1843421) (lf 122608297689136) (lf 1843421) (lf 1843421)) (node (lf 3375385) (lf 7231871355800711905300) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 105563317436440) (lf 8560226103384309628990) (lf 303139)) (node (lf 1026930679425286276) (lf 113262583201838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 7010528434717234380808) (lf 16577781927) (lf 16577781927)) (node (lf 3539273) (lf 1044928582776586282) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2617319431) (lf 94568939094044) (lf 882795691481956388) (lf 2617319431)) (node (lf 33538124898341) (lf 954873077803057180) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 1117015865776078944) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211049) (lf 6936741460621285212172) (lf 7584211049) (lf 7584211049))) (node (node (lf 9597722761) (lf 123156241842222) (lf 7010564482205951082538) (lf 9597722761)) (node (lf 1089971177395601554) (lf 8265096195010743402526) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 122606553661476) (lf 8120901717) (lf 8120901717)) (node (lf 136905574121688) (lf 8781415869095107444750) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 972861642219094152) (lf 83567984214040) (lf 882803388063350834) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 9150404810258172526636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843843) (lf 1062965523287736382) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 1044916484390125588) (lf 3522847) (lf 3522847))) (node (node (lf 1026915284316102818) (lf 8855446045267516456984) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874249) (lf 1008922871206674478) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 7674647250169005228040) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539285) (lf 882803394237464626) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205152083657170948) (lf 131954482479132) (lf 8707800041680603316260) (lf 9740205152083657170948)) (node (lf 90673421238059478307651620) (lf 1117024657037197340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948559) (lf 1080987063388209228) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107241) (lf 801717703244398604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 109964249595962) (lf 9002857878166480322602) (lf 1204243)) (node (lf 3825508373) (lf 92362869424168) (lf 3825508373) (lf 3825508373)) (node (lf 14564270233) (lf 122606552809508) (lf 14564270233) (lf 14564270233)) (node (lf 134156258083004) (lf 8707718964792682594318) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10478164998020038606860) (lf 864783497632743448) (lf 9003074055346641010738) (lf 10478164998020038606860)) (node (lf 34638307647519) (lf 900814488574951468) (lf 34638307647519) (lf 34638307647519)) (node (lf 1597603) (lf 639585917635510280) (lf 1597603) (lf 1597603)) (node (lf 3457327) (lf 7010609506107596963860) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981061849222) (lf 105564390883356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 8855337975369133785142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 7674728314962298044424) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 1098982773421408318) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3408249) (lf 7010528450110397169700) (lf 1597579)) (node (lf 57727649128457) (lf 12885278748) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 131948912148538) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 8781316788803793485836) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10403045515) (lf 1080956280485314600) (lf 846767993437749286) (lf 10403045515)) (node (lf 61026184060971) (lf 819741997224280094) (lf 61026184060971) (lf 61026184060971)) (node (lf 8117540287063797563540) (lf 1004392886252634124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114389) (lf 8560145011103226118156) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 109964249628744) (lf 127550328602672) (lf 1237015)) (node (lf 105015642841255) (lf 927847087629516840) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 122606955462698) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 738671706507608084) (lf 3178761) (lf 3178761))) (node (node (lf 10805829785) (lf 819738698957897752) (lf 8707746011679214305340) (lf 10805829785)) (node (lf 1663171) (lf 954863182198259758) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 7010501413119470108680) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 1044925284241702948) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 774708756306296856) (lf 1098968476816900132) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 12885377052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920480632667160590) (lf 116561118134348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192058063) (lf 7010501415318493364236) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11610988677) (lf 10939220014) (lf 801734195516145706) (lf 11610988677)) (node (lf 62125695672361) (lf 105563720089630) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023635) (lf 1004407180038225934) (lf 2023635) (lf 2023635)) (node (lf 8121131113) (lf 846764700405825550) (lf 8121131113) (lf 8121131113))) (node (node (lf 31337759285257) (lf 1117009268907638868) (lf 1044942872669356080) (lf 31337759285257)) (node (lf 3825541145) (lf 105564659367980) (lf 3825541145) (lf 3825541145)) (node (lf 1826975) (lf 134154579509296) (lf 1826975) (lf 1826975)) (node (lf 3522841) (lf 6567806583544469602324) (lf 3522841) (lf 3522841))) (node (node (lf 1351843) (lf 1080969473886650392) (lf 9003074085033454960744) (lf 1351843)) (node (lf 5302198343) (lf 136352327729198) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 8781415865796572561416) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359055) (lf 97867272699952) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 100066497314844) (lf 1071946878650089508) (lf 11208351879)) (node (lf 59927477723179) (lf 116553870311452) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 8855365006862502707272) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210993) (lf 8707628891700623392780) (lf 7584210993) (lf 7584210993))) (node (node (lf 14026924169) (lf 136350381572142) (lf 846770192461004842) (lf 14026924169)) (node (lf 3825623077) (lf 9150593953745941037086) (lf 3825623077) (lf 3825623077)) (node (lf 6510288921) (lf 122607493185586) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 1071934784022118414) (lf 2056427) (lf 2056427))) (node (node (lf 1946378259) (lf 1116976278524887064) (lf 1071954575231483954) (lf 1946378259)) (node (lf 4094124061) (lf 927836086473277484) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 1099009165928333422) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 801722101290909716) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 774706000279355420) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 1117015860944044078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 936823494652919816) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473751) (lf 104464342564920) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10268778629) (lf 878301993499017246) (lf 8781713118765142343716) (lf 10268778629)) (node (lf 130303739125925) (lf 864783498035396638) (lf 130303739125925) (lf 130303739125925)) (node (lf 16175079633) (lf 8855392031758801862734) (lf 16175079633) (lf 16175079633)) (node (lf 132507124990184) (lf 9002812825677532119052) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013723795) (lf 131954482479162) (lf 8781505956480817807402) (lf 12013723795)) (node (lf 7852236837) (lf 954855485616799784) (lf 7852236837) (lf 7852236837)) (node (lf 1007709) (lf 1004407181514620964) (lf 1007709) (lf 1007709)) (node (lf 909375) (lf 747685509006147604) (lf 909375) (lf 909375))) (node (node (lf 1288046537603203086) (lf 6715389545532692463640) (lf 1062952873400696888) (lf 1288046537603203086)) (node (lf 106115691372703) (lf 1008900880974053420) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852597349) (lf 6051198663690790535176) (lf 7852597349) (lf 7852597349)) (node (lf 3309873) (lf 8781496937186935144468) (lf 3309873) (lf 3309873))) (node (node (lf 22542605918217) (lf 1008898681950502940) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8855364996966898057270) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 9002947931467330224136) (lf 7449960491) (lf 7449960491)) (node (lf 3178857) (lf 1098992669026058320) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 747687701318516772) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 94561892663324) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 9150666024534118629430) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 720657313635139596) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490266249) (lf 954870333990141982) (lf 8781415882289246978086) (lf 13490266249)) (node (lf 130304812884133) (lf 9150341752166807830558) (lf 130304812884133) (lf 130304812884133)) (node (lf 1990867) (lf 9150666041026793046100) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 1062926485121597452) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 13087801420) (lf 9003056036550084984874) (lf 46731190542357)) (node (lf 11363716799950563344404) (lf 864791195287994408) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1007643) (lf 1071979317867429924) (lf 1007643) (lf 1007643)) (node (lf 8121098337) (lf 846764700808478740) (lf 8121098337) (lf 8121098337))) (node (node (lf 88521357582479) (lf 7822194189957278826520) (lf 1098982770468175928) (lf 88521357582479)) (node (lf 105565935550622) (lf 9150512896649229615148) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693605) (lf 8781316786604770230280) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 8707745989688981749780) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3219847) (lf 8781415881189735350308) (lf 872488965)) (node (lf 128104447385737) (lf 123151745138716) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523139655) (lf 1117009263874179130) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823917) (lf 87970325921804) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 94568939208748) (lf 1098969576328593446) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 1116979577059917854) (lf 61026184060943) (lf 61026184060943)) (node (lf 680007) (lf 122604942196748) (lf 680007) (lf 680007)) (node (lf 8121147447) (lf 8560226075896518934540) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 1117002671837872200) (lf 882808885621522480) (lf 10268893331)) (node (lf 135802505322663) (lf 7600959370658021179432) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 122607492284464) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 8707601874500905631764) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454623) (lf 9150404799263056248856) (lf 8707908141265799938108) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 109955995090990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 747672308692598792) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 91270202982438) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 107215269855256) (lf 7674647265562168016932) (lf 13221601413)) (node (lf 1053936882281627786) (lf 109964048269340) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 1008919579114340430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957436235982) (lf 747674507178983436) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9961593105863866925062) (lf 109964249595950) (lf 936842186350526506) (lf 9961593105863866925062)) (node (lf 1369155862660497448) (lf 1116998271308333086) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 2023623) (lf 1004392886789505044) (lf 2023623) (lf 2023623)) (node (lf 136905775554793) (lf 6936714440123032567822) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028832560971784) (lf 756688302966538264) (lf 1062977062656868400) (lf 10330573028832560971784)) (node (lf 33539064487979) (lf 864791195556429868) (lf 33539064487979) (lf 33539064487979)) (node (lf 8302034753247350751392) (lf 116011093688376) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490077) (lf 8707628896098669903892) (lf 3490077) (lf 3490077))) (node (node (lf 3020234789) (lf 1116976278525280280) (lf 3020234789) (lf 3020234789)) (node (lf 15503777927) (lf 123151745384494) (lf 15503777927) (lf 15503777927)) (node (lf 108807751456828358694338600) (lf 936823494652854280) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539279) (lf 127554087092272) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 13087801372) (lf 8560136017098110894116) (lf 1122313)) (node (lf 33538393350157) (lf 1080977167783411740) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716473473078771784) (lf 8855446071655795523656) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194641) (lf 846753699786522636) (lf 7584194641) (lf 7584194641))) (node (node (lf 14027071625) (lf 927848737836482614) (lf 1098971775351849002) (lf 14027071625)) (node (lf 7852236851) (lf 7379472340983537303592) (lf 7852236851) (lf 7852236851)) (node (lf 14564368585) (lf 950352990869733412) (lf 14564368585) (lf 14564368585)) (node (lf 16443613373) (lf 1071934784022183950) (lf 16443613373) (lf 16443613373))) (node (node (lf 10671579275) (lf 864778000074522648) (lf 9002857882564526833714) (lf 10671579275)) (node (lf 1564735) (lf 900825490133680172) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 630578717843881992) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 846758097833099284) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 954849988058529820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 900825490804768822) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 8560136001704948105224) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440987) (lf 855787294031331388) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 7010510435711887654948) (lf 1335429)) (node (lf 26940786647049) (lf 927836086473162780) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 116561118134330) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 666609713886167052) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 774711505823563816) (lf 936839987327270950) (lf 1006739467)) (node (lf 1062952877763674276) (lf 864785697058684958) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632900) (lf 122604673761288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 7231970430594467725324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 116561320345684) (lf 855781789896425520) (lf 117108257235077)) (node (lf 31339772698647) (lf 900812289283145768) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 122606686961702) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 1044923084413141012) (lf 3219847) (lf 3219847))) (node (node (lf 105014032031887) (lf 819738698689396760) (lf 1071984262045827128) (lf 105014032031887)) (node (lf 106115624304800) (lf 8855446056262632734764) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443580645) (lf 1062937482117349384) (lf 16443580645) (lf 16443580645)) (node (lf 3506487) (lf 9003083046053221351444) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 846766893926055972) (lf 1409392645)) (node (lf 1044928033423917192) (lf 105565330522140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 109964048302152) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1098966279404814348) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 954857689941966892) (lf 8707709970787567370278) (lf 9887652997285959254020)) (node (lf 61027123585067) (lf 8855256897381701435422) (lf 61027123585067) (lf 61027123585067)) (node (lf 12618104419557378146326) (lf 1004407179904008204) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16712130743) (lf 720657313769357326) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 954876383787122766) (lf 1071960072789655600) (lf 10671546515)) (node (lf 1107986125593821334) (lf 1080956277062467624) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820701) (lf 116011093688368) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 6567788569145960087572) (lf 3326221) (lf 3326221))) (node (node (lf 15101075617) (lf 1080947480969297944) (lf 9003083068043453907004) (lf 15101075617)) (node (lf 117111478853765) (lf 136347495383086) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 765686706665242632) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 93469226237994) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7231862348606289805445) (lf 1116999920173121560) (lf 9002812838871671652388) (lf 7231862348606289805445)) (node (lf 33538393350187) (lf 123158187999260) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092016033906830) (lf 1080980471687282772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211053) (lf 765688905688498188) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706439) (lf 113262784528430) (lf 1098971775351783466) (lf 13892706439)) (node (lf 133602945163411) (lf 1116979577060163614) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 122605479067668) (lf 1777753) (lf 1777753)) (node (lf 136905708437720) (lf 8707610878401625505806) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 720660063086346376) (lf 83566776254488) (lf 1099008059235991600) (lf 720660063086346376)) (node (lf 94902964506261946789871642) (lf 7822239236948668891180) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 1062965523153518652) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 846758097833033748) (lf 3440927) (lf 3440927))) (node (node (lf 125905424130181) (lf 8265096191712208519192) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874309) (lf 1008919572671741998) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 801715504221143048) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424597) (lf 97867272749106) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205143286557491204) (lf 116561319460892) (lf 8707718976887310499876) (lf 9740205143286557491204)) (node (lf 59927477723173) (lf 1117009263874179100) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448521) (lf 1008922871206674508) (lf 14027448521) (lf 14027448521)) (node (lf 7584161841) (lf 1044912086343614476) (lf 7584161841) (lf 7584161841))) (node (node (lf 114359947870348) (lf 1116999922186387510) (lf 8560136020396645777450) (lf 114359947870348)) (node (lf 4094107685) (lf 8855211866882985787432) (lf 4094107685) (lf 4094107685)) (node (lf 16711950553) (lf 950357388916310052) (lf 16711950553) (lf 16711950553)) (node (lf 137455329968316) (lf 8560136005003482988558) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 10478020865789331144716) (lf 9150296712871999160344) (lf 9002866889763781591090) (lf 10478020865789331144716)) (node (lf 34638576082975) (lf 1008911881190768684) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 8707493781512778776584) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 1062930883168108564) (lf 3309867) (lf 3309867))) (node (node (lf 1035927981128999074) (lf 774711497837576220) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035209) (lf 1008911881861857334) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 7674701293364533772296) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3318163) (lf 1062952876890751036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 6567806592340562624548) (lf 1597575)) (node (lf 57727112224777) (lf 1116987273641295900) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 1080973869248479290) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144620) (lf 7010429357724455305228) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 107215269986344) (lf 7010564480006927826982) (lf 10403029131)) (node (lf 26941189349415) (lf 8264916051025648255006) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771093) (lf 1004384090159480844) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114419) (lf 8781496932788888633356) (lf 16712114419) (lf 16712114419))) (node (node (lf 954846693886673028) (lf 131954483134576) (lf 103358120001584) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 1116985074618155048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 950357389318963242) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104910) (lf 1008889885857529880) (lf 8781505966376422457404) (lf 8191210140627843104910)) (node (lf 614467) (lf 105565330522158) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 6567779555349635563528) (lf 15906676933) (lf 15906676933)) (node (lf 3440955) (lf 90170691354660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3277185) (lf 1044925280483147812) (lf 4630683653)) (node (lf 32438747504683) (lf 1008906378532012060) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322785372643846045710) (lf 1080973874617516104) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449731119) (lf 6567779557548658819084) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136196747268) (lf 1116999921515298860) (lf 8560226090190170095654) (lf 81000834017453136196747268)) (node (lf 61027123585039) (lf 1080950779504181278) (lf 61027123585039) (lf 61027123585039)) (node (lf 2023641) (lf 1004396184921784334) (lf 2023641) (lf 2023641)) (node (lf 2039929) (lf 747685508603494414) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1008922877850550356) (lf 1071961172301299760) (lf 12282159239)) (node (lf 8120639543) (lf 8855446054063609479208) (lf 8120639543) (lf 8120639543)) (node (lf 1810645) (lf 127558314950704) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 8707610881700160389140) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 927847086555775000) (lf 8781695118660283990078) (lf 319523)) (node (lf 8412670170696942895236) (lf 116561118134318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 7231889363602151653384) (lf 15503777959) (lf 15503777959)) (node (lf 3342667) (lf 1062942981286101034) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617368583) (lf 107213926793244) (lf 936838887815708708) (lf 2617368583)) (node (lf 24741897609229) (lf 1008916274136809500) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 1117024661869101168) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 7010528436916257636364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805698701) (lf 123158389325870) (lf 8707664936990316838954) (lf 10805698701)) (node (lf 133052920774802) (lf 8855392005370522796062) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385241) (lf 122606956314666) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 78069084061710) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134344) (lf 954846689523630104) (lf 936846584397103154) (lf 972865490711134344)) (node (lf 94905178115550791936065562) (lf 105564659466284) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 106994141370981130044981282) (lf 1062972120357503038) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 1062930883168043028) (lf 3178789) (lf 3178789))) (node (node (lf 8412490009117514285188) (lf 9150593950447406153752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 1080980466318344238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 9002812823478508863496) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359063) (lf 936846589766008882) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10268778631) (lf 136352529055772) (lf 9002947946860493013028) (lf 10268778631)) (node (lf 90673421238057828838834188) (lf 6346436652957855711262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353737) (lf 1117015860944044108) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 6936777489418304241676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 13086851130) (lf 7231979454286396899370) (lf 10134659219)) (node (lf 7852204069) (lf 105564390932520) (lf 7852204069) (lf 7852204069)) (node (lf 16711884953) (lf 950362886474530852) (lf 16711884953) (lf 16711884953)) (node (lf 1007679) (lf 8781505941087655018510) (lf 1007679) (lf 1007679))) (node (node (lf 85837127663780156267462668) (lf 7822176175558769311768) (lf 855787287454646328) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 8265042159511796252716) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 6936615357632695353352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 7231970434992514236436) (lf 3178801) (lf 3178801))) (node (node (lf 1384489) (lf 900812289282998300) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 1008906378532192310) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 8560226073697495678984) (lf 7449976939) (lf 7449976939)) (node (lf 3473761) (lf 936856485370658884) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 7231889378995314442276) (lf 1335443)) (node (lf 57728185999369) (lf 109955994992668) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827885064449117683724) (lf 136347495530554) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148748914294828) (lf 9002677717688710758412) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 11476787339) (lf 1080956277062393896) (lf 855775192826708006) (lf 11476787339)) (node (lf 26941189316623) (lf 86865311285278) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406036) (lf 1004396184787566604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205973) (lf 8707718963693170966540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080579607) (lf 927851487487967304) (lf 129749620293680) (lf 2080579607)) (node (lf 135802505322675) (lf 954868685393788968) (lf 135802505322675) (lf 135802505322675)) (node (lf 1663131) (lf 1004406082405629994) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 6936714443421567451156) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910169) (lf 864791194214252568) (lf 8781532987974186729532) (lf 106113677910169)) (node (lf 1613893) (lf 1008906378532012078) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8560027915313891016712) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 1062939682751217700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 878296495538143256) (lf 801730897383931940) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 116553870163996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967755) (lf 123158187999308) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080995317913796814) (lf 8560027917512914272268) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 94567463469188) (lf 13086703662) (lf 93462246850602) (lf 94567463469188)) (node (lf 1369121227842879528) (lf 927847086958428190) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728663) (lf 1071979316391034894) (lf 1728663) (lf 1728663)) (node (lf 8121131065) (lf 1071944681774759950) (lf 8121131065) (lf 8121131065))) (node (node (lf 10330428896601853558792) (lf 1080987068958376032) (lf 1062957271447273520) (lf 10330428896601853558792)) (node (lf 8120639529) (lf 1008900880973807660) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 134155384815664) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 765693304271880212) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 1116998270905679896) (lf 9003083092232709718120) (lf 1368227)) (node (lf 13893181639) (lf 954873077803057198) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 74770549178376) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408207) (lf 10737877040) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 107214597963804) (lf 1098968476816965668) (lf 13355835527)) (node (lf 59926403964941) (lf 123151745384476) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 9150512912042392404040) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 8781415867995595816972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071631) (lf 136352529055790) (lf 855777391849963562) (lf 14027071631)) (node (lf 3825623061) (lf 9150666011339979096094) (lf 3825623061) (lf 3825623061)) (node (lf 8120901705) (lf 14966587448) (lf 8120901705) (lf 8120901705)) (node (lf 16846332141) (lf 6936777490517815869454) (lf 16846332141) (lf 16846332141))) (node (node (lf 1946378251) (lf 6198817661073102192664) (lf 1098976173398360114) (lf 1946378251)) (node (lf 33539064438813) (lf 954857684640153644) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 5460866824533992112136) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 6936777493816350752788) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 86864505847836) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 1117024657037197358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 1044909887320424456) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490135) (lf 114359947362360) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11342520453) (lf 105564056305694) (lf 9003074047650059616292) (lf 11342520453)) (node (lf 103915460059277) (lf 756691603917439006) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670280) (lf 9150539936938691559502) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 846753699786588172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 136352529055802) (lf 9002866885365735079978) (lf 12013756563)) (node (lf 7852236821) (lf 1008898681950552104) (lf 7852236821) (lf 7852236821)) (node (lf 761883) (lf 1044957720103157796) (lf 761883) (lf 761883)) (node (lf 1720442135784570942) (lf 765699907515662356) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1288063580369010710) (lf 774702702684110872) (lf 1071960072789655608) (lf 1288063580369010710)) (node (lf 105565935550622) (lf 1080958476085723180) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 6124985639985762959368) (lf 7047258181) (lf 7047258181)) (node (lf 3326257) (lf 9002857866071852417044) (lf 3326257) (lf 3326257))) (node (node (lf 57727112241189) (lf 1080956277062172700) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 8265096208204882935862) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 5460875833932270125068) (lf 16040960235) (lf 16040960235)) (node (lf 3211625) (lf 1062977066146562152) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p35450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa146b680910bf207dc0dd8dc7037a1a241699267047a1dac386877724ca494a648cddd05c237f416f8d850376092c40881db1b720d1c6f282851ada02441438df90bf20d2c6f781cb039a371c0de8c91192649c491a82231bee15ec3328619100e1c343b5823d05360a746bc8dfb00ba16cc0fa8325064e498c92b86a30da613dc08d52578d0a49562b58640a46b36e42fc9205047a1dac386877724a5204613c8de5047e49bc6ea47178e2e204211fd23501f608fa91ac1bd24b91cb64128760837706f40dc81bb1b7237546ee872d04f2487e6f282f105e636149118dfc8e5b06ec6ea81bd243e08ee6c2804901f649a211cc0b70e5a08ec6fe41db9b8e06f40ed8239049607540e98599008a37e41358d6c8473076c0de82390b3207540ec82870092379411fd2571b0908e60ed91db1bea0e540de8df9016e37f42c187130e5a08ec6dc823903b2009402280491ada361404884190e4e48ec11f423983b602dc6fe872d047636e43898df90b06476c6fa8dc7037a15742c98df70cca48d46b682851bca0b9c17f8dd51b0a47748e2880724ce1c343b58238a46b024420c9219047d476e0de804d0b3e0762396c0b71bfa06f40e9804924aa3612389c0b71bfa37e40de85f50bf236e411d91db03a508ee13c925a816f37e40de859d03aa07640128045009a01246b68df51b0a1c4c05b85f904751c4e93a8df8816f37e42c28419072a1864405880f0e221c4c3d3872d0756042c05b8091047748d46dc41db9b8e07dc11d8dd503b6377416d926d24d637946dc824b050e08e46fc876b0e1a1ddc16092758cd2371a939c8070c311d96388876483b708ec6ea81db04963774935c1bd05be0b846c2926b1bf9076e11d8dd51b8e06f49378db9240a088c6ee8df705b60b7c1708de51b0a37f4024859d03b60a141438d6d1bf202442bd86650bf208fc3b5870d100e1864938c41923f237d2937cddd24db06f416d82df05c237946c28dfd04f249ae024859d03b5498e24b8499099a0fd402fc39b00be11142d883c8847706f411d8d85009203ec931926983b6157416b525ba4b63792300c6010c06148a11cc24b0472371a933cdb924ce371a931d2631b72092c11d8d8501f6371c0de922105a237f46ee82f31bca0a141438d6d1bf202442fc823f0ed61db4386870f0eee1d8c6d59267a40a0a6418e8dee9b5703ec0de82d70d1a15c4168804903ee371c6d59265844637dc33282c09b570c2c6488c931b5607840288057004635e4050809d0a4614dc08c52638476361407d81bd04f2379492ed22124b94986160925f8ec220943bb525d9bfa496e1798ddca4b304dc198423b847636e490f923584f248d292bc2f11bb9487e0de921ea4ab0be46ee5251837a167434481db001a0b5211dd25124aa377211cc239047635b42fc82891bf1495612582351b8e0bc46f28285050e35b46fc80910bf208fc3b5870d0eee201c92982231bee15ec3328616a4a707dc6e392050cd20b02928cddd05f248746fe42398122094411c521d837a4872927c8270ed918769158df5037a075430e81d2a49b06f400581daa4971674923c1bd248d49260de81daa48f01140ed5245873201342cf83b4a4870e64026859f076d49061cc804d0b3e0ee291fc605048d48f60de859303a948ee412876aa473181431652378026091291acddd05e23792919c7ef0e5948c629b849ea45f1cac916c81b0f4d18760248d85008a35b4012800b072a06f42ad85790b3216746fc8dfd083212341d587a70e22202c1228db90bf2097c30e522b837a01342cf81d6a453202c913c81b0eb5489630780a5048d488e07d92218d120b5a90fcddd05be0be46ea8dfd243b167434482d7001a076a393c7270f4602dc08583aaa437182c12252198c321dac4128806a42f0b44169800d0aba076a90ac53309ca151a909c419188548360dc8057055607928e0c82d0e9546fe2cb86eca31f12bc3a7881f0fb5373634486a29b7b36f46e65189a41a0f4c36191889b7b36f432791bc9be71af435f918e9b9b36f48df4dc380aa168c0f24dbd8cc219548e042af9b7a37cc6e182af1b9937ce14e82991be536f66d78dbd054a36d2908c2310452164c2f4520f814a148a906c6c30d7a3782905c5770c7a18b2904c09f0c0a0922903c5b30bfe19223d9c8190f6548166d58dc7052e36e22f9c53909da11e42a345f18be615642f852038a72120c27284cca40308140fc8d9ea3cf14e4277854887d314ec8f343e187d20f842664caf8c16190a656ccad195e13328ffc60d048947f68fb863ea3f747640cd83fb82ce008a1fac3fb096a0fd28fcc3990932166c1dc51f78c12181c29151f589ea05528f9c4f502ad47c63f985cb90521f322e4c5cb0a9e1722053c167014d47be3e7881f0e8547b629581710a8647ae3a088290fe547a61ff841c8f8b1014227422f837a06fc1174719906a10d438c87c4a3cf0efc22651e59b4a36fc1048dc88c8f182c12446458c8e158c32251e38e9620b439a51e189ee055a0acc16106ba0d4a0a7c1590972053a8efc0a3048d47762fc8616a3b7002c12251d9825e05940cd51d78b1e17a28eac6230c5615da8e9c2cd0631474626384b701120fda32bc6570ca2469a8e7c9bf066a2fca8e6c12502fd472e04b809b0a4547262b7855b238f01240ed51c581f60b528e1c1b50391) (ReplayFast.packedGroup 6 0x25c444788910bc217642e692ab15ce1b3c7ea84e925922bac2bb81070db61bc41ac92cd06e62b8a958d2b115d14ace2558140a5571aac94386cd0b522b844b8888f112217842ec8ae70aee3f549644ae995d24aaa3a5c74b0e9a20b4414873f0f961f940b892b309212ba65708971250e223c44887050d9a2bbc2f085d90b9a2b9c7ea92c90aee1aac36d86cf0dda13a433d8aeb07622ba496f83a11fed4b2631086dd0dd93f5626e853725922baa570cae5035227bc7ea8a7702b64a1c27b86cf0d5e2b841bc84c3239a1d2c416873f09962b940a9928b02062bb42958173257f0d641c94fd5a50e13dc36786af0d561b342d484c309962b940cf815315c64a2c57692bf15c24a1c366888f112217842ec8ae70aee188436e86ed0a6e471457583b115d20b341d08fd4a3f3120c8fc47558f421d52973cfdb1fe60bdc7cc478d903e1e3239cc81f0e714b9635692e38d5615da970c47d0a894ae60b185430fe220b408f836f25714b7e231845f15de178457352bba5761d2a96ec4dd02c64b2e965817ea5b7010c0888019017d4b66158912ea5af034422452d58906127a969c48309351d6e2ff86750eb54b460b992cfa4fa1cda966c15b023e49e40bf52cba3c6050a964c527090227bc574810708be0e8424891f124e14b1e29a86f09bab169c2c68dd4a58b042c94452c3820e4a2624092888ea70b343a981590ff21e6a960c4f702a54afe3828aeea57b0cd418c52bb905a1fc295cc74b02fd4abe29e837d255b04d40ca529589ee4a0a943c9ef255a4a544b88ae302c21a4434e8aeb0902042c26b849306ba4a1a956c52f25594a56572929525594a9e29c92aea537059c0648192a52b2b8c4f7835d02c21b6494a86910a5e042c95c87f90f364a6c53b819f071e0d9c1be8159059a2b8294dc9ef0a5e120434892a715da134494d8492a54f14e495352b989021d1c3e987eb02ee1254284840f15d14a4626b848125214ade35792b589e6178436952b3881e1422415c82d10554ac60d18ae4a52b4a5495652af89d214cc2a452ad8d3a2baa955caed255314e4945529d877e0fe294ac3590d222b9494a929d15da4a9c53b81a725154a9e4f792a70a5e12040ad92870926135c4b881ad25154a9e277852f0902040c0838971035a054c0a7854d0996019c2288ae90da616ec1f78ae709a60e8424792a587be4a8e3e692a190521eba94ec9ef0a5e120434884d1253a4a7e0858492a53b2b944f7852f06b21f3c40f8743253629dc94e835902e60584571529d8206041c4b8928589ee4a1294dc7cf103e1d0c297815b2533042c0b9529593de14bc24083590d2214f429c8a7715da056c268929525114a5e40f87cea52b042c4f75293905220ba948c49302864a3e3e688290e6d4a363e688290e994a2e277927aa513124c943c7cf103e1d0c0b95285833e04a40a95283825a054a940c6970d3615da93fc7f90ea549f64148740a4f714d42a4527982e649de3a5882d0e7d485629c9214a4eb13a4367527189ba150a0e4c0390391486e04c921a8ec301c43b088250e3949be2db85b5099949b6305864085af15ac2b780ff05ad49ae2b7856300b607c2934c043017d1cee3fc873aa4cf16342f543e18b220f842f7475b8b1a18b239ec75b1036202c30b42478382026413f824685170a2c39e526589e61b3a931c60501320a0c12341db83b61d626bcc5ad1af1497605185229beb070c6fa525b89e6133292bc4f702a948de2d9860b246e07d2191c60504850b660e1868b06460b640f952238386488a929c5fd0562024c11e523581f60b460e182d0a43f169c320521981260aac11e52178ad648160e182d6a3f314cc24f51c7813e091239ec0430e7937f68e580be8f531fbc3d447578e5a1d5a6fdc5a90aed37763268ddc9bf30e5424683a89bef070c2b1856b03ea0b6600a82d89beb004c00c81f50aca0b626eec5f70c2d375633a85ec8dab012c8fc46cd8d9a12dc36a4dab8b8636163bd8801903620026bcc05d03e91ca641387289927164c9244c918bfe18b2385c70b000d204615282c08f4f143c379476d8cb2170a3b5c60d0a451cf605f87278dd61b8c8e5471ba4be0b1a389c1bd238d1c4604c80be8deb0514377c71b0e79144637785110de91c3603184cc8c3b169c2f645798b4e17aa1dcc39907710eae30b82c1047f076c404423b837a011414281d2837717e40dc8091083206ea11cc05d03e1076e413877883ab16740e8c1bd03a906ee90c823c816f06f40dd81db047608fc12581d103b2003411c8dfd016e488413e82871baa36e41a38de4847308ec0de81d103b201246c280451ada0094006823f0496476c6fa83950376162417682ff1baa37941688279050e499c6dc8df90e26024420c823d24761c9a0e8c23f0b3a37f40e88d6d050a496a0e8c23f049608ec2cc82391b72371c2c98df71bf219942ce8dfd0e2607442bc855923b637d41ca81bb037a00cc04884190c32201c405870d0e221dac3d3823d07564814245848d03e2361400a8118847f187411dc1bd047e37749358dd5243a37f417c823a8e1f06f490b423f9bba32446ea81bd047e37e4143921e847f32446ea88111b72092c0dd81bd0bf208fc6f282851ada02446498dfd05f2361407d82d124ce08f43b5876d0e1a1c3c3bb87631b55324e4088db9049632446ea823f1bca)) (q (ReplayFast.packedGroup 6 0x1fbc39947238fde1c8a3f4c815106d155e41285568e17209438547e7904a204a398c8250e61155e3fd85568a131fb428447e58fd214223f1c7e70a111f863f585088fbf1f8c28447dd8fca1422257c7dd095d1f6e3f084ae8fb31f6c25747b78fbe12ba38ac7d9095d10063db8400800f1c5400341e78b4606dc0f3536f848615ac120936d803248129b5c12903294c2629b9308a6d313dc9a55367835e4bba16cc5b505b135e60df8d78a4a706e492951c78382471a11cc1bf0471486e0e0921aa413070490453658b3a3732910c1c324414d8e2d98caea3ff07048ff47c58a761f12323c1c10c8d07660de81d887630e641d843b787320eda347c4870d1d477e0e091de8203122408041d7837a075a0e9c1bd03a507ce0df81f283eb06fc0fa4241838209022a5c5390a95151e29c85468a8b14e42a241f1837e07c20f7c1bf03dd07b60df81ec8943120c250449d89061272204c39d08110ece1cc83b2876b0e641da44498a7611222a6c5390a990f261cd83c88493070412442438382090a122c1c10489112e29d844a888f14ec223444d8a761132227c53b089d0b560e182d485a7070c16951c5838647129b0c12d23c1066629e8198832714f40c941958a7a06520cbc53d032d498e0e09262a44b070491251d98a7a47629afc6cf0d9a4c443558890833714f40cd535d86ce48c29adc3c109994d661df846f07f14b7608f92dca6af13cc2f086caa613120c3509308a6ab04249a353538b5217ba98bd31716e54d4617c830120a14d3e96f874ca64f054c0ab810d25d54a6e29e929aa5430ef48f483d925421ee2976c12d02a94a7e95183d6819b4bb436240c9819203340115293a5a204fa918c11f02fd47b64c581071715478e36e86db0aed1ec640f87b0968f15dc94086ab0d952cf63128b3c8e931e843a4474190521d0497d4ae78a6a2b9a59ec6210aed1f3e29a91d28f9b114c5be4491a3c612445b785390a6a13bc2a2847906562d9c59e8b570f9a14c45b447cd930201ac97d833d020a1d0c39c813e8f1313bc29a92e089230cac8f18b3d25122d5c4c081610db21e245a387cf09d213cc5b68b67264e041c24084dd0a5649c48f687f10fe620b441487e30f9a1424248840f16d11f3e35784dd0a564bec19e81050e821d0c414881f0e6e1f3c09f929f00d61b2c2f08b668f13260419c8788967b478c9188b3d25131c145b84795a5261e5259ed1e3167a48c69458b6e967b14ac8f184f716ae058459e8a8f269e2d9c2f0847b010a0fe4263835d24621b2c348869d16da1344944534f8a5613dc0b084d9269e2d1c35786cf0d221a745b6835d24624a229a7c3730db21d4e0b0875326514d2e35786d2a6031b641b68ae2a463040c085923116d92cf6094819d167a02148f04b3d915a22ac9808b6b033a04a429e84f716ce4c9c1de8b3d0d5e478436992950d9e01dc03e85cd0d3a0f2408c848909992cf65ab934b0db22d1c3548b6907fe2cf431b87198e321bfa980c19d025214f4068819302ca059c97591e0a3c7478c5b8870116e5478e1958b73269e1c0c5b785351302138c5ab816115ce2a3c980811f06e6478a573c539034a2b9a9a7cb730e0615245b752d78a7a0efc23792d6a69b1204248534b86e22cf224dc10525990eb624d83ad0c594d26082852f268f1a5494852e18a724b829a2c52f260d4d0e082852f25994d0628c84cca67f0ef41ee528b8a7206ac945454989e214d429c854895df2bbc0a18b89267b040c99dc4e924614ce6348869d17124cde2979288a66b13dc36753338da616ac266529f8d3a4a7c2408b6ca6630dec59e532f85da0b9c0b9532d823e050a24fc4830a6e127a995c08508f603c2994c37923994c0608f834326014c9e22f8b68a64b1c0c5b9532389ea021407980f1012a02fc023804307e64c8626481508fa71fe43e9531f8a7213c42a4c1ab0a91051e29c81468f7b20b43de523f838248fa0a3c1a5251504fe0a384a5027d4bfe1bb92fea4f714d429c81a124f513f628384fd02e54c7637e9120a463120c918531b97124c6624084d502161a542978492a62f1c1c5b853158972132c36753138a464b2420453118d5a1734365530fa3e2150a986c5d90c4a19f2985d0831d920ac4849529f8d221a7494f8b6ca6130eb424d5307820a4a42918c69d24614c1626b8aeea60742bc20b8e4aa3cb424410f91e48f132cf4354837703be048426e831b0f1220b439a9301820a050a97fc1df06354bf623683e88eeb20643ba51e3a3c605fa572c10702e5223e96781428657223c19581af15c94bee0b0835d25f304140b952f7821a008a576c6990aed2ba6085852f0d2a4a22195c88f0a722ba2194c32909960caa447c88f15d94bd609684eb02a54bce29c927aa55b144c28592aca5e302148f952ef8a722b9a976c5cb10394bae03e807700454ba63c592df90521e52958c4810742123a955c82d0f114a1e1669152a4f713c42a447d7905a1f5c257449f89d6127a8e9c53908ee13b42a24fd585c63e5a578c8330f8720643e14aef820e050a575c53924f51a9e353833723a5223e447870315e12ba64478af10e022bbc29a8ae788fa152a571c2cd02b12b862d685ec94ef472c01149ef88ea11324b8c6af0d9d223e5748ae5111e06bc57648918bb24b242bb488f8e0a2bbc9588a77250e1b344f7852b15c2) (q (ReplayFast.packedGroup 6 0x4c960ad817ea5130f242664b6f891e2d5c21148ad8a5a47a45ab848e9157166c1d84491a51212445b78145115622b49e09324a79718941da53c18a6e1a749e053c9a536207a9e3c15b02e52db603d812b24ad2da61ff879e96cf13dc9de8a098996054a248c49116ce2dbc5b6852709a22da422f83a10a861fcc2e5934d021628229e2c0472787166c1db53c189ee4d7a9dfc3bd26e14ef627b93bb8bc61b4a939c0cf0045155e2ab9272a7734aec2a153b78106053a9dac08302ad4ece25a84c902a94ec62ef857689234a2450484910bca051404493b12766179423d83f50466012c2cf83b8a767051404491f4a76313d4264847b07f14ebe26581568fef1f0c3fb53ad8252055a987d30f09254eae987934ca7531fcc2a15289a5122dba9d3c36b02c647329d2c6ab05a54e8e1cf934ca74313b423b854ca73f14d42f9539da4fa05c29cdc12106764c12952c3a10a5a4a949a6539986e648c29cbc04707694e562f186cca6f74dec24953938f761d129c8c5e70bbe0ed29bad375027d4b1600a8110a5471f0c3a843f7a64e0fda1eec4af0f660f72905c4030c76111a7efc5f70af6171430c8f0d8fbe1ffa5b9c01902210f7e1ef8b71a546123a221d1f7088610225b5c3bf089126069888837a3c61bc21e6c3bd086d05160a284511e1a0f349c34827812a02fa1e6cb691e1a05142288981034a2a3c504811f0a62209c29a87cf271a2d9c5b9854509c213945b68107079a4b12413cb691e1a28244c081a5151e047c0a2883716e2118422b8b6716d613b404393590bce2dcc271810524163f7a09bc137104d4e362778544a62f12d42a24f0d828a114441b8b6f1e1a2da422f845516ce2dac04385e526b20fd4273931701e6011c1dc85970d094c5e0a28b6f16d2117c5b38451106e021c78685e507ea11545b581b125ae034420280ed008e02fa94fc11f02b605f2786d31716de051441b929f16e2178c5b4845f08aa2d9c7868b6aa70349dc0be529f88ca11745b38b6b1ffb021c27985e726b13c3604384f326b1106e1d0934d08362d5e3dd87d08b7b14b494f4145828a4e045ab8b6908f22d9c23e8b7108e62dac4c084e11ffa2dcc2de8f0d077a2824298938d253f0e8494f934ca71f1f8441a538d96da4e2e2728aea9ffb4e040a292a89fbf0d040a14fd7825e008a786c10514112d5e5ab8535028a152c5abc9811fbe2d5c1a08b7296af05147ef8b5716da4e2c78684e90a6e1a749698ffd0096044417080fb1fad4e2e4c08fdf0682040c5ab8b6d26762dca9c4c59b07692d5e5b78527130213742a187f324fa28245ab8980a70f14d42a553798c6a10ea998c4ef0a994b0e8e181db05913f7e0a28fde820304bc0805237a5460f626eec5b303e905164c08ddd16e60d040a28a09130237745b984e32702069423c847d08e62a3c5b48b6716e22dac08f83ff077a04140a192370e691ae62988107260a0e849614145930237745b983412662282435c8ddd16e606945478981023e138c9058144a66326046ee8b7316de0d044c08a0926a21fd439c86b9020a04fa35cca091bba2dcc9c081a5151e4de41e6c981023e056c27184810a5e041c9059305270a2d9c99892310e9a1d542e5934d09260f3435c87daa70b14d49c1c4ed0a89482e0ad87352382482a9c0c98114122dbc9a887f324fa14ac5abd2fb16ad4dfe2c883b4a6fb193421a537ba51e05029bcd37716d949660f49258a6ef14cc2728544a6eb1afc2495317a62e2dba9b9c04d0b3e49229b8c3ff08694d4629592709bbb377427488370d3a4dc436685df267614dc9a853718bce1b329a8d2ff25a54c9e26386d2a5ff012c1da52b98a6e4b4a8fdc69d0d993776504898116da135c2978107257247ec0738b691bba150c5b781a508f22a3c5b3811f258b0e840a092c3a51e4d328fdd2b9141226045b681070a5e135c41b8b6923f6021c5b383a1269a1f443ea87b30dde4acc1ec52b9941226045b681070a5e135c0338b6923f637742a18b6f08f211f42398b6716e22dac1d083bd07fe4d343e592378f7a48026eecb6913022db4083852f09ae20dc3f985cb269a124c6ee83a10d222d9c90cc4f30bce0fdc26386d0a3f728244c081070a5e135c41b91fb269a1f2c2e591c10fe6150c5b781a5151e056c08f920ba66205fa8fdc39f074247ec5b352018c6210d28fdc5e707e937765b68981073e04249a64dc38b220ec24f7c81b0d0522461df83f0906f1244504482d807a010424e48298b2a165c36584c707e1209e0988022904b1734448481f89d64c9a1d6c4830759206e2ff920a903314bc96248178a5e4b0a40ac53d23f5204e35492fe9013137495c41bb84be06ea402c2ff26a11fee29d89ee8393162c0e447f98af63772191c1c106451fbe0db92188f43070491b43a78406480211ec20b1b8507860db81e083cb06dc0f241e3836e078a0dcc1b904790e561ca83a687530e541d444938902124a247c481091d125624084948f3b1e843ce47878f421e1a3f0c7f90fc11ede3fc87b68e8f1fe43a3472190361c823c8c81b0f211e9641387a48eb3209c3ac47df904e20223ddc8190f751dce40c87728fb3207c3ec4783903e1e0a3eec8290fb91ee641487b88f0320a43c0479f905a1f7a3c9c82d0f2510063cf84008fdb1e7c40b47eb8f3e20123e4c79f0f911eae3cf87aa8e67) (ReplayFast.packedGroup 6 0x1c8c401488f820a14ac447541782ca148a447c88f25f550561ff8438a6fb1c044ea478f8c521bca353c6a70f1e4e9a7ebc1331fad480623083ff077a480220dc46107fe4df420d481390261f2aa09c4730a951ec63d894118d7a0f5a1eec3bd07b9033626a80cd09254c1e2978121260d503e0ad92308d4f0494353540d8f3a1f6aa05c56b0c59502620485228f1f49fc3c753d581864f540c24b6f8a5a0e845b754079e0e0b8c77d46a786d61a9a3c2c785060950169f294039ce6095c867472ba44e1caaa00c5e508f60fd29ffc62905294ff63818baca7db4fb49ff93fd218209b472753ff849a098c1308e54a7fb095412b8e66a7db4fb48178e3504b640529f6d3ed1c66099c80d53f7849a099413090f0a7eb095412c912ca7db09441278e3aa7cb09341318e60a7c3159435153dba26239cc12d90cea7a701249e8c59d24912a7e54f93d106f60dc455453d1953a0dcc5ca4a9f86ee0db41bc8a9ea5c70dcc96e44db89b64b8a9cdc629051d4b2e08f92caa6f7012c1dc53578a5a0ffc2de866108354ba638089d0a5c7135427189cea57714b424943e387da0f8c26652b38b5616a426652918a4e124a927c9d309ba32128b0caef23c532ce296842116ae124a577c58f15dd2df62cc828924912d2e0688192969314f41c44a9987424d32548c00b0489208e0618cb28fa71e1c41147858fa61e12544cf5f091a4582507c121059a0db4354930125d20c624c2c2c11307493c3bc43bba3d64f1a08dc1450776046c0d789828d771aec3ec49839306068c54a49839712261c295810516be0dcc1ae92cc8e9704149fa411b828a06bc08d433b823e4e643a786bf0e724c1208dc3bb0a5e1204507814527a2046c4c4898b06760d644bf81610db2042c0b9873f0e8649f43cf92970fe64d342a1840b13090cee0d1833b0d224f444b0815b10320d744bf433b834614bc9e889890a221894310898506761fcc2e5927d0fe212044b0815b02164d340b8840f0f3e1b644bf43db8e8e1e6a19dc83f107a150c381845f131a260c279935726224b8a19cd2bb27c5046e9e883bb028a2a6419c81a302360cec5c893d127fa2a5a19dc10727a214bc35792b516ee0cec34884930faa1d2497d8b6086771b342dd85e3065601ac5be83a1269a1f443ea87b30dde4acc1ed411ba7a20cea08ac11b001a045219dc1a306761c0c083852f09022a6c5b28b8102b61b643a593988677041c29786af256a0cec08f81a315222a2434884930b962d22544c6cd0b76178c195806b15122a4a19dc6af020e14bc19d8b4b06fa04d4196833d0656178c3668691243a4dec033823296970cec35792b5020e14bc3fa869109264e6c2e58a9116931fcc2a1845f15251fd636685e327b50cee0d193050e6a470435792b506761ae49f08a9086772a4c9cc8b5a8673041c297833916a204843fa833b17211fd60908335020e14bc94886910d9a17845bb86b916f90ce60a281a3028a0ce49e981070a5e05143818b551536056c9e087f50e9a150c93e85cb02e24f949a64813a3824f0219cc1a3020e14bc9e983390d224e6c948833515150ce608386cd0b76178c2f0832b10260ce45a4806b16962a2622f92a49027041c29793050e6a1cdc2e5934d10262d241d08b4a90274aac8e093c110262a2254cc3bb27a2283c0a28b8f27da068c5c793ff16a6041c2978a9927ee1a449cd53f7823e1abc36784f316f22d8c9cc874d0e9e47049fb53ffa7da4ffc9e081a315314ffe09081070a5e1d343a791c10b961ce43f8934d09264c140a085430d220ce41e886cd0656179c5bc53fd8d2a4e6a9fdc7f708754f9620a8b808feb056c3f887f523824f929eec4f30bc20fc29d1c5ad03e94e6e0ad81070a5e124c40b87cb06b247049aed35d0719283e0a281af141d4d1e2778970a673134c20d433b86764d1a994c17f251a124a507ca0f0e0a2e22507ca0f0e0a1c045c847f58fea1ce43f9927d020e14bc1ac817302c22d949cd8b44941f0eec9e881450346283c3829338941f068c5074aef8b1a1442507c52f15de1a44382898916a2041c9e98a0e95df14bc3828989152e2d4408393d302b64ca43a6874f0b961ce49a68aef02820ce49d1832aa673262454b810702b64f7499c835d16c14f7608f81070d5e14bc36784f316ee2d849cc874d0e9e172c39c934d15de05049ee93a3a7462ddc1d08b7ca7f3182c12253dd80d60caa1ddc145035e0eea9ead2a30875283e19a9290884f143c2a243bba7ba051450a8a1327de4f541dd89491422284c50386af256a282c9e8939923821fc49f1845f14190eee4a493d11422284c50293d50d5204842938481140e058c1b593a70e9e470493f87550fe220d49f184510db21f6428486ff0776109c1fe862f088e283a9fbc5cb0e721fc40a0934d07a24f8a9fac33502854fce381898ca7e31c0c5c053ef8e06285a9f6c70317254fae02083b8a7d30e7429153e7818605f2003c7eb000d4f960bf836707194f8e2938542a7bb05140d793dca7c34e645ac53df8996066a9eec70514254f6e19e832aa7b347049cc53d78bce1b4a9d1c067027a4e8c90c539982c64e629eac1a313b94f4e090811f03462a2a9e8d3d1130e13745c453d189ae13444c444918f561d7a0a2c491028a13c45758145035612429e7d2d525a61bb408793cd8b2e0ed29e0c15b2651)))) (q (q (ReplayFast.packedGroup 6 0x33e61268cf8aa5b3544698826519f1526e022949aaa57156c0eb4cd799ae3352a94c0470771336e04c824099af336c1268cd6aa4f164ca65c04503ad32b667e84c10986131425994cb19595496695826b1a99548e2d681eeaa4354846518cab04c23272a90d52119da099c67c552184c609b4698551f82c648c2a8dc5932a3554760a581b0aa37089ca8cc03f03ad543e112950e8ebb1d74391806caa2f01c4391875caa2b158c31654cb84e2355a647c2512995323628a86f09917323c6458ced04263232645c219041a322a647cd2b19ea083c6475513949e1c0c52955118b5a07caa69c53d29a614f4555837317c106ee2c281baaa1f16b402d81f2aa1b17e40dc550b94e254263818a74aa0f2ee43818bbcaa0b16cc0f74d1181b60e4a687c5ad29e133966a58ce51a2234ac0fd82131a1d33966a581f719da33d4100821919ca54046454d1183ee07e4106820f1a2254046474d0f83ee352c68795011919540e02d81f09a43016c0f64095812a3482a80c05b29ff16b40f84d598a2a142c3c74cbf80a601c265ec05300d90ace57f870316050a9665f8cbd054a0aca65eccbd1a6932fe65f8d59054634eaa7ec4d9186553c60f880170aed534e1bc836d1565344e02a94f085670adc1598cbb29a6343a65ec2a7054232f4a698d12a9f7192433e54f98b6607c2a7bc7590ef20b0a690cd21053632faa7ac53b0c89343632c8cb78b42171204ac53b0a7a0a7415082a71a1a32dc02e809501a553ce02b82b529e129e61b6837314f153c62d281e4a9df14ec33a8644a9db038411954eb8a9e154c1d554e98a76539e30585b30c9153960708228a9c7027c32354e182b614ac0b854df8fe24f8e26893e2a9bb2c8458e84551635536e0f285c529b31fac3b454d781260a6c4c1c983057d53562d98238a9a714ec29e809f00ba034a6a5c3171a9634ac1088cf49a6f13dc3694cff85e20bd48364317862e34dc10a8cec862f083410d8cfe862b0c5c2568314a45f13cc27b808a816300cc1ca922f0161534601591c2a99f018c02e8448a9970244a6554cda48a0ed4020823287cf0f9c92254cb8bfa0a741618983930606e2a64c0570b46531e14f82c324be0792a62c54f0aa61862635c7ab0e49317662e8f5d05f640fa62ec2e505c63c72507c335141d064634482d4830f06440c3839098b7317462d845918d5530e17a82df20555306a6082f505be412aa60d05b05d2456a62cc46308ba119462c4c5d88aa117c62e54bf888e037422754bd89d214dc34e92d2a97718f41e1844696df134c5b754b981f2027401154b7826a0df40d1819882a313ac03e810f02a152d6733902f04e244b2a59c2430492026414a54b1808216441f583b4a00718142cc827d0c5940068018fcb0cca4002a57c27b008a02faa56c27d28a9077e0ef8377213d52ae29b83b8a8df003c00d80be9b4b165c2cd85109b2336941088205043a36426d2d46f042e07fc6d2546fa8de3652a54d4a921de419c126912aa95352a41278261204552a681b82552191529ea5390671d26098c89554a7a94e39bc1308e3ea94f09b41339036a94b1c1c51b54a3807a022aa50c1ff040a40baa4fc67524cd527600e8011017d526e2cc81d6a61f134498754998d8639faa4bc6c321b952560cf81948673134419c549386ba2062a48c1ad15d551fe34a947ea91f2bbc2f5548d8c16091aa45c26b21f5429680590a516fa3922a44d053230a521e5be8e80a90b09341298251207e456c5be8e74a37f14dc35091bf25a5520e89c834b222952068859119069642faa3fd319021651f63ea8787061151ee814907f04a640f2a3cce4520fe09ac81e5477a44a182ca3ad1df0a4551ce15d90c2a8e3020403d8022a8df082c803546d8666077c7d354259fba0b747cd4ab1a84a2ac2a35c60b048551a6090888f89ba223aa32d46528d24444126904aa8d3094c12c902aa8cf006408c5465a1ae42f41329016a8c714ac0829292a8c30ccc81f545fa8be518482782f91e35518617b82f51ec9517e8af8f5d060240fa8b8c2f71cf94566a2f91710d7e4562a2fc6c30d7a457aa2ed45d1c6e09347314ae989aa2ba2a2ec25704a240aaa2dce51217a51661319016a8af1a5406654558b32074227fc043023105e629880ad02ed05be0b784ff02f1514e29b86250d421bb221cc43909f6150aa28c07f01e5513e34284410cf9513602484a08a030124026849c886b140421a539da73a1d320a1c4e302855126969944925a9512e8ea86f2a893012c08854478eee0b1aa22d1d90266066c40a851f078a1122099c4c902661124a21c40500455106226844b0992147c0cd543f89ce0fe2a1ec2450c1618143404fb985360a9c7dc4fab853e3eaaa1dc5630bd150e61bb8718a86f010c023849c8e3318dc1de83ff0e310326a1380c8a86b478c37944af8f8612ba1fdd1a707a64672064c0c9284e06640cb813307f550ce03f807900452df60228b7ca863021c078542f878a033c224542d84ca4072a15c56b0d4550060439400a80f50aca0382e905ca3e62a15cf031fa20bec7ca5429a69e0d4aa13c165025e0652a12c2cd157112462488394a84711ec079410182ca0402a10c4d10a561d348e0927d0b961fc40b8934d082a150a997d32f0631276638289d8a83f1604961541da632042c1ae82cd0f09506e2e280712833) (ReplayFast.packedGroup 6 0x582e0418157046608a409593a2ac1314c40568174ac0f0e1419655e18abe008aa1bd1cb081120b61d095e1277d0ebe1d7882d286e140402753bf88a64efaa0ac62f28290c163c18304ac0711ec3425415a82a1d243e355e1abc2580ab02c3a12c05305e1d08c16ac071354296848eac031acc9ad55ff905a0552afec597076157ee2389376abf30b841a955f3a48a57cc1da55f78c1e1022afad19908323a428fcc4e523f157ce2cb828eabe3184c20f55bb89ca50dcadd55ef8fba1d32af6c473242957ae0f5832e8bd316342f455e987fe21baaf3c23d00aa1d8203cc0790045579623783e8ab1b115c061958c80f304dc0f48079019e578e1e28064abc31f0c3e847e58f861f92aefc3731821577602295a0abb70d044dd55d9a3020bec82f4c5d98ba41448a882e91ecd575e2d98230abab159c2b886b528f5574e2b085690bd157462af85670bd135e61148d79046555be2b3839b0ada0e74ab755cf84f64f4aae6cf8505ea41c2a11c0852845572e3ec87e2ab9336941d843ef87de17c2ae3c0492b4d554611b86152aa157161358e80ab8703ec902456f8ac215bc31655c199f2472aadfc2631d0d56f60f681ef00c249baaddc4e523f24e2424c55b9814a0922a05c55d281513ee9128522884706f40e0828c883f107c27d8422ab6f445c172910aab6b12dc25c832eab6708cc11485ad23ad4dfe1f2937eab6316640ec4d8f9fc63c4409e8d8eaa53166ca9455afa9823dbc79395ad85ba3d8aad5c4b30a4556a62ca85970941569e2cc9248a4e7032c93955a5a52e1f8aad1d1db07e956862ce81d8ab3f07f4184559d86e60dec5d6559b88ea112aaccc28f0dba52caacbc36f2a3d5656205879eab270efcaa6542b8ab650aaac8c35b2b1f08dc1aa43ad89ce0eb2ac6c635282911ae276846b25394d562969354ab1740e49e390caa8f70e6c24284cca37b02ec05e8022a297499c2c69514a19f51ec8678265049a4422867d14f04b2433a883d14b237a094c883547da8fa4aeaac4c55b0ac617baac3c4b1097e054a504c4b71411357e7058d5f0406383aac2ce1b1c1209947075583838606fc197548b897a121c902832ea6430944a455131a24e44c42468f4e96e312d4990486f890214b43ee486d90da21bc01143d790be2174011407596e20f5a039c073000201d243ec12d276921ee43d887d004556062378b6aa86311eca18454788e6151c25a84b9089253c628f8192953314b454c53f5837e53c2687c1bf1a1d4a9610294c88e9704843a54c5b89a64a922dec4d30b7920a62c6882898b3316462d530f8a4e4c3a67fc2f919fd4f1e12693f4a49f136c92744018a564f1a1cbc39708010d462cd8350a93f169ca4f549582525252a57c099295d072604f8240836b06d40e452318212137429384930f96470491853ab89a2149c9d5449989ca1262a48c4f1292155fe29a938ca613139c9845443889a112c1e29442888706b49c540a18a460284221557d833a04a40ab929b25d555ee8be8e7f083245e2abcc44f08fd41fe83f957905e60bf482d5579a2fa46b417b9068a0ff464c83f82ef235955de04185ecaaeb139429992d2aae70e742b6839b0ace11ccab9518b87320e6c2b3855f09da11e41f883f3010e17aa85bd18b2282080485b414982921332ab9c641088d55c6a2f8f7305ba3caaab7c641089d55b629086f2aab713e42664d9188f6557a1d3cd912ab60e9c809820f1b5955ae2f18230aad30d8c1c953d9a7b21f2aab3c2dd2acb558c8718265217d558e1268259223d55863a48176925352cc14748178a5e205a48fd1271dd60a6c875491d88a24f7448e845508be247a48ec92908b22472aafc3990736021427a83f2aabb399474382531ca5556e6c88dc9206e07f484853dd87320e6c9ee41178e0a045aaacc4f7090a0e6c357812d0999555e09492c0aa5f0d740b08172a3d74d448f592faa6530424082886e95130bcc1708a8886730ce40bf48178216056c99441178aee244c2bb952f0e02250401081a9109623ec902881711d20b3419a81172aab0e64a5e4117909600440108937022e04247ae48178aee54bc010920511f61c044a081a90d5e212c1cc8011004252f449b811709ae21c41ae81612aaa205c1c58691065a12e4367555582120d740b08f5f1ece0b849fc552f8aee54bc4895461859a5182aa9d5532aaa4174171917eaaab0b7416d906aaaa741348ae82ef22c954be2bb83930e022504a9788d6aaa30aec865552f87320044010801d002e52f41b1893710e254bc45a811911f608dc15d810b1e75553e48383a1121d553606584050891106e1de853109c20e84083934d0b7a1f2c3de841a912311b4448552d8c5e16ec33e44998a6612721a8c499076d0d3e1a88507069d4ec62ea93b0a7f3135c40b4d3b8b4e181c2bb4cbb813e4fe204ac0951a2a34ec1588cbaaa430de41b98b449a73548469c926319f354b467c8d1f04c233a267cc24f19f154b66988ced04aa345269cd52d2a9a09841378d38aa9b33b41348d02aa97011caa4c5970771551e48995458e06246aaa1cc4d2a831c0c628553f8e0a2d8aa9ecc112a771c0c60a55398a7614f4a9bc0090016034aa9ad53517ba1c045ed55358e061c145ef55338c6e312aa95c2410486002ca9555318a2a1bcaa63c057298d08f60db823caa5f0704122856d0045)) (q (ReplayFast.packedGroup 6 0x2c2a1bd4370a454bce9798f92ac93097c80a52f39f5a095c7124b97974a2a841b58b969687049cb244b418a6a151259fcb3f028a06bc5a047db8e921f6a5a0d2ef25522d045a1525b8a6a4bca331c5ed0bd61abc92d46578cc6195c8d0864d2345198e8d291a90cc646aa9e3d6ef27ee4f1c86056efa05e41a4129901aaddb135c08f815b0216126c96582f3102d576627485372db13d9e1098207201920167b388052bb15bae17e903eadd30b9c8af5151a2a20b8417b9040a2a341441759150ab4711ec2f095a3074d4a66297929883430684b6256e789ee4f5ab27c0290afa0f4c24683a92c9e171ab72c2a10c715b8e357832cadc34a549b0803d02314f561de93d4ad5b5ab40cc56df88c6150aac7c16106be563a3fbc7f70a855b763a687510fba1f0c253843c8a070ef406185030e315b6e03181f0adb31bc436686cf0b52478ab6bc58d0d995b56160877b0eca53caad4d5a909424b542739396ada716b411c56d1ada23c1c7f982f91fb55b46b688f0505e63c52b68c2f105fe3f921dbc591076d5b3e20983d107295b361f283b0ad8b13c42a656bb849618b27d5c2e905da3e82232c4650e025aea1f5c3eb2d893ade75b8fcb1f563afa75bceb7054e0ad47d24eb79d760a8475b516784fa546a836cfc103f23ea2171d06d22ce5b3417e82e31ec941b6b6796d120da0bb482056d185ca0bfc82756cf9e363c7c1738f2aad9b459c7af82eb1efd459e18082fb05d2459ab65d12720c607e48545253a4a600d401c8f76a4a73c7c01b90628edf024c92980c70e661dbab64c1e5000a06e2b63c1a5273d4c8e0d496b326455b162c885eea70711e49c156c38252055cabe96c181ba5afe0b281928a0f11cc28356bd8806113ab5dc70318a511962328c54aac355843ea4adb95ba1c0456d56b981f205a2b5bc701127d297629385290a5629729c9c1bd037e08a29c0c15b27025382210c421272605dab5ac09f04915ace0d4956896735ac459d870516715ac63818701166d3f860d285f29f3b3f847ce4c6b8afe0f4c0398c6b07295abead8829303a55ab627b96ab82ae054c02c803d297157860de95e103b15aa601f96a78b260762b52c48909060462b51c68905a5514e094929b032603c40b292ea95db14dca298aed0dd95a860299667804e01c2a5ac57b0b460f5433185c4a7bf15fc11e83950f4a1d8a9ecd4b52ccd460605093de8677135c297833b27b258f28afd181209e459c177915ea3035a8483682dd23015a8616d82e320bd5a7e1668333212951860e39460acc31ab4355857725025982b4ec27904815a6e017816d015d5a6620c9697811e02cab4ac057053e0792b49d02d20b208148054f9d9f263e5c10d8f9cad230cf419f898cad1f3c74176905ea96b5a3ca5a826104c63a52a5ad68f1ce209b4a5a568f84de09c41328e66accf5a3cb338e3504e652d2b33c2692ccd5a3e81c8e4104ce41a27f0d68f042208347f0568f9f8e08547df568da4de4a2218dc6a906355a2e306824296d304a40cf91f295e314a45b4454781f20442217c4a7085e1f72283c0d10a8e06942878513089213240c945038a0e140c8c781848307060c0c084ab095a1414283843d15e21bfa90bc00d001609e490b8244ad13009c2bd841907a60e52b43c27d2b4d3d9e7b38f7305fa3c72b42c10b2d070d8470a568183520e4aa49c16129252d063808b40a66311f4998567f820e4b2ab3ec1a910f959ee08392ccacf31c14627567791c21dc609686af2b050e5e1cb8770ab7317849b444398ea210e43e184a30875151e0d28546905313cc414529189a24a42247c4d1091d2a662698a989bef183cadc4df5863a37d46fb8248a6274fa4989535788b64d5a9e7c537279d1c662298718a8731aa4a1c4133825e04ca1efc4d307bd1ae626b86b8a543114c950441b88ae106ab3ac5d30d9559ce274869d12e14c9e25a9326ace34e645b2566f8b6649b2b36c5d90da159ae084930eacd31784366566784d638eab32c6ad0da530c62c9871295c3164c1118ae088cb1c1462b445d88ba30c461b445d88ca1172b31d3b1046559862ec86ccacbf047c0c1565d86820cdc4cf559388de564ab2cc5db2cb1596e1b78be0acb3173c2bb53e9890a4fa2b2bc14b046159560969606aca7157c2b886a2aca3121c351448f8a4e123ab27c7a50ffd10e63a891c10f861fc421c564d81ca1a12b25c6f30de2189435143c387861feaae9c16324614d5608f834126a930c623295d288bb11746185649897e04ac53b564787861332b22c36102f147361ba815b2399590e36c886e981b0d7460653af896e4ebab20c35f028958fe3188a4aac7b041c249563b815205ba9a4c11f2691587e054961ea6930d049a45639801e007c088563786be5822b1ac40f10dd58ce96a84a109ce4912ae9c459189108beae9822eac630d0419f8974ac5f1c0c590562d809204621a8c04b06a158ae1388fc8ac5308c411485dd2491589e25a8448ac4b0b0c92f81e08fdb1fb43b45623825a0e0a9c4c49d27124b52b10c04903a551b6ade946c875f13d408783aeac3f03a407980c108a210da977c53525dd58761018d12ac3736941dc561980925682b0bc74902f10f661de845307b158560218112ac274b3c996561186f62ec28efc60523bd583e22f8c32ac1b184caae825f04d642fa9bcc3bd26f1) (q (ReplayFast.packedGroup 6 0x4e5a190c321006e094c5fc8fc2864300dc129921906423e4a037c053005a16141e8806f2d9d0c86190803704a63f1c01b825f0c262c2c1258fa28f5313ac969466584a63e4a2e3ca091a6d0c8619083cf07a600dc12f82531c4a1ea46c543218cca00dc12f825324320c847c9823b1c490c8601b92190642009401681f70b0a097c129824b1f26362c9e882210ffe3f347d28fbf0d82168c5fe920c864300dc12f82532432092c2e385a31f2638947d2804504424f447df8fcd05f20b849238f011f7a157407d91c50642046408884eb02ad171e0fb8585006e097c129921904962e847c98e250ffe01146c593d11f7e3f34360964f0b8e1eac7804ba183ee2e8401b920d180e200c39181f7006e094c90c8f931f4a088465f8d8a980f07dc2c286610b892e862c28763180e1da23ffce2501aa3aea3d4c0e31f89199601b825304ba3f0201bcfaf24323e44309824b006e38a47dd81d300920be477f4037a4323e4475c8fb30b0a1ea41e581f70c26092c5d08fad161601149e88fbb248e164c7da86650d8217243ff87a5006e3bfc64980871b1100de01b8df89d7348647c88bf984964dca3d5c7ff0f4a324a3d4d2191f22184c1258ba1161601140e9824b24323e443098ba1161601147d693d11f76160c75c8d8903ee1eac38985930b3e3ed47d983d30cca324c3d4880317f21722649c02d07a60ea42458119003249a23d5d2191f223ae46c48eff0f5649147d947ab83ee092c90c8f910c262e845858c930f561c947d7813d00e60f4c7da8fa38b26491a649c029049648647c8861317422c2c02293d11f76160c6fc83d319263ed275cd2191f22184c125803f2a363ed42bd8ba11f5a2c2c33293d11f7651340fb82211f463ebc2d186c10b861ff4396969501aa3ae2a26c24b27af00fc0e9538f83fe168c02b94daa6bb0b3c2bb521984ca09647d64e29849616749238e2397422c2a603c7a50fd60e5430a85c49807168c8804c0180824f325fed4d90b8d2fe63608fae97eb2fd4711824d1c412fd613182511f212fc61288fb097cb38a41278e2297432e84135825f1f592e867db82511f912c2e7128e2d04a6388a557c08323c10fde27983f6947313cc35793d6934b5c7c54c48ed809a5132475c3630f1d1ece1de83ff2c3e47a221bc08301d10f66083934c819342e44d28a39020a28e40648c030a6a2fc40d7938315d64e2c2a58bf5099e3004228847317f214bc5fe8a9907420ffc1de87cb0fa21ef43d987bb086e0f648f480c100ce02a407440c997e22c2c60090b9134a28e447588ed24321cfc8e0879317ca1b649cc8703155e301c0d1933b297a012c06483671742563cab48b52a43342e44d28a390a564862585cbf117ca28e429590b9134a137458587370b964d34948927d02c24d740b94b0ba172269451c852b16161d0c90cd2fb17c92c2e85c89a509ba28e4295929725224d341cf8b0b17fa4864982814100ce5c845fa83bf08de0fcc27996fea4334864b908bf4a43342e44d2811f155e0344256811d09ba5c140c981a317e12c2e51c852b09025c9c58584ad17422f940b086d9271e590a585d72317ea4a5c9488a390a5642e44d284dd269a0e7c34893050282019cb7f90b9134a486419e8b0aae4f0ffc5fc572586e2563ab91d2972e432a645fc571f8f961ef49df51e7835e479ab8ec33d111d5c6e297963cae2b14bc0838170ae23179cb7e5701834e2baab7fc6bf180d5bce29b8522a70306acb62518d8d9a4cd42dd96f2a1732fc4b888b6996d22fc49c0927d21722f940d48a390a564634ab48b5306be05cc081933b021630029c0ca390a561fcc3818c072e362abc3a681a92e02150cb7f938125e25c52b80ca39094a5c02b8dc8eb11da04a40cf819302ca42e4b8cc4f72af92da65b48bf0ae2f0dec0c0518d947205845f25145807e053a5b4cb6921731c0c6034b6996d206a406088eb11da13dcb8b8aaf02520344b61815717422ff432280831a4218dc85c8b0b228a08048c65717835228e429597170a864f8c26c8c0117ea1a7498a92f0ae2f28e40ad87f123825bfc0c04b6988a22da4b8acbf508be2fe29c0ca39023a4c54348869d102e30025b4c1a9018228e404292f1029e2da408e8103155e4e0405480f2a5d713dc042808325d61b4c36784890b1e4acc2f656c18252067494d96c125d55c4e28684ccae235244601570f89a22062b86c26b1bd15c2e08492caae1313cc2f65707824e4b02b82ca390a56147c96b8bfd2e0a150c22a8bf8ae0b2f943f8882b1742590e1b886370db21bfa9aec3592c861d349ae8aaf2e07068c1c95643891a590ab80d3252dff0dec5d056438a4e2f9493e816102e22fe42079642a6bb056c9ae56fd89e60fe2b7dd053213e07e488c444188821912a5cd4b902565aaab64c37113e117f62d285fd055a5b223f7c72d247648342a987eea2030794a6c85c29b7344041e98db8adf3117c9f156f7811247cab7ad3ed051a0512b79ca09275e040c0338c5aabf325844ee9475151e2a5aa3ac1af27152a56912860528e92a3e54781050a56137409c96f30e060d9c54d8a8d02c24bec1ae873f0e861e4c39c874b151659cc54a811502361b6440c95f91e095bce09c96f302360e42b79c70315361a7427489711516283c54656f185ba45d2b77d133226e193489a406f8f561c9403740b187a6) (ReplayFast.packedGroup 6 0x132c3578a0925e24ed450282d30daa282c19582cd066622d254bc319062a05140d488571166101442a952114224cd43668a09275e16ec2f0810300ce282c62d8a0c916b0e848aa48b3acf60c52202c3150e0610140a28df906324fc4991845f16f51e1634a8784880b0c543818df9028a0c649918b7b09b24fccb408b6502c214ac1ac81a90a861fc43f9879324fa4c040b9929916aa040c97a8b8c862b051418c81a9080a2d4418a836d16c10c5618c83151bf2284c27b8b8f080a2d4445a88b3152e2d8416687950c5e19743278631170614ec5ba923522221b9c37593350d9a12f426386ad0d564ebc2c68577007a1804a5c96bc96eb0c545c7840516a20c646fc8a13152e2d843ca864f059a4cec5048b89266a042cb5186e71ec52a5e1c981448f2b1aa436c93010d4f1e5437f4315952e2e4420286a71426051418c819f167e04a42028a9717222d445b0836d0db21aa419b82cd26021e5c96f92970f1a20bc98c83150dfe2e2415084eb02a648d48854a97880a2d4445a88b32a42284c5c48fcd16c1101659f8145063206a420282cb16c2280c54b4b53865e2c2e1129500952f2a5c0b18a1306322d145c886a51bf20dc436c812d16a6055c58584b509d61f2c5c4882b090214bc37f96430f3e18bc5c183fd08ea111a5a9c319168a2e44352812d25e22ddc041807d0656074c67285c1067e3eec5c4848309d62d4c19786b316ea5a4c88e81f921452dd629b935307d61a849694b53825a49bc4be4b45825a13dc3579369266a4d84b3e832f0b1e1a5c9358d0e880b2d8418c812d116a22cc0d48a03152e058c2028df909ee1abc9b4967326c25b84b3e951b00320cac67292ea880b0c640d483710db25a04509835906a61e5c96f9297105e2c2c0418077080a2e4427b86af266a4a5445481f113111016585807d06e21b6409688b511661a9498c96430dfe2e245c1862f25ea043440f847524e610142254b0b825a055c9b084eb26362e42501c37d07211e1e853900b05d6425218dc3330f961f5495587872b3e0c6a4c4c12d24460cba4c3c689238925f6096950302ad22a635685cd0da52296452911b214207e482b48a5914a40d41009010914b07ec106908e8113132c8e880890daa47d241ec11f08021fd69678140871f36fc6d381f91b310c660a2831902360e3c41e883f0fea3f0a41fc537090652f434e933b0d9a49d41cc8591009658e426186ad0d56151c2bb91e3161520f61c7830b1c510c661c7830b1c520e4c1ac838f063220fc41e8fc316f225244bf952102c24c047e2898690630cd4a34431987260e3c3fa833506b20c2c3828b5307220d9c18c47f58e064fcc5078b6486330c64081933b16e90c6618c88a9114e548408a8f0486331aa409082cd141e1b6418c8a0310ae21543c5878d2a424b7c4188115069e1bfc14e8f4c871f0e3c45288a3241a262438280c92a422d3c08d897d09ba51345028115168a1fd4a494a8f9f9e3f547ed438f93120e3c7ee8a8f13b93f761be8d8b83460e424c4c38f16a22a5c4c48b6106e22cfa4c4c9891b1659cc5c8834106fa068c7ee4d8b94262624082837d023604545b08b3f06e23c221c7c38f16a2284c6c5967313122e245b0837306ba4d0a6c5c98902f62e449f98b6106760d041b98d8b17110e3e1c792be96ff0dcc24d438f871e1c0c5bf8b651f864e643a6927d27de14ac97d4b7face6046c4c38b5f02c64e643a6927d07260d64508852b25f10e3e245811b2ce237e4a9f8b79071e0d64293870506e659fa5bcc70513150e3e1c783672a7e058c08f951f06721d342e597050d2225c4279870516f2117c5bf57058a4e1344b1e967b8e0a2852b38c48b023659ec7e183930916046c293835927de0454b82815b02e63c149fc873f0d7e4704b38567b8916046cb3d8359022a5c84b82972325221fd634887f4ae471f2c3ea91c10e9210049cc8a068feb1fd47824c5b88be316ab90c48b022a13444bf89490db2058c1b992990216524c39f8f0505c21e4c0ac567b8916046c1c952bfa41a228c45287050192548495f8b4eaa4314dc274869d26bd4afe4be95210916149c08d8a05257e59ea547ca8f12c1507634a833728391e1698c835d02161e12b8fc69129255c162458b748f830cd47e747b18f621f02b7fd2cf26094ed60d493b4acff59ec50a564fa1460844844561f83520e42afcc2cd0666455aa6dd08b1db20aac86052a187424a821d9c04b076553660d59330a7434e848e985330235515e0ad84d72cfd5136081810926762d3aa09c4dd0e952606a5e869d0a6e36944c0532388f64c8a9f9d3ef1425486600e802102d24fa2906cb5516a13f36980816106ba3f163cd874725313f0e9f989889f7b15942f74fbb82163e427dac70116fd3ece3808b789f4b1c045c54fa3a8aa07542884f918a5e515a75dc52b020a05841ae929296c706bca094b5396c62d4a75cc6e70cf92d563818b549c5326245a88a13141e2d826c5c9891426138c6c54df99bf22e443828b929bf31c043818b8e9b170414afc8d8982b64b2a649c47d26ed301e31b89a496eb04240828a108f9b2dd422c87cc96eb2ddc22a8b7497fb14a42a14b6396c6283c50a4ba18a62126a585c6010dd91a9e5a88a970d4e2d82332c05307a601c4a0c85c8864311243244037a43200dc19086648fff011c6fe47ab8b22))))) (q (q (q (ReplayFast.packedGroup 6 0x3c12449c1a306fa1c14064870317462e540d0898f09ba22ec45c952114322e7408a810529263c14348833d272a2bca187d3fd175d0686449848b0252068c1be88bd1192284427b92c125e206840ab923500fa348446688d12d862a4c068830f15e62294b538311ab421b32187c481059a57e484c915715f22bec4f88311061e134c1de940d260123460108118919b04a40ab8d2100fa2e5445f8af52d860ccc452911b21425a9c10290b6919323245d7870329222eb2464c37d11922e8ca488703173d23264498129034623249788bc51456042c9808797252e2a645e548c99126507438188c8917b236400f800f1126122c09481a302324b02449c8cd112622f427b870317b122f644988d111a62eac1be8b9d034204a40d193b502a65b0c57e92352bf1224e0d1812925360df429e848302a213ac9da815302ae56f4086923500ee578446a881f117222f436a889291ab0e64a5e95d4919b068c46688d527164e7c5df48d5919a068c09492f1178123360d181292536233446a88d7103e2f52466c3cb0a7a0df40d1812909e2288c283815700ee23342b4857311a20f2490192a70d69288e46992a72ba923360d1812909e2055cb6093809193524451348c5a52e124a0d0c1a1034604a494d92f111922cfc462881f06fa233422c8b9b17522f347e68a22919b0df45cc8ba7177e3f3450f48c5918a116446648c988a204a40d192f10a0e03440c9851f02ca112425a839b2afa231446a845f1191068622881a30342141c06888d511ae514a0d0c12903464bc40d08bc1179e114c5e341a188a2068259fc8c708b2233a54dca0f144d23766cd82032019236646e87030e02235457388d8952f53047b74a93ad86514a545c229274608ca50ac1f5242128460948aae941b03443fd4a0b8bc61a124c6c8330f864efa4c5c1fb223922be35793ba914f1a9436c87189147048416692bc90ab50947e946ef82520e040ca43198eae534218ac315028a1ebc18a85350dde0c649c18fb28ddf0c5445383150a6a0c542a5847d06321c0418a86ef08e62e123d9c10715311bbe18c81450e0222bc09c86ef077a0c5429a885508a2262c50a898d0a6206bc9c591ed1f4a2a6445187cb0fa2019c3de87bb0f65262e4578139062a14d423e8854915f0c6418a8a0b0e0205143d7898a8ddf0c5445786ef14170c5450581ad0289282e92d83148ddf0c6418a86ef1f4a05143d7c53526cd1bbe1d0811b131a4bbc18a44df820e14bc26f86ef267e1b0c35e813f251e58f2377c7af0f6a172c3779374931b3ed418c48a38a5e138491b83d886330c6418a81a506320c5493d83191146263418a938b171a282c5c985350be62dec2838b871702106c50b4a0b8632228c4c6831527162e3429f93a116f62e0459f8507142e2e1c0838c06916b069499848b38d520ddc38c48a3828e0c5218cc319114522c63c483148b3713bc8e984770bc24ad429986cd098e166a18cc3190289228e54d831511462e34457d38b114f06bc0a248a39702228c5c9831509160514a48811b0a6a17cc5bd8855131a285c20d8473170d228e245831508fa4e0450b898d028a046c1c8839306ce0d649a146b9823e1ae242bc50127a1215618a93770236152a3f0c1bf037a08aa3e6c52f15c9166e1f896fd0b364faa2ecc70d2d1901d626983a108a60ef403a440587423a6a1efc15b27f10c6e025937e86330c549549491107e046a18ac40506320f7c99a86ad0d5e4c54366831b09ee0c54382814503524ed497885d9217217b42c894bd17163f34a9f45d9880a0c641ef93350d5e1b3427b9315028a06a40ab950f2a3601f435592c1238a4ed419592f106360e441b385d90f9a52f41cc93cb26fe548434088a3114e18bc3ca47cd969e2d7c36ac333059a5a7c81f81f92215176618c8315028a06a41c883672d020d6420283df0d9a176499a86af09ee4c540ab950f2a3601f49608103276a0cac97886ad0636122c08c801f00424d7cb3091e30a1e1bac36a88a52d8619e430882350f9a2d648c68b5a8f9b1344240852b0db205841aa87970f364a5c3a387e1269a10040bb840f15251b561ef8319080a13dc98a814503524b0418d815700fa122c08c801f00424cd4b3092f10d5e131c22887cd24162d747e68b4c87bf101434e86910632215436a8567004200441ef88b090ab101434e8691063215a4007801f115e0f7e08c83df028a0d640d4955711651b5642a840506324a0427b88a90da921560a288550c06182420185630632101427b83150352215c09497192d86509c1be93b525e207bc19581d5114a1a0462c485790aa180c18c81a90c12158c202869709ee1b541c8867d116a1b1c2f195c310ae0e220bfc15b080249dc0bf4857825a215a42ac6dd080a1a5c18c814503520f7c374839110aa22d4ae18b45071122d60d49295071122ce18c8315028a06a41c883670636101427b810b25221f2c3ea87930e92100454686d902c20d4c98082cb151604b4357967d10af25f419748558a7a5c6424494168dab0c5438284050d3a1a4418d8b8b2a7e123e268949287bf0c64b4081448637101454b86970d2222cc18a8145063206a41c883672d020d6442b88552a42284429384f7141a1b5469b92b5277a16ec505832b08be0e8424783df00ce055c9b0814f023a2814081831a8dab283450381a909ee) (ReplayFast.packedGroup 6 0x1374354836d11f2045c421812102c2247493887f10fe620ac37f842f0fae12043ec81a302f23382421ca0f10e920ee15c898111ad1dd61a382b9273247043f889810ada15c42ba85670abe23e446b84dd0a86045c48e88da868f0ae408e884085730474221856d0ace0dc431b8649110e0d1c41d80c11fba18dc1b885710042159c00b82d5108607d4354964310661dd415c8853059a426a429c29722260c3489042b98ada007412482b91132436241dc56d003a09242b880210ace005ca5b82d5108607d4429883b21b2421c44cc30d21c920ee155829b21250d1e2b3856d0c920074124811d0886005c41d80d30186235477b8ed51dba0a5c768831d1dc20d1c779838b1131221e2b3856d0c92007412484430c6e0dc408e8017110e034c46a88d111ca3bdc76a838b1de63b741a382971dc20c7476848e58ada007412480c310a2239487e838b06ba43ca472c2ab053644dc849838b063a44bc1a3911291ab15b400e82490ace005c0fa83891dee42d415590fc91a318dc44cc56d003a092475f8fb91f95221e0d186370732004401094bd02264ca478948539dc23b9c1868ed0904752f408c47e3822e21d236ac56d0ae215d42b3855f022e222a21dc8d5206240741288e3c87bb130c36743d7a2be07ccb75915083e7457c1799150823b13dc4c08443003a005c50f81a9153623e436a81f307ba587c08e80c92ab2264444588db01a6208a08ec36703520044010801d0ace005c6c8897d11ca0f5c26c845908760474094887b0f6f4ee4992443b83520e6400892c1297a23421eec4f72cfa2a245b441f38886260450f81a903e60e4219cc2f51f9d07ce19c8a9b03e624846c8893083e7110c4c08a1f153623e436a87b706720f7418581a90ace005c498839306b22a240f986a9088613641de845908761f649dc93c08fb30e64443443b8db20d9c221856d003a159c0bc82490c9218dcb21882f10664b7c3e183550876030414d82ab26151ede0d4887515121f621eec16110d90ce64c08443143e06a419c8161144624d43ec43398daa0d9c4c08443143e23e454d86d90f6e019c24580110042046426884810352110c9608a09023a34dc19c85bb07ba2a4a3ecc0210ae20c2c16a80110abe214cab481d728c20c523dbc48b0352004401087b6867324cc19c47b78232053a36ac9810886287c54d81a90ae200842b38017127e2a244be82d511d207cc36a43dd8d520ef41ee87b70fb220d43f184290dfd1b5644c80110abe076436a497d89ee1abc94a897d131225c2544c4f7277a132c9da48f9951221c429788f8953726044c74921873252f44904a938352053caab808511052a26295852710d9288e0b1816110a1287e2b685710aea159c2af8a1f12260e64a5e890f0902219c0b08a23120e1b645784a2392261164a6f890e943f240c6c88a11822e245a4c0d28b08860e644c094bd0a6a55fc5088847121e4e0c23e88671206106c48b4a11835e4aa24c0d2a9035e241a49ac19d1421221ea5e88869267110c2288459123a557c4924931873252f449d492f88aa2ff2485c47b27b923e61cc94bd126d21b61cc80110042007400b94bd10d9239e0358dde919f0e64008802102221262435c15b25a24cb2221c44312152126275849c88870e64008802110d624bc4248443126121264248703126921ae0108571240a21ac47c4885a8be55c416f82e920bd21ae424848b2ca624d434a80110042157c435811902160d747b28f731efe0b741b192491e55212650f88e7126604b44248981110a5554497886b0a5e5bb41bd88ce926723e450f88e7126612cc4b886912aaa24bc3578a9312621344a49886a926755544978a1f11ce1abc549893109a22604442893314460e642b880212ab2212408488f9240a058c1b996e3259648c41c58a88952714e4277947a9303287c7ee88e69267287c473857100424814499888506fa04d4b714933a55224c44c087051265288eaaa801111a1288611396a8943f5554497886b1f9a23e24f8c3711f05264e0ad9421278126463578990888712642218110932314f409a947a931f15c42ba855f0ada159c08b498182f615b42b8801d0ace157c00b88cf01a6192475b93f50726178c75c939491b317dc2c386172452534246ac8d504c6095c86148d59cd2093472b48cd8c0a471a464c5132ad922f61119620917314ac8f548b1a2c21bca452d61302dd228e28096a6912714dc96492d3073215da42cc66b05911eb63818bda89fb0d74571810b09f91e2e50f8a210742289238ace651c72093472944afaaaa1e2a187c83f022906862f1867c82f305e41878bad03420df454d8b9e861f068c9cf938b0a0e06841be92a92e022b9c29a84cf0a96114418780c917be2f445eb8bc3179204843548481077a0e8438a87d70b961eb4a089604861f1c045d18bc517962f4c5ec81210d520ef49008481095d06860bc81a10346265c9548ae713361c044cc4179912606840d1830f132221640b0930106ba1e6c38287030e8e26644cd839306c620fc4588995021605e44c9485983420c3c4a5478b89d22602187d703112606840d1836706b20c3c42d833506c6286c42c83150d521c1438182cd114628a4515878b2a421e0496f8115144a0d3c0848f4d049a0c0a187c30f111f20fc452430f824214fc19a888f061d229608a8335020a)) (q (ReplayFast.packedGroup 6 0x3caa463c1b511a24672461c6b11bf51c5638a88c3205a094480c48c384c6095c85f485b97ea4bca420c841229219848a648418c9e19548a347f98ff2262446f47f991b6235c08987f91082232c23688c708a20e64a5e88d307424eac085885a9083230c4c088db11ae1fe41cc88cb1312237ca5e93dd11a6231c1d08ff7275606a4420810710b5262646d870311ad26063fc88db11ae232c22f88c727ba1c0c46f48db8ff214d49b388c28ff3249c4c788da8edf15ec2d087f91e1a1712158c2b10edd250629796ec927b00b49ef4937805a31aa48ec3bd1239124601c84909267009c65e40758a5a01d23cac36d0f2910de0d4843687b3135c1ec49318b0a5b3a47ec48911f9233e12988ce925b135cb8d492baade044a493d57302250a0614091de924b0a24a4d40a5814a57da491c2390ac6471a490c87d2c152476269935691ff13ac9e748fd897e522a47dc52d26711e3e29a878e91f314ccadd48f7820605fa386cb4903ea018438648f5844a540a479c6ad0b5a34da3dbc52b0f6d23be092817e91d34f64473c295062912462c584910369239602d94f891ab011caa5943f279923462c391c2919f0a6c049950c917f03fc91042d785ae47da45dd0590d7a417a45bc26504d638821c7c20304020e3a44cd10f2086098c73c488da0b6222e1358e388413082444591e5043608646d6488b8412369c844821d21450826104888b040608146ef488b841236fc105911c8413080410482071b91222644588892d26080410490369117222cb27820d042a4242445d00b200e086c809488983f207fc4c54887838e0c52442cf191c123c9c13583149107384c70f82e11c2121ee2c394d090f3400443c86530cb23ffa43ccfc90c9a3f1a438d6b11675059e1b181c910e20d8c0cb8167048121c61b18179039251ac75b486f90de42ec1538ece90df0a8414f8ef890a7214c150829f1c09214e72682a71c012146803903b056a3b0a19cc2e90671213e7d48fc105423fc2426c08324ad10f60d5843c909713dc0cf93ac90870464011812b103d1f76381893e880b1c0448b4113822623cc20281130fba1c0c47d47dd8f5e044c47e8701080918fe9df87bf0f7214c41ff83a1134a21bc0b5841c880b18fc29a8404888706bc9cf44058fba101431f84ef08861514421890f263e11f423c8847122e219c481841b120d210eaaa84048fbb10148f3863e8dab056c0c0463f8c7e044c47d463f8886101431f81130a7e15b42b885750ace157c08b88fd121623d42178637117d18fe08988f68b8302148fa442f89b24efc3de842e8307030c31b837b0872060a26fc4cb27791216061971688b316fc99f443d88fa5b12202c11311fd047608f815b27cd044e2b685710aea159c2af811d087a10144a181170886047421e840512861704089888d0c6215b42b3863f2e02069c2768927271624f41cc8ff9074224b2089c11d087a21dc08e843d080a250c2b685710aea159c2af8117003a00840bd81690b82047421e84051286110c00884850ace14e4a4888cf0a6a213c49e811323fa041c31881af1e25101621e85c1023a110c2028459109e4e648e087f109be1ebc4a044df89ba24bc4964459a922250443b83730db211640b184df127a12049f187f115e224b226fc52b073214dc275849d06ba040c200817f24fa12949d444058b8210f408e8443111a14f436c84df292204a44a084591fba23bcaea836d09ea13ac493893d080a05e4a1c892c880b21dc1cc94950a26148447588b7293a24b4056840489bf10f408e85c10db2110c0088021109e21dc0b084df11de0df40d192ad255e0444290810511d622dca4e892d07fe14c4b2280ad0e7e32543cf44df823a10f4507887688b311646c88926887b1c0c21e44a78a562b9221ec43d0b82047422184a729221c0442688750732004401088cf0a6a044c49d833b1116069c2a585f308a2574449281071e163c3c1e984de894f5adc21ec5c10fba129c3818443125610f444486d506e2235a36ac1a310961a9436c83ff10e2058400880210daa044c49b810710de3c24417964302f11b5636a89230e32235a21ec703094e1f7442586d910e214c422183ff02c2047c1b9843c8fbb1c0c25384430b823644491961f06ce235c36c86a50e3224aa253c7af0b8110f60bd84430ada007400b824901a6235c06181850e9a1d443ee87c3094e32d465c829d087920ee87990cd04c2409a3ecd0ed218e09848104775833a04a497846d589ce0e6400880210a6e044424e46bb8c520c522e0c6bb112e047448d80110ace157c00b86d51226152442383430eea240c2f7808b0b82239a3bac7cf23151b5608e95448d77047435d88470a92551a35dc6d5122e047435d8ae72a8d1aee36a8917023a110c44083992802240c1de891b2a8e047c271847d26ee219c4878481020e230cacb836f0e9e1aec6c4449989324f4caba46d5823a0d1e380891a85732214a2f82e105d65a3a08ec11d13020e642b685710aea159c2af82b91226211c4338117122e247448594bd068e240a217c7f1125d0d1e48781072a9e4eaa15cc42f10761dd41a382b91302110c47c87d90daa3f7445d47d98fb205e443c47d98022008400e80171b16214443d92b7110611648f5442f868e20ec3ba82b9085e21440bc8d8a885f26042af85670aea15c42b684430db2) (q (ReplayFast.packedGroup 6 0xa961948e211b623dfc78983150e061b0c1528e9d226a430c8998259044640c2152c2a51d7214e45134e9d9d3a492c7d9906f049a43ea7d9c25328593a76990898b04463a727d2c00b23964f444c54eb9a44a090c120942b01463ae27c1d25d04813dfe1b889df034e3dce3818a269e2744648c2831504d6094c7408cdb21bd3886194869d2dc61abc25c812d026a1b4c08d81150446277c5ca8e01a2324614132905293bf0dc41b989de972b37cc5ca8f609be70b7416f8f209b63285c515823706e20a9486a90df05ba0b7c80e8bada7a63d0a45ec38b06c63c4c45e8a45142e2eb40d189ed06e644648a991871e0e0bb417590df1ed2414c8e48242975b0e2c78988bd148a2eb41b88a2a975b0e2c5d68cc9a2720b848874bad87163c4c45e8363142e2eb48b782dd05be41c47c295c7239246ec129824321fd2eb61c58f13117a0d8c50b832905c20bdc17c8f61208638849b987132b8e4724b108a6f22d2164c984916d044245ac52d825304860f4c6d848bd86c60c5445e8703035e290245ec38b06520d8c5d58bad28d6332470091951be60bb41758f71117a4172700c6fd230e0bb417586bd1ed2414c45e91829993454c37e915c975b0d8c1c581c906822eb435f91151dc645bc38182a319912eb61a0838b06c60b7417082df0e061b0c5d6907106e233261b98e0112952eb6194952b0446090c8e48f8a975733245d58bad0d7e520a5d6c24d04a609447b982e1069646ec5d68b7d20e13dce8ac86bf209e3d96111923c97572eac35f90da97570b7417082df20522eac38995c70d86164c8834cc9a9023c1c87390d119920bb41758f3f117a4062789d3152dc53c1e1268253290a09441a594889df352148684ef78742117c9d54ee192e24e943674edf96f61a2a76ec2d305a215ac00c82449dab142c28a86ec9da3237c8ad82eb23253b3e910801904813afe0e290e305ea0b74738922328c90a9691282410392090ca3580a328560a9475cc4830a453ade74f82f51e7609647ab4e9faac642fa74dd02d19d63c6467694c31cfb22fc2914e719e8e3cec1328f169c9b3d347b782531e7d38a638181af12b138862458e0583520452700d491033e27a26fdcf150dce3c42452c341020a138c4524da79d3e099471e42fd8b5a540c17e4a8f823e13743db42fd825a4d848f985f085cf0b9c54782fd24460bea547cda705cf0b9c5478fd11bf60bbc1798f952c323f62547c2dd05c20b6c16f8ff31f32586478342e79fb63f3c54782e505ce3c14b0c8fe49bf73f3c7e882f11e0537e638280c89bbf58646dfca210d9936b62b2925485f70bec7ed8f9905ea3c1a17dcdad1f2e0bec7824dad85de0bc477d42fda5ce36b417e82f31f2d36b67f282ef1f41369e6d396d124420034ad04da78092570c2ae81d89b230cdc9434d8b822a0ae26a3c1a900fa053a68dcd1b0426086481b4d1ba23a083c82c45578b06155a68bc19f02525ab49b54d0f8b9624b2680c4f526b11a2e16996a30d164cd267fd471029d339e4c590392196095c7384b978bb20cba555cb9715560da41ba8ab29557596c5554ce1a39649a2664d0e70d7a438265ec4bd230132e665c8cbd222a0b7481e4cbd85ee0b848154cb9a24640b4175910a996b12f48fb92e4992b4ec43664c6baaea4bfc8fc4c5ba5322ff68f78a9897eb19347ef4bd38b02085c8e14bd18ab254525e7cc670742320a5e6c0272bcd1d86364971287e713cc1f9402980aa08f41ea80290ec10a1e2cc82870e252f16129829b130b261446744dba49e136c26884d713ad2efe082810b177e25a25e0c79306ad2efe3a989a0975b39f4750834b1cc12eae7c28f4906963d925d4c00925892e9e085810513712dce0058b72974713a45cc869f0d952e7e539833f13f92e760848a4c97370d0408486951ee52e0e8b2910d053a0a9c5c14b998b22163c969475386d61d4a5cac2f52085050e1a08142972706a409692f09723015c2d1829f22012e3e02496a6971b0a345c4d3ed06292e1e14793c706292e162cc859510092e0e76f96b521a52e066e0820b22552dee27b897096f325ec4ff8b3326862a125bbc4bd097e0cb20f1c2a103c52dd62c896cc96cb0a9c1614b5185422d425afc58516bb194c2fb84190c311c2e67b820d1a8d15561028b44836f015c0db872d0e161554b4a427984f20c525adc22b11120caa25dc483097612c4aa495fd00820fe25acc5a10afa086c360876c96ab0884a814b5184020c340f1c5a503c52d36128831495e7346c5798ce7169a332457282df1a2d2d3e100830d160d2d3624184892c592d162d1969483ff16040ff85a30b892cfe071829095fb0a84b0e493d87a624f2579caf31a352bee020954895f300ec25d84b10116038c1f84af585220c52579c2f505ba332468b84872b852bc602196a495cb121c244920495c712c4ad54a9b8b4a53cc3f686389527262c5118e1a9513093c74a4a238496094c3898e0c943f287c5118e4f04ba399a511c27304be430250fce712196096c8964991ac1a557412890e2931f583488f498b9316098c13582512049262e4c48e41049a39724c4c25304ca38ca4c0c26304d6340246fc2f72de1236e2ac855b0c81235e26992b091a70f3c61c48cb8a1e111a402c805119633fc78f82f71efd0f5e1eb915122bd0f5eb7483d69197201467f82ef05e6) (ReplayFast.packedGroup 6 0x2a061b185410dce25dc37e8b3515020b7ca32948d20992a0678d8f2906965234738495f8d22257c9fc834115021a745434b35a44228d600c8a33801a02fa15ec33f067a086c15e821912de25b46cf8a018b9a4a024bbc38b10be25dc18a86fd143125de18a8957aaca523474e45418db20e2c1b1835905720b2c4ab8315140215044bb80a91462218437e8a19060228b4a468f70943340b482e905b04a62862518c16105ee0be478c8f2702de094c5e0873e92ef25dc17b82f9110925de4bb888d205925de1808f4d04c656122a0c95714020d8c18a82b915ca1bac37185410d7a1c5454a8ca719ea098c69546bd85ee0be478c8cc71c122a541288f168a831b8c375895714020d8c1c5831502c20ae457286d906b202a493195a901ca28c417b82f919863c84663816f1e4a0dcc393873f0d7a0cf4519852307fa1e7c0d781a30a822a0a35ec95714020e2c1b183150d7a498c37595a914620bdc17c8f1906b202a40b7874905722b94663872719861b8c0b086d912ee14bc28483fd0a4628ce07f81a302d125de4bb821901c235f2518c86106e628b478e810b020a06a40d18968945b0c047a6824d1e7d28061b18315145a448c500905e945b0d8c1c586bd062a0ae445d90711e561bf40858105210228c4685903d15ca0d8c37586e3152a40a41288e452b5225dc10c80e11b4525de59a8edf12ed22ee17a8f5b04c609941268e1f1f1a498c7a446bd8d7a218435f95cc8d7b1adc4fd832b0dfa1af445d86c3145a420483d949f1463433ca469478945b0bd47c58f8f1eb6527c1328f8c917722ec8918a0184c609941268e8b2326498c87346bd8d6e1afc35e88bb06023db47b88f4d293e09947b748bb8d6e22ea4fdc33f0d6e0c5437e8a2c92af0e2c1b183b1062a255c38189fb10c20dcc37e8a01145b071c45dc8bb205a4174a4f905b04d6094c71c8a19a91a4062500c9fd034e276a4fdc341067e2e7ca48894692af28047da81c706e63c8483882f910c1254e11b895705ea40721d8c2a506c64dbc1d8494d8ab61574431d36d04890ec642e86af07164c5419882a51dc213cc1b18edf2ce6046c9a381c310c648142ae857113f64e541d883b9129a004c917895313ee071c19e8d991e3a01ac0848a5493f70d8c08d89e114320e2c084895714521c145134957846e0dc47a143b1a72a0ec44fd895392ae25644a9894712aa071c77b83a120e60be482a49fb93ee071c19e90550e2a3c74072803b0212415c6cc83d114a927de4fb89fb13fa27e450dc1091ded253601181e9017e10ec38a83712d920cf44a5486390ba1abc1c5931506620a9476f9673268e00544318a19129a27864f08958943329b4502c70514d52536152885d0d5e0e2c98a8331002a218c1b18edf2ce6046c9a3894d14e2289c11b837128e5253608482a510ba1abc1c59315066200544318ee109e61c1452c8ef714c1218e36685ad272a07c242ec2a507160d8cb5192350e1e217476f8ee1267613bc2798863129a28d451b8a3102123bdc519486390c60cd4199894712b24e544f0c70512b5217615283630e1e48d4b51838b10ba218c19b833503522572431c86106da0de47d94861a30e3da4180905290bb0a94168800d00320d8c76e870f071628b45028a3b017e10ec38a8373068227840cf894c854b0a94430885d06e20db450c485d90ba1b9c37086e907160d8c42f831510c6221e699888727a63f12431c36307162174373885f0dc21ba44318a1b04ca2a4e67d888694370e2c1b1885d0dce217c431889905ba41ba4f3c26304d641ba431d3d327a2492c005886313c745b416f8f8090c709ac12982411cad217e88c9185062a09ac700924b1d01217643082a507160d8c431885d06da217a44cd04311320994126916d24c6435242fc38b059a454c8b7831505ee0be48218f6123920a1c8b6826b04a639e412390d490bb0d8c1c582a510c2218c50289e310ba461c783915305da0bac86f8f6920a6472414382472b8a461242ec38b10be21744f3916f05ee0be435f90431ec228ec8e487132c42157464a49e790be21741c582e105ba0b7c8388f8523921c4cb10855d0b2632548dc86c31475278e1b981a313c1218e4318cb9117a0dcc4f081a7146e1c0c3828a3b01921b349ca923c917b332488c486386da0b348874861854a28b4430833513cd21861b18a07071622f488c915310c21b9c700918524965712430c38b10c2218c8c382ed05d63da482991c92c421c4c2ae8593192a460c35e8a44917b0a94516837714350a961c58363117a1b9c1528a931e26286c1bd89e3034e04d452096e316ef1c0c5224a9386c60a9450388bd0dce0e2c5bb93d327a21674925800b143609047e189e306f63f149908a9305be39e27e2cf5105be443a7e1c19f026a253cb71834114892dde1b182a5140e0e2c5bb88bd0dce1b84374888714360dec7d9c1a313c5369e19e89e78352253a443cb9513ce40c467e906f04d63ecc6d3922501323dfc29142a5871622f437386e10dd20d8c15281d51b62221c70089e703aa38045bb903119fa41bc1358fb31b4e489404c8523172a3dfe0d196b893cf279c16e910e93cf099416e916c910f0dcc4438f7f1f69221e0ea869d2dc604b409a811513ce276c4a2888702123ee619e8f1c9f6b068c4f64e9da63a388637e905d04ca46426d8c3630629)))) (q (q (ReplayFast.packedGroup 6 0x549218bcdb1053214dc241838b06c6071c4ed89470dc2488c4af8a930dfa222a14cc363062a0c5c14c810b035226aa14cce0505320b5c1ab4299918a0c5c14c89ab0e065244611429989aa0a621abc8c5062e0d5c61394910532134461548c5862e0e2c1b18f21118a0b6437e8f28918b3c743738f2b0d7e06a41abc2d713610c5e09c8105022a071a14cc36306b20af45408e71244a0a6466589e714f21ba43708968853314bc131826502de3dbc3a182f71189071e14c81c7057b0d8c37586e70dc60ae45728a7904c6093415e9263192e2a5214cc2d707160d8c78c8f1d1e42331466383410dfa3ca416c86eb0dc62a5478b8299175d0b6618b8f1885af0e2c1b182d71e323c8437e8f2905b20c5e4428f27291a094c78b42d982820d8c37386cd272a177c64842d786c6071c37586e70dc60ae45728ee109662a5415e824d14f10af679f82f71e91071e1b18a811ce2071c9b782b8838f0e2c1b186e90dc2257c76782dd05ad05060e382bd0352050441f8b170e0606bc5894141857a071c4f9835906c60cac0d48973020a0e2c08a8b1105b22c140a08b1717360d043738f6912ae3c7216cc1c7057a2c444f98363065606a408a8973020a0e2c19a93071ed23c746668ccf145a25144ab414189ae14bc0d781a3162629ec382811f08022c543a1927d256e1ce494b87f3161e05041ec83d126a1071e15e836303520b6418a81c7205a0cf419f894f136220fc08a897713550b660d482bd06c60d640d781a3062e0d5c16c833d067e08646d389b1107e04544d5810b1afa038470442d986b20d8c1c582bd035e068c0d48357062a0c5c679905319ea38e437e80e1143241746cc86130dd61b9c5e0821d0406429415c8d1b05b2527c9328dd486af083410781c706ad0c5e0d181af03520af41b18359062e098c106820f06af281c4bf8b61151a056ca31431781520d8c18a825104d60d5c37e83171992339a18bc6fd03520af41b186eb0dce1b8c4fd8a7f19de2a5418b8cf499df29fc38a9029067a1af418789b094ff29fc6794cc9a8d641f2658c4f70d2225c2656d2b30bdd329e0828fb8973f03943404a799e9a0bdc7ad49e793ce29e47a682e9221529e617a82dd1e95279e81694c31e3125de0858f18913338d473282dd05ee0bd47318e732446383a1abc38b19fa33ec1b18e3d087625144f343538dd62bc45e042d7a8ca0b5c37e8899221d0b5e16b82651a8a45cc6a1947685af349c692947722250af636c836306b20d4c0818db105ae1b9c91182a5057a257c16e9465046a0d5a4afc38b12ae217a1abc16106ae1e6c3a3816f04c609c48884957973e255c13295be857b0d8c1c58db105ae1ba437086e706a6488c549837312ee0a940b083590dfa29e4445946513160d2c5788ce9204e3e947bf81a9034603848fb93e92c720af44af4a939526380253cd2250dfa51ac6838d050a46028c7bf497799da40c4675902b0dfa0d2c81d947720290b5e1a9897714f232e4ae1868d194e0b5c3764a7986a629e4653c5371c092c0e005946694f325dc1a98db113b60b5c37686db0dba570c53c82e12096519413582471c6d29e6867824728f125de1a98db113b60e2c17b81c714f225dc581826504c6329c5438af11961329e1b186eb219e3ab4652c09924d12c0e4bb8363197234f4ae180fb0ad62a1c3758537219e2a4408c4a87950e1bb24bbc6db12ee570c1328cb8950f0d8c3718a951782501253cc53d098a130c6ad8d3f14f2093437e83311a4653a46ae42d786a636c44ed838b14fe0b5c259853d098633f468586cf06e61afc37e8a87062f341ca77831694ff342457282e119dd0b5e3718db106a60e2c1b18a95178210ec1b9837106a62f043718363152a36c44ed86fd14fe32e481d8e35207a570c16b86bf0aba18b433a86cd1f6a02b40d18ace94ff2c0c1289029204e0b8435f85ff202e570c2ae862d0cea1b348118fb5043602b40d18a7e97831b8c1b18ce0960738cc7228e430696517435f9235194a2f0408a96731605329610d8201043238fc7188d61293e016c01e922f1dc12f060cf8edf150d276e1c589db19ea414c67986fd11161bac4a3488ba05a416c50c888a928f1b8c4a349db8716276c6958cb91a524464ae1868d173e1bac4a34b9f92ae447c1388e6493b70e2c132824d04c625dc4b086eb1c02255c74349778db61b8cae18ed092c325843768947194e498c68e496195e232924a3c363152a338438a49458dd61b8c54a4541829613ee01e811086a70d8c18a83530a821b9c37086e907160d8c4a284fb10bd25161a985410dce1b84374836312c225144a38715244a25a474e8a9728ee09ac694496995ca39f24a2c3630a821b9c1a9837306da0d644a2496186c6150437486e10dce0d4c4a3837306da0d644a29524928f56144a38ca705ea32724a3c94705ea55946528e6528ee38824a3c6fd1c82326c71a8e4328ee26224a2c1a90346276c19f833d038e25bc4b18945110a59cc085896889f72e5421d8cad15ca13ea1a9c5410dce1b641c5836306b202a44bb89611be606a40d781a301c22e7c5e089db02c60d4c3cd874724fe4e644a389790a5605d25e0c1c7206208646ce4b9f8656046c34e9690950308d41268eb692c30dcc1b185410dce25dc1ac81a90346276c19e8961038e2a024edc9db02c2257a27dc8bf09f5) (ReplayFast.packedGroup 6 0x97c7ab443b9c1e094c70d43578f060cb6037838b06c6217c3cc8887065a10ec1ab88c512ae0b7c9258e788f33217c1c5921d12a6255c3cc8947129d1e664af879892af217c462895712bf43fc17c8f4292af251c1ab49538e261574ae1494f84a2097c7a882872269251e4a3825122320be489c4947918a0be489c8ea104a62df48dd48c5a90e3c4a443c79921aa0b8416f8bad21fd217e121824110af156c92647ffab1e1e6c3a3927f25f6503c2958adc8f333c4c19190de8f07068c3c18363071601bc14c8799035e1ffc3818ab48fff0dec9fe4799918a2ae23c1c1a306c601bc1c5829906e60dc455381af06e60dc43818aa28ee7253490b92488b1326444c7417582ea068c54f443ba7a60a1c45e825306a50d5e7a88e1704a62df47c0427590ae4b4a0bac85d06b205d40d481af034626745f18307155105d613a8357034621741b1806f26e60e2c1ac81a902c21b640d789a30a561c0c0ba89a70e7e1d0ca5e8793252e04544d08bbf02b23da41cac2e125210d5e42e81610db209d41ac810502de1cfc8e08793273256440d18a9c84eb068c42e835904ea2aa40d481af133a2f8c183c52b093509d61c5836300de1c3c196885d26e60d6436c816106aa1e643cd87730e8e4a6413a826b069a0d4c37595c709422ab418381a913410d4e8b6918505c246ea1a6c06f07160d8c373885f27a6278a13ac06f038a0e2c1b18359223209d445e86130dd21b84443432d84a2097c45e86e722690c1e0b086d9020a4e643a692df06aa09447a893d311790a661838f650652487414c43078d5e1b34369921d09725b8a15ec37326850a663579315066109de2ff8675243d0966673825904e2592212cce3504b2393a0e3ca3505a10506ab2894680df0d8c18a835700de050413b81c70e2a34ac81683531459071e13b8141065a0b2c1ab81c706b20bdc17c90151e321afc4a94277828201bc37186e70dd60cb45729123207a34fc54388ba828301bc37383570282093413b90e71a4622ec1a993e484ef0504131824d00de1b8c37386eb06020bdc4b082bc828301bc37386eb0c260cb457282cb0386071c14c8161028207dc1c5836306b21ffc21d80a901ca05bc39f87430e8a1e0c3b98307060609dc11b894f198e330c79095a91e4a1c9c1a6954b0ce628cc79182d1240a16242b886b124b2008c012803b1afa0f44163877b245a0e542989594929f0cb416581c706b21afc4a7443b80de1b8c37386eb065a2b941658357038e0e2c1b183590e2a10ec4a586bd0d7e0dc44a74953846e253e0d481a3022a20fc4cd82d7154d1ffe03786e30dce1bac1968ae506ae0d8c08187ff0e2a1af44a5ce4504a240a23ffc299020a042c081806f0dce1bac1ab81c72b52252c17c87ff2031252e03786eb02061b9cad48299020a042c1ab81c720521ffe11b81a9132901be196835706c601bc4c5834b128e1ffc44c82f9166a433a4a4cd0304a633a23ffd2230ffd251e80c825320b5226673882531e4d1ffeae180fb0d1a13fc29b86ec86970934ab2826505ee3afc884406f865a0d5c03795651d6e0bdc91190ce80df0cb416583570532071c1c58359206240b481c901504be0d3444c81a9069601bc37086db219e570c518434b865a0b2c1ab8299038e0d8c1ac86e925b628c4867406f99da40e41968ae505320d8c37692231e321ffc08280e101ae03948198d951d8601bc81a432d86ae071c1c583631b62251c4a4832d12961ba4370956715260d2c5798ce920320b7c6708e70929732e486782e105d63c1c80c432d8716071c1ab8db1128e2524166814106c61b9c37182b906a612cc2628539098614ec070832d0d1e1b3c0898229046606fc5d585ad180a2cf46fc49498e2a10ec16e82e10696405481486e71315251e6d8835728ca1b9c15c8cb9128e0d4ca2e94591ca1251e68c824d19e10d5e1b18241048600642b59205128a0d5c18a49458dd214dc430cb0305710d5e1b183230482026400c82430ad6481440a80a300165a2c91286ed06ae5a942914815902a218464e435793ce0d5c4c088150a450d5e1ab958491170994a6095ad152d21de1328e7b05ba3a1a430c86104ca351416e8d4c90c334ac16e8d26902b549440a8d0304d633b240ac2dd04e235121d8c2b9022a2dcc29b923f23fe1bb218bc6db26da47fa14cc1a910ba0d8c18b8299023659cc50b42a58e0a29d214cc88b062e0a94515883f022a0a6451242a5854a071c1c5836306e20ec45b980fb04820444021843a8763071c1b88359054a0b2c44582d7062e070c42e838b06c6251443083b112a621dc4f68241039204d4009800b102925160e38371054a0e2c1b186e71d9e254c42f488b862e0a940e3838b06c625244ae883f022a0ec4767894b046e0dc44a990de862f38a438181a306b2071c15282cb05ae0d04572836313ba27a429c853513be0e2c1b190531c02446412686e3152a437a16bc6d902c60dcca149398838f071c0d481af05ae2ddc52042d7838e253c1b18a07107e28fc08a829982120b5a0e3c1a9038e14ac0d1829906b220fc44583171572126c462c37b175d222e38181c686af22644c58ecf2982099471c82df1c6d071e0e3810506ad071e0e38357835e06a44d64317907e26c20e3c299027220fc0e381af1855071e0d18db106b20d040d78ab5038e0c5c45289db0dce)) (q (ReplayFast.packedGroup 6 0x25264a280b310a639247448d131ad125167588f3129e63dc2059c02f2d3655ec05948c5822a22648858f4d05ca445a44cc11510af215c178894890af3d3c16d8f4a8f07182c33c95d70c910bfe07694e30d0102860de809503460c2c0ba93731f46217c44c862516fa569cae3800b001a004401f8169128a03b442b953913160bfc08d84830a6e231425080a1096e12e490e86831eca0cba17fc1bd061605d442f88990c4a569c008898b2b8e2df43c186e5131e4f6c17f89a104b60bcc73249a1a22e0be47a742ffa1820bfc79d498f931e268413390dd1e820be487a49a19ca639541798e60931f09441278e7f1c2a0be474c498b8a3a52ec8f1478390be1bc490e898b0f0609441278e7f1cee0b7c70a4783931e099c3c1498fa1ba3d0416f90d29317263c4c590c1217a0b9479d498f9cca263673182df1c1d262e12d91171e9e252616f910c928b1884312830b012a05d41c684750cf610241188327063a07ac59e91e3090e1a3c37286990a46046c4a28d311946096c68a4945928a347c1338c9e928b09441278caa91333e8c0de851124964f4490e859d0022033c08d8537118a1bcc25b84b92bd6478a067ca1f019e22641288a889133033c87882671cb9033e134826b04a6395204ac0cf07260d8c04a89a70d62226403f951b24921a1433e85590ab622ee23a864891331ac407880e908ea491c2ac855b0b2653ea358cb7d1346569a04ac39306c60c5404a839107260d8c067837d0d621bac37386e30c4a1884191889925b60ae4572831d0452335c4c54899a86203bc35e84750cf604545b996b90812533457192d28d630e4c04a83630d624dbc66d824128d65a2c1d88815128a19f42f18eb88d6302541c8839306c6096496d836304b252740a0872711320bd416f86e90dc251940e18ae5063a22fc34482290456038c2ee85d10d0215dc30491f712923a6a04ac39306c6033c4d083150d6203a496d80950282226439382df166a5192393ce7115021c9a44cd0cf11760be4393c8991e31025606786b101e20e4c1b180e925b611d4977839106fa268437586e70dc626ac33d82b90d9a2b9418e8889056602543938a3302d24c4a358c39306c60c544d086b1110e335c42d92db05722b944c5c6eb0dc61af48e589468d630e4c1b1831513421b9c4434185830a2c4c1ad823729b60b6614f908483a31b8c35e40cf93be0e441be80cf2a6e092c0e881c904961ac2067c39113be092c0e881c9019e18944434185962625e45418aff06b6058c36c811f046e0d549a78184819f277c12582d9104e033a167c1152c72262a067c2d913be0e4c06580cf08ea14ec1c8824b03a207241be825901e61bac37386e324320b3c35e96392b8604dc59e881b0d662d4c34146bd84b21c5412586bc85b3277c1c98391049607440e482d901aa00f438a82590dd61b9c37186bd857222ec57286bd131d0b661c889df049607240e8847507262634065837d001a05a4008800f01e6010c16c86e713e63e5c51690e7049a448a4f9c8bb1df6278e17c8fa091770bdc45d42d98a76092c0a0944f0d02169ca6a91e311fa028437490cf05f20bdc16c498d8022003c03f822901e60c9c18e81eb008626341a5c9e7028251941a582df113107461be81d110ae11d44f1924728a249224f1c5930b32513a42bd5372492569c2c981d10cfa1a1406e823103d207ac06988570c910746a2a923d03a219f4a2785590ab619224efd5690629277624196f293b7096418a46b1904e216a2b9c85b06290b3e2b986b100460b3c34749ab8dd61b9c37186250cee19d407780f125b600ecad483b9017e004c04b809b01162be4571852309820fc24d3c23b03a6268e01f80e8931b1b9c371898c9343336c12081c901de03a4009800b08f6022a4cec4750891266e007801f02312646085931923de59124c7c94b207926363478b3c92d3263437f4141828225a24c5d1e315d9053627b88a92502598499a4149829a5a940a4497d97260724191946b19b6090c33e84370ac625f4ac4497f802a002408c4977821614bcab0931892e7567455a49699d3e40b24b2c043008a0ae24b0c4eb1189257e58196b892af074cb108d46929f4b9436748b788c20e8420f4887806e22dc4438fc8928f00ec05f48b7806e3eda443c24d1f3d21761b1832300de0d8c42f8cdb0f431e8445b8f9f04c638b23d0cf932c5638923c0c06f07210e2e068959a84b3262c12c434d848207240518192865b03540c9406f835201ba181c03f2a364f44366406f86060d8c08d817500de0db4196406f86c60e2c037817506161c3c42e8303023604543c089ab02161e847b48f511ec20b847c2924b069a09ac70b47a182ea0c2c42e830306c60e2c037870f023604543c08379034625923c0c30b066a04147b48f5d0dfa0c4c7b88f310f42221c79f430386c601bc46284eb099e4dcc24c94bd02ea0c2c42e870f07160d6418a8303260205841b68a0f0f3636443a39609138d0c0e18189ad0e961cd48e093c103462ad2181c30b038a1c0c4d88335020a504c39a873723821e040d193c115620c0a462c53704eb4dcc13a417586c605d418a48879c9a3d345be82511c25128629b84a08f3309ac85e435786ae3cfc87382ed21a10d5e1ab8f4905be436a1abc2f905c23cf20bac35702e91e0e7298e0d05be394221dc43b04a2) (q (ReplayFast.packedGroup 6 0x2860028095061605d49cd80a128de2e22050c7910c421894185809502ea00149cd81a30b9e05ac2e68537090615dc159867510364fb405086df02e10ace3c886210c4a0c2c04a8175000a4e6c29281af0b9e05ac2e6967305661a0c0728b88856715dc33d96590ba216b418a93ed01c2035c9cb87ff10ae0acc41d87d905de14846c9901f1d820f44103842d164d0ace42b8255049e14844288d95040e0aca42bc86f203620ec8428ed3056a215a437c86f20d614846cd82ad1ece0aca437c24d29b6422c42bc1fb05651ffe3ff905121ba093488b47ff8ffe42fc13090188fff0954127902c8f230c2c04a8175000a4e6c29285cf02d6173429b85110de61a8436e87910aee1ffc5c4481b8b4e16cc5ad48058d02169c34247ff81ca59342d386808f2315a418a8649173e4f62292c475061602540ba816b0a6e001429285110de61a842e7898b03860c54a3293c705b605022e7d49d17111496185809502ea05ac2e680050c4a14922e6c5370db61a6437845258b9e0c52290d005200e093c80642e585ca4214126908a85cb098412a9082830b0e6c4ce811282e34b6cad440a18c421894314817127da33e49f4852328de472c050840882d70014185809502ea05ac08d862927fe0a3c05d80e50c8e1a020b5c005012a0c2c0ba824b022a05ac9ec8cdb030905ae04a816b022a0c2c0ba800505ca1a5c40242e584960c8c9f6946f293a33e40d181710c4218942e78b3d0b9a22a436684b10dbe1b94a1b416b812a06bc0b5800503460c2c0ba82e50d220d1608a880485cb29741c68367068a0b9436c870312de27b43ff8aa6868b14841a28703148a574c4ae452189b6056c1b0881909361c0c4e943458e0629ba172c703157105c612585130a36145c29088c9152a4fb404b8a3302d105ae04a8171022a11d4002830b02ea05ac340863b125252cc08d8185a78e0504178872682d70c2c04a8175071a0d9c0b881150a4a11d400281a3035e18a4312832302364fb42e780e101ae159424386db0f2200240c286750896143c37886910d2e05ac172834502b60d841a08ae9139d061611981f1074e061457f47918c524fb429d80bf23961b9440245cf8c420c8c9f680d7293a51bc40d83c30aed14960028095034606bc4b58ad509ae27a41858175022a2014b8f8ab4868b0b940ad834513ae273c1b08ae8868b0d146378c85015a0d844524345a8ae0d14056837b178d0d160ad811f2dfe5c52172ca7312b2297c9aa8a6a82e3001404a81a3035e0c2c0ba885310ae18a4191811b10120b949f68691068a0384072946f02e21a0c903822d074e2cc45898a8306be4d0a0b8c62906464fb4054862510a6044c33a85cf23c61bc4292817115a22a8c55a8637046e20ea0b8d40f02b61d3493e810502e1173e42985cf0b9a1e44083886f281e056c3a6927d2e2921be5688acb1546301c5644857812a06bc0d18853061605d428886911011214e4b9959d06e22a8a404c2e5068a20245ea8c2318de2b5463d8637023a1b640b0853101860ffcb6e4809890224b429787cb2382503c5688acb156a1ede1ff81610db21e7a3c8cbd5190a308c6378c7b114e31821a2ca41068a29aa3c1c70314ba1e0c3c88c7f184227345348ad32732041c0b094208f07271c6398a630f062b3a3c8c92f08aa1fcc2e5879110a61edc515895d101227b2429cbd913a6202456c47b782c21b64af44791984e291449689b08f0724b4946940e868b29944f4816327321b643a695e914bd0b964cb89cf1392270c4d6895912d6120429780c307fe058436c95ef0da9078e22f87b682d729cc64289d715ba30ac1af83de814311d44f7402fa7b600bc74c825121e900be133824f1cc100962e891e2800b06f4185809502ea02843148d59119214442ce80052c9a035c07280bb017a1a040ec85a70446178c47e80250a6e23ac8fb851d23c619241cd899c804b16740ec8223037a594ca159365026e230c1974005812a0284314808d061605d428881af052600bc8ed96192b420024005800d004a0bfc06f847b24420014057c6470cf9001618581750c520a4c125864b0cf209242b185f52b1207c435b9673015e00140b581e305ca023c6b382071c8d0b9676482071ae5078e76b808f1cc905ae0b581e3011e0b946af41e39aea080c765416b843208046b1808f1ae1001605982c903c61dec3b28791000a0d1408289f6800b00140b5808f10a60784724416b9aea3b2c57e8ee6816705ac42b8f4c815f02bc3c180b303c70b243bd87790eca1f7c4a281e3131d1e0e05987831b02080c7984783843208046bf40b391323d32057c0af02d61e0c43782c50ef21ca405982e59cfe0b9473a486f90de214c059872f0e2e186cabd841905ca45523c1c2df05e208646e840af82d60b2492f80ae82d7215cadb40af85921dec3bc87910e5225244c78345020a02ba046c0e714421a12017c30b012a05d40508629052637dc0fb85110b3a1a444648d59049606f40d7864b05fe037c23d8475248a044c3c1867d044617442f188fd23c6148c29b81152856136c9b28249011a2314164877b0ef21d9439487df1292263c0f1802f2d3602bc0b589a1103204144ca49a185be2e0a0f1c9a303c6268414f8eb493473cdc79a8b5f1e7126860f181e100aa361a4c7c115131e37fc70594f31c39263e16f82f11ced) (ReplayFast.packedGroup 6 0x3b43e0863b12521e9c18a47c1808a5a9a3c1c0e1144223a2046c29102a2068c032808d01c228849ec8295028902360a881a300ca02340de81c104ba0a3c0a2408d81a211d407682910bba06143c18223011a491a3c1c0d108ea03b403287830f4f092c12e92252436112a3c1c2910bba03440c285d123c611d40768065062a46f43d3942e878b041c77b42e9974e2e744a8429188ea1a120a8c0d108ea0a440a84197a50214420a8c0d102a2132409a899d0a3e065c0ba838082a311d406881850f0601940c9851f133a131c0cc958307260e02075c06501a2061423a819d0252064c0cc851f133a03ac3c183930f8103ae03e815101d613fc5b8406581a2061423a87d900ca1e0c148c0f1007603ba0b5c185286603c2099cb07066a25d2046c0d101da02f48de81332bc501e67b4905305d2454a032c16b0fb203440c2847506ca18a40329445288202f432380ed007e0a42032c16b06ca18a40ce87d901a211d4283853d0312206c0328285011a03b2032c3810c8e18ec31e83650c52061423a829101c202f48de8079285e0f1428785190a3a019419384cd099e1bb4348928115da1a142dd953d12fa58c445d497daa7a22ec3818c4d149e26ec35281071f2122ee529949318a1206e31484750d011f660b587d9103607040de83650c520a4240dc19d037a06fc28380e1103608b42f18911110f1c0c48c481b837e141c44a88f11222241443288451172117c38189012b462462404c8e1066a21123ecc16b01a21f642648135133a147c1c081968fb303440c981990f83147c1c0899d098e560a3c1c0d1004604cca78942e8d7b1c0c6218c3918a2117c5b7468bac5e2c921a5ca3509fd0b9617281f903fa23aa0e3c7d9038e09543e041c7903641920c3c6870d6905d6002968102d705ac1b18005035205d40c38315110e32943d0418782ea05ac1b18c310e264724342867d0ab222ea0bac363062a00140d4816b06c6571c31086e7030e1b8c47f8b03048a49a442d416b86c600140d481d102d61b9c37586e328aa05d44be812d2b0e351c0a984b31bfa1af418a417582d618841b186e7000a05d412381c71b620d8c0e881a928aa0d2c0e8945503522684345824d1e960c0488a468ba8aa3e520bac16b06c61b9c00281d128aa05d415c434b9f563bec1758f1482eb36c40b58363000a07440d494551dba216a0b5c00503a20d8c0d4834b0cfa05d4a46952b02d5157671b902b04d6412a0bac55d069619f40ba800506c607440d48957029e5414071825916b515760ba800503a20d8c0d4897d12ae15721a5c175000a07441b181a9247a0d2c4be855d829e038c4ed434b800a05d423a8113069607040d48391029e5b041c4434b800a0d8c0e8923d1b620d2c76e81c704b113e62ae8fbc82eb00140e88363030e06a4342880502ea13e42f7855d06c648f40a78a0916161a2c096832f240a28d44ed468b86c648f418a82d3069513e61b1923d252a1a2c1a5831483a306a49db4187a646001204ac7831011001604a8005062905c6a2e945a8237433c27c9464800b05c40c3811b000a074437396a304b2519496d814105be1c9a0e8c995030e046c00281d125b648d4a2e89a38e2a268c65c41d182e2061c08d800503a2071c15c41d184b21bac0e8499582e2061c08d806f132a216a4d1c2dd05c2252a4cac171132a1b9c08d800525b628d416883569343405c86d83011e7926560c3811b000a09644ca81c728c926560c3811b04b24b6c73882df028113e61708140830f05c408d8995030e51544d0418782e24dcca008995000a01bc977811b0722268c004800b007e012407980e908ea268433d86e704621b3425084f91692034c0fa818724de2bcc66c8b4d1931268e0b889950236569c4d0c06f1c460c524cac171000a011411d924716fa164c33e868501c602fc0098ddd2c51263e0228973ab4e4f44288496f840a252614f894892d703947cc49498e362d124a3c009002602fa4a2c0550b46506a47ec0e1072523ae6e082551b5d235e14e8e96918b43cc1538ed28ccb00b4332417187260e340d18170830b0e740c248c3a19239bc12d912a914f449c735825b218922966c282c69133094413390ee90df36cc879885795fa4212428cd6b1d2e2bf4725481b8fb2093c81a47c1a1da093489447919f323ec41268fc08d630e6c1ce84470225173e07283928a4b0c5412ed3c70a4a097412782692049097681c825d202914969e393f704de562a067c0cf0629148629085251cca09a4743452584e6099c88f4521a22e39fc135917c87630e6c1ce811308ea1492159c2b306ba0d6c50942b396c20d845204167859a1f0208dc167023602540028edd00de51ac0e482b30761059e04a946b02361b9c33e811b00de0e440b38171800a0e2208dc0950b9e14dc358851102e21e4433e8aef0726046c07293d91f4614842f186a28f230254a354171812a1a0465d921b01da03bc04681708b9f173c37986b1812a188412145cf812a5a2a296c099128d14962238cbb244a11221f8cafb07e114862b58a9127a10ace358867d2a3652bc07441758d0232eca4680ee82e34f6408d416b8f420c520b3c06f012a00140e481672a1e336c07440a18a5a235a04ac00506c60e4c0d1838907190016185809502ea00140b58537014205c4314959911d505c6191968b0de5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c45344b838c0a37dc5bbd25d04912dc650e837114791dae6fb876a96df381c715848d1c5d2da66218c571872106c6254b61806e3c425a9cf7b04ca09ac1298f1f2d0a52bc7a049f399ca27ca5a6c2dd1cc52b7656e8744969741a416e9162969330dc1d08c40968b41ac74b825721e52d0e03792a883335aac0cc4b35a4f24a7a598cc5b13692c9e0b08c5a96232c4458bc6330c622ed2588cc490c6e2eea587c69d0229269e00481cb134d07a619e8335161105ae7f882ad1f61029e09a929b0c52064c28f81651192029ca19816b050a46f433c81e904592c2ea8180ec960b13ac5004afb9b8244a41e89126839b073418a4af9822603440c2892a905b52647494295a79a0a522f5cb990bd51ec641687b1277d287e2978a1e952b2a543a84add8f76107a56cc7c326e11dbe326876e90b309ac42c4ad78b4a5b924c4c26b13112b5610594b495a709fc6524ad180562f4a1ecc52f07b124c60168930949b00145264ac9808e4dfa55cc69d2bb12ac626b970a955b13145a14aa7853e5b52145caf1051518fe229863e954716049c74a9fa816144254ec5a117e92a5e21682b515352a563e183cc9527040ca974a9182524f22546c53b0d66591a1e6c3ff079915061cd839d0a812a268f1878e950f1a745bd4a818d3a1abc27791f92aea012c9bb937f0d9529fe087937e94f706acaf64a79adde19bc32e91b694d752f41cc952094cb461c82982eb22a529767fa8f9b05d63f4a51fc5e31467020c1184a31a4e65792516c11308ea1ac234fc4e90d3e59b21e6c45307990fce1df83f2944b283c0644a1f8a62062250cc1a52715285eaa68064942704a40ce93c8903f1dc4aac881e939b112408943dbab1e0f6c4e64a09ad7e0192503c3a118d128160ad81611571280604192ec89bf137c42649f7820e27da4fdc5c9283201ca4fbcbfd02dd22462f084f31121277e094853d09ee0674abe89df02ca2d2a053c0e9014e01fca198fd72d7d27ce266926f2db5277e09484f70d5e4a54b708775091203ec5cb49d3996203224e8c5e52c05273e1de84530b791fee22d87fa9363172c54c492f8fe624ba4d5ced925b243024d3c07f15152686287861092fb15fc5c8493b802a049c944428f851e57741494525851e14920ddc297037524e63339128917752cc5c34143800a314445d800513722b0408f8bb706f6503c3a7873905d2050a45dc0052a862b9c3f2c005189e1c0462847b588b63fea37ac7e50891131eac692a302390bf60fc906481d703ac03586f50f6900160ba8004834f100c3084005834e29b40029491140904ae0958156834f05d400281a7098e524464188bb000a24e449d8d1702f24a14425803d2922320c0cf8a0316d213dc29e89352d4a51b459941a7800a06240d49491098e309464188bb05fa069a263c0052922131c3828c22898f0014a48870517aa18cc26382fd0f2a2ffa263d4910e0a1c0464241a792fa1d3493e89cd2ad22e2a002c005034e29b42638535034e479c4d04627878219222edc6270bb61a123f2c0c123824a7a281c37b0a05069e26389a715ce131c4d381a725521f944d88c248fcb131c4d381a7255214d42f987e513a2318a3f2c189034e4aa428389ab07fe19140b085310db2273c9df8ce30fc9269e00289a693a31c0463249ab935631fa4d3c4c70a6a269c61291e713631c0461349a7898e14d44d391e71361269e0c484c70a6a06bc8f389a727321d3493e89cd13bd273e31b863117ad269e56b870115b1206e1b88718898f131c5358705000a29b2263c9a7098e05d43828c24898f269c26380051035131e4d384c71fba00144188df8898f269c0c480050a621d0426349a7831214c44e889cf1846274c61186d9134d274e4e98ad493df113c4f6c50f0a3a1bc24e9c9cf031214c43a0d3990e821d324e8c9d1000a22ea4e8cc850e02001464149cd82c258da4e4c1791a2d26c697489d293571c0463e49a7941e4bec5ff873f026a0df43c996e317aa0b2c1b8815893431c04537499d825a13dc9b086af252a34dc367922316a50bf627b89710d2e0bf24cac0852aed0bf63579369025a13dc0d4967d25820bf4ae1832e92fb03249d38ad691771c143818c8690371c144e84809877e26723fdc0c326f11e9e2c9859d0da115062278112898f1c1456b4189831231bc61e8175098d062661e818902ea31c20c4cc3d0a6a479c0c444c78e0a31c222cc0851a0106263808c7282a30c9419385d881d713840358458811b2df43d380ed007e5aba032c47501a2061403280eb02a2068c04681890a821e9c26394330ff619d411947fb81a211d407680a90522184c0c2850708964bf43fd94430a1e147420184b5008e12745c285770de21a44940868918ba1af4aed8c54898f0704263800f08ea03b43ecc629017d1e9e0de8b7d286603b22a0c1110a82010c0764783a7da0a3419544c781c22e321e1c629128d0a4631e83c28313054404681a3031218a40a2418980ca03ac0a8808d034603440c28475049651540c4863d287a4fb4070894705210626a2a81a301a2061423a853d2882112c97e87fb0d06062428c8403096a131c2c68cad0d9e1a7450081150386560c4048c5c8523092ca2a923f2dea19d40f883a7112a25d457b89f5161a008c1b08105046e010c7a0408d82a20194148808d08ea1a043c180d108ea) (ReplayFast.packedGroup 6 0x81472543118b662d5216cc2d91da60a5c76642d985360b620d6cd77053636ca05cd4e30c1637dc19040b597b23b1a000c0b5062244b4897864f14c202e400085110d3a4904536912708320e847338a592bba492c2f381f704961dbc89540b9816a0c44896912f0c9e294405c8a71035e0e4a05cc0b5062244b4897864f2a1102d60008311016a19f42f185112c325a9c059800d244102d605a831100021a0433e8bab224e02e4896911707261cbc733841913f2298c1a18955035a1c0c52f40b58622292433e8681225a00043978e67016a10641f29126816b491405a91268e5f02e433e87c1000102e6000867d0b261a04188912d037a17442f29245224e02e41c980e51cce106453188690e06297c29a943481731a0423e9512816b10645244003816a000c05c4311800230145ae867d17fe1cbc528803f16ca06bc5388703062229d25ffcb5d0e5e19f46028b6501b630145ae867d00021cbc1108c6514511cbe5ae867d17fe30140008c7118de0e4c36681a914c2256c34e8115248231ec3974c6f98de31c263fc1af16c931f674b82a11c9531c65ae867d18e12d760008a2116b9318e6208c4f186e3bdc6294b5d80022ffc6028c6316ba29848ed8c0513fe1cbc10c8c2496bb05d4340847b08fa11d42dd95130a221a743488c608e5f39fc2908dd922fe45f4abd9179004e02e42c2872f0e2e2d7263dcc73027a3092639cf7b1c2a10647bb4c6398c6179c6398c6f98de0e4a639cc630bca31c66028a5098c730146318393035e06a463785e314c22964538895b08be144434e86912cd629b2637c1af180a05d4a854c658c9a42c414f8ef298c7301452886810ba211d451680010b2616ec0de851123c61bcc348853718c329245238a4b00ea293261ed0b3215212347994c27a4820f949bb4c259ad60a4e6f484191bc5033e14980ce98475c346b54bdf896a113a3d6c7ad17bd16e694092e50da612d42dc4c0789de1b4a5ffc001295e30145ff8b6501ae0a745144bff8d02039406c829d072628725dfc21d040642b25a8c2011bb117f610c909c858336cc6f58da9052e0b043bd87770eca48ec2fe4ad79bd637646d48b511ba1248e58c80751639237646e8de7043245ea46ec21d04363762468cdb31bd2233c6bb48c59dca45f45e290dc853b231414e829b1de51f9e87791a7178a3bba3b1d0ef053a46a2000c0010fce1d8a000c7e7205e00046e08213222d210613291a69007080482847e7980a000447487e7108241a4401900d2942419ca58906301c61a04468906490071f9c42080011006419c10d90509083301400088e9042207e442090ad215e52c485480e30d0242ac468c41314c12106000820d042245ec401c00103ee54023f3c0010fce366c10c90508fcf0004107820d1bb10fa646e820f03f236a2000c3e9000237043b1c8e90e7b03847e0442d81c63702000c3e911d2000432b80e11f3209947f740018e7a1a0460283e911d200042168d9a80031cf40008681180a23a4216c0e116c9000639e8c0507d237946f48deb0ec635dc153842d05861dec3bb92270e6223440008003018d1d8e1f488e901ae36323acd4f31dd51cf61f488e901ca038c6c646579b3609946f4464d85420a9c76646398bee1cf21f4c067170e0fa442083150eb2195c31c9129205e44b4897912b07aa00ac2c3864d10061c8c4a280711782014c4918ed88c73195c033876315ae41a483390650bee15ec2d083d51a1a1ff439687e715fa2f044918ec7054e10b431c4ad780ce00ac13291a3234e0f542c08d0d128a200c5e08723197e2f64491c23312451d663ac88e891b30f4c56b484187d2092c5df902f225a44bc42088d8977f30141f4867d00ce08cc4ff4bb5a34641a4015807107960f443d5919c973f2bf4150926087d323a45df8681170e02641f49129205e44b48978651173e092c05f8a61008e2ebe2099126973f44bc894865111b10fa64748bbf0d022e1c04c8c0507d225ac05f804717a92d961c98a5087d3092c5b283e923562ebc83543e9849630144748bbf0d022ffc5da8baf0f56468c77883e9173d2ffe76382a714512ebe6028587175d2f8e06b8fa896cb30144748bbf0d0225ae528875781ae0e4a0edcac903b61d5a3b1d1ab04ca41aa3accbf50eaf2ff418a826512d5076e12587570cd2092c3ab80d90eb23bcc835829f058600ac0ed88c68eb32bf43b1872d0eb21ddc43d8b651d8d1d5e8d5906915fa00ac3ab88c6977f2efc56480d917ea2f566028b8701322f8c831906b1d8e41440168bfe97832f548064bbf849625ac5648bb5224e44b4897864f17812ed66028bb5177d3016334865d23552ffe02982a7058e1dec390806d027a49a478f4bfd81ca3fba5fac0e51f812f8e18a826522fa0bd49348f7a97b33b641328ef097ab422c13290ae90233bac76c8ef31dd206d40ed881097a7092c3258bbf178303945da8fc0977f00ac8ce91270b0e4b0a5dac58b175f00ac96146fda25e1bf489248f58b4e23d211fc66b053e531c161823f29892eb62a981e497570f9492249498ce2252256bc02d0afe32fca0c8d0c8923104c24847ed95fa1fb456b464d8c9a32da058c57b083202c25d3c597272d2e7e2168a66973b584455d4b9b987e31341d08c34972f0de45f74369947a28741b48a2e8c1b1834b5a4b8b8212135c95d4b8594ea)) (q (ReplayFast.packedGroup 6 0x1a743428b1f2c0611d40858b191636269458e4ccda25a37048959127162b15ec1e9802d128908f6930823c9457301440180010cfa28ac5918b371996144434e8691000a042c94887d50e92100454281a31096280c58a8a2512f5332e4018870980b200c60288971996169c64bcc710a221a5c34d8c970c1632c46434ccb8002193c4b5cb23166e144434e869116660e4c08584d103464cdc0ad8a848927144434e869109262cca44bc803180a332c0ba889712d5332e60285e10b76200c340847502ea2c6458d8b1d0a221a743488075163d30164018cc910e2193c2d3948e8c9f3014327912c9993200c66341db91d2076c3404319a25a161c897868101b202fc76c824b063253ca663c1750d1533169619064998703847f74cab998640ba5c0cb81040a080c6f3464f8c9e44ba5a8c0e11f5117f684585fd1b51200e4018b51195636a4845909d043628848564cab96a217f48454b51900632ac103c20704062d42103cdc1040e445a401c80321164034106909c9007330c401902e998707ec0fc911683fb0fa40fe902e996f0154b334cb1822e2282655c03f194756842884c99840e45f263fcc790e0631d25d7cbbb17571c145dc4b6b987e1c0c6214b65807e5682249c9ff166e042c29784d102de47bc2494a6d924e2c0252bcb230e0a2c82246c48d1ef9189e27996fd253a189a331c0610cc528ee2c9861c945728ac8d3864f235128ae32a86612355249e3828afe8c13169c322864111b618245b5861c90d342ac87682ad234915e69939710888b11142bc478b888a466c2bcc3d51bc511161e783d11bcd085e10a904105be3c7a10ac2dd05ea3d7a012caef0049084e10990671b36087c8284213842e084c10a8de6864358c419e89be842f45ec10b8dd8856f3a5c72582ad1ca902d605891a3016a3a520b5d06b1d8e0adc830413182d63ea205ac415233902c6afa841708263a3a000c001016a02c409885350de61b6c288912d18e232642ce832122561984530938314b24914893841307a610648948dc101c6399a190c9271a750aa636d8aef1a7504c605881ad000202d405885350de61b6c8968c710cf22bbc69d912907322ebc43440b1816215e435b80b5225a000446d813122561984288869d149a0aa469b85af24da2e1c0678a2b192d0aa64ad811502123d3a098c0b1000215e42d3926d170e329405880010b4e49b45c380cf008a19042b680b5218219142bc8d2f1a6231c42f382232116144434e86c90d8e4f14893878b29b60aa422280d724e6034489284cd072604c41c340b182ea02c2149c1b11f8102c62bc80b5225a0004433851112d644ac3428321147627d4aee95a123b60a4c733803f224e02c476c4a3b800202d42bc8867064244b44b5912b0a221a7434d864b0d6e31c451580cf0c164b949de924114ad28ae0fb857b12aa491c860824b23ba202c40085c90b860f2c2d193c52116449c11083d31b810c864b5912b0a221a745c38c870b66422ca50832092d7169c2f18c87192d02c66e0808f016115e605a912d000232ac2bc896a8ccf0324a528a3a8af328aca8586610cce44ac89485a70af211049368a6c92d7000405a8cab170e44b4a85896b24d929b611194da83fb07f46e0496b8b4e1d7e330912a885b577428843218c9644b45c388e9205e486ca9485870496449c0da875f0e2e1fac30f86170826154c8948679225617141e9842c8527535406e908b0416370205ac96b0e5e0a4c05a8c7f14a10a4e05a896b035b11f434240b592d61cbc2888001016a21d40d6829313fe325c64385b30422568401f88dc852702d44b5872f0a2206b4000869d14e2328c5b28a6d0d2219140d48ffd12b6298452c845f2cd506b64b5872f2a1602d64b5851100021a1465586b70d3a06b464b81752c0611d4ae494e7016a5774ad0803f13ea2efc1908293149102d64b5868508ea1cbc00088e9042202d4b2680d91755325e64b8510835b05d40fb8c710a2232ac34d80010d3a1adc4b586850d22219c50e89d108ea57240d6860b29ce4b949de8a5512aa295e08a8a4905d231ca52ac8e913f7038c11641ad88a21cbc06780e301b21f9c0d6891f07a627ec52b966b14a932ae0ba9512993b1cbc3f386c31189007637991e3003a0922638c1bd03822e1a4b5c00112d631c46528c8498e3327400085a70c8249b43038b87019e1bcc1118535194631c41c94ca394a2327e3828a4e98e331c4072876f145125ae64e85110002169c8eb86450c8249b423783bf0c12033c3b7896b0891327600085a7193a327c6518ca58b4e1f04b5380cf0022321a651c17500022e1c4338c86993f05d457785a70bde1f3ca894c9d8bc605d457780010b4e32745c380cf037a088ca89853525de1bcc63887f923c5327600086791932089c4aa82fe993332140004c97970e0a3c7d14c878382182c0cb4a2b9ee628aa642cb870c1622ea641c5a724d931ee009800b01152dde0528b7698e3255406b82d8842308440fc820520cd08468068211215931be855841321512ffe76681f91d8d2f661b68379156d1dbe3348673234515e62c985788e5f19a433791a6816b0c545c3872f0ede539c65d857f17822e4405a4bab84962d767f68fa9254a3af25aad19b1dd64a9485449f988be46624aac27b24351dbe831826523391cbe420906686871b0c90943219d26) (q (ReplayFast.packedGroup 6 0x124c2f38367016b06a40009245016a271463a83071599031600e8007004a08c42ea956b071a078c067800103ee04ec32781e7018904ee2ea926c818b0d9c0678d2d225a370488b8e671db20314936912e818b023c02a82b529e617dc3b38a9b0e461ccc21986f9196e24cc06284e10276463ca07401d83c623a4012800703ee00741138d11010e1cbc1c980e703ca1a1413d82a9053e3bbc7788ee51dda168c361857b1b562162154d245016a2f2200ec007003a08c2058c5370c1a1bca00ec1e3019e0aa46418007004a078c474839305520b6406f83190926033c63881f70762153c16487790fbe00746f48b9f2355007618a81cb0b260d0c058924529560c342eb86dd00390d0e30d85510c3d0c66249912d1cce44a420b8c7e861b52ac37942d98552078c00380cf01da0c34327800703c6033c15480ed061a07dc16c81e7876231942a782c70ef61d940f38057154e161216cced905b244ba186c5a7242211bc65742d9856a1eb2154c1750049079e7788d7705b23bca0f2c1f7225a445c8958ed903ca1b0c2bd80570ede44ba0f2c0cf03ee44b488b912b1db2168c361857b00ae170c3fe872d03ce0c2c186910d0c8e006416841e3804a23f40038231004a173c0128007112e0e4c06b8593008a124c63881f7295e057c923824b03ca44b489490c109223b642fc839907722a5c0f1912e83cb0b243bd87770eca48ec468805503ca0eac2a990f129ae3bc20f1c53705521bca0f0c2a10e362bf20edc13d1ef502de26c81e2804b00040038025016e23a423281db044e1cbc2888c410d3a313c920810b18e6020c08a41db804a02dc23280cf18e2001c0ed864f0e5e182c2d385df03c108f629180a30c8d076e01280b708ca001c1188c4111d2033c63885d50bce491405a8c2508fe109448b85110d3a321c0cb8c4f0bea2d2489387ed233d02de638800703b602dc11e864f0e5e089c2ea85df170e182c08b8571190d08f605b802501aa038439e8ebd053e2eea05bc0b70926036444b94af02be2eaa0f0c1170ae2065a05bc1db000e00941188229295e078406c80b683c3310462985e70f5630dc22f9199169252f462741db804a119205bc15f17750096000800703ee192c05b80cf11d2274401286b70bc6282c33e924503b6039c06e8fc104f607848d38ef112fa46720f0c26b16b9076e666831903c2037c65d824b05921dec400922d0e42076c65b83fb047a466c2d1857b0b8508f6b448fec83b7379c6f185a30afe170a012c0b711d2192c000800703ee0094113868501ce03741f381db04f62d74290826b015a08f48d34025800e009411841e186320d0c5aa82c900661dec3bc87210e52078465b83d3234e5a6477741e183c2379a1a1cc2304d602b48d38ef1233a0a7c49e43199d263a546b58b151d1d009605b88e9000e2744067864b18e207dc92283190cf211d451680a5068618e406f83b10a9e0c54164877b0eca213c012454f84d6153c8d5872d0542511a1d8cc7d0e360ec231cc007016e27444749245063219e45168343019e11d4052864b18e207dc63282c70ef61d942a78315004b192c0fb8511119200946ac89dd26ca2b5c02a8afd0b0b0eac8d5454f8762308c1358afd23550ec66b58afd1d2d0d0e8968e67224e10645b5431993a223a492280b516d509ee7498e951c0652642bd8b90847b1b0c62141dba25a445c8958e670686449a05bc64b000e07dc4e883b10496076c13d9245016e1a1406c80e302be33343f3823d03c34a946bb40b7800e27441d881db248a09ec125864b03ee178c11383190cf2078406b8fc105921dec3bc8765245a1f7c05b8fef00aa192c2a782970755153e875893121d90eaea7581e4816f37a46d98de3016e17e42c284130c3107861d881db04f6001c2f183190cf2089c4e892450496192c63881f702be061428880250de614dc9b28491118a0b243bd87770eca48ec468805503ca07842a78553061a0eac8b14491a25a370476c90c12252449c3f787a312610c6634080d9047f057ca8341db800e227c1d8824b000e274432581f70f56076c06a80d906320b243bd9227245a1c842488055176a21ec832893120c5076e1d8800713a21eac5c380bd0176092c3258c7103ee06140ed808301c60384340860b0e7a0b243bd92270ba207dc0128aed022a494c4638f9883b727443d5864b03ee076c33c831905921dec9138721092201545da887b1d8e41948318413047d12463af8d9a863344b48178dc12252449c1e8849083b71a0418c81db1bd218e46cd4319a05e0c646e043b1931e001c1d8889f94aa1a121d8cb87076202646388007146a486ca19831503ee195c0ed8bf50d0108f611e87e6913708c400348978452001a31cc5870c9619e45648deb1bc618e40da46578cae3702401d257099634da3b7c2b518051d76015875d10f51d7e0da8de285b3194c5cf400790060b640038c0500021cbc4b5400785b2001c401875f0e5e332a3afc3ef10e2124e3b7893922590b6600388970d0a057444b8cc91006000433e862f199d057e16c94da82bb039c1c94007900630145158cd70ebe1cbc59b889f11360004288869d192e1a4459986ad021634dc4bd811527f23ccc6c18f791ef6124c987815f02ba015456a8027000d1d7e438872f8e5e1d7c8964cd7945630144018cc90c5e00040ba8ccf8a22) (ReplayFast.packedGroup 6 0x21f3c5952dad0f968338e9304ae43ba1e4cb8d061a07ea18cc70313b10c3607082fda0da3e6201dc03b14ae2e3401d82e501aa07ea172c15f175d0a4e655908a83cf057c06b8130807700ec3c180010c520c5457b815f01b21a0c0e3808b8d1617845908b1b08be2c6201dc00103fa19ec0fd86210c52079c18a815f27da00ec35888c12a0e17844a3814d011509ee84590c1055a44ba108d12905fa42aa0fec2112116528489541fb83fa0fa484541e78c520c549f680d503fa0b9480640b1a50220da04ad0b120d607ec8bf40178b26001e13d95228003001c00b80950002193c39784930446164c30e846f0f824d8c0674001812a0a4c00b8001000e02c40f3966f061a07dc11186cd072606a418c86b70d3a001408a810b1ef23dec7a78e151efa17dc2bd826b0b421db41d5cf0d0c2d0c6604a94af03cd0c3600b80b100020c344b541e7816202541498001000e033c0f381f70446088436683930352035c07285790d3a001408a92430216018c7a08f7b178a3aca0f3c095085a033a058c0950526005c0008007037e14442ce81e72cde0c641c9838d0f5a06a40d1838903d60c9c29b80b10de615048f14327800a0454a15810b2d6a3df475982a71e9d0c6600b8871061b001c04a8511056a56820f3c095002e14442ce88c90526001c0df80cf008a57740fb822304420e4c06b87ad12560a742d986450c8253d48f184032b0227741868c7f000a018c48f8c9d140d025600b8007170e0254b37864e812b02544748b870526005c003966f03ce0e4c1c6831901ae0384072892b0bce16b40df8511032e22c436486c70c1e142c286844b0bb205440308a8a83cf001c00b809511d200044b581e7064e084c02d803b245e4d2c6904327aa460c9c1928ce5014e22ec258855b04f5079e1c68292812b23a41498017000e079c04a8319a9da0e4a04ac017000e2e1cb37829311d2144434881bf0b5a475c1c9838d01ae06a40d183670a825794458853709b602520f3c87103ce0b6647e82128527005c00382d90c9e1cbc18c822305250c6600382d90c9e005cb378b86860f03940c942d9802e0004629800708ca144434e8691189e042c94887d50e92100456282d92c76033cb37830703ee088c1108935137a0454b358f4f1ef63df46c18e151ef22d4c20b83d515390c1e000801718a61194288869d189e042c34892910faa1d2416c963b2c32476c6398c4085b358ec47442b5801200fca7f821e853b0a744d54293994a119210fc8dd2256445c10f8dc0802f05d400b413ba9aa0ad407640a793e61c2c69740639b823b6488b912722561b0c3324017802e1a14003806308ea539c06780e501b2580c5c39245008a04ec11085b30c92181c2b5855b022607dc32581bf0a22232437985370d461adc4b982d926d2029c14987e71fd236343328ebc85b307d40308381032a2aac7f3413b800e018c00b868502760ad4067413b802e1a14003806302760ad623a94e68277001c03180170d0a16cc5c3804508ea19242ad81d8802f018c00b80070446321200bc0630cf2001ca6a801711ea03b200bc0630cf2001c2d981bf0276539ca7f94cf002e143c458413b8f822e1a031c67d00c6001c474822319460024a7f406382761a04a5780d901ca11ec23a8a2d0132001c33e80e3159216b40df80630bc62324458850b0a1a14dca8382b505b237d4aa9863718961c0c62342d9849619f40fb868101c62b24325816b10222f4c37e82a71bd50ad64a3926905b207d41e482b485b307dc18a92690cae4edc5ea829280c719f4577868108f628b400385ad037e17bca7f952300c601844a386af0a2235643b088b0856b04d40ca814f064e556a09dc0070cfa1a042d681bf170e088c2c98a2d08f604ec2f742a992fe2db213dc5ad29fe018c33141e78b5a523a0f2c1b11fdd078e91786d2827722c48f189a1032d0316a7f80092d4d00969b488f303e9007606e8684800f001c0fb801d215e422c33480c50d6e009409d90ad0456078c725826b03c9078e47e8230827700940038393003a42bc845866903c6079c06b813a83cf001c00e802503c602d6a728392804b031435b801d215e422c334800703ee00944748e4b04d602d485681e5859215ec0f240b5803a009472588e9018a42bc8458669000e178c2f380b51881009600e8b511136031400e90af211619a400380250076038c2f18c41272231ba09dc1f70275031600e90af211619a400381f7018a23a4725826b03c642b42bd909d0d860b240f2c77b0ef220043ef85c90b860f2c05a94c483c742bc8458e4b04d623a433481f705921de43ef83432606106405a90ab07ca42a2062c1e311fa03120f1c01d018a42bc8458669000e07dc114839301ae04eea57908b210a094c766815f1309031600e90af000e031409d88e91c96119411390ad213a1b0c4e880b5188504ee23280c50276038c342413b818a00ec00e90af211619a400381f7044e17742f2900d1782161c96183b5007242a2062c00704620074857908b0cd2001c0fb802511d2392c232826b0bca0b243bc87df068602d620c924521510096003801d04522f8c00e90af211619a400381f71d9a2f14a579084803b078c4748025000e0074113839301ce1a14397838d010e0d9c0d180b4803b001c0f188e9003a00941c981a32ad608c406280df071a)))) (q (q (ReplayFast.packedGroup 6 0xcca4f803b167208b60fe859904590a861c980db04610a4e7f68ebd1f8253247d4422d83fa09ec01f81d88423094474841fba1de0944749403b82ea00043148001006600ec65d821103f603545c642118066000433a8315007632ec108823128a9084633a827b0cee17fc5c694a9038e08b43458627174e111458c42078a16399a0f4cb6b074255045cd403b800200ec0f481fb807e0ada0f4c001007600cc33b8b7d01d900ee00080330cea08ac01d4137825e5afa04ac24d21d5013e1cd839d139900ee000862906460004019867503fa057c57b4033800200ec0198095200500ce019822b006607f4019808b012a2ce4000803b0382181445083e7009d0256000803b012a09f4055c599249a48fa04ac033045605d401981fd0d06000431483150c9600ec0e0868b095e11d423d926313ea287c04a8b1b16422c6458f8b1d00ce02b426c92a0812b0ec458d404f8b721b32019c03b000200cc8b3827d200619eca5788cd01d900ce09b804f00660e4c01d8d1103ee081c125800124c652c4073842d012a07ea019c207000200ec027813703d2498c055815d296200042c6803b0496498c21681c11a220e4c1c681fb0352068c1b3803309b502aea5883ef085a2ce463f80ab04221054b654207800200ec0f4854e812b025463282c50ef6489c3b28207036a403483594f31d8d081e8548759233d0256817850b1db2449c01881b50e565a5a019c2112d9610540198d11012a0a4c32682c50ef21ca4b4b8bfe83f7399c74b8e4b01562a9c70141e982ea04de02780010b1a00ec30281c1026e07a4a5881fb0bce1754041820708fe037416042078baa52f43589281068907ee02781e9000207eca58803b0506295cb6580ab040e039c17e4207885a084420a8c4083f707a4000858d247200ea0f4c137009e00ec000867b0d6217842f180010c5218140e0814d18f6091209bc04f000200ec0e0861308ca551c31494b1062a04dc2e885e5167a1734041807f03d2544c05a81431d1e39fc5b58b9b07421af435f8c3883d3119400086290e2104de00084650c520c54027868b061a02d4055ce671c9607e471d404f84520a8410381fb0156000401d86050382498c24680010b1a0e4c0d480df034615049728ab9000a013c36784b507da27bc23f404f800216342a08ab916ea4b9422886910d924a0408a85d30b56013c23f87c50a76113c28c9333026e15443828b2d150627f4594897903d21ae22a8cb372cd625ea2a7c58d247112362168b3701e603b40d481a3018225ec4ff8a8502b64a7c3a6927d0802129c081933b16650fee2b88a108543081c0fd822914ad081e00086290076000433d860524c6471c07640ab815607ec1148b38815705d40fd82290d15022e1fd854e807700ec000808b007e02ac2cc81bd040e569c31186cd264e16e41ce94bf0225081e01d8a21011506e62168a2913324d0c5524131866a01b2045c207046202ac045820703ee04c4000803b0b3206f42f385d5072606a40dc824b0c46491441f8005022a0a8423f80df058315048f1928125ca1bc4367850f17bd0a86358842d250244c461e82c1173e12320dcc207007607dc0988001062a154415081b9211644bc6e08e67222e009c68980550ece1c8c036813d2b8e3d3a2a8c08b015600ec1c981a90bce00042cc81bd01521d5c072815f0a8210b4514899915722f5c5e189f7179112368cf848d235d081e000803b0b32022c09880ab037a081c1c9838d0352068c1b384db01be057c53644db8d6210b455c8b78847f1aac65892e48263000401d80ab2ad604c20f1c03f03c5022e0558001007616640de808b047e00fc15b86cd0d2e4f4431185b90ace2842248c03f16fa5aba11fc08b047e09ec1188a5684f72e0413d908a876302b41d8423f8076022c1188001026318a4a2a408b81160b9411f80df02622eba11fc03b0156022c11f84910bce175400086230b3206f4358842d25ca4a048f186cf0de212d4287844718a631644348bae892300ec510808b092108fe04582e500760c5426d823e8a17449c20a91288923081c52b408b8156000401d864b0bc618a433d8925062a546c103808b092244a211fc2a1175d02ae055823f08ca3444285454fa25e195489543fb8cba19bc8d4427b970215420dcc4910cba43cc1288e96815708fc232850b0eae09ec103839301be0fec1d88491059202ac160877b0eca153c858829721e502ae1d88491058e542c160877b0eee1d9491d8c7f0a9e02ac85890f3037201545d6455384a236ca13dc23f04f654d22a8cbbf1b5108fe0ba823e8a9f323c42b449185420b1c3bd876510a209444374207840e17f215bc62912e508fe01d8001047e12440fb85210a9e089c06e8682854309ec15b82510541153e31483150c9602d41d8ce670762392a290c62909b701144134491800218a418a8599124a075c345803f016a399c72582031ad510ce9be89d6816b544c0568b6a807700ec5c68491086602d426d44338bc627ec34143fb88660fea248c03b092202d45c6450d81c61a0a285c15f2a690a8684282a121e512465c6803b0922136e17280d50451124e3148791062912465c680010c520c5411f80d70f2110b621684338cb619cc897442da2520fee32e91a48793178c11541e78d2e2a7a01dc3c9171a00ec0f38a6c807705d401d43e98c52) (ReplayFast.packedGroup 6 0x3ce000803304461b340588b7d00c208f42da81eb0da60e1c27980d1031611fc079423d8066088c00080950116245c34b869d16fa07dc030805d037e07d494091d5147218149b98c4100c62f3c5a4967881630184000839301ae02c40c2d209171902c6030800100660e4c06f82230d9a4c9c1c6818b037e025414986b10d2e4a048ea860312e6111ca9b4011830a004415b40a781aa08845c64063847a449a030c00100c602c44928061014e498c14e82430d06038c109817515ed090e031803329fe004c004800101621f6403040a780c2000403180b1006616cc1e181f080c302c4000926300c62494019892b04f60a745d78a6d2a6a0b642d6858d29fe548c2f680610d5e13cc05340b18002018c05881e9054108ae2a98d6a83d3515400041858c4208aa058c3e9030a018c232800101622ebc14e86050a8200cc0df83e7157207a4972808b1a6e1b4c279815c83d30f9c2a081bf0b5a17b4279808d0c4618147b28b8c830b0e4c1c680b100c600cc000818503d20f9c12141e98a8218146fa81e920062ce41eb8d4b04261b9436f950301ce34842db85b5089a0c940528b77014e146c571424380021504302838d1bea07a40df92e50d9a1b4c37286df096212cc5c141e9837e16b42c69267058218b20c2c03300020a745c68a6d0b320ad40ec416b843e2ce2058c063006600042d980b10cee2c2a058c001006602562d985ff0c81018e0b580b10066018c04a82250a19025600080b100c602541198045056d025603182430162061401980010446178c2f282d124c60c5401985ad0f56025401981bf00022cf42e681e885a305d40584095a0c602548934063848600cc031822100020a8618a832327d902ae0008625006606fc2bb822b0b9a0a82031c001016205ac12183150c9607dc076867b08f608cc92280ab00c50a860f480b51d1d018e031829d03f608f411f86c3114a0a820f4cb9b03d20a8e3818c38854315fc2e485c307a616846f5423d847a3a3a121c3e90161066e74790632336066c893423fa2fe39fc64790dc847b467c64790ea8373162c961419b8062507a0b5c033000202c433a85b30bfe06140df862902ea08aca838323037e16cc0c28b3d0b9a18a418a85ff0cea08ac0ba867702d6552ca00891f16fa52a43ff81c70d86234a0b5d3ed044203b2058c001006624ac13d81bf0162498c14e8baf2a6a0f9c1c6839315720d9c0bc80e5035206e400240b1800200cc495827b047a02c45e8823e81630004019892b04f608f45d7829d04fa18ac125860508ca07dc0df824302d602c42b285ad2cc6022c0438c0105462042058c1bf25ca4a0411580b1262a4cd4112851301d2066c0d84243837e18143158df5058207ac1c0423d800200cc495827b047a54d414e86050542090a151c6fd054e0a8c8cb42a180660e341c981a305260004019892b04f608f4a9a829d071a37d41c9862b0542181421b81bf23c615dc2e6800505a210b4a85832707ad0b462e68487000200cc495827b2a6a0a746fa860501ce08cc2f495e505a2542c1eb86e516ee04540858cd085a3121c0198df5000218141eb86e516ee354c32e8d308543400c14e423d800200cc495827b0542158c3028623047a2e32150c00107ce00cc495839303460e341508b8d0c5a37d40df83e703460a4c160d2e525020d12150c92b037e0e34111822b052707ac1c4427b837e17fc2d988db1b5a15da11fc465047a2e341f39238847b06fc2a081e70b32088c110857701da180c9b983f7264e55e2115d2810d9907f601f805880bf035c24940598c52569a01dcfeb1fda3f6c33686c318ad00ce01d803305fa017c02c82310d9a020c043869d03fa0c340ae41fd807600cc00082fd00b208c4115807f2d0e0374172403380be016417e800107ce00cc2ff87e105420e4c11880e7009e4b9436984e9000a08ac186807f034606a41c6836700765a1c0af8bdb133228a455285270935075e07e82d082bb0ba4631408da502253a02fc05900760004019846500be09dc150405f8076000402f95352006057a02fc2fd0456016601d8001006617fc160808d00be09dc0ae805903c61ab4320415d800200cc01d82c1011a057402f82770b3206f42ff827b2b62476c00894bd25ca001469b844100020c340eb8b37165e25ec50d8b2a80bf0234160803b0066000413b81fd00be538c5c6405f81aa000406c80d7061a22747f681d700be2cac46a84451fd508b68d08de507a646620ebc5ff09e620a4b7e85b1047d057601d80330002295c0ae8599045a09ec01f81d704fa1242116c2770001057652b827703f90236160803b000200cc2ff82fd045a295c0ae81bd0b322494ad894ad00160034008803f02be023497280e908a234dc0d189270735057601d822d14ae0bf411e80670526057418680ef166e06a40d1897b13fe2a1426e810510790a4e01d822d11fa295a11ec2c100020f9c01d82c105fa000401985ff05262e3407694f50c8a190421f85af0d9a1b4c36f86e5096208f21cdcb37150a2cbc4bd89ff0a5213742a1810507750a4e01d822d00020e6c12582fd05060e7407282931fda19bc7e0439d82be0c34580439b807600cc6488000861b0c34339866d225508b617e822d00010d168f1868f23a90c36894866f234108fe11f86cb0d2e32c494042fd800209dc01942c18002)) (q (ReplayFast.packedGroup 6 0x1c0c62542438db2058429583712e4a0f6c3cd874702e64cf412142938e0a26f20ccc12903324daa13ec24b10b648fc3d041b986da1aa436c8633037109ee26894fc84ef583c0c4424383120584253423f8be23e7211ec5bf00e908e64b38ac515822afc20d8aba8427287c4da8be90312302c26b874b259e4bea103c15b253249dc36a41fb8ab24f820b5c3a109a60ef43d841218a6202b41034063823e13840ad853107fe0ef4ae585090df61d54a07403b80c62d0c01d40f382b62cd2031c03b2afe14d40b5853906b207ec112847d263e11cc0908063297a1a7499d8a8100964f34635854726fe2e8c0798383155629e40f140638a620d6410989b91582018c24d42138a62084c11c815b18b626cc5bf8c0884732b1455f891d15750486abf8451157a26d46178c411876056c082811f09c20ef4318812117d22a0450f8189093605cc240822d8df61f6a115d2772781089629a9382840f185421041fb828e00ea0f1c9bd144a304a0b5c03b2afe11cc277928b0a6a4b849c18a49148e05ac52593bf0f7e172c0538a99107e2932053c10326760ba202fc8ab1b861b3201dc35900be00ec0538443035e51d40028a1f0902078c29a8363270e2d8c18a8451015a042c10383a115321f443ea87bb0e9247a40fd9644840f317c60c83ff02c21b64b0b850883f7058450285071841078e02f80a728ea287c002803b06b214d4a48817516c6045460f81fb138e31e4636810b141e18c45fd864517960df44f840a78076017c1ac8c430a6a4c7c9c189bf1872029c6289377271611f423981a518ae312c56392010f8e1d540a1d3991829029e9c18c39263e26fc6218107014e141c62580251349029e62d815b158d00ee02f83590a6a00ec1b1949100de2bac9c38315271617cc2678451000a287c08a931902161a543e887bb26ce029c05689910a0a0584659841d0c2a305a053c701000a042c4e28c1d068205847a6947f04c625da01dc53500be4c7c01d814326ee4e2c23e81a503c61c042988359137a2b1427180a7020a21aa0f1c701188100ee29a931f00be0d6401d852f090214d49c1931f0e02081c4de8b4907b21f2c9a48ac50a0e078a103c53527064c7c1ac8ae7040e084c62d821f82b60584559421389160ba2103c9b326922aea01dc9b50e023104573803b157906e6353958e80bf06e429a931f27062574529947502ea2d8c537810900bd06e60dc835906c614d4a48806f15d64e1c18a85f32716133c228800525de2d8c34a8701040e2964533895b07420ffc4568109068223ec138947c840f1c0453041b9840e14d498f81b9149229344f2935512a106e664981b8840f2b9c0dc41fb938e2b3c5bf8c1e83d3138c08283411b11078e3808c130f6e31220dcc70114a1066e096832e831f058c51e403b80760f7a0c2c7011871048609086a90e961cd43de84350fad034e0ad811f01a500ee35f803a82d758fc528415d8db20d52079c4bd0d5a47f2069c4d70f9a041c3fa40a7814e26f2058d65d239d02ae1a08ac6814f0d0462b409d82b62aca04ac37306e22a82045c55b287501a653e83731619018e5608373181d01864d4837312cd017e5318a5b14d22e144d2403b823e056c297810725a24c12019c14314990096a998bbc80230f54a8b8ad0800300cc008806100020094688803b01aa061201dc2390b6a156402e94ff2a32078c3148464804b00cc008806100ba53fc01294d5000200ec492821314ae0364341403b80660044030805d29fe0094000803b171a084c466862914ad00ee01280110002087c52b862903d100960ba80610726035c019806100220174a7f816b0066018400894d5043e0e4c06f848c802300cc0308001002200940538d1108c900960308025000200ec031805f1719018e31488cc8077004423280610eae01840008185004b018400080250a42009401982230022018406c80d7072600ea012c00100c2004403181750c520c5401280692a0e02d472a88d71ccd01a601980010b66004403181750c520c5431082232a8e4dcca0080aa80c700442328001006601840128223002207dc1c980df0346025435880630b320134a55822300ba06fca6684bb2482139c2e6935907f2034c26085b7013a18042bb4063861a022c1fa830d00c654d463f8207047e1d8c36183d318d10046000803300c201a400880a78c522334053407f8f1608b2012c27d1199004603493950bc608cc019806100ba009403f81f7037e0004314862116fa12bc15b80110dbe1b949208315119a16cc0f588a907ee02c425886832a72002c325847500c654dc2048523031e1bf411f81fb07a62f9c19a89b2816308ac6e0408b9b8236cc6f58c8f1ad501fe0ba8069800200cc03483e7044a1b3411081f700c206fc05380dd01aa021c03f80db0c0a2334688830d0496245c61b92e51fda1b4c27493c3189e066c1d283a3079e3314894406980c2022c6bc8a39006607ac11980b100020f9c0fb81bf04ee2ebc079831d24122e3415780d901ae10b43589361137a30dc55c80692a962bec7cc879103723fa2079c00107ce018401981bf01e62e3406c842d0d62314c61b8ab92cf2552c6208b4913f103ce302923907f60b02045c03300c201741118025016200045d78095011603cc0ae81eb019226f41bb833522ed057611186cd0d3a00940fa8a3902b9) (q (ReplayFast.packedGroup 6 0xb0455a427786c610fc000827702c50b3e4d8874c82c710fc1f7836300025accab4838d034629044ac836713d2058ca8f874d0b960a941678ab105e62e2c52f443f835e55a21f7c3ef007a14fc1b196b3107e09dc00043ef8a7e0d8cb59843f059e55a41c681a306ce000438283ef13c2290c084816325ba0bcc918443f8a7e0a9221bc5cb24fa5c54b1a83d8886b056c9ce940e886728c4089846f0d61085662e821505e20b6c78d442d9eea3d8416d8f688853045c01e893e86df157c2b385750ada1f8a109d5350786214c1b782128843445c361912a883b0a9413bc27706ba0c9220dc1270321103e4ac82c11359102e8f1944a87f713ac8ed85012b421ea20f7c8f303dd0fde3b5824887e71754b32412b80f604aa1f7c9e90e0a27aa1f6c97f02a90fa601d839287bf188c8ea92e52ce90f0e1038ada8777084c192cc290e0230aa18cc6a50d890b3e1b1800510da120c27485370d3a52f499d85cd0de21444a2496390096475428a93cd01ee0b3a14ac04b05290c3618c843285df27fc38289fc854b0bbc1528a7285df1c0c3808a70855f3e5416f8f96853309ac8944243a4462dea103c7030e0a2b7a050d6f923e2028201ec175007907b6b0c8b65029d04be1b08314807b0014010803d0426042c3828ab7025e06a44ce956901920c545ec812506c205fa097c021156e001408a89af128204bc5ec80c8825f00144a0836709a214ac1c6894106ce056c085835906c601bc40c886b0532034617b8efa807b001401e870502c2120429586d906e61c0c0688277021654bc103817f0e7e49f406084ad10561e7c3f986ff07fa4f8c317842908a2112c64040d18e0a134406894931f9a274a068c03d0e0a14ac29f810b06ba1d04a9780010e7e0d8c3c9831505de266201ec70502c2008429f810b06ba1c0c0008adf06c601bc18a803d133a0324980879b0e8e5914566403d86ba00844b682431549008629f812f007a034401041b3885e0a72010c8f1004254f2068c03d01a2221c09780d1007a59dc29f82cd06ba054c12581610a561c1436c93010f2a24543cb879b0f3a18a494b874703662a4c99d41b3907206cc0df81c30a5624344cd848109a2042c948934d0a123cbc7b181770d26103c2fd85a50aad0346097803d01a207b40cc95451425066629b869d297a4b241cc814c81a314fc01e815303da18a40b0812f0a560664aa0835d021606740688b6b053a115411782a3284611ec99580a90d020304a0a8176845f2694a9689ce833300f40cc41ed8a7e00f42328199804204ba0a9c3652c82000203ec19d0ddd00860b284f7033a04a49d6815300fa00841c08198804300841cc882282cb04a40ce929b0a7a0c94aac830c807b05d401e82af025e067c094929b15f208bc01e812f03da02142f882af1a4214fc1ce816527ae22220f6c53f025e00f4157839d15f2067c094929b0eea055c0a785f109d608244cd801503d908beb7b8083276e08bc00a8a8b009228542ac956924910056004801506890b061ae800082cb04bc0cf9568807b04bc27b81290a7a4a14425803d033e5a941608af92ad20eec0cf8129069a212c9428aaf1bbe5c640b2832d0ae50eee2b0899b132a47ea167c6ad26b50abe097819f140509de1ae82138e0a0aba0f1d1d92409051631e863b032d04be0f1812f04ee0b3c29f814504260e94418953c842718a4149883f020a0eec4188c09181e3bdc10943bb97c22f9c5f6816106ba316c5f442cf825e0e8c0538277133e21140f1853f135205141e193010f2a18a425b86ad0d561e5c31782930cfa26d494b930d13661b1c4498a99137109de1ef812f03c614fc13b953d2a8a051445c862908a21a0440283bb053a18ec5b5845f0546564c2ed8065059e007c9ae8100877714fc22a8b6a84ef14fc09783df03c61abc1dd81450c520a4c13b4145828a0d941b0800087774cecb1c83ba84ef0fa4607827711710fa608284dd0a560fa477b8c0b02c24bec45c835d29261d0c3489297272a0f6458d83d1067a4a4a1f4c4810a56302461781610db24bec45c873f0e861e7c94b840b07b10eee25783bb06c90f7e09783a30d5e0f0e29f812f0746029c0f189a902c20d7400083650c520a4c4d983bb166226e21ddc62905264ceca5e869f25fd0a4e2f09602825f05d40f140d188ea0344264812f142d0346068929b1411078e1e1870503c60f0c14987050a7e119435781350a7a304c45c83df0776117c61b92d7077e13cc9a043df8a564bec39f882b117214fc5d783710db21194588845d0dfe28e4256971d14ad0f6e23783f285270a4c1e1cfdd07861c1406483db10620aba1edcfdd07861c1406481a3111d0f0e7ee8705019226644d793010f2a1e5c317863706324a5c4e580d12bca270441f800502162a644e243bb8e0a31021d8c91d13650a569228294874b1c0c5f943a38e0626fa0b5c45302d50e766638b38802f088c00b432183ee0c82168c26b05a10bbe36c9724842b0bbc10a421d843a23621cdcc2724890e3e1358b5e87130014560437d80761e3a1a2c843022103ae27080ea864f00ec5444325825a207a186c77113bd0bf6244893a8417082c4a24149807a0522172c53d19790b662618cb485a3288c4c442c18d5a4cca15bc20b179900a61058028856b4f944a541dd83ba0e3a157c70318590a861b8815c853b) (ReplayFast.packedGroup 6 0xa9205bc16703d2058ca0581cf05a61b9c375803b1b1602dc15c8b032d720a941f393350c5a12f4261860082cf013c03786e70dd61b8c007816711fe0ebc1158aad25e108ae0b186eb0dce1b8c0b388ff075a18140e1940b039e0b4c0b18315042f268c0b8416782c607a4a0581cf05a601bc01d82170e0e20fc333895d02ce291210bc1cf148603240b3895a83d3073c0df8163062a1b9c375861306b202b401e802103d2032423182171552058445c8963093e1ea4081839f15ba591210bc0ad0a52056cb04874524fa1eec3f9841f0a860e7c26792b883d3058c37381bf2816073c16986eb007a070c382802100de0d640f483670572040c10b88ef156d085e0108163062a058416696450e7e47043c993a7069e08dc55241e980422f6452e41c3850e58ca0dfc1c300de1b9c01d8359037e07a43828bf70e0231dc5bd8a032ce6214c4e18acb143e126a0f4cc75039e03220dfc1c302c61b9ca05803b06b20c2c16981bf18ea307401e802110622b340f489c4837f00ec0df82cd042d06fe01d81bf042f1c1460d41bf80761c140b18315064606fc5e341e9824a0dac47b849e8387298401d870514bd06fe15d827c803f00ec963401b856a500c81e400f80360e644708217001e2434432810b004221fc4c98904801f003c00d8865042e008443f839911c20d3448c81bd03861a741158346801f006c4328217004221fc1cc88e1069a246429f801f001e06fc0e18111014e06c40f48f0306263bf21ccc01b069a246410b853f037a007c00781c30ee2211426e88650222029c010852b10fe06c4a038f031df60d6416e886a869b1c0c10b4347893e040c200835907ad09f611b90bc83d3006c422886504fa07a448c427d8036219400f800f022221144a0933b1219085e13e803b0a6a0d341a381bd0386085610a8216869b00ec0de8535038631741a3d31f2c7109f600d891084bb07040de84231711006e12e806f02c60c540de801b28de09f212ec17502c60c540e081bd0ade09720e9d45503a60114067432b81064e4c167c1a902c607440418015022e2a2c0fa85590e250a561369022802b013c0098014833f0aec11b937310be571c7b290c51b5e554449b90c8822f08c461882288227013c28883e70a6a13bcb6c40b7833e1c1438181cf14ea013c0b1812910e60d345218315139208dc94284f701920b3491a90d106664ed44ff404f816e15b42b885750ace157c0278113022e250c0ba82948227013c1958294809f044c1958113009e1012089c56d0ae215d42b3855f022e0b3c3ee404f809e57ec0894295816e246a027c295009e0b3e0ba8346809f0a5408984710a6a1f3c5a084f115f2044c238804f01824d9c4238867120e243c4818881253e041c1674347816e551a14ac55f0ace02dc2ba85710ada0a5408b83470657044c29a8b62852b0a54089893f0a6a2d8c48b42958ada15c42ba85670abe14fc08b8295007a21d205bc40f016e0fbc1cc8571297a0caa207c3ef016e0a521f7c11308e655fa05bc11308ea55fc05b43c7886e1d3205bc7f915f20f1c1f7817512262204433837b023e02da1f7c3ef02ea244a1f7c3ef02ea211a1f7c3c702261fe457c853b2ab205d4440886711c60dec09280b7816e241a1e3c90b02ea240a1b7c3cf1be10cae1b7856d0ae215d42b3855f08510aae861908d05563b6a14ac56d0ae215d42b3855f14210a0e1418710851b2e941bd8ab2851304b42e0423f867e2c82109c35d1821081e1b0835b1479029605286b3025a13ac29b8483040e49bc2d981eb0b5a0fec6a582130da200ec1ce421380761a74373867d1671081e275812d0d661594103832f2b8605542758537010a4e22052c6b30aca158c103812d09d6120c052896104260cbc11f9601256613345ad83c710c615a42b384eb0a6e120c9f6825d174e1ea424e86df021a29da11fcd390629084e359926f03d627cc69c832a814b029429b9531014a158c494848309d604b493792b30a6e28cc1fd40a582c613ac241812d040e14dc31480a507f60a240f5823f0d3a0a34b0092b32712595c9c58464814b081c09684eb0a6e120c0528283052a1ea410995f2852b029431486b30ad2159c103812d09d614dc241869d051a58042669389078e04348de428d82c60a52052c62902c6081c29b828d047e1a7436f80a5052b14e4232423f825a13ac29b8483093e1ea414a8213991a5802052c4eb090604b454680a50d6615a42b39601099a148c9c483c701464bda103c12d0a6e043a0d9c1b30545073e29f8163039e05d41f7806f133a0a9401e896109d604b49da839d172608fa0e7c163062a14fc1f7835900de073c0ba82072ce600f4002811513c204245b08f1119b6217c70382711df5073e0ba81630426569c1f786eb0dce23b4002803d28aa073c92395c726e60c8c18a806f0a7e27840848b6f1dfe094478042138c2605d41f7806f06b214fc1039673007a001408a89e1021237ec068c0d11e09081e29f82a5061a0084295810504264b3410343ef8a7e00040ba8163062a14fc20e9673007a1c141c6c35b14850d8e1758f9685830b04130826f1f910b067c982691f3d09de12d90c2821f13ac08795fe82c705d40b141a388a61c6431b84ad27a9058eab481a32d66058c21f83ef06c6103c160816304ee5acc41f800506c60e341b389408583))))) (q (q (q (ReplayFast.packedGroup 6 0x7c288804b0dba4f3417a83ac869b04d4b00404f809e0c520b5c03b1b4a1a84aba4063869e0d34031816b158a2864627416b958a141cb638c49186e31040a38c57162205aa031c36706be313c240928b0a6a55fc4de938308e629444a08c371882312437b806286cf0d7c6278c570a6a4c7c528934913790d7e2999377263e4e0c23989bd023e0d7c62b86a509c6310461b8c490a062eea1afc53327060d5e01d869d297a3694635434f82120d32097c163025d0d366298163062a29c41b082ad00010d2e31582f4868f2bcc1a3824f049a33da1a3cd2f04aa33aa1a2c2691d550a960b1831502ea042415243398672398c1278e508673099c12d90bc864f0c9c133824f1ac90cd63618b3a865739bc12d90c8864f359c12d8dae864b058c18a8001054b0eec1af82a486270344910825e83d307a480b902905c2406212bc257046d0c3e8d1906504ca44a2160c2c11fde3e641328fc0861b2ea4a5143038c16045a027c04f08150be60278a9085eb013c1ef4145809e0512177c04f168d0236027808c85db013c1934197809e065a16cc04f13150536027814c85a3013c97242cf809e0b6215dc04f06890ade0278b3c856b013ca1942af809e49ca131c04f1fad07ae0278aec83a3013cb2c41bf809e34ea0dcc04f276106a6027957c833f013c8f14157809e209208dc04f2501045e02785768047013c0114109835e0fa201ec1a9072604240ba9491007a020c0e88163022e098c09c83150f02055c27584f5000a2c0c0dc81cf03d60c74120811b18621c4c9b988db033e571c9e981be833f058c18a8c891856067c5ee411b846656cc2f4811a83730cac01e4157807a06a4041939310fa0b3a084c03d010607440b181170352055c9d784f7133a587c479870c807b05d413181a9292200f40848b09133a2ce2084c263292200f457f89fd04c652440ba8b3702c60c540dc8b12807b05d4084803d04c652441774109a92205d4157816312c2058c18a836102120002157c263292205d41774157896212fc0ab42ad82ea006a140c28120ce21048954281850209841379146850341e4134903684fb093c6c942638352098c1c9426da28e44ac1398e6e84c707dc0b1895702ea0422099c13306660cf44cf40d181a2098c17a89e284c73f941808f9684bf097c19c82ae84bf3c0c78282dd1df503460688f1484b358c4592424793ea0ccc5174237846e3a2c1758e74846f0b748b8422b89660f720f4c1e921ce0b7486d41e985ee0bac86841c3a04e09b472f41bf8d2a441c8c48dbd18cd012602481bf05be0b4479d41bf8f323942024c43b04a6097c16f8e62803701bc084801b02c60c5442f8036803704240b1804927a6492c00d921d02c60c5442f817882cf0f4c15b40498092058c0849373003600ec18a81670e1e1dcc25081cf000a06fc1929535054a08dc0858f46837f058c08480490036059c387803b00de073c3b98315060626746c78997135a2754aa889c28093058c00d81090092070c05f895323920c5412281be83872c0c4b08b72837f070c2c441798b1206fc16f817882cf059c0f4915b05da464a0f4c16705f20b7c8ba41c3837e0b848a78ead04a244220dfd1111cf6094486b417988763d1a0b3cf8d1ec60b847b7414189ba21aa084c17902ce042400d8163146a4814910868d0dda14dc1a58163062a1c9c86782f9028105e60b3810902c6091c2b58a352409059e084816326de006c0b189da8213006c0b1831502120964084801b02c60c54a3281412ace0b8416f90cf0e4e0d2c934809701361b844ee8ce91a06094c67641098212058c00d83150dd21b840df81c302ce336c0b183150aba05e4442416782c60c540df922515a620540b38f828387058c9128ceb19da3e0a0dfc1bf15a6070c0f48271169a39920f4d11105ba447a0e1c26310ed06fe44589e682f30b7c446416799d6260464d410982c6006c08485372d161bb2084c16305722c0c12040b7a08e41dc17090568037058c37186eb0dce006c30290030502489491f862d15c625348df88608037058c0378109037e05e4373831516f6502c05b86eb0dc600ec0b392052b8628d438a801b064a54d417c82f7046e3c5a0dfc16328160b4c084806f0dce1bac371817902cf058c18a82b900de085c0b3834b098a4bc447f4179850e4514ad3416782c60c5415c821715e23382084c167021207a405b81bf02c61b9c5e8803b0386214c0bc41c38d9a0f9cb84897082f300ec1ac81c282cf058c084945502f104260f480b7037e058c37386eb2816003c01d835902122b9490282d301fe214c0b381c3854a0f0c5d0830c82cf013c64a897109661802084c0b702c60c54373803b02ce2904513823706ae0a1c08482a482cf058c18a81bf0dce1bac05681c302cd07a605b816300de0c54a05803b03d229044ac8a0305a628dc16683351df2442a0f4c06f140606fc0b18315015a1b9c375940b05a607a40e1cb7d050e070c002810b110507a60b18179a8160b4c373816782c60c5415c92db042d042618782b8816f013c0b1806f0dce502c00781cf05a607a40b38005016e16648018b7d050e5154ad3862d1922002c006835719fe08ac01d8163062a0a944f086cd02123d94441839104a205e479682ad1eb108ae30186e70dd61b8c01d816915c609f430084bd045509f6261822b8d9e) (ReplayFast.packedGroup 6 0xe0f781f305a2412c00181ed197207a433580b701ca3e520f4c00303da07bc0f9827f03d232e482782d12096160c168904b0462201c91d88cf1d8a035c7ca423185a24774825400383e60b440548af503de07cc168904b209e32e41188003209a08dc82482570e2e1dfc12142578bee413c2c182b90c320e3c20b9045063602da121c2c9058a07dc10082a720125b4c762423785a2412c2fb858307562d62001c1ef0006413c82486c11972086c305816305721b3459282330492020c5b94003846207cc65c81ef05a2412c0b1904f00760ae435f80c90cf202dc20b8343101a203c38b87e924661dfc38480030592008410c8f952a3a365a118c1f3197207bc1688669209507be0f981ef05a2237c11b823103da07cc0f782f705ba0b4446f91150b0e083401892c2846f19a465c423185ee0b740f781f305a2237c65c827f03d2083411885f90b0e19a430b42318b0e201c405923b244e233ca688ee301aa375a0f7c2dd05ee07bc4b28cb904ca09348ba828321b507be16e82f703da095c13890db064645d20f6c23709e106ee2c78cac834f056c1ac93c10e9a49f496f92992602069c081803b02c6303c608933b2a75069e01d835902c61004608419999fa350416e8d48813b020404e81ed00ee5a8c0b18526813b058c34d869d00ee5a8c0408691033258645b281d910060024a88837f15560274887911905be3d4204ec19b013a091c6ed8203213d027601d81a70216027429784d1158630445f793a724ee54ba04ec3592926027440c41a797da303c19982cd2d3e080c6e7419b93ea1434586848f163d06660b180772d4613dc09c808105a207bc1bf8aab00f2052c0cd81990a0a40c45a7904283330b4416e90971ba6443c8b682010331066e82991851bb65bec84f819980aa1d7203ccb9500f101de04086970d3a4da409686af09ee01dc0cc815480ef04b40b1807729fe0e141984199ab8625fca7f819a823358645b28154811b038457a4081811a04640408199034e4da40c8c191130e5c1a0ccc163033102060b180810333023434e828d070a04540538f088103046404083c91a6e1abc284412b99aa337c16e8cdc810302040468127258203e408c82d10b3a003c37493bd059e19f2040c08d09ee04ac08c800f037608cc04081988377023427b812b001e072c0ccc023001e06645818b66834f046404682d102c6069c2ce81bb0b8e08c443c80c88463003c34e86e912be0b3c69b41bb961e032434e82e91e1e19bc78041a7811a06ec34e81a68377023427b89208233178c04682d102c604640dd9223107e0ba40648f110cd23c020ddc2430d924b04941841a823302340dd93b7011a06ec2f38351046252f408c423183761b1c04681632caa149a08cc1cb1442046407b91e08377179c0dd811506a252f20ddc1630bce0234168825f04f20a14111933b24860ba47888f011c0e3c2c77e8eff0cd206ea0d3c11504bd02360b1803b036213dc0468a01025a1abc1219606811b058c01d81b1099a150404184f705a2003c34e86e90dc21a6c1bf8aab05520fcc064808d151607d42a7855104f208c436385e7055647dc29181a7080e0bf401142ab8bea058c01d81b103ee0b44007851f0c2219144af884d024e0abc168803b02c62ebc155866921f6535c77a45519aaa19a4699454f9aae19a469a454182c600ec0d88a3f0a1313dc007819911521422296c4eb0f524bfc96a4529826a075a278ce3705c239121a6c53d06990b4635d82d0851b025414643019b3236041808de086c73f941b18fce85a3003c01d816306ce1b9c1c8846505a249d499a86cf09e600ec232835909e2304461f8a4f186a31340538b268a4f2aac1c188548a4300ec5f78c110a2a283c4dd45158076293a286c03b1641142e01d8c468a130aa40fa450599f633f4ade900e8a071344af4892e8a03058c57b44f5833a4eb2278c70501910c1e06c830689cb098c0c944e18042084e109800089b7011401f80ec899f1744aeb438da24a3a3412890e886bf15fc1e9820a8487090c91a40898bce5b9c04486cc819303241a7835f0a7e058c1c6801b00010d7e064816306c203241a7853f0002006c064ca5118261b641ae816100c614fc2958021158a1d4c3a08465019226f45bd8a870d225c3c627431586be0c52125c24b2d15074e12581d2899b269c18a4275849609d21a5c34b0629054e125815282c7058c18a44c9849614b2191c24b0645079e12581e6897f092ca6544b384961d6a176c2ed0629129e125923e851f0a3c18a4499849637f2249c24b12e51246125946e891b092c4a342b384960aca244c24b17a10c5e1258316890f092c24c44638496492a22ec24b1ec9114e1258a34888b092c66d4443967e0c52220c24b247910fe12588cc8877092c64841d5849607520e4c24b039110a612593d086fb0df418a44238496571a20fc24b22951076125951a881f092ca93440b849632ea202c24b28a90fbe12593d287d34ffc18a43df84961c4a1eec24b24d10f0e125921a8777092c91543af849648721d6c24b24a10e6612591fe8723188c18a41cb83960c52142c285062909fe13f83148483092c12040bf849602fa122c24b04890d9e315831486cb092c1b240bb81760c5205ec0bd06290d7e36d86df06950bd616886ce82d714cc272803b26761a74a5e85cd02d6)) (q (ReplayFast.packedGroup 6 0x4f045f74121821630d4269869126d216ec2de84ab17720dec40b40858a76042c24583bf010a1abc144937b02920f6a042c52f17de4f043a685cb010a12541cf83da80ef1c14027818902161a4407589bb023e056c0bd863108ae048403b812517dd048622b83ff06c2048203bc033009e01dc1094125824a0de49e088170ea2128c56c418981d6013c38289bb023e00cc5bd8bef0312128c1168c470c62115c9b887c70eaa4f02116c0eb009e1c144dd818909a630d40198b7b17de04945cb864b0a5e042c04286a902b602249e083db14ae1d343a7839f066649f42e5878d265e12520c4c04f0e0a03ac4dd803316f62fbc4098033009e047c38280eb13762dec5f7852f02162a649a68c35073e02141ed8c470c6206163ca8c1081d703ac08fc04f0e0a30fa075c4d7020e056c075874d0e9e49f42e587390f9a24b4179932c81d7056ca0780eb0dee10da075d40f09ae14bc02787f32dbe577a027c535263e192c01981852afe4aa41128473034a08e40c4804f188a26e42638bb6809f061401982252afe11cc32592a9034a08e40538189009e0ec44db404f830a00cc112957f08e6192c95481a5047200ec07580e5022a029c08f818911d2003c4a084d706ce056c37b84370e6e4cb419e804f00d106260c489b512820dec5d9411f807655fc95480e511d22e3430296bb0d36007c18b82e281d700cc0c280a7022a0894954957f0076192c0758493008a0694239823902b65a0c0568189185e30ec4da83610902135c11640eb830a0894019800f01d60734027c53509de00ec1f981130d2e013a075d57f08e6192c27792a9034a08e400785350076044c34886970d3608f4027811f0d5a1b4c2dd80eb163e248c58d40eb81d60cf49a240eb988a03ac619436baafe039495441858066192c007816a80671c04325846500760dac1d689bf030a184c2888691182a00cc1de8c4a8067141c2398ac726ee4e640198d0f0e990616380864b075a26fc232836b0a6a4e0c0c283bd1896141c2398ac726ee151401984b5020e310c2308a9911f61f2c1fe86f4877b1094380864b075a26fc1b584650a6a4e0c6218b690fca4e2c0d28ac7098e2ef21d6c64b0a9211921b5c70114a50c3e239937684df43dc6da83d321f107060de81c10a490986187826f04d2098483a4343881a0f6213bc27707c90ce63578c06846f08dc5904335aa8651fca894325982a2b1c1b58bf28607026405f4215842a3172159c2b3068508e611c8abc847b03240e18975136a26cc11e89b68567182c2ff8524852b0dec181422d823e25041de822d253103ae19e80ea8517182c33e4005800a303a12acaf304aa32a41278ca084ab096c1288d2e838700144dc402f866a00bc12a8325035e058c037828b0002099c12d81c305e23cea13bc8a704a2099c87541cf883609da0e1c26704b642fa017c33500de0ebc01781cf02c6070c159402f82c60c9412a83af052a0f240b1802f075a0b6c19c41c38f5e070a1f2c8a7049e39621d7c335035e00021c9ce5b080e3a4a0e1c163052a070c21d80c90036095419283931cce0f241d7802f85e600ba1d7c39307920fbc1d7898c8727197472f865d049e3a5a1a7c38d083639a214ac325066a09540378b8c838716342cc8255066a0c940b1806f0c4a0a540648655082e070a12ac335035e095430283e702c605d4b5d4255866a01bc12a42a5a07e33c40014255854a0002108d0ed042244a20e1cb450386096c12a8e42864b0c940708335855a0e4a192cb7d02c60ab40ba8335039e0d3c084832507ce000421d926307c90c960ba8109055a0c9219ad26302c6109c0ba82ad091a0e4c07287ff09122a2c0f8841f295210841048334884f058c0ba82ad07ce10ec08480c900020f960b1839301ca071c32d867307c910860e3866d295109f6154826104fa365220dc267049e395a1f2c83b04aa40ea18fc31f0d6900de01b8d8e852b0f9414a825b04aa38fa20bc8db0875092e01d853504950f267298e65049e39fa195c4170792099c12d832b0d8642fa20bc421105a0944a4b90ee87930f24732824f1ca50f261e486c3080f093c73743c98d86396a14ac2951cb50f1e253800b2d0d092e12586f28757074c5c640419122178423684f3253a0104257961a871f11c45a0438982b60f1ca0742df8ac60b7a15bc6f1056e144216fc56b05bd0dfe54c8b57116d068635d81a0802b003c00a407d807a01f21afc20512910d0ea5985248663197c6474321805a0d7a17cc19d05f107ce0e081f2863714cc1c4413b827659ba15dc00f057503ae22d80ea86072a54b2f42fd89de00ec00f851126220ade36d82b685bf0adc167c19f0de50b16ad2934c8557133c32442a991d63652145c0cf08464fb2138c50f2c4d072e0e588e684df09bc8a1425984e20a2c12c8d94851709941348d9a84e3372c6d082611bd109be137903484b309bc6e042579d5209a47364241889a112c25a8426846f00844fa41799e8a094470c4049809210a4005846307de1b9c1d7969d02f101261208613046e118c1f7859d075e0122120c42900160902121ca530042315211bc6e70852002c12084630b1108c6085954283e7169c18141ed97de008451741e9881603ba0b8c32104b102de21f80ec800707cc15c8003016e07bc2ae800303e60ae405b832302e102de569828b28c9) (q (ReplayFast.packedGroup 6 0x1b6cae180eb00760194018954314fe1ea2018c03b2a7a00c4a89406582c6010c00a802305a21bb436d95c301d600eca9e951302c21194007835900ca02a44bb88052a86067c2758b9880cb00ec0b1846505a21a0457a82ff29c6052c077404382c600eca9e951302c2090c021803b2a260d6429b8ae92a85010e01d81632a260084121846505a2005476a8023001e1bb496486db03a2570c65c8043033e16ac2d685a90ba21a2c11f878703ba052418640438076058ca89802108ca0b4400a86ed0db6003c96481d1186a008cae182430d4a16ec2c885dd0d1608fc7dd95430f520234186806b1b3237841758dce802b008c1688163001e00ec1ac86e90dc20194054827f00862bc4a8984652a7a058400a853d0486472c4bb82632a86125c95981eb012a19e4308851f060d025629e8af100860b44007868123ee0be42a3401582c600eca9e951302c21194011806515e202a437086e924461a4408182d1001e0d6405d96b916d614c40bb8743252e00544028681012a550c98c929118a902560f591f7070a02540cc40158046019405d96b902c600eca9e846515e2010c13f86e10dd20b44072844308ea11ec15d80f7002a1a2cac48c8b2811005601180152446058c2e882290146581c0fa40a3896e130c0c38151012a2152032c02301561b84168851b0a2e1ba405196b901f2058c01d951308ca2daca9e824300421b6435280cd0bca30d40328c471036541a066c02301561b84168851b0a2e1ba405196b90076058c121951300421a945b5853108ca2bd42c78691020616ec11f80ad019a04d4aa18699092e07cc0dd847b0d0102ae011922305a2058c57a80ab0a7a131426196070a7a534c1c1819881571b84374858f1bee2774b28852280631a5426a94928047008c1688163001e00ec23295132a7a058401885dd0ba217940cf86ed16d614dcaa1807982160d6457480aa8063008c01d81632a7a544c15c82cb0d1601e4090808d02e200c40828ca71e9a550c10784a129620c0203cc0230076058c34595132a7a05840c482b905960d6424f95430216170427c9205001a0edc5b58079067e02ae62d8c3880f3042c3c28f6b074230e2018c03b0486008411f87848047058c011858f0d121a8c90280fd00620b2c01d835900f206c4a89953d011a041478280a585ae02aa046c3a3137501e601188bf0b1e0b4437486890d462b9490280fd001a0064370853d00f20234273849d256617ac9bf83e10d020c7c172408d8bde17c42d380fe80f30b4401186e90d1222fc29e8ae5240a03f400c83f715ea0234344920501fa0b4c45f8229063a078c06b819480631ba442484eb29620552011c58f0d22058c01d85bb13ce544c37486e12a7a058401880230d46550c34380a52caa01e2052c03b00f70d645748242806300ec0b1951305a256bc334825f02c600ec1ac81b10042090c4dd81050682138c78e83190b0e2074410927d0e7605bc09f8031041e4b0a011c48305a2058c007884909d6029429e81010252028c08792b302aa008c03d83ea814b13ac03c812d160a02941f5815480f32aac1c180788147472c05140ff8a7a148c2b185ab141a1022051c0a315e9023629e801901fe0fdc57a808d065903ae01d812480070e0c08f8aab01d6000c16e907083130ae40eb8529025a04820c2c1292c45054e1238a2f03be2872048c1b11f7e3f8c7138faf1f4e17e4048815282f70c2c19b82cd07062aac8a94153852e260a092c1b106c603ac0f78fa0824300ec0d880d0823f0e0c5558a64821b02f40e540eb85ee0b8415240a38146483a056c03b2a7a0d640568703011102b601d835917de4c0416683050f2d02260108ac717e60c94477408581921c1402f8a4e80ef13dc1f9405f809e1c14019804b0d3a3134348805f137624b43ea87490a5e4bec608405f8e0a013c019807715860594027870500bd012e02787050066012c5bd805f97de304404487948097013c3828077158602b402582d109c1012e0278705006601dc5618911015a012c626810d1376135c083811f0a62021408a8c1102c21b6407581251736017c7c340eb8902106420882c48097120c27494bd0a6e4cec075804b076a048416885210dda0d340cf41218a220c54378410d8e0a013c4dd80ad023e02144888077158600cc2458107021a13cc090812507220d9c17a412589e614f428881150a42334c7c486af026a0f8c3654121820e120429886130a220d6460881610db205dc39f87430f3e4a5c1a1410d8e0a013c4dd81070916047c61a8b9b06fe19a433081151eaa370c7a940ad809e1c140a98c10811318cc5dc408588a201dc02787051586192c019811f08c2115c61a8c4725ae143c28e89ed08061bb416888292d7501de3828077009e00cc6268085188e18c40448a87030a2fba044c04f006601dc62689111376022401980eb297a4bfc99d40858066013c03b8c4d297a4cec0258085015a0ed4075c537297a2e8c6d286af0a4102b60278085137600cc03b8c4d1222022608f95df0a624cec081869d09d24b3421a8359015a14442e6834a810b00cc325804f00ee3134a5e933b009624440868085011211bc22c8433055e1822042c04f00ee31340198537297a1a7429685910d9901de027803301d6047c38289bb03121a4434d810b00ee311c0428c3508c22a643e591c10242) (ReplayFast.packedGroup 6 0x1a944b44023807601840b1953d2a2619f431786850486008423d84750d4a2dac61a8c47277e1f0c41996431771003600a800d04460312006c0150b260184033800d0d464d9434381630076544c00c953d02c201a40328383155602246c8802280cb00ec0b1953d2a860064a89832f026a01ec032400d80ce0054030828502c6000c01d83590d3254f400681f7010201e404982cb2b862c1404680a50121024e0308163070a0ca203cc015001e0be403c408182c600340fb800f2d46020417c8163011200eca9e951302f6069c563408980760e945f74081802a0a140b18003007601e40588090801b00ec29b95130d220054b5388a307f600340b8808d24420414ada80ac80cf0204033806102c600eca8980192a8654f40b0806900f70584297803b06b205cc574873f0e8631545638793252e1b641b9839502b101a601d954300f6544a033c06100d20204032c16300760d64a8980192a86019c240852f158e305462a8a0508021b641b9817f00ca1cfa034c069010300542c9800f0a6e58cc3768b8f0ba2067a034c06102c600ec1218067802a071401d8359066901860ba8364803300ec01f8066802b047c0b1803b010a047c00c801505a2000c01d868515ea110c07282331f3a0e72011c03b06b231540448a528033047c0b1803e8007000c049808100c209e413f8069004604ec1d340038126020400c800300c209e400a888911ca008a049c0610032000c13c8015010608ca040c06102c600ec00c80030d1501a60308019000609e400a401980c237dc0b1803f003208d401d8359010a544ca838021048654f405181610db21a9415092df105e590c37f8c470c5e0e2a011c06105a2058c01d867d01090066030801916e60454b5c8537090600ec0b181b104f220fc00a8f9d0d1608cc27d80fb02560fda00cc06102c600fc01d806102c606c413c80230626006403082d102c600ec057808480cf08c4a89406190ba0d92021c03b016900fe021803b000600fc042806100420ba4626802100760d641b28c1105a205841498c3f18b630d2030c00305d200ec0428a4d149e292403082930dce59a2030cef7148d00fe033800300760d6401f8b2114fa27d4034852b093625d201fc04300ce000c08a803b06b2020401f80a700c230444d48ab30a560502030c0030086020401d835900c226ec56182bd189901860018043022a00ec0d880671e020d941688f11198202040188359007e021429581730e7e1d0c93e91c10f264a5c3f980d10386259c03084d1269a4f8c36c86d502ba104c3cf80930bf2233c215839681a314ac168835909ba3aec435806b05262aea040c51505d225444f2833d25c628f2033c03b00ce0212021c003107d00fe01f804280cf4e541b280808087010c08081b100ce034434880a7107e3bec780820d0335019e0d882fa8087017c3c480c8807f003c01f81330d5e010c277833900be1e9c22080c911520bb2021c03f23b6000411d80a7297a010c58f8975046e29f429780f30362034c060806701d1010e19e804303623c0410d82191e1e28846bd403f89ee044c26587a703b200fc0a7800303560002089c4f702aa04646df410180860cf411b40f985e23a02008c02b002101de03b824b00ee18143c480f90d365aea07cc03b00ee007c1cc800b09260c5c1eb407786d600ec08487890a7e018c02f92a900ee0da406681a5070501de01d8b8d092600343c481e7240a042429f806300be002c12a80cf075614d4277800f0a721abc089833900ee2dc422e8601019a0cbc0c68168813b0a2c067407d88161a0203bc3f3023501be01d8535059d00f623c83b48007000c1568076800700f40018165033a064201ec03d09ee003c037807700fa06a407c810080df000c03784f70d5e4da4096832f0b5a540ca7f869d07d901de00183650139012e5558369004207b41b68c10800701bc1568b7b09ee003c01d822b266a1b3498a86ab00ee2e3c8e2804b0192055c289807d0005012e0258c9e823f0ab41b2407782aa288416982b880df00f403b806f09bd006e00d808480ef00ec042406f89ee047c041806f0d8e08cc02484f5010101be08f86ab0d5e471403b800f0d9a179c2ef81b9033e23fc037851301f21bb427f82d1050e181410b406f8d9a003c08f86ab03724e540648083275e01bc35791c5098612f449a8121070e2aac1a98669117904863758600823f020cb7384f70d9e0d44a5e811f00de0d9427a809c823f25fc27b9361275a02040248a8a821f163c0df4103820637bc8d883d32369040e0818ded07aa46ca081c3d106dd03fe1338d6e81fb09a41398d6681ef44b48d38659235503be1c98899118503ae07580ef04ce096c7d640ef97e23f02075cbe51c4903361c681cf069d02ae0f4867e81472ee41b88c10812b042452081750e0a290a03cc03b0486010c1a084e30d220d642dd81c500f2041418487d3063101e601d95128087254401089ba8063087c0c789e4802b008c081816300760d64a89953d02c2010c00a850f0a6e550c5b58ae90076544c0b0846518aa2b1c36c8373284201e42818181053a030440440158086058c01d953d2a26058400a802302060b441ac86ed0dae00c462a8ac70a560dcc200817f0e7e12a4032c4ad024647043c9882b0f3e06041aa86ff08620ac2018c1630086005401182d10dda)))) (q (q (ReplayFast.packedGroup 6 0x83c2804039a15e00b4100917c805b000c896802723561974001802b1de2009c8d594f30e5a1ddc89682a7058d00a610d917c804f000c0e08027215e16cc014802d0b26000c0378000805b000c0148027215e44b40158011234e014c188802d01da033c9b18473000100b6001803f00563bc4008895501ca43c48d1829b0ce22eea014c003004e42bc29280112cdd009e0018fef000600a42d3802b1de244b414f8057002200b40728e95019e023c30580270e3a1cc406384250c85009e0018039005200b407288e90b263a540738de9004e44b4101802b1de2015c036917d027a0f7c7bd4039800600b40728e9501ce37a4013912d040600ac778808f11d200a414f8057002200e465f806d079604e451d810d22fa04f47bd82bf0eee06dc07a811080731c8c3be82be805b000c89691a30ce6000c01f802b1de244b414f8011177500a6001802b1de244b414f91a70aaa168c10287690e5a1fac3bb802d019e14947f780e101ca37a48d1802907aa19c47bd85c505860fbc033402d80063fbc00191a7005a37a4896802b1de2039c1af91a2805b000c896802b1de215543b38723040a0a7c7f7802d1d2a23a4b508167079649148ce402d800600ac77885550ed21fac10285a3053e03948d180290ce20f547bd8aa30b8a41a42be95cf235900ae0018039000644b400891a30ce60322008c043005a00ac00894ff29f219fa01cc0df1fdd00b60018069000600ac02e8ef100a200e46f48049233a00b4008864b23460f4489680ed01e2000429f81af034a123402a821922f901560388a7d0e4a1c8c3e4877d08ce030c161404980aa1a140018bfd009101560218049008e164402d4049800600e401580110086012402a91a680b700d41dc4055ada603b2024c0030b7600ac00880491de2535433f4049807203040764039800600e40738fee807300e4015805b002253fc33f40398056016c00894f88057000c857802b1bd2330c00190af005637a401c919d2962469c89682050b46004432588e90776531c0324039800642bc01c8003234e00ac6f48011225a08140248ef101aa036c06e8e95019e02ac8d1841502c62c6a024c003040a15fc2d1864b0aaa1da43f585c5079e01ca01cc003215e00ac6f4864b007241a4896852511d207e406a8ef109920a7ca7b81b48073000c02190af005637a4008912d0072330c74a4039800610740b191a3082a000c8be8201163500ae0018c99000600440158039079601248ce8055234e0f54039406197fa23a202ac043006a370a024c00307a201ca015c003005a00ac8ce91db20d100e600180550022192c03887250fd600e48d3832103fe082c8ce90690afa0134ad091ac8073000c02a80710e461df439287c90022192c02191a3000214fc23480390736164c8ce84151d2a12fca57912d21e20a5c16140398006000401f8043006a0044834917d05ee46b42c780610b362c6201ac00326ee0002008c00303ee00d483488e90022469c2f185dd0bca010c9cb91a3233a162c01c80491bd20f4402980d71de232fc38f87a50752122c030c00322fa41fc6e68b4a80a7000c7f74049800600d40244011800600d44748cc300060184778803511d2149404c912d1bd200441e191ab043a467402380be8023000c0308ef100a600d483481f7002201ce03491a280c3000c01a806111d1010e0018068806b000c0398043006a033c0e4806901d901ce0018043006a033c896864b0442089c85791a712de3bc420580dd0cfd010e001912d0c96010c6f48221044e42bc8d392a500cb3bc406d8fee8087000c0e6810d006a3a5489681f70c960b243bd88010e4245f402191a70bca088c92290af0002467465b847d07a2468a021c06500e60d042e44035806a000c021806988fa0002021c0430d09019e2be91ac8087000c2f287ab233a45f411190af083a37a489681f70c9607848d586792346000422983d1021210f424389b32c2a076a01ac003006a52bc878912d03ee192c164877b0e42010c2f2822704461eac6f490af22fa467414b8055005a04c4b124043800644b432581f705921dec3908801006a073402291a7008637a403285c900e60d048be406580060f2c1e983b52339010e0018cc2806b000c89681c103ee192c834852511d2026403391a70b0201949618039005600d48ce8de91ef6038c0418087056a035407083b3026e485402140658006019c8d3852511d2026489684c9017e01946f480471de20f0c8ce821d2355019e001852511d20264834912d03ee192c2ee85e5272e46742c5803925860f740018f7b007e000421e88f905d1019600188e90a4a036403e406181ae3fba024ccc311d1010e00181e5007f000c1d7403b80060fbc01d8323171900ee37286df07de00ec00183dd0132570201dc00324c60d1a017c0030a6e2774571827519f1008e529835d1829006e00182c08033000c00040158006065a006c511000700ec00d800d005e00fc00a800d05a22fe42118049094200bc202803b16d6550c011940105460e8400c8002804700ec00a800d05a22fe42118049094200bcaa18b7d18aa1a5400c80431c3d000e00a82d117f2108c5be800302f23d4a006c06102c600fc006868508ea008c030803b02c619f4317868508f62dac0328c55189610bc61c4065807654f40d9803b1586142caef8c350db2) (q (ReplayFast.packedGroup 6 0x45f64107800226d2081c001133d04060008a3c81f7000452740f98002292206ec00112a1035e000838481ab00041c040cd80022e92059c001176502860008bb680e7000450e402388e200742a284b500461122034c06900e6147428c91d30b2611c49c681bd0a720a442f7822709b603b424c82ec80e711c498b844880d311c400e80650a96035ca7180a280cb11c400e8680805b040407d8065049a012200ec00108e2007433a802d048201a40c5838480d314d4000801d0cea11c42a284b5088e1474258802d048214e45c1850701ae0a3406686ba805b15342a584b511950076000801d0a0e0e1200ec471003a11ac9bb95fd0052040c00085070519009619383d301e9007600e81fd01060c8c35d401d88e20354070854d04e2152a00ac32700aa014c024833100d1002635d800d0d3a002408a864b011e00545b282270442282c00e80e700020ba47878eaf1e024a9477e40158d76003c05880150bc6068404e82aa802b000435d80a3011e0094014800f0162003434e80090d361a4402081d9001600b400a85bb00320ba4630835d181a303c1178c0a802b027433e82090b660052016c53501ba0922004c00100e6010427b86bb001a1a6c34b94d9011e58640ec8009115204640f8812d030a00b4025801902a602cc0b680f880e7003c35d85e3013a0532013c47b0bc213cc0078a6b0526188431282ef07820fc41fc40258d760a4a011c50f0a3a01ca00fc0010046007c563824308fa009a00fc001003e048c5de80c30046114452980250c6a315c23e847b024200a408d852b09b21fdc1e640258002007c0918bbd0186294c0ad802308a20094090847908fa00a462b87fb0f8e1d54242402582b614ac21c817d094a12ac9fd85428047000400f8123177a008c0908243158e060c22a811a8047000400f8025024614d40118ac7034a2b9c7f08c570c8a1ed40144023800214d400f8123177a294c0ad84850e9a172c9c09377270626fc62880290f66046a00fc001004611cc0898a53024a2b1c0ad9381137e046c050874d0b9610dc49686d70d22007a050c0010285008e0008113020e294c09080850032008c014811b27c61fcc3dc8ef701420e840b686910211044e0008c510002044c4df8a7b14a630541ae8018822700040838125158e2ef4529837b151e0c3c09041078002049c2288125158e2ef4529938126ee26fc628810709ae14bc1bd940f268610d408d874d0b96044a093c1270052048422f811a824f008c1128084824b000428382428047008c3e78120804714fc00c80010045048e0008c4a8243000462a411b8002310a082c7cf0051013e00080268053000402789b30a9200a2027c001181200045238161005224041ae804f18664fe4574869118720bf402f8c36809f0004523810500520d5c9c58c2f1872069429884e3068221ac55d40298002013c15180850002291c08d8be700522aec5d88001239a1d3496f927d06ea24045358c3309fa302208dc001010a013c52380291576056c4808b9d14d630cc08d89b3281e041ca108c2e82370004523804f010a2404535827b18662dec3489493181102c623a86bb01621a02027c00118690106000804f010a01044ba823714fa27d459088950d1629ac58f810b16363bdc4c98b192b72046a020c04f073a000402789f5164222540908b1b010a29ac0208b1f078a2c62090c001009e5374000804f164208dc53e89f5163a4d443f891c1023a2bda027c0010a6a013c98f8974809f00040908535024629f40278b2308fa4e345929377163e0cec58641238002051c5738026809f00040278121800227d208fc05700a60f4403c402180022ee40108a1c80530004014411b80022c1a016c12d024e0b52015c02d0056001a089c41502da4d32084d5f100190216000808480ff11fc06f844e800304240004003800601fa075c00301d50276001809c81df000c077411180060702086c0030565040600182a881f7000c13e40f78006084207ac00304ed03ce001832a8083000c02040f18006096206ec00305bd036e00182b681a7000c24940cd80060332068c00304c1033e00183e8818f000c14040c58006074a060c00304d902d6001825c8167000c21640b180060512057c003051d02b600185cc8157000c05940a580060b9a051c003019d025600181c68127000c46440918006057a047c00311d10236001964a8113000c10a40878006529a041c003171902060018e9280fb000c747407b800643aa03cc003224d01ce00186f280e3000c8d2406d800644ba034c0031bd5019e001906280cb000c6cd40618006149202ec0032341016e001912a80af000c8944055800635aa029c0031b81014600190ec8093000c6d9403f84ce09ac003403981fa372a016c003005a0a64748402d84e6095a015d14304ce3aa2000c003000200ac09780948057000c000835b02c500a661a8021148d009e01980c8802f032404280770065004e559835d13c900460198062800f000c00381f7002200b485740118006004c0158ef1225a009c8d582a7002200fc5dd40138006001c89680272356197c07b91a304460182003c00300563bc4896802723560a9c0088007234e03dc0148b00800f000c8968039000600ac778912d004e46ac15380111a9e35442d681f1000e540c00b80130ab637a48348525048a) (ReplayFast.packedGroup 6 0x11f434088050c0e1922005c47d00061aec1be81ad001a1a0436d810e800f017c06440058002017c064843d00be0004064801d0016001c0898377000a324c09040058002001400e812907122b9c08c40078016000402f80c9000e049c3548377000a18dc37f883524fe0474573813c800f017c0648001000a18dc0038013005218fc64981088027017c06487cf0001001e000805f000e0322005c00100be032400e8103020e046c003c00511660412002c6d706fa000e009800b000a163401880b5002e188433d80150bca1744014811701b602b4344803b1156006400180ab04ce001c16d82f11c21006620e8088802b00140058031002a107401140158016005c00087cf004e06ac0028c932bfa19ec009938d09f200a4020803101da005404f83990119005600180f5064e01ac0e183a1020d001e7428e8307a235a2002c00b004e001407280e1002a2e9c023859711aa12ec26083c10922004c0034015804e0014070800301ca002c1fa8029002a093c00c92631b720f3c1ea8db68033000c00a824f07ea00a4931910522060f446dd401587ea00a400c801b002a371a00dc3cf07aa371200cc3f5003200a2002c00b00460004112802900020084001801b08fa050c922800501dd006e010800b2006006c07740218002002c01380e72afe007c19180f28037000c014924520060092002c005079e03d200cd1411b920f4489e400b80260064018808f004e00a4922800b0036008420e802e80370f3c1e9802b01ce006c0014031804e0384017c13b000500b6009854b0001009e00092ef2552013a002c003004e001412d8db8804f0174753825b220900669c180008017002c00c803f00f10086060803f068a020200dc03901fa03fa00cc00b007e09cc89f40138a6a0002005ce6b1d4a09a403e40059d4635b475383f500c9000600580850036009c006802d0176000432381a10d02039405240018036009c0058085001a00b400280bb017a0444058869d05264f140148691012602a40008019015e178c50588af2c9a038c06c804b01aa139413780310026008407c810100e6048c1a481a2805b11142318060804f021400c813b0d75002e042801b004e002400680a3011e075406985e3001602741224027810a006c05a8a6b001200641b08023004e293407c9241078e00a41d080f48003021400086bb003613cc01484f709d200641b0812f01f6293477b80f88003006c274808509ee00343648685025e045404984b9003204ec00480e501b2064c00080d71e1100861ae810b027e4a448f794e0800b021400d800f14d60064526835d0009006e098801906ba04ca00ad13b07a64502008c47d0191001e0cf8498800700540038003008e165caa58491017e0a0c04b809b002212240cf802e8023005400380032a9600d400a80070006006c5d34003803200840038489000614fc010801501ca4aa40084003800600840038b4109da13bc2f44021800e0054010804500b1008600a801908fa001c034802924c6047c016809500420f441268066803711dc00c4007807a032402180290036001c00a803700924914335811e8087006c0214049800e015c0688253295e0142021d385003100f600d8681002a00f41e18060807b00f400d8015008627441dd404380065004207403d8036001c00a8029006e0114922811f04a60c0c0108048806f00a400a80f101a200f41ea87ab018d006e0218015009a039400380c90c2a006c05f8b73020e02fc04c803680370054022801a809b152400c403d81e2001c05c811e804301ec1e88050802b006400a847d019201dc0194015816e00a40108015000e01c4015811f07a209ac03e4021802a023c026859f004200f400c40218042005404783bb0146001c076840b00da03242f2814080430054922808e802b016c0418015248a0054014805b004203bc02980cb07a6015200ac0630029008600a802100c711e400c4021802a016c01080df01d5008602d80150cf6020c2cc802101165aea010c05b002a19ec074808315c2024403181a50041018e07480150cf6016c041859908765aec301807700fe04ac04184232765015602a82510091005603184b300b603dc04380b70052047c06281f7002a0f44065c07d04a201ea062c05b018a020a05bc0cb0a6a0062043c05b17f2020a031c05b01062fe4001405b816e051402d8605003214fc23c80292d76400c2cb808700a619bc031414580b6010c0a1c0ed08161a0a065d383003101a63e7801880b71634302843f01da19ecb5d405380a601a402d407180a609ac02a406d80e219ac328806c80e3015c32980708173034413283d100cd01a61e9807880070fd4001802880cb0f4c01440238646020a00ec0650c7a0074238838f096a02e200ec023003a0182011c535004606f400e8471001a0df42ce82d88047008c0658069008a02fa034c02300d2007423881418cfe102c051400180020a32008c0010021004e00080128097000402540178002005a018c0010061017e000805e80670004019413f8002304209ec001157904ee0008206814f0004053413780022c5a09ac001120904ce000951282630004a9e412f80020ba2096c001121104ae00081b08253000461d412780022fa2092c0011881048e0008a4a82430004622411b800226da08cc001157d044e0008bea8213))) (q (ReplayFast.packedGroup 3 0x1a040644005800a048a004c0051499001e06e8005800e00046498007000a0d7400d40058002003c002800d0012002c0fd806f0b3a0052002c0a9000a008c00f897702c2006a011c7890001001600280a0804302cc00280f8803b002c064401b82020014066400380060bb200cc00b0d09005e535816a802b000c067400980060022006c00d0017000c35d40058002017c00280c9003a04b40054005800a0002009c479005100160018425000a032435d801306f90016019805f000a1abc2778015019211f421e88b5271a4ddc95b8029268e1b4c34885bb00ea0c6c0e180c30529005600a805f0249005609a800a8027) (q (ReplayFast.packedGroup 2 0xe0108139001e0004005957f002e002423980130006001405389a4800704dc001400b8066000e0008003002200b2001c0190006003400e800a8007007400c8593037a000400880150005002e04780e500150036006810c8033000400880188007000c06440198032032200ac8050191003633a80c88017) (ReplayFast.packedGroup 0 0x40018549000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35450 : (runProg 6 (evenMask 217) (s35450,get4 s35450 0) p35450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h32 h63 h64 h72 h78 h87 h88 h90 h92 h93 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R Z7389 u16 16),(R u1 Z3 1)⟩,⟨Z994,(R Z5085 u78 78),Z994,Z994⟩,⟨Z1913,Z5694,Z1913,Z1913⟩,⟨(R u113 Z2712 113),Z6887,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z181,(R Z4216 u32 32),Z7486,Z181⟩,⟨Z1130,Z5202,Z1130,Z1130⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5847,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6993 u92 92),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z455,(R Z4554 u32 32),Z7612,Z455⟩,⟨(R u26 Z1327 26),(R Z5336 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2306 45),Z6334,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R (R Z7176 u16 16) u88 88),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4956 u32 32),(R Z7739 u92 92),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z5485 u102 102),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2526 49),(R Z6754 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3564,Z7268,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z7417,(R u65 Z32 65)⟩,⟨Z1018,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1018,Z1018⟩,⟨Z1967,(R Z5735 u93 93),Z1967,Z1967⟩,⟨(R u126 Z2762 126),(R Z6917 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4300,(R Z7525 u92 92),(R u65 Z233 65)⟩,⟨Z1155,(R (R Z5225 u32 32) u87 87),Z1155,Z1155⟩,⟨Z2206,(R Z6054 u88 88),Z2206,Z2206⟩,⟨(R u126 Z2989 126),Z7014,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4600,(R (R Z7649 u88 88) u92 92),(R u43 Z522 43)⟩,⟨Z1400,(R Z5377 u32 32),Z1400,Z1400⟩,⟨(R u109 Z2327 109),Z6440,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3353,Z7194,Z3353,Z3353⟩⟩,⟨⟨Z810,Z4996,Z7782,Z810⟩,⟨Z1742,(R Z5528 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z6789,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,(R Z7305 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4068 u87 87),Z7435,(R u65 Z65 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5143 u78 78) u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2032,(R (R Z5764 u32 32) u102 102),Z2032,Z2032⟩,⟨(R (R Z2835 u87 87) u127 127),Z6942,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z300,(R (R Z4382 u32 32) u87 87),(R Z7569 u88 88),Z300⟩,⟨(R Z1223 u32 32),(R Z5271 u32 32),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2235 107),(R Z6169 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3067,Z7069,Z3067,Z3067⟩⟩,⟨⟨(R Z587 u16 16),Z4700,(R Z7673 u88 88),(R Z587 u16 16)⟩,⟨(R u26 Z1429 26),(R Z5427 u87 87),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u64 Z2449 64),Z6504,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3452,Z7218,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5025,Z7849,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R Z5554 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,(R Z6820 u88 88),Z2648,Z2648⟩,⟨Z3683,(R (R Z7334 u16 16) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4146 u78 78) u93 93),Z7453,(R u65 Z128 65)⟩,⟨Z1106,(R (R Z5168 u78 78) u102 102),Z1106,Z1106⟩,⟨Z2061,Z5802,Z2061,Z2061⟩,⟨(R u64 Z2851 64),Z6969,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4474 u32 32),(R Z7592 u92 92),(R u72 Z390 72)⟩,⟨(R u26 Z1311 26),Z5315,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2251 43),(R Z6261 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3191 126),Z7125,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4922,Z7698,(R u45 Z628 45)⟩,⟨(R u26 Z1536 26),(R Z5459 u93 93),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2510 113),Z6716,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7240,Z3498,Z3498⟩⟩,⟨⟨Z957,(R Z5061 u78 78),Z957,Z957⟩,⟨Z1866,(R (R Z5653 u32 32) u93 93),Z1866,Z1866⟩,⟨Z2671,(R Z6846 u92 92),Z2671,Z2671⟩,⟨Z3724,(R (R Z7357 u16 16) u92 92),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,Z7400,(R u65 Z19 65)⟩,⟨Z998,(R (R Z5092 u32 32) u78 78),Z998,Z998⟩,⟨(R Z1939 u102 102),(R (R Z5708 u32 32) u93 93),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),Z6902,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z187,Z4236,(R (R Z7502 u88 88) u92 92),Z187⟩,⟨Z1140,(R Z5208 u87 87),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5863,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z6998 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4562 u32 32),Z7628,(R u26 Z475 26)⟩,⟨(R u26 Z1333 26),Z5358,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6342,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u64 (R (R Z3290 u32 32) u62 62) 64),(R Z7180 u16 16),(R u64 (R (R Z3290 u32 32) u62 62) 64),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩⟩,⟨⟨Z756,Z4961,(R Z7752 u92 92),Z756⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),Z5494,(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2530 49),(R Z6766 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,Z7279,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7421,(R u1 Z37 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5111 u78 78) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1999,(R Z5743 u93 93),Z1999,Z1999⟩,⟨(R u126 Z2775 126),(R Z6923 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z247,(R Z4328 u93 93),Z7532,Z247⟩,⟨Z1159,(R Z5247 u93 93),Z1159,Z1159⟩,⟨(R u43 Z2218 43),Z6066,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7023,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4624 u102 102),(R Z7654 u88 88),(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),Z5385,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,Z7199,Z3373,Z3373⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z5002 u32 32) u93 93),Z7788,(R u72 Z820 72)⟩,⟨Z1755,(R (R Z5535 u87 87) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6797,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,(R Z7311 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,Z7439,(R u65 Z69 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5149 u32 32) u78 78) u102 102),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2044,(R Z5770 u32 32),Z2044,Z2044⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6949 u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4390 u87 87) u102 102),(R Z7573 u88 88),(R u72 Z328 72)⟩,⟨(R (R Z1227 u8 8) u32 32),Z5280,(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u107 Z2239 107),Z6182,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3092,(R Z7083 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z593,(R Z4906 u78 78),(R Z7679 u88 88),Z593⟩,⟨Z1475,Z5445,Z1475,Z1475⟩,⟨(R Z2484 u128 128),(R Z6540 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3458,Z7225,Z3458,Z3458⟩⟩,⟨⟨Z906,Z5037,Z906,Z906⟩,⟨Z1833,(R (R Z5562 u87 87) u102 102),Z1833,Z1833⟩,⟨Z2653,(R Z6824 u88 88),Z2653,Z2653⟩,⟨Z3696,(R (R Z7339 u16 16) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4160 u78 78) u102 102),Z7457,Z156⟩,⟨Z1110,(R Z5175 u78 78),Z1110,Z1110⟩,⟨(R Z2075 u8 8),Z5811,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R u64 Z2855 64),(R Z6974 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4496,Z7597,(R (R u72 Z400 72) u88 88)⟩,⟨(R u26 Z1315 26),(R Z5319 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2271 107),Z6300,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3203 126),Z7137,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4931,Z7705,(R (R Z665 u78 78) u93 93)⟩,⟨Z1583,(R (R Z5465 u32 32) u102 102),Z1583,Z1583⟩,⟨(R u113 Z2514 113),(R Z6721 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R Z7249 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z970,(R Z5068 u78 78),Z970,Z970⟩,⟨Z1877,(R (R Z5664 u32 32) u102 102),Z1877,Z1877⟩,⟨Z2675,Z6852,Z2675,Z2675⟩,⟨Z3738,(R Z7363 u16 16),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,Z7405,(R u65 Z23 65)⟩,⟨Z1002,(R Z5096 u78 78),Z1002,Z1002⟩,⟨Z1953,(R (R Z5712 u32 32) u93 93),Z1953,Z1953⟩,⟨Z2731,Z6906,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z4256,(R Z7507 u88 88),(R u1 Z200 1)⟩,⟨(R Z1144 u88 88),Z5213,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨Z2946,Z7003,Z2946,Z2946⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4570 u32 32),(R Z7639 u88 88),(R (R Z506 u78 78) u90 90)⟩,⟨Z1369,(R Z5367 u93 93),Z1369,Z1369⟩,⟨(R u109 Z2316 109),(R Z6364 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3322,(R Z7184 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z767,(R (R Z4968 u87 87) u93 93),(R Z7763 u92 92),Z767⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5500,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2551 113),Z6779,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3583,(R Z7294 u16 16),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R Z7426 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5129 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2012,(R Z5754 u32 32),Z2012,Z2012⟩,⟨(R u63 Z2795 63),Z6932,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z269 u8 8),Z4348,Z7536,(R Z269 u8 8)⟩,⟨Z1164,Z5255,Z1164,Z1164⟩,⟨(R u107 Z2226 107),Z6094,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R Z7043 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4656,(R Z7658 u88 88),(R u107 Z554 107)⟩,⟨(R Z1411 u92 92),Z5403,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2338 45),(R Z6460 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,(R Z7205 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z826 u78 78),(R Z5009 u93 93),Z7797,(R Z826 u78 78)⟩,⟨(R Z1778 u102 102),(R (R Z5542 u32 32) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3654,(R Z7323 u16 16),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,(R Z4124 u78 78),(R Z7444 u92 92),Z88⟩,⟨Z1098,(R (R Z5153 u32 32) u78 78),Z1098,Z1098⟩,⟨Z2049,(R Z5776 u32 32),Z2049,Z2049⟩,⟨Z2843,Z6960,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z335 72),(R Z4398 u87 87),(R Z7578 u92 92),(R u72 Z335 72)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5293,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2243 43),Z6200,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3102 u92 92),Z7092,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z613,(R (R Z4911 u32 32) u78 78),(R Z7688 u92 92),Z613⟩,⟨Z1488,Z5449,Z1488,Z1488⟩,⟨(R u49 Z2491 49),Z6588,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3464,(R Z7230 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z928,Z5043,Z928,Z928⟩,⟨Z1850,(R Z5568 u87 87),Z1850,Z1850⟩,⟨Z2661,Z6830,Z2661,Z2661⟩,⟨Z3712,(R Z7344 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4172 u78 78),Z7466,(R Z164 u8 8)⟩,⟨Z1114,(R Z5183 u78 78),Z1114,Z1114⟩,⟨Z2083,(R Z5824 u102 102),Z2083,Z2083⟩,⟨Z2859,(R Z6978 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z4514 u32 32) u93 93),Z7601,(R (R u72 Z404 72) u88 88)⟩,⟨(R u26 Z1319 26),Z5324,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2275 107),Z6308,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 Z3207 126) u128 128),Z7141,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4937,Z7725,(R Z693 u16 16)⟩,⟨(R u63 Z1587 63),(R Z5469 u32 32),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2518 113),Z6734,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3525,(R Z7254 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5074 u78 78) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1884,(R Z5668 u32 32),Z1884,Z1884⟩,⟨Z2679,Z6858,Z2679,Z2679⟩,⟨Z3758,(R Z7367 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7413 u92 92),(R u65 Z28 65)⟩,⟨Z1006,(R (R Z5103 u78 78) u87 87),Z1006,Z1006⟩,⟨Z1962,(R Z5722 u93 93),Z1962,Z1962⟩,⟨Z2757,Z6910,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z226 65),Z4296,Z7516,(R u65 Z226 65)⟩,⟨Z1150,Z5218,Z1150,Z1150⟩,⟨Z2201,(R Z6038 u16 16),Z2201,Z2201⟩,⟨(R u126 Z2978 126),Z7007,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4578 u32 32),(R (R Z7644 u88 88) u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨Z1383,(R Z5373 u32 32),Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z6408,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z7190 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z775,(R Z4975 u87 87),Z7776,Z775⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5523 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6783 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3594,(R Z7298 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3935 u32 32),(R Z7430 u88 88),(R u1 Z45 1)⟩,⟨Z1063,(R Z5134 u78 78),Z1063,Z1063⟩,⟨(R Z2020 u47 47),(R Z5758 u32 32),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2810,(R Z6936 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R Z273 u8 8),(R Z4374 u87 87),Z7554,(R Z273 u8 8)⟩,⟨Z1174,(R Z5265 u93 93),Z1174,Z1174⟩,⟨(R u107 Z2230 107),(R Z6121 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3056,(R Z7055 u16 16),Z3056,Z3056⟩⟩,⟨⟨Z565,Z4678,(R Z7665 u88 88),Z565⟩,⟨Z1421,Z5409,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6480 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3434,Z7212,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5015 u32 32),Z7810,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1782 u102 102),(R (R Z5546 u32 32) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2626,Z6812,Z2626,Z2626⟩,⟨Z3672,(R Z7329 u16 16),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4134 u78 78) u87 87),(R Z7448 u92 92),(R u65 Z115 65)⟩,⟨Z1102,(R Z5161 u78 78),Z1102,Z1102⟩,⟨Z2054,(R Z5789 u102 102),Z2054,Z2054⟩,⟨Z2847,Z6964,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z383 72),(R Z4406 u87 87),Z7585,(R u72 Z383 72)⟩,⟨(R Z1306 u93 93),Z5300,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2247 43),(R (R Z6246 u16 16) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7109 u88 88),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4916 u78 78),(R Z7692 u92 92),(R Z617 u92 92)⟩,⟨Z1519,(R Z5455 u93 93),Z1519,Z1519⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R Z7235 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z933 u90 90),Z5051,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1859,(R Z5574 u87 87),Z1859,Z1859⟩,⟨Z2665,(R Z6839 u92 92),Z2665,Z2665⟩,⟨Z3718,(R Z7351 u16 16),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4200 u87 87),Z7479,(R u72 Z173 72)⟩,⟨Z1126,Z5196,Z1126,Z1126⟩,⟨(R u72 Z2093 72),(R Z5832 u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2872,Z6984,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z437 65),(R Z4528 u93 93),Z7607,(R u65 Z437 65)⟩,⟨(R u26 Z1323 26),(R Z5331 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2294,Z6316,Z2294,Z2294⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7167,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4947,(R Z7734 u92 92),(R Z697 u16 16)⟩,⟨(R u63 Z1591 63),Z5477,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2522,Z6742,Z2522,Z2522⟩,⟨Z3546,Z7260,Z3546,Z3546⟩⟩,⟨⟨Z990,(R (R Z5080 u78 78) u102 102),Z990,Z990⟩,⟨Z1888,(R Z5683 u102 102),Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z6870,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3763,(R Z7380 u16 16),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R Z7392 u16 16),(R u1 Z4 1)⟩,⟨Z995,(R (R Z5088 u78 78) u87 87),Z995,Z995⟩,⟨(R u109 Z1930 109),Z5698,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6892,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4220,(R Z7489 u88 88),(R u72 Z184 72)⟩,⟨Z1131,Z5203,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5853,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6994 u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z459,(R Z4556 u32 32),Z7613,Z459⟩,⟨(R u26 Z1328 26),(R Z5337 u87 87),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u45 Z2307 45),Z6336,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z7177 u16 16),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4957,(R Z7743 u92 92),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1621 u93 93) u127 127),Z5489,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u49 Z2527 49),Z6755,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,Z7269,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,Z7418,(R u65 Z34 65)⟩,⟨Z1019,(R (R Z5108 u78 78) u87 87),Z1019,Z1019⟩,⟨Z1969,(R Z5738 u93 93),Z1969,Z1969⟩,⟨(R u126 Z2769 126),(R Z6919 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4322,(R Z7526 u92 92),(R u65 Z237 65)⟩,⟨Z1156,(R Z5230 u87 87),Z1156,Z1156⟩,⟨(R u43 Z2212 43),(R Z6056 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2996 u90 90),Z7016,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u43 Z530 43),Z4604,(R (R Z7650 u88 88) u92 92),(R u43 Z530 43)⟩,⟨Z1401,(R Z5378 u32 32),Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z6444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩⟩,⟨⟨(R u72 Z811 72),Z4997,Z7783,(R u72 Z811 72)⟩,⟨Z1745,(R Z5529 u87 87),Z1745,Z1745⟩,⟨(R u49 Z2579 49),Z6791,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3632,(R Z7307 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,Z7436,(R u65 Z66 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5144 u78 78) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2038,(R (R Z5765 u32 32) u102 102),Z2038,Z2038⟩,⟨(R Z2836 u87 87),Z6943,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z320,(R (R Z4384 u32 32) u87 87),(R Z7570 u88 88),Z320⟩,⟨(R Z1224 u8 8),(R Z5272 u32 32),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u107 Z2236 107),Z6173,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3070 64),(R Z7070 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4712,(R Z7674 u88 88),(R Z588 u16 16)⟩,⟨Z1433,(R Z5428 u87 87),Z1433,Z1433⟩,⟨(R (R Z2457 u16 16) u47 47),Z6518,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3454,Z7219,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5031 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5555 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2650,(R Z6821 u88 88),Z2650,Z2650⟩,⟨Z3684,(R (R Z7336 u16 16) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4148 u78 78) u93 93),Z7454,(R u65 Z130 65)⟩,⟨Z1107,(R (R Z5169 u78 78) u102 102),Z1107,Z1107⟩,⟨Z2063,Z5803,Z2063,Z2063⟩,⟨Z2852,(R Z6971 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z392 72),(R Z4476 u32 32),(R Z7593 u92 92),(R u72 Z392 72)⟩,⟨(R u26 Z1312 26),(R Z5316 u93 93),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2252 43),(R Z6281 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3193 126),Z7126,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4925,Z7701,(R u45 Z634 45)⟩,⟨(R u126 Z1560 126),(R Z5460 u93 93),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u113 Z2511 113),Z6717,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩,⟨⟨Z958,(R (R Z5062 u78 78) u93 93),Z958,Z958⟩,⟨Z1869,(R Z5658 u93 93),Z1869,Z1869⟩,⟨Z2672,Z6849,Z2672,Z2672⟩,⟨Z3733,(R (R Z7358 u16 16) u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7401 u92 92),(R u65 Z20 65)⟩,⟨Z999,(R Z5093 u78 78),Z999,Z999⟩,⟨Z1944,(R (R (R Z5709 u32 32) u93 93) u102 102),Z1944,Z1944⟩,⟨(R u113 Z2720 113),Z6903,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z191,Z4240,(R Z7503 u88 88),Z191⟩,⟨Z1141,Z5210,Z1141,Z1141⟩,⟨Z2155,Z5972,Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R Z6999 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4564 u32 32),(R (R Z7633 u88 88) u92 92),(R u26 Z478 26)⟩,⟨Z1360,Z5359,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z6344,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R Z7181 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4962,(R Z7754 u92 92),Z758⟩,⟨Z1654,Z5495,Z1654,Z1654⟩,⟨(R u49 Z2532 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3574,Z7285,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7423 u88 88),(R u1 Z38 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5112 u78 78) u87 87),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2000,(R Z5744 u93 93),Z2000,Z2000⟩,⟨(R u126 Z2778 126),(R Z6925 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z256,(R Z4330 u32 32),Z7533,Z256⟩,⟨Z1160,(R Z5248 u32 32),Z1160,Z1160⟩,⟨(R u43 Z2223 43),Z6068,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),Z7027,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4632 u102 102),(R Z7655 u88 88),(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),Z5386,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z6456 u88 88) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,Z7200,Z3375,Z3375⟩⟩,⟨⟨(R u72 Z821 72),(R Z5006 u93 93),Z7791,(R u72 Z821 72)⟩,⟨Z1756,(R (R Z5536 u87 87) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z6800,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,(R Z7317 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,Z7440,(R u65 Z70 65)⟩,⟨Z1095,(R (R Z5150 u32 32) u78 78),Z1095,Z1095⟩,⟨Z2046,(R Z5771 u32 32),Z2046,Z2046⟩,⟨Z2840,Z6950,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4392 u87 87) u102 102),(R Z7574 u88 88),(R u72 Z330 72)⟩,⟨Z1254,(R Z5287 u102 102),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z6188 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3099 u128 128),(R Z7085 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z602,(R (R Z4907 u78 78) u87 87),(R Z7680 u88 88),Z602⟩,⟨Z1477,(R Z5446 u102 102),Z1477,Z1477⟩,⟨(R Z2485 u128 128),(R Z6552 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3460,(R Z7227 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z921,Z5038,Z921,Z921⟩,⟨Z1837,(R (R Z5563 u87 87) u102 102),Z1837,Z1837⟩,⟨Z2654,(R Z6825 u88 88),Z2654,Z2654⟩,⟨Z3707,(R (R Z7340 u16 16) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z161,(R Z4164 u78 78),Z7458,Z161⟩,⟨Z1111,(R Z5178 u78 78),Z1111,Z1111⟩,⟨Z2080,(R Z5819 u102 102),Z2080,Z2080⟩,⟨Z2856,(R Z6975 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z401 72),Z4498,Z7598,(R u72 Z401 72)⟩,⟨(R u26 Z1316 26),Z5321,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2272 107),(R Z6302 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3204 126),Z7138,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z676,Z4932,Z7707,Z676⟩,⟨Z1584,(R Z5466 u32 32),Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z6722,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3517,(R Z7250 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z971,(R Z5069 u78 78),Z971,Z971⟩,⟨Z1879,(R Z5665 u32 32),Z1879,Z1879⟩,⟨Z2676,Z6853,Z2676,Z2676⟩,⟨Z3739,(R Z7364 u16 16),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,Z7406,(R u65 Z24 65)⟩,⟨Z1003,(R Z5097 u78 78),Z1003,Z1003⟩,⟨Z1955,(R (R Z5713 u32 32) u93 93),Z1955,Z1955⟩,⟨Z2734,(R Z6907 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),(R Z4258 u87 87),(R Z7509 u88 88),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),(R Z5214 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨(R u26 Z2956 26),Z7004,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4572 u32 32),(R Z7640 u88 88),(R Z507 u78 78)⟩,⟨Z1371,(R Z5368 u93 93),Z1371,Z1371⟩,⟨(R u109 Z2317 109),Z6372,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3326,(R Z7185 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z772,(R (R Z4971 u87 87) u102 102),(R Z7764 u92 92),Z772⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5503,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z6780,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,(R (R Z7295 u16 16) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R Z7427 u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5130 u78 78) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2015,(R Z5755 u32 32),Z2015,Z2015⟩,⟨(R u63 Z2796 63),Z6933,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z270 u8 8),Z4350,Z7537,(R Z270 u8 8)⟩,⟨Z1166,(R (R Z5258 u32 32) u93 93),Z1166,Z1166⟩,⟨(R u107 Z2227 107),(R Z6108 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3045 107),Z7044,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4660,(R Z7662 u88 88),(R u107 Z556 107)⟩,⟨(R u26 Z1415 26),Z5404,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2356 109),(R Z6462 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3388,Z7206,Z3388,Z3388⟩⟩,⟨⟨Z830,(R Z5012 u32 32),Z7798,Z830⟩,⟨(R Z1779 u102 102),(R (R (R Z5543 u32 32) u87 87) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3656,(R Z7325 u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4128 u78 78),(R Z7445 u92 92),(R u1 Z89 1)⟩,⟨Z1099,(R (R Z5154 u32 32) u78 78),Z1099,Z1099⟩,⟨Z2050,(R Z5779 u32 32),Z2050,Z2050⟩,⟨Z2844,(R Z6961 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R Z352 u87 87),(R Z4400 u87 87),Z7579,(R Z352 u87 87)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5295,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2244 43),Z6218,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7098,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4912 u78 78),(R Z7689 u92 92),(R Z614 u92 92)⟩,⟨Z1489,Z5450,Z1489,Z1489⟩,⟨(R u49 Z2495 49),Z6592,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,(R Z7231 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z930 u90 90),Z5044,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1853,(R Z5569 u87 87),Z1853,Z1853⟩,⟨Z2662,Z6831,Z2662,Z2662⟩,⟨Z3713,(R Z7345 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4174 u78 78),Z7472,(R Z166 u8 8)⟩,⟨Z1115,(R Z5184 u78 78),Z1115,Z1115⟩,⟨(R u72 Z2084 72),(R Z5825 u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u64 Z2860 64),(R Z6980 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R Z4516 u32 32) u93 93),Z7602,(R (R u72 Z405 72) u88 88)⟩,⟨(R u26 Z1320 26),(R Z5328 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2276 107),(R Z6310 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u126 Z3208 126) u128 128),Z7142,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4941 u93 93),Z7727,(R Z694 u16 16)⟩,⟨(R u63 Z1588 63),(R Z5470 u32 32),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2519 113),(R Z6736 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,(R Z7255 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z986,(R (R Z5077 u78 78) u93 93),Z986,Z986⟩,⟨Z1885,(R Z5669 u32 32),Z1885,Z1885⟩,⟨Z2680,Z6860,Z2680,Z2680⟩,⟨Z3759,(R Z7368 u16 16),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,Z7414,(R u65 Z29 65)⟩,⟨Z1007,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1007,Z1007⟩,⟨Z1964,(R (R Z5727 u93 93) u102 102),Z1964,Z1964⟩,⟨(R Z2758 u62 62),Z6913,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4297,Z7519,(R u65 Z227 65)⟩,⟨Z1151,Z5219,Z1151,Z1151⟩,⟨Z2202,Z6042,Z2202,Z2202⟩,⟨(R u126 Z2983 126),Z7009,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4580 u32 32),(R (R Z7646 u88 88) u92 92),(R (R Z511 u78 78) u90 90)⟩,⟨Z1385,(R (R Z5374 u32 32) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R Z6410 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,Z7191,Z3339,Z3339⟩⟩,⟨⟨Z776,(R Z4976 u87 87),Z7777,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5525 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z6784,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3595,(R Z7299 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R Z7431 u88 88),(R u65 Z62 65)⟩,⟨Z1064,(R Z5135 u78 78),Z1064,Z1064⟩,⟨(R Z2021 u47 47),(R (R Z5761 u32 32) u102 102),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2816,Z6937,Z2816,Z2816⟩⟩,⟨⟨(R u72 Z276 72),(R Z4376 u87 87),Z7561,(R u72 Z276 72)⟩,⟨Z1205,(R Z5268 u32 32),Z1205,Z1205⟩,⟨(R u107 Z2232 107),(R Z6124 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3059 64),(R (R Z7056 u16 16) u88 88),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z573,Z4680,(R Z7667 u88 88),Z573⟩,⟨Z1423,Z5412,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6484 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3437,(R Z7215 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5016 u32 32),Z7813,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R (R Z5547 u32 32) u87 87),Z1784,Z1784⟩,⟨Z2628,Z6813,Z2628,Z2628⟩,⟨Z3675,(R Z7330 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4136 u78 78) u87 87),(R Z7449 u92 92),(R u65 Z117 65)⟩,⟨Z1103,(R Z5162 u78 78),Z1103,Z1103⟩,⟨Z2055,(R Z5792 u102 102),Z2055,Z2055⟩,⟨(R u64 Z2848 64),Z6966,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u72 Z384 72),(R Z4408 u87 87),Z7586,(R u72 Z384 72)⟩,⟨(R u26 Z1308 26),Z5303,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2248 43),(R (R Z6248 u16 16) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7110 u88 88),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4917 u78 78),(R Z7693 u92 92),(R u45 Z622 45)⟩,⟨(R u26 Z1524 26),(R (R Z5456 u93 93) u102 102),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z7236 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z934 u90 90),(R Z5057 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1861,(R Z5577 u87 87),Z1861,Z1861⟩,⟨Z2666,(R Z6840 u92 92),Z2666,Z2666⟩,⟨Z3719,(R (R Z7353 u16 16) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z175,Z4206,Z7481,Z175⟩,⟨Z1127,(R Z5197 u93 93),Z1127,Z1127⟩,⟨(R u72 Z2094 72),Z5838,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2878,Z6988,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),(R Z4536 u93 93),Z7608,(R u65 Z440 65)⟩,⟨(R u26 Z1324 26),(R Z5333 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2299 45),Z6318,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u63 Z3218 63) 64),(R Z7173 u16 16),(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨Z724,Z4948,(R Z7736 u92 92),Z724⟩,⟨(R u63 Z1592 63),Z5478,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2523 49),(R Z6748 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,Z7261,Z3547,Z3547⟩⟩,⟨⟨Z991,(R Z5082 u78 78),Z991,Z991⟩,⟨Z1889,(R Z5684 u102 102),Z1889,Z1889⟩,⟨(R u49 Z2693 49),Z6871,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3765,(R Z7385 u16 16),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,Z7398,(R u1 Z8 1)⟩,⟨Z996,(R Z5090 u78 78),Z996,Z996⟩,⟨(R u109 Z1931 109),Z5699,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),Z6898,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4228,Z7492,(R u72 Z185 72)⟩,⟨Z1138,Z5204,Z1138,Z1138⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5854,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6995 u92 92),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4558 u32 32) u102 102),Z7618,(R u26 Z471 26)⟩,⟨(R u26 Z1330 26),(R Z5352 u93 93),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u45 Z2310 45),Z6338,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u63 Z3272 63) 64),(R (R Z7178 u16 16) u92 92),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4958 u102 102),(R Z7744 u92 92),(R Z750 u47 47)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),Z5490,(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2528 49),Z6758,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3569,Z7270,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7419,Z35⟩,⟨Z1025,(R (R Z5109 u78 78) u87 87),Z1025,Z1025⟩,⟨Z1996,(R Z5739 u93 93),Z1996,Z1996⟩,⟨(R u126 Z2771 126),(R (R Z6920 u16 16) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4324,(R Z7527 u92 92),(R u65 Z239 65)⟩,⟨Z1157,(R Z5231 u87 87),Z1157,Z1157⟩,⟨(R u43 Z2214 43),(R Z6062 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7018,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u43 Z531 43),Z4608,(R Z7652 u88 88),(R u43 Z531 43)⟩,⟨Z1403,(R Z5379 u32 32),Z1403,Z1403⟩,⟨Z2329,(R Z6450 u88 88),Z2329,Z2329⟩,⟨Z3359,Z7196,Z3359,Z3359⟩⟩,⟨⟨(R u72 Z812 72),Z4998,Z7784,(R u72 Z812 72)⟩,⟨Z1746,(R (R (R Z5532 u32 32) u87 87) u93 93),Z1746,Z1746⟩,⟨(R u49 Z2588 49),(R Z6794 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,(R (R Z7308 u16 16) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4082 u32 32),Z7437,(R u65 Z67 65)⟩,⟨(R Z1091 u87 87),(R (R Z5145 u78 78) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,(R Z5768 u32 32),Z2041,Z2041⟩,⟨(R (R Z2837 u87 87) u127 127),Z6944,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4386 u87 87),(R Z7571 u88 88),(R Z321 u8 8)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z5273 u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3076,Z7071,Z3076,Z3076⟩⟩,⟨⟨(R Z590 u16 16),(R Z4904 u78 78),(R Z7675 u88 88),(R Z590 u16 16)⟩,⟨(R Z1438 u32 32),(R Z5443 u93 93),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R Z2482 u128 128),Z6520,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3455,Z7220,Z3455,Z3455⟩⟩,⟨⟨Z883,(R Z5032 u102 102),Z883,Z883⟩,⟨(R u107 Z1828 107),(R Z5556 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,(R Z6822 u88 88),Z2651,Z2651⟩,⟨Z3686,(R (R Z7337 u16 16) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4150 u32 32) u78 78),Z7455,Z139⟩,⟨Z1108,(R Z5173 u78 78),Z1108,Z1108⟩,⟨Z2066,Z5804,Z2066,Z2066⟩,⟨Z2853,(R (R Z6972 u88 88) u92 92),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z394 72),Z4480,(R Z7594 u92 92),(R u72 Z394 72)⟩,⟨(R u26 Z1313 26),(R Z5317 u32 32),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2269 107),Z6296,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3201 126),(R Z7128 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4926 u93 93),Z7702,(R u109 Z657 109)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5461 u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2512 113),Z6718,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,Z7246,Z3501,Z3501⟩⟩,⟨⟨Z959,(R (R Z5063 u32 32) u78 78),Z959,Z959⟩,⟨Z1875,(R Z5659 u93 93),Z1875,Z1875⟩,⟨Z2673,Z6850,Z2673,Z2673⟩,⟨Z3735,(R (R Z7360 u16 16) u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,Z7402,(R u65 Z21 65)⟩,⟨Z1000,(R (R Z5094 u78 78) u102 102),Z1000,Z1000⟩,⟨Z1949,(R (R Z5710 u32 32) u93 93),Z1949,Z1949⟩,⟨(R u113 Z2725 113),Z6904,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z194,Z4244,(R Z7504 u88 88),Z194⟩,⟨(R Z1142 u88 88),(R Z5211 u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2175,(R Z5984 u88 88),Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z7001,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z489,(R Z4566 u32 32),(R Z7634 u88 88),Z489⟩,⟨Z1362,(R (R Z5363 u32 32) u93 93),Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R Z7182 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z762,Z4963,(R Z7756 u92 92),Z762⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5496,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2549 113),(R Z6770 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,Z7288,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R (R Z7424 u88 88) u92 92),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),(R (R Z5127 u78 78) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2006,(R Z5747 u93 93),Z2006,Z2006⟩,⟨(R Z2783 u102 102),(R Z6928 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z267,(R Z4332 u32 32),Z7534,Z267⟩,⟨Z1161,Z5252,Z1161,Z1161⟩,⟨(R u43 Z2224 43),Z6070,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),Z7032,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4640 u102 102),(R Z7656 u88 88),(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),(R Z5392 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2334 45),(R Z6457 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3378,(R Z7203 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z822,(R Z5007 u93 93),Z7792,Z822⟩,⟨Z1771,(R (R Z5537 u87 87) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2605 113),Z6801,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3652,(R (R Z7320 u16 16) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,Z7441,(R u65 Z71 65)⟩,⟨Z1096,(R (R Z5151 u32 32) u78 78),Z1096,Z1096⟩,⟨Z2047,(R Z5774 u32 32),Z2047,Z2047⟩,⟨Z2841,Z6956,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z331 72),(R Z4394 u87 87),(R Z7575 u88 88),(R u72 Z331 72)⟩,⟨(R u26 Z1255 26),(R Z5288 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2241 107),(R Z6194 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7086,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z606,(R Z4909 u78 78),(R Z7682 u88 88),Z606⟩,⟨Z1481,Z5447,Z1481,Z1481⟩,⟨(R Z2486 u128 128),(R Z6556 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3462,(R (R Z7228 u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z922,Z5039,Z922,Z922⟩,⟨Z1841,(R Z5566 u87 87),Z1841,Z1841⟩,⟨Z2659,(R Z6826 u88 88),Z2659,Z2659⟩,⟨Z3708,(R (R Z7341 u16 16) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4166 u78 78),Z7459,(R Z162 u8 8)⟩,⟨Z1112,(R Z5179 u78 78),Z1112,Z1112⟩,⟨Z2081,(R Z5820 u102 102),Z2081,Z2081⟩,⟨(R u64 Z2857 64),(R Z6976 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4500,Z7599,(R (R u72 Z402 72) u88 88)⟩,⟨(R u26 Z1317 26),Z5322,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2273 107),(R Z6304 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7139,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z688,Z4933,Z7708,Z688⟩,⟨(R u63 Z1585 63),(R Z5467 u32 32),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2516 113),Z6725,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3519,(R Z7252 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R Z983 u87 87),(R Z5070 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1880,(R Z5666 u32 32),Z1880,Z1880⟩,⟨Z2677,Z6856,Z2677,Z2677⟩,⟨Z3741,(R Z7365 u16 16),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7411 u88 88),(R u65 Z25 65)⟩,⟨Z1004,(R Z5098 u78 78),Z1004,Z1004⟩,⟨Z1956,(R (R Z5714 u32 32) u93 93),Z1956,Z1956⟩,⟨Z2750,Z6908,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R Z4274 u32 32),(R Z7512 u92 92),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5216,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2180,Z6033,Z2180,Z2180⟩,⟨(R u26 Z2962 26),Z7005,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4574 u32 32),(R Z7641 u88 88),(R (R Z508 u78 78) u90 90)⟩,⟨Z1381,(R Z5369 u93 93),Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R Z6404 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z7186 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z773,(R Z4973 u87 87),(R Z7766 u92 92),Z773⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5521 u87 87) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6781 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R Z7296 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7428 u88 88),(R u1 Z43 1)⟩,⟨Z1042,(R Z5132 u78 78),Z1042,Z1042⟩,⟨(R Z2017 u47 47),(R Z5756 u32 32),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2797,(R Z6934 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z271 u8 8),Z4352,Z7543,(R Z271 u8 8)⟩,⟨Z1167,(R Z5263 u93 93),Z1167,Z1167⟩,⟨(R u107 Z2228 107),Z6117,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3047 u127 127),Z7050,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4664,(R Z7663 u88 88),(R u107 Z557 107)⟩,⟨(R u26 Z1416 26),Z5405,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6464 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3432,Z7208,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5013 u32 32) u102 102),Z7803,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1780 u102 102),(R (R Z5544 u32 32) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2616 113),Z6810,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3660,(R Z7327 u16 16),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4130 u78 78),(R Z7446 u92 92),(R u1 Z91 1)⟩,⟨Z1100,(R Z5159 u78 78),Z1100,Z1100⟩,⟨Z2051,(R Z5780 u32 32),Z2051,Z2051⟩,⟨(R u64 Z2845 64),Z6962,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4402 u87 87),Z7580,(R u72 Z380 72)⟩,⟨(R Z1304 u90 90),Z5298,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2245 43),(R Z6236 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7104,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4913 u78 78) u102 102),(R Z7690 u92 92),(R Z615 u92 92)⟩,⟨Z1490,Z5451,Z1490,Z1490⟩,⟨(R u49 Z2497 49),Z6614,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,(R Z7233 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z931 u90 90),Z5047,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1856,(R Z5572 u87 87),Z1856,Z1856⟩,⟨Z2663,Z6833,Z2663,Z2663⟩,⟨Z3715,(R Z7346 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4176 u78 78),Z7475,(R Z167 u8 8)⟩,⟨Z1117,(R Z5187 u78 78),Z1117,Z1117⟩,⟨(R u72 Z2085 72),(R Z5828 u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2867,(R Z6982 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z406,(R Z4520 u93 93),Z7603,Z406⟩,⟨(R u26 Z1321 26),(R (R Z5329 u87 87) u93 93),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2277 107),(R Z6312 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7148,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4942 u32 32),Z7728,(R Z695 u16 16)⟩,⟨Z1589,(R Z5473 u102 102),Z1589,Z1589⟩,⟨(R u113 Z2520 113),(R Z6738 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3540,Z7257,Z3540,Z3540⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5078 u32 32) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1886,Z5676,Z1886,Z1886⟩,⟨Z2681,Z6863,Z2681,Z2681⟩,⟨Z3760,(R Z7375 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3859,Z7415,(R u65 Z30 65)⟩,⟨Z1008,(R (R (R Z5105 u32 32) u78 78) u87 87),Z1008,Z1008⟩,⟨Z1965,(R (R Z5728 u93 93) u102 102),Z1965,Z1965⟩,⟨(R Z2759 u62 62),Z6914,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z231 65),Z4298,(R Z7522 u92 92),(R u65 Z231 65)⟩,⟨Z1152,(R Z5223 u87 87),Z1152,Z1152⟩,⟨Z2203,Z6044,Z2203,Z2203⟩,⟨(R u126 Z2984 126),Z7011,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z512,(R Z4592 u102 102),(R (R Z7647 u88 88) u92 92),Z512⟩,⟨Z1397,(R Z5375 u32 32),Z1397,Z1397⟩,⟨(R u109 Z2325 109),(R Z6412 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7192 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u72 Z808 72),(R Z4991 u93 93),Z7778,(R u72 Z808 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5526 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),Z6785,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3596,(R Z7302 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R Z7432 u88 88),(R u65 Z63 65)⟩,⟨Z1065,(R (R (R Z5138 u32 32) u78 78) u93 93),Z1065,Z1065⟩,⟨(R Z2022 u47 47),(R (R Z5762 u32 32) u102 102),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2819,Z6938,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4378 u87 87) u93 93),(R Z7567 u88 88),(R u72 Z285 72)⟩,⟨Z1214,(R (R Z5269 u32 32) u102 102),Z1214,Z1214⟩,⟨(R u107 Z2233 107),Z6140,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3063 64),(R Z7059 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z579,Z4684,(R Z7668 u88 88),Z579⟩,⟨(R u26 Z1427 26),(R (R Z5421 u32 32) u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6486 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3439,Z7216,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5017 u32 32),Z7844,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5548 u32 32) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,Z6815,Z2645,Z2645⟩,⟨Z3680,(R (R Z7332 u16 16) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4142 u78 78),(R Z7450 u92 92),(R u65 Z126 65)⟩,⟨Z1104,(R (R Z5166 u78 78) u102 102),Z1104,Z1104⟩,⟨Z2057,Z5798,Z2057,Z2057⟩,⟨(R u64 Z2849 64),Z6967,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4410 u87 87),(R Z7588 u92 92),(R u72 Z386 72)⟩,⟨(R u26 Z1309 26),Z5304,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2249 43),(R Z6252 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7115 u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4918 u78 78),(R Z7694 u92 92),(R u45 Z625 45)⟩,⟨(R u26 Z1525 26),(R Z5457 u93 93),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2508 113),Z6704,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z7238 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z936,(R Z5058 u78 78),Z936,Z936⟩,⟨Z1862,(R Z5578 u87 87),Z1862,Z1862⟩,⟨Z2667,(R Z6842 u92 92),Z2667,Z2667⟩,⟨Z3721,(R (R Z7354 u16 16) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4208,Z7483,(R u72 Z178 72)⟩,⟨Z1128,(R Z5198 u32 32),Z1128,Z1128⟩,⟨(R u72 Z2095 72),Z5839,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6990,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4540 u93 93),Z7609,(R u65 Z446 65)⟩,⟨(R u26 Z1325 26),(R Z5334 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2300 45),Z6320,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7174 u16 16),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4954,(R Z7737 u92 92),(R (R Z746 u16 16) u47 47)⟩,⟨Z1604,(R Z5483 u102 102),Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z6749,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3550,Z7262,Z3550,Z3550⟩⟩,⟨⟨Z992,(R Z5083 u78 78),Z992,Z992⟩,⟨Z1890,Z5689,Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z6872,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3793,(R Z7386 u16 16),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7399 u88 88),(R u1 Z18 1)⟩,⟨Z997,(R (R Z5091 u78 78) u93 93),Z997,Z997⟩,⟨(R u109 Z1936 109),Z5702,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R Z6901 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z186 72),Z4232,Z7498,(R u72 Z186 72)⟩,⟨Z1139,Z5205,Z1139,Z1139⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5857,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R Z6997 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,(R (R Z4560 u32 32) u102 102),Z7625,Z472⟩,⟨(R u26 Z1332 26),(R Z5353 u32 32),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u45 Z2311 45),Z6340,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3281 64),(R Z7179 u16 16),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z755,Z4960,(R Z7746 u92 92),Z755⟩,⟨(R (R Z1623 u87 87) u127 127),Z5491,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),Z6761,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,Z7274,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7420,(R u1 Z36 1)⟩,⟨Z1031,(R (R Z5110 u78 78) u87 87),Z1031,Z1031⟩,⟨Z1997,(R Z5740 u93 93),Z1997,Z1997⟩,⟨Z2773,(R (R Z6922 u16 16) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z244,(R Z4326 u93 93),(R Z7529 u92 92),Z244⟩,⟨Z1158,(R Z5232 u87 87),Z1158,Z1158⟩,⟨(R u43 Z2216 43),(R Z6064 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3009 43),Z7022,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4612,(R Z7653 u88 88),(R u107 Z542 107)⟩,⟨Z1404,Z5383,Z1404,Z1404⟩,⟨(R u45 Z2330 45),(R Z6452 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3372,Z7198,Z3372,Z3372⟩⟩,⟨⟨Z813,Z4999,Z7787,Z813⟩,⟨Z1754,(R (R Z5533 u87 87) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R Z6796 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,(R (R Z7310 u16 16) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4084 u32 32),Z7438,(R u65 Z68 65)⟩,⟨(R Z1093 u93 93),(R (R Z5148 u32 32) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2043,(R Z5769 u32 32),Z2043,Z2043⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6947 u88 88),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4388 u87 87),(R Z7572 u88 88),(R Z323 u8 8)⟩,⟨(R (R Z1226 u8 8) u32 32),(R Z5274 u32 32),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨(R u107 Z2238 107),Z6176,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3080,Z7073,Z3080,Z3080⟩⟩,⟨⟨(R Z591 u16 16),(R Z4905 u78 78),(R Z7678 u88 88),(R Z591 u16 16)⟩,⟨Z1471,(R Z5444 u32 32),Z1471,Z1471⟩,⟨Z2483,(R Z6534 u92 92),Z2483,Z2483⟩,⟨Z3456,Z7223,Z3456,Z3456⟩⟩,⟨⟨(R u26 Z894 26),(R Z5033 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1830 107),(R (R Z5561 u87 87) u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2652,(R Z6823 u88 88),Z2652,Z2652⟩,⟨Z3688,(R (R Z7338 u16 16) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4152 u32 32) u78 78),Z7456,Z141⟩,⟨Z1109,(R Z5174 u78 78),Z1109,Z1109⟩,⟨(R Z2074 u8 8),Z5807,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u64 Z2854 64),(R Z6973 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u72 Z397 72),Z4488,(R Z7595 u92 92),(R u72 Z397 72)⟩,⟨(R u26 Z1314 26),Z5318,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2270 107),Z6298,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3202 126),(R Z7134 u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4927 u32 32),Z7703,(R u109 Z659 109)⟩,⟨Z1572,(R Z5464 u32 32),Z1572,Z1572⟩,⟨(R u113 Z2513 113),(R Z6719 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R Z7248 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z960,(R Z5067 u78 78),Z960,Z960⟩,⟨Z1876,(R Z5663 u32 32),Z1876,Z1876⟩,⟨Z2674,Z6851,Z2674,Z2674⟩,⟨Z3737,(R Z7362 u16 16),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,Z7403,(R u65 Z22 65)⟩,⟨Z1001,(R Z5095 u78 78),Z1001,Z1001⟩,⟨Z1950,(R (R Z5711 u32 32) u93 93),Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R Z6905 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4254,(R Z7506 u88 88),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R Z5212 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2176,(R Z5992 u92 92),Z2176,Z2176⟩,⟨Z2942,Z7002,Z2942,Z2942⟩⟩,⟨⟨Z500,(R Z4568 u32 32),(R Z7635 u88 88),Z500⟩,⟨Z1368,(R Z5364 u93 93),Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R Z6356 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R Z7183 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z764,(R Z4967 u87 87),(R Z7760 u92 92),Z764⟩,⟨(R (R Z1674 u92 92) u128 128),Z5499,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),(R Z6775 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3578,Z7290,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7425 u88 88),(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),(R (R Z5128 u32 32) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2008,(R (R Z5753 u32 32) u102 102),Z2008,Z2008⟩,⟨Z2787,(R Z6930 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z268 u8 8),Z4346,Z7535,(R Z268 u8 8)⟩,⟨Z1163,Z5254,Z1163,Z1163⟩,⟨(R (R u43 Z2225 43) u47 47),Z6072,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u107 Z3035 107),(R Z7037 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4652,(R Z7657 u88 88),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),(R Z5393 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2336 45),(R Z6458 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩,⟨⟨(R u72 Z823 72),(R Z5008 u93 93),Z7794,(R u72 Z823 72)⟩,⟨Z1772,(R (R Z5539 u87 87) u93 93),Z1772,Z1772⟩,⟨(R u113 Z2612 113),(R Z6806 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3653,(R (R Z7322 u16 16) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z87,Z4112,Z7442,Z87⟩,⟨Z1097,(R (R Z5152 u32 32) u78 78),Z1097,Z1097⟩,⟨Z2048,(R Z5775 u32 32),Z2048,Z2048⟩,⟨(R u64 Z2842 64),(R Z6959 u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4396 u87 87),(R Z7576 u88 88),(R u72 Z333 72)⟩,⟨Z1296,(R Z5289 u102 102),Z1296,Z1296⟩,⟨Z2242,(R Z6196 u92 92),Z2242,Z2242⟩,⟨(R (R Z3101 u92 92) u128 128),Z7091,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4910 u78 78) u93 93),(R Z7683 u88 88),(R Z612 u92 92)⟩,⟨Z1487,Z5448,Z1487,Z1487⟩,⟨(R u49 Z2490 49),Z6586,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,(R Z7229 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z925,Z5042,Z925,Z925⟩,⟨Z1849,(R Z5567 u87 87),Z1849,Z1849⟩,⟨Z2660,(R Z6829 u92 92),Z2660,Z2660⟩,⟨Z3710,(R (R Z7343 u16 16) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4168 u78 78),Z7464,(R Z163 u8 8)⟩,⟨Z1113,(R Z5180 u78 78),Z1113,Z1113⟩,⟨(R u72 Z2082 72),(R Z5823 u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u64 Z2858 64),(R Z6977 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4504,Z7600,(R (R u72 Z403 72) u88 88)⟩,⟨(R u26 Z1318 26),Z5323,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2274 107),Z6306,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 Z3206 126) u128 128),Z7140,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4934,Z7710,(R Z692 u16 16)⟩,⟨Z1586,(R Z5468 u32 32),Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z6727,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3524,(R Z7253 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R Z984 u87 87),(R Z5073 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1882,(R Z5667 u32 32),Z1882,Z1882⟩,⟨Z2678,Z6857,Z2678,Z2678⟩,⟨Z3756,(R Z7366 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,Z7412,(R u65 Z27 65)⟩,⟨Z1005,(R Z5099 u78 78),Z1005,Z1005⟩,⟨Z1959,(R Z5721 u93 93),Z1959,Z1959⟩,⟨(R Z2756 u62 62),Z6909,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4276 u32 32),Z7514,(R u65 Z225 65)⟩,⟨Z1149,Z5217,Z1149,Z1149⟩,⟨Z2197,Z6036,Z2197,Z2197⟩,⟨(R u126 Z2973 126),Z7006,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4576 u32 32),(R (R Z7643 u88 88) u92 92),(R Z509 u90 90)⟩,⟨Z1382,(R Z5370 u93 93),Z1382,Z1382⟩,⟨(R u109 Z2321 109),Z6406,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z7189,Z3328,Z3328⟩⟩,⟨⟨Z774,(R Z4974 u87 87),Z7773,Z774⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5522 u32 32) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),Z6782,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3593,(R (R Z7297 u16 16) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3890,(R Z7429 u88 88),(R u1 Z44 1)⟩,⟨Z1044,(R Z5133 u78 78),Z1044,Z1044⟩,⟨(R Z2018 u47 47),(R Z5757 u32 32),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2807 63),Z6935,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z272,Z4360,Z7552,Z272⟩,⟨Z1168,(R Z5264 u93 93),Z1168,Z1168⟩,⟨(R u107 Z2229 107),Z6120,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3052,(R Z7054 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z558 107),Z4676,(R Z7664 u88 88),(R u107 Z558 107)⟩,⟨(R u26 Z1417 26),Z5408,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6476 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3433,Z7211,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5014 u32 32),Z7809,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R (R Z5545 u32 32) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3670,(R Z7328 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4132 u78 78),(R Z7447 u92 92),(R u1 Z100 1)⟩,⟨Z1101,(R Z5160 u78 78),Z1101,Z1101⟩,⟨Z2052,(R Z5783 u32 32),Z2052,Z2052⟩,⟨Z2846,Z6963,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z381 72),(R Z4404 u87 87),Z7584,(R u72 Z381 72)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5299,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),(R Z6244 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,(R (R Z7108 u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z616 u92 92),(R Z4915 u78 78),(R Z7691 u92 92),(R Z616 u92 92)⟩,⟨Z1491,(R (R Z5454 u32 32) u93 93),Z1491,Z1491⟩,⟨(R u49 Z2505 49),Z6616,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R Z7234 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z932,Z5048,Z932,Z932⟩,⟨Z1858,(R Z5573 u87 87),Z1858,Z1858⟩,⟨Z2664,Z6837,Z2664,Z2664⟩,⟨Z3716,(R Z7347 u16 16),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4180 u78 78),Z7477,(R u72 Z172 72)⟩,⟨Z1120,Z5193,Z1120,Z1120⟩,⟨Z2092,(R Z5829 u102 102),Z2092,Z2092⟩,⟨Z2869,Z6983,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4524 u93 93) u102 102),Z7605,(R u65 Z434 65)⟩,⟨(R u26 Z1322 26),(R (R Z5330 u32 32) u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2278 107),Z6314,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 (R u63 Z3215 63) 64),Z7149,(R u64 (R u63 Z3215 63) 64),(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨Z696,Z4946,(R Z7733 u92 92),Z696⟩,⟨(R u63 Z1590 63),Z5476,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2521 113),Z6739,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z7258,Z3545,Z3545⟩⟩,⟨⟨Z989,(R Z5079 u78 78),Z989,Z989⟩,⟨Z1887,(R Z5682 u102 102),Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z6869,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3761,(R Z7377 u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,Z7416,(R u65 Z31 65)⟩,⟨Z1009,(R (R Z5106 u78 78) u87 87),Z1009,Z1009⟩,⟨Z1966,(R (R Z5729 u93 93) u102 102),Z1966,Z1966⟩,⟨(R Z2760 u62 62),Z6915,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4299,(R Z7523 u92 92),(R u65 Z232 65)⟩,⟨Z1154,(R (R Z5224 u87 87) u93 93),Z1154,Z1154⟩,⟨Z2204,Z6052,Z2204,Z2204⟩,⟨Z2986,Z7012,Z2986,Z2986⟩⟩,⟨⟨(R u43 Z519 43),Z4596,(R (R Z7648 u88 88) u92 92),(R u43 Z519 43)⟩,⟨Z1399,(R Z5376 u32 32),Z1399,Z1399⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7193,Z3352,Z3352⟩⟩,⟨⟨Z809,(R Z4992 u32 32),Z7779,Z809⟩,⟨Z1731,(R Z5527 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z6788,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,(R Z7303 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R Z7434 u92 92),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5142 u78 78) u93 93),Z1067,Z1067⟩,⟨Z2025,(R (R Z5763 u32 32) u102 102),Z2025,Z2025⟩,⟨(R Z2834 u127 127),Z6941,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4380 u87 87) u93 93),(R (R Z7568 u88 88) u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1222 u8 8) u32 32),(R Z5270 u32 32),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨(R u107 Z2234 107),Z6160,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3065 64),(R Z7065 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4696,(R Z7669 u88 88),(R Z586 u16 16)⟩,⟨(R u26 Z1428 26),(R Z5426 u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2435,(R Z6488 u88 88),Z2435,Z2435⟩,⟨Z3451,(R Z7217 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5018 u32 32),Z7846,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5553 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,(R (R Z6819 u88 88) u92 92),Z2647,Z2647⟩,⟨Z3682,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4144 u78 78),(R Z7451 u92 92),(R u65 Z127 65)⟩,⟨Z1105,(R (R Z5167 u78 78) u102 102),Z1105,Z1105⟩,⟨Z2060,Z5799,Z2060,Z2060⟩,⟨Z2850,Z6968,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z388 72),(R Z4412 u87 87),(R Z7589 u92 92),(R u72 Z388 72)⟩,⟨(R u26 Z1310 26),Z5307,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2250 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3189 126),Z7119,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4921,(R Z7695 u92 92),(R u45 Z627 45)⟩,⟨Z1527,(R Z5458 u93 93),Z1527,Z1527⟩,⟨(R u113 Z2509 113),Z6714,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7239,Z3496,Z3496⟩⟩,⟨⟨Z941,(R (R Z5059 u78 78) u87 87),Z941,Z941⟩,⟨Z1863,(R Z5581 u87 87),Z1863,Z1863⟩,⟨Z2669,(R Z6843 u92 92),Z2669,Z2669⟩,⟨Z3722,(R (R Z7356 u16 16) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4214 u32 32),Z7484,(R u72 Z179 72)⟩,⟨Z1129,(R Z5200 u102 102),Z1129,Z1129⟩,⟨(R Z2096 u102 102),Z5840,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2889 u88 88),(R Z6992 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4544 u93 93),Z7610,(R u65 Z449 65)⟩,⟨(R u26 Z1326 26),(R Z5335 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2301 45),Z6332,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7175 u16 16),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4955 u93 93),(R Z7738 u92 92),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5484 u102 102),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),Z6750,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3551,Z7263,Z3551,Z3551⟩⟩,⟨⟨Z993,(R Z5084 u78 78),Z993,Z993⟩,⟨(R u45 Z1892 45),Z5693,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6884,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3794,(R Z7388 u16 16),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35450 ok35450)
