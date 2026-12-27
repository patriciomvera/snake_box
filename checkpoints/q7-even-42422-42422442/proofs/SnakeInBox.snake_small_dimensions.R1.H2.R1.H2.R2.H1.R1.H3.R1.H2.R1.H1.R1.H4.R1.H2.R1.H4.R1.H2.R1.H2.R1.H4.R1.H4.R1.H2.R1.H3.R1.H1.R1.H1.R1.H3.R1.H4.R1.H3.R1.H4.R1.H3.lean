import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s35430 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 103366038880306) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 954868684722700318) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298791052) (lf 950363984509779982) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727060930605) (lf 7674638245168773726220) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7379454313395251101828) (lf 105564056305694) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288653839) (lf 136354475606112) (lf 3288653839) (lf 3288653839)) (node (lf 134705007206549) (lf 846767994981285926) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587536) (lf 103363622961166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 79724190736521) (lf 131954281570416) (lf 79724190736521) (lf 79724190736521)) (node (lf 974911) (lf 1135020367875637326) (lf 974911) (lf 974911)) (node (lf 6510321749) (lf 1071986468652433516) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 846770199171924010) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279072875734794252) (lf 9371720687753653223440) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 125908377215173) (lf 9372026969911710318676) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 96766150443016) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 93469628776486) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3285391) (lf 129754989428796) (lf 1089541)) (node (lf 1417261) (lf 8855392005370522796062) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 950363984912433172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 8707745985290935238668) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 113262785265742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567661961230) (lf 1144013272942362668) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1728711) (lf 14161362986) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 846764700808478740) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 97317584773257) (lf 1144024269602144328) (lf 97317584773257) (lf 97317584773257)) (node (lf 1126003272882405530) (lf 1144052855897833596) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423)) (node (lf 139104127525053) (lf 936846589766008882) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843104918) (lf 9298059812248247402512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 116009215262728) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 6272532573176966791180) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 9002803834970951778346) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 130857453863016) (lf 11074117765)) (node (lf 59926672416781) (lf 900814494748966956) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448521) (lf 122608298491966) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 792721504877281294) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43432789811215) (lf 1008900885470511148) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607889) (lf 9298086849239174463532) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272277) (lf 1062965522482430002) (lf 15101272277) (lf 15101272277)) (node (lf 136905641074869) (lf 9002803822876323872788) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220629) (lf 1135039060579942512) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 136353670496340) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 765699906710355976) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 1099005863165591656) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 417827) (lf 9372080975723843518480) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 950340894631034892) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 792721504743063564) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 114360618450986) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 878296495001272336) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 16644571304) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 1004399484933111844) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 7674611224670521081870) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 116561320247380) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 109964049154120) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608356753915930) (lf 1071979319612260414) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 936838893184614436) (lf 17114783987) (lf 17114783987))) (node (node (lf 153937533632520) (lf 900812294115098640) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115624304800) (lf 9298239987019668127816) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 6936723444023752441864) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 8707655926492527198244) (lf 3293453) (lf 3293453))) (node (node (lf 6641602578041397330052) (lf 8264916051025648255006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906463941) (lf 1062972117002059788) (lf 15906463941) (lf 15906463941)) (node (lf 7449976939) (lf 7674584201973245181964) (lf 7449976939) (lf 7449976939)) (node (lf 3490127) (lf 7674728336952530599984) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8560172059089269456956) (lf 1335429)) (node (lf 128104984289417) (lf 1135012669817847838) (lf 128104984289417) (lf 128104984289417)) (node (lf 43435743043599) (lf 1062965520066510862) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484331) (lf 96766418878476) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 954870333990141982) (lf 1006739467) (lf 1006739467)) (node (lf 7449485327) (lf 1135039058768003184) (lf 7449485327) (lf 7449485327)) (node (lf 9003002018649834406036) (lf 1071979318001647654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367650955440) (lf 8781587005880947834894) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88520417992841) (lf 16644595904) (lf 88520417992841) (lf 88520417992841)) (node (lf 12685041835) (lf 136353670398036) (lf 12685041835) (lf 12685041835)) (node (lf 761941) (lf 15839518828) (lf 761941) (lf 761941)) (node (lf 2056427) (lf 1062942981286101034) (lf 2056427) (lf 2056427))) (node (node (lf 1288081174635470862) (lf 1080962876280012816) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630279) (lf 1117024664016519264) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8707709954294892953608) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 96768163708966) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 130854635290686) (lf 4630585349)) (node (lf 59926672416811) (lf 8855446048566051340318) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 1071972719723921428) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 114358605185036) (lf 8523751535) (lf 8523751535))) (node (node (lf 3020038157) (lf 16644374563) (lf 3020038157) (lf 3020038157)) (node (lf 7583703057) (lf 1008911881190768684) (lf 7583703057) (lf 7583703057)) (node (lf 2023647) (lf 1004406082808283184) (lf 2023647) (lf 2023647)) (node (lf 1675407238955302996) (lf 1062937482922655764) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 6493974569610265067656) (lf 1135020368882270286) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 173731159187500) (lf 1080973874617516104) (lf 173731159187500) (lf 173731159187500)) (node (lf 1843297) (lf 6272532570977943535624) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 936852087324147772) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 106113677910161) (lf 8265096187314162008080) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 1004396184519131144) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 8707502790911056789516) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 7674692304856976687146) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723149) (lf 1135001675372658732) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573321) (lf 129757338665068) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 1071944681774759950) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113809185431691) (lf 136350984929315) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564863632) (lf 1117009267363840044) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950553) (lf 950367286131720252) (lf 16711950553) (lf 16711950553)) (node (lf 134705544077493) (lf 7674701299961603538964) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283283) (lf 1144052856904466556) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341855) (lf 136354475802720) (lf 8523341855) (lf 8523341855)) (node (lf 942147) (lf 936836692550746120) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 16375873652) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 900812295054622750) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 1004392886252634124) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 882793497290637324) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227973) (lf 129753781469226) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1140924423) (lf 954852740864573456) (lf 1140924423) (lf 1140924423)) (node (lf 130304812884133) (lf 136352864993352) (lf 130304812884133) (lf 130304812884133)) (node (lf 8855446076609906933904) (lf 1004410480049553444) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488242360368) (lf 7231916388498450808846) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 26939175854089) (lf 138550546030716) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 131954281709680) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1062972120760156228) (lf 2056413) (lf 2056413)) (node (lf 136905708437720) (lf 765703206855852070) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 221195) (lf 1080956279210246160) (lf 221195) (lf 221195)) (node (lf 565315) (lf 9371900865823608832078) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 7010528434717234380808) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 7674692301558441803812) (lf 3457297) (lf 3457297))) (node (node (lf 8412526040113556504708) (lf 9371720695450234617886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513093) (lf 14966423564) (lf 15906513093) (lf 15906513093)) (node (lf 16846266603) (lf 6936723446222775697420) (lf 16846266603) (lf 16846266603)) (node (lf 3391829) (lf 8560226095687728234544) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 8707800054874742849596) (lf 1335431)) (node (lf 1044928033423917192) (lf 1117002669354450974) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 122606285127700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 7674692288364302270476) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403029131) (lf 136352529367070) (lf 10403029131) (lf 10403029131)) (node (lf 4228210703) (lf 1144052855092527228) (lf 4228210703) (lf 4228210703)) (node (lf 974937) (lf 1004399485335765034) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 129751902421006) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817679) (lf 139650862964862) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819194011) (lf 136354475704416) (lf 12819194011) (lf 12819194011)) (node (lf 16980386013) (lf 15973736558) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 801737501433020464) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282395) (lf 900825488254631952) (lf 105014166282395) (lf 105014166282395)) (node (lf 98531217785703672605851654) (lf 1144050659827368032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 114360350015526) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3195253) (lf 8707908152260916215888) (lf 2483200005)) (node (lf 33538124898317) (lf 1117024659587334174) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 122606553661476) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 130851279847436) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731940485) (lf 139651064332414) (lf 9731940485) (lf 9731940485)) (node (lf 97318390276241) (lf 1144019870012129324) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002143725928598) (lf 1004417077924724784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576213) (lf 6936714443421567451156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850312) (lf 136353670520916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 954876383585796174) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 8781289765007005958152) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529118) (lf 1098981673909780540) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105563922088080) (lf 9371900831738748370960) (lf 105563922088080) (lf 105563922088080)) (node (lf 99135164195684672269221896) (lf 950362884595482632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621357445551800392) (lf 6272559594774731063308) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3309873) (lf 103365502009386) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 97318390292621) (lf 131953476305008) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573265) (lf 1728672) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 6936714440123032567822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124955787) (lf 1135014320024813612) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378164161560985618) (lf 1117015864433705004) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1007709) (lf 1062965523153518652) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 114359142055956) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 116560313360530) (lf 864777999537651728) (lf 116560313360530) (lf 116560313360530)) (node (lf 17114325151) (lf 1135039060378615920) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 10738532360) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 6936741473815424745508) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 136350717427742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695947) (lf 950357387305697292) (lf 1695947) (lf 1695947)) (node (lf 136904835670185) (lf 1071944681640542220) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 7231970450385677025328) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92918464454791) (lf 1080971122617221136) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488486540) (lf 136353267646542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 1062972118612672548) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 8781442890692871716878) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361882121) (lf 109964049014856) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 954873084245606472) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826971) (lf 1071972723750453328) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 936839992696242214) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 810742500590714896) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 9372026966613175435342) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 93467615510536) (lf 7315693605) (lf 7315693605)) (node (lf 3424531) (lf 8707718976887310499876) (lf 3424531) (lf 3424531))) (node (node (lf 126455112851618) (lf 954862087652933662) (lf 126455112851618) (lf 126455112851618)) (node (lf 15906513037) (lf 950349690858405902) (lf 15906513037) (lf 15906513037)) (node (lf 16040943819) (lf 6936741460621285212172) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 8707908134668730171440) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 8781695117560772362300) (lf 1597579)) (node (lf 10994736873683535806474) (lf 8855364983772758523934) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967695) (lf 950356288330924052) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 103363488743436) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 12080971939) (lf 11476787339) (lf 11476787339)) (node (lf 7449600039) (lf 1008905284121002028) (lf 7449600039) (lf 7449600039)) (node (lf 1827033) (lf 950373881993625642) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 747685509006147604) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697043081) (lf 1008916280780783688) (lf 114908697043081) (lf 114908697043081)) (node (lf 855787295240175770) (lf 1135039059573309552) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794719) (lf 6272523563778688778248) (lf 794719) (lf 794719)) (node (lf 14020088509751603462204) (lf 1062946279820984368) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 87421577519247) (lf 1080969473349779472) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503843527) (lf 9372081028500401651824) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 134149546344456) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 6936768498711723900970) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 129756331606096) (lf 10000343173)) (node (lf 26941055082509) (lf 1144050655398182942) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 116010289201200) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 81373390077966) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 900814494413422636) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 9298059827641410191404) (lf 132503030833297) (lf 132503030833297)) (node (lf 729173) (lf 1098994319367241776) (lf 729173) (lf 729173)) (node (lf 139104933028053) (lf 93468420816916) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10109185075051814354963) (lf 136354475827296) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 139101174472885) (lf 1135020368680943694) (lf 139101174472885) (lf 139101174472885)) (node (lf 8302034753247350751392) (lf 7674512142180183867400) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204578824383) (lf 13154648132) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1008911880453079184) (lf 9298239956233342550032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 1071979315988381704) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 81373255860236) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309875) (lf 8560172049193664806954) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 109964049055816) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399313) (lf 1004393987374891044) (lf 14027399313) (lf 14027399313)) (node (lf 62129856716849) (lf 6936723447322287325198) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927820697673220230) (lf 12886376611) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308920467) (lf 9298239971626505338924) (lf 16308920467) (lf 16308920467)) (node (lf 679963) (lf 1098994320172548156) (lf 679963) (lf 679963)) (node (lf 1040503) (lf 747687708834709540) (lf 1040503) (lf 1040503))) (node (node (lf 10671546515) (lf 9297870661063897497616) (lf 10671546515) (lf 10671546515)) (node (lf 106115691323553) (lf 1144052856703139964) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990887) (lf 7231862342004387381256) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 93469494558756) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 864785697058684958) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893197963) (lf 950367282910494732) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 6493992581253686394892) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457353) (lf 8781496952580097933360) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110510650499205) (lf 774708756708950046) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228259883) (lf 136353670299732) (lf 4228259883) (lf 4228259883)) (node (lf 64327135043605) (lf 14966620196) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 7231970431693979353102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389073414974177288) (lf 116561118781524) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098981675319459988) (lf 1135017069340753992) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056395) (lf 1071984268823871592) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 1098969579281874982) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279055281267048460) (lf 8264916043329066860560) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 11953940565910645915652) (lf 9298167936022699835476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 7674638242969750470664) (lf 15906709733) (lf 15906709733)) (node (lf 3473689) (lf 127554355527716) (lf 3473689) (lf 3473689))) (node (node (lf 92919941079177) (lf 1135006072748081182) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611341) (lf 1004399483456716814) (lf 15906611341) (lf 15906611341)) (node (lf 9224444023324234301610) (lf 9002776796880513089548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 9003074054247129382960) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 8707718990081450033212) (lf 1106053)) (node (lf 97318121808009) (lf 1008911880251244574) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970471896088716) (lf 1004407180038225934) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429734148749317144620) (lf 8707655913298387664908) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 900812293645844612) (lf 107215269904414) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449485351) (lf 1135030262674980960) (lf 7449485351) (lf 7449485351)) (node (lf 134704470204565) (lf 950362886608748582) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 8781505941087655018510) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520417992845) (lf 131954483134576) (lf 88520417992845) (lf 88520417992845)) (node (lf 1396180759832051750) (lf 1144027567130394702) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 8389402717) (lf 1099008065611399276) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 882798996190953514) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 105565197041680) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 1135043459767304276) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 7231970428395444469768) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 6936768496512700645414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3375473) (lf 130854501072956) (lf 872488965)) (node (lf 26941055131685) (lf 1117009266424315934) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 1044951121959649300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 107761535320076) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 123158389915744) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 900825490133680172) (lf 1450033) (lf 1450033)) (node (lf 2023635) (lf 14966669354) (lf 2023635) (lf 2023635)) (node (lf 1675407238955417700) (lf 855771900063236116) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 114909770817673) (lf 954876383787122766) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126004372394033306) (lf 927851487286640712) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827023) (lf 76974940848136) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703836) (lf 1044932980823097394) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627843104910) (lf 8855364976076177129488) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 122606285029384) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 6493893502061884063756) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 96768432144426) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 130857722298476) (lf 13221601413)) (node (lf 33538124849165) (lf 954857690277511212) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 116011631378500) (lf 15101206735) (lf 15101206735)) (node (lf 1144046262788374758) (lf 846764700405825550) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5301739535) (lf 1008900880973979692) (lf 5301739535) (lf 5301739535)) (node (lf 864788446778294416) (lf 9371873825534146887724) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14564368585) (lf 14161428530) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 96766955749396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 172051) (lf 1144046259834699888) (lf 172051) (lf 172051)) (node (lf 516127) (lf 1135023667215827028) (lf 516127) (lf 516127)) (node (lf 942183) (lf 792721504474628104) (lf 942183) (lf 942183)) (node (lf 1148553160883421374) (lf 15570567272) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1351843) (lf 774711505488019486) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 116009215295500) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 801728703997820940) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 8707908131370195288106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 98966986424336) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 138551351378044) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 950362886474530852) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510992464) (lf 8707628892800135020558) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9346855575561) (lf 123157383241824) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 113262584037454) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 14161526846) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 1062939682751217700) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 927833891879370768) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 9372081006510169096264) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925283) (lf 7010510420318724866056) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 96768029491236) (lf 3375377) (lf 3375377))) (node (node (lf 8412526040113757855906) (lf 8855211861385427648542) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13624713357) (lf 1071979316256817164) (lf 13624713357) (lf 13624713357)) (node (lf 7315742763) (lf 8707601870102859120652) (lf 7315742763) (lf 7315742763)) (node (lf 3539279) (lf 8560172052492199690288) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 8707746011679214305340) (lf 1597573)) (node (lf 792726454291169416) (lf 1144019869072605214) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929465414) (lf 1071979316391034894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726061) (lf 97865930522636) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885787659) (lf 1008895937332641822) (lf 2885787659) (lf 2885787659)) (node (lf 4228210727) (lf 1144046258022760560) (lf 4228210727) (lf 4228210727)) (node (lf 9002984002601856041108) (lf 1098994318696153126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085497268139327664) (lf 114358739402766) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 97316511015049) (lf 138551351017507) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819259563) (lf 1135023666410520660) (lf 12819259563) (lf 12819259563)) (node (lf 1024093) (lf 1099009165123027054) (lf 1024093) (lf 1024093)) (node (lf 2072701) (lf 1071950180540858410) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 136351522619408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 9298240000213807661152) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 8781496930589865377800) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 7231970444888118886438) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 134153170223166) (lf 1409392645)) (node (lf 33538124898341) (lf 1117015863494180894) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 14161182740) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 127552744914956) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 16644374595) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 1080969475228827692) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023623) (lf 1004407182319927344) (lf 2023623) (lf 2023623)) (node (lf 139104933028083) (lf 1071944682177413140) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674566190327676371080) (lf 1144027568137027662) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953559221) (lf 136352865189960) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 6493893499862860808200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 1044938478381236284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123705863954577) (lf 8855391997673941401616) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 950356287525617672) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551800420) (lf 8781289767206029213708) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211569) (lf 8560136020396645777450) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1144008874627416108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595529) (lf 130856044986478) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 10738581518) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 87420906365063) (lf 136350985117740) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564830864) (lf 9298113870836938735660) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16711885001) (lf 950373883201585212) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513108) (lf 104463537258516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117110136283269) (lf 756691608480759824) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 1135030264285593696) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1044923083607834632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 6494001601647080685604) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 927833892818894878) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 950350790235832332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 936836692819181580) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260741) (lf 130853293113386) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1140924421) (lf 954870333050617872) (lf 1140924421) (lf 1140924421)) (node (lf 130303739076749) (lf 1135017068535447624) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 950373881590972452) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 7674638246268285353998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44531361898505) (lf 139650057658494) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 16644571316) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 14161576004) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 792724804620124198) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579283) (lf 136350717313040) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 9298167932724164952142) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 7231889363602151653384) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 8560136017098110894116) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 105565197156382) (lf 1368103) (lf 1368103)) (node (lf 14027366541) (lf 950340894765252622) (lf 14027366541) (lf 14027366541)) (node (lf 15906726091) (lf 8781397853597086302220) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 8707800048277673082928) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 8781587031169715273788) (lf 1597575)) (node (lf 1044931881915957384) (lf 9298059819944828796958) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644899552838074382) (lf 950349691261059092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 8707709956493916209164) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 1135014319085289502) (lf 11476770955) (lf 11476770955)) (node (lf 7449600043) (lf 105565197271084) (lf 7449600043) (lf 7449600043)) (node (lf 974919) (lf 1004406082405629994) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 130851414065166) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559503) (lf 139651064529022) (lf 114910844559503) (lf 114910844559503)) (node (lf 16845889707) (lf 1135030263480287328) (lf 16845889707) (lf 16845889707)) (node (lf 1810645) (lf 16376291444) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347516) (lf 846773497706807344) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521357582479) (lf 927847086018904080) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 9372081019704308629600) (lf 13893181639) (lf 13893181639)) (node (lf 7449927751) (lf 8707800026287440527368) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 8781713119864653971494) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 8781695128555888640080) (lf 4630683653)) (node (lf 59927477723179) (lf 9298239963929923944478) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412305) (lf 116009618112550) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735787) (lf 134149814779916) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11611021453) (lf 105564660326444) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833321) (lf 8265042159511796252716) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 1044951123838697520) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 91269397528596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638256168252833928) (lf 1135023667417153620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091061) (lf 1008919579114340430) (lf 16980091061) (lf 16980091061)) (node (lf 123709890896033) (lf 720657313366704136) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902398014) (lf 12617777212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123156108132496) (lf 8855446040869469945872) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135754527527676485877768) (lf 950363984107126792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621357445551784008) (lf 6493920523659648335884) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3326257) (lf 8707718980185845383210) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 16644473000) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595473) (lf 1310815) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 7674584203072756809742) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955783) (lf 1144008874291871788) (lf 113810124955783) (lf 113810124955783)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 1062972120223285308) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 127553281785876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087049461892) (lf 7822131135164449013776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139650863194270) (lf 1144046259633373296) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 6272631650169745866760) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 7674611236765148987428) (lf 3514795) (lf 3514795))) (node (node (lf 1315106069256880132) (lf 1134999475678314526) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1925323) (lf 950362884863918092) (lf 1925323) (lf 1925323)) (node (lf 9150666052579048063176) (lf 1098966279404814348) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342663) (lf 7674692308155511570480) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110510650499207) (lf 136352529252368) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 1135020367070330958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 1071972720797663268) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 9002803819577788989454) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44533509398541) (lf 109964250579016) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675319574692) (lf 1008916279774150728) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 1071979320820219984) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 1044926383753330726) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269899) (lf 864785696119160848) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 9372081009808703979598) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 6936768480020026228744) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 8707800041680603316260) (lf 3375385) (lf 3375385))) (node (node (lf 1035920284480454790) (lf 1008905283181477918) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906611397) (lf 1004392886386851854) (lf 15906611397) (lf 15906611397)) (node (lf 16040943787) (lf 7231889365801174908940) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 8781695110963702595632) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335443) (lf 3195245) (lf 127555966140476) (lf 1335443)) (node (lf 11611234443) (lf 1117005967889383454) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 1004399483859370004) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 8707718963693170966540) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 12886278307) (lf 13624270987) (lf 13624270987)) (node (lf 7449403407) (lf 1080962878159061036) (lf 7449403407) (lf 7449403407)) (node (lf 1777863) (lf 1004417077522071594) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 765699907515662356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97317584773261) (lf 1080973874818842696) (lf 97317584773261) (lf 97317584773261)) (node (lf 1126004373065187498) (lf 1144046258828066928) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778319) (lf 6493884492663606050824) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 1098975076840013872) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014032031887) (lf 136352327925776) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893165191) (lf 1144052860461236348) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 720654015100207116) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 7231916403891613597738) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 130855843250256) (lf 11074084997)) (node (lf 59926672416805) (lf 9372080983420424912926) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843385361) (lf 122607358967856) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735759) (lf 738678309348737038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 17043571204107) (lf 900827139401121836) (lf 17043571204107) (lf 17043571204107)) (node (lf 106114751733905) (lf 9371846803936382615596) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288969) (lf 14161412144) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028021) (lf 6936768486617095995412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10403094675) (lf 1135030264486920288) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472877) (lf 1144027567935701070) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976714764448) (lf 81372987424776) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140204310388927) (lf 1062963872007028816) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123158188531856) (lf 9372026932528314974224) (lf 123158188531856) (lf 123158188531856)) (node (lf 114912455598217) (lf 9127485448) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 738678309214519308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 107763548586026) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134610055) (lf 878288798419763216) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884139) (lf 113262583939150) (lf 130304812884139) (lf 130304812884139)) (node (lf 16175079633) (lf 950352990869733412) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 8707610878401625505806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927828394321764490) (lf 12886376515) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1089970077883973778) (lf 9372026947921477763116) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007691) (lf 14161510460) (lf 1007691) (lf 1007691)) (node (lf 16712130803) (lf 765702107344224292) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671546503) (lf 9371657637358869921808) (lf 10671546503) (lf 10671546503)) (node (lf 106115557105825) (lf 1117009269242888264) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892547) (lf 8707601867903835865096) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 6936768495413189017636) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063557) (lf 7379472335485979164702) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027415749) (lf 950373879980359692) (lf 14027415749) (lf 14027415749)) (node (lf 9150666052579047833768) (lf 6936714439023520940044) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359055) (lf 9002857881465015205936) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261177481) (lf 878296495940796446) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288686607) (lf 1135023665605214292) (lf 3288686607) (lf 3288686607)) (node (lf 102762089264516544363790356) (lf 1004396186532397094) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 7674692289463813898254) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10035389090457605750796) (lf 116561320345684) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 516147) (lf 1144024268595511368) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1071984269629177960) (lf 1663131) (lf 1663131)) (node (lf 16980599027) (lf 11141382182) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279072873453092876) (lf 8855211853688846254096) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14295834821) (lf 9371954912317672259668) (lf 14295834821) (lf 14295834821)) (node (lf 16443580645) (lf 8560081958509419560968) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 129753378816036) (lf 3375389) (lf 3375389))) (node (node (lf 128104447402149) (lf 1144013272002838558) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298791108) (lf 950357387439915022) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1941613) (lf 93467883945996) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 129754184122416) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 1138821) (lf 3473761) (lf 104466221613116) (lf 1138821)) (node (lf 128104984289445) (lf 1080969474289303582) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472298741900) (lf 1004417075643023374) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104396091627) (lf 8781442889593360089100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900812294115631238) (lf 900827138461597726) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4228259855) (lf 1144037461929738336) (lf 4228259855) (lf 4228259855)) (node (lf 9003002018649834406084) (lf 1004407181648838694) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8892402629997261095088) (lf 104463134605326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 97316511015053) (lf 16644571171) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819341491) (lf 1008922876843917396) (lf 12819341491) (lf 12819341491)) (node (lf 794717) (lf 1099008066416705644) (lf 794717) (lf 794717)) (node (lf 2089211) (lf 936842191719497770) (lf 2089211) (lf 2089211))) (node (node (lf 1288081172555055118) (lf 954862086713409552) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 14295801989) (lf 1144050659022061652) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 7674692286165279014920) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 7674638259462424887334) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 134153036005436) (lf 1409359877)) (node (lf 33538393350187) (lf 9298113863140357341214) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125265038) (lf 1062965520469164052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574823) (lf 8560226075896518934540) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957195) (lf 131952670957680) (lf 1140957195) (lf 1140957195)) (node (lf 3288702993) (lf 927847087897952300) (lf 3288702993) (lf 3288702993)) (node (lf 1728663) (lf 950357389721616432) (lf 1728663) (lf 1728663)) (node (lf 1675403390463279188) (lf 936836693356052500) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114910844559497) (lf 1008919579315667022) (lf 114910844559497) (lf 114910844559497)) (node (lf 1548349) (lf 954873085050912840) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 720654014831771656) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703804) (lf 11946688562) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140627843072142) (lf 1117005966949859344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 6936615359831718608908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457325) (lf 97867943788586) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 134156391448686) (lf 11074183301)) (node (lf 59927477723173) (lf 1008900885806055468) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948559) (lf 127557510103144) (lf 16174948559) (lf 16174948559)) (node (lf 1080995317913796814) (lf 936836692953399310) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5301854223) (lf 1008913530458210348) (lf 5301854223) (lf 5301854223)) (node (lf 1080969475564863656) (lf 8265096202707324796972) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711885013) (lf 950363987596787772) (lf 16711885013) (lf 16711885013)) (node (lf 139104664461493) (lf 8707709960891962720276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425491) (lf 138555109695612) (lf 5704425491) (lf 5704425491)) (node (lf 1040447) (lf 1144030866470584404) (lf 1040447) (lf 1040447)) (node (lf 942187) (lf 801728703729385480) (lf 942187) (lf 942187)) (node (lf 9408965512754617893054) (lf 15839002732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368227) (lf 98967322083358) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 122606285062156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 846764700271607820) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178821) (lf 127554758180906) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 105564056190992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 139650863005822) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178546321) (lf 1004406082002976804) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510992432) (lf 6567833601843698991118) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175854093) (lf 123158390014048) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 116561118920788) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 14966833214) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933528) (lf 1098968479770247204) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 253979) (lf 954855489643642896) (lf 253979) (lf 253979)) (node (lf 106115624206496) (lf 1117009269645541454) (lf 106115624206496) (lf 106115624206496)) (node (lf 8929278100447367282850) (lf 6494019600652427411464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 7010609514903689986084) (lf 3408145) (lf 3408145))) (node (node (lf 8412490009117514285188) (lf 1116987276191432734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906463885) (lf 1098994316951322636) (lf 15906463885) (lf 15906463885)) (node (lf 7449960523) (lf 90169349013516) (lf 7449960523) (lf 7449960523)) (node (lf 3244369) (lf 8707746005082144538672) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 107764756545596) (lf 1138823)) (node (lf 1044931881915957412) (lf 7822320294045380313118) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100948774286038799349235726) (lf 14966439950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 7010609501709550452748) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 1008913529518686238) (lf 2885804043) (lf 2885804043)) (node (lf 2886000655) (lf 138555109474428) (lf 2886000655) (lf 2886000655)) (node (lf 9003002017000365523092) (lf 14161330214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 8781695092272004923406) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059465) (lf 138551351337084) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819259547) (lf 1144030865665278036) (lf 12819259547) (lf 12819259547)) (node (lf 15101305045) (lf 15972810835) (lf 15101305045) (lf 15101305045)) (node (lf 68727732084797) (lf 1098971778305130538) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 88521357615255) (lf 1135006071808557072) (lf 88521357615255) (lf 88521357615255)) (node (lf 6912811079) (lf 9372026976508780085344) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 103363220307976) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 103365233573926) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 129755526299716) (lf 2483134469)) (node (lf 24741897609229) (lf 9298167906335885885470) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 14966489108) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735147) (lf 9003074034455920082956) (lf 8523735147) (lf 8523735147))) (node (node (lf 9731940491) (lf 16644595880) (lf 9731940491) (lf 9731940491)) (node (lf 1369155862660481040) (lf 136352328155180) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1630359) (lf 950367285326413872) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 1098966279941685268) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7674638247921714299016) (lf 1008922877850550356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953559213) (lf 1135017070146060360) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 6936615357632695353352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139544861982818492) (lf 1062952876890751036) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123708011454623) (lf 1117009265484791824) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745161) (lf 1004399483054063624) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 78074720927756) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244337) (lf 8707709972986590625834) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 12886376616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858284177) (lf 130856850292846) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431687) (lf 136352529481772) (lf 113809185431687) (lf 113809185431687)) (node (lf 8855301943827363070096) (lf 9371900847131911159852) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867454554312) (lf 1004417078730031164) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9298276040563618513076) (lf 107762072190996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98966046916740) (lf 6346391609265000529936) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114341567) (lf 1144037463540351072) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1062937482117349384) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 6936723459416915230756) (lf 3293443) (lf 3293443))) (node (node (lf 1315075282931302404) (lf 1008898686111711262) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8560262142083443753096) (lf 1004393985764278284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 1044923083876270092) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293509) (lf 134151828045866) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4899086345) (lf 1008913528579162128) (lf 4899086345) (lf 4899086345)) (node (lf 6936768500368374268044) (lf 1144024267790205000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 679955) (lf 1004417077119418404) (lf 679955) (lf 679955)) (node (lf 132507192107241) (lf 8560081961807954444302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398543) (lf 139651064430718) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859460757) (lf 138551351476348) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827019) (lf 1062965524495695952) (lf 1827019) (lf 1827019)) (node (lf 136905708339416) (lf 801732003874881574) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671579275) (lf 1134999474738790416) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 9371954909019137376334) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 7674611221371986198536) (lf 7047258149) (lf 7047258149)) (node (lf 3358995) (lf 8707709969688055742500) (lf 3358995) (lf 3358995))) (node (node (lf 127004935774343) (lf 900818892124389406) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906611409) (lf 116009215311886) (lf 15906611409) (lf 15906611409)) (node (lf 15906726059) (lf 91268860657676) (lf 15906726059) (lf 15906726059)) (node (lf 3490133) (lf 8781587024572645507120) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 114361826410556) (lf 1204363)) (node (lf 1044931881915941000) (lf 9371846796239801221150) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405666967755) (lf 1004392886789505044) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 8781496932788888633356) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 1144021518340046878) (lf 13624254603) (lf 13624254603)) (node (lf 7449436175) (lf 927840490828185644) (lf 7449436175) (lf 7449436175)) (node (lf 12618104422856315781190) (lf 1004407181917274154) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 16846348531) (lf 134149948997646) (lf 16846348531) (lf 16846348531))) (node (node (lf 88520417976457) (lf 927851487487967304) (lf 88520417976457) (lf 88520417976457)) (node (lf 12013887643) (lf 1144037462735044704) (lf 12013887643) (lf 12013887643)) (node (lf 16980353237) (lf 16376389748) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 936845490254381104) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014166282391) (lf 954868683783176208) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503794375) (lf 1135043461646352496) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 114358336749576) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 129753513033766) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 127557308317776) (lf 4630814725)) (node (lf 59926403964941) (lf 9372026940224896368670) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 122606687879206) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192090831) (lf 720657313769357326) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11610988677) (lf 107215270019116) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766673) (lf 8855337969871575646252) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 1062965522348212272) (lf 6510288981) (lf 6510288981)) (node (lf 134706483601589) (lf 6494019607249497178132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1204243) (lf 1144030866671910996) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 1080977173152399438) (lf 16980091053) (lf 16980091053)) (node (lf 123709622460577) (lf 6493920521460625080328) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544365527102) (lf 1071961175657136190) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123158188531870) (lf 9298167898639304491024) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485861384) (lf 1062965519663857672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 6936642381429482881036) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 104465013653546) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 138550546071676) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206729) (lf 1826976) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 8707601871202370748430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 711647915559436422) (lf 1144021519279570988) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 9371954890327439704108) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 1071972722408276028) (lf 680011) (lf 680011)) (node (lf 9298276040562678857908) (lf 129752305074196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087049461892) (lf 8855148803294062952464) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691421873) (lf 138555109671036) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876131) (lf 6493992579054663139336) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 8560054952304818077732) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 1144006674933071902) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663115) (lf 1004406080392364044) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063144) (lf 10738565132) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375433) (lf 8560136023695180660784) (lf 3375433) (lf 3375433)))) (node (node (node (lf 110512261111943) (lf 1135014318145765392) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488437388) (lf 1144027566325088334) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 1071979317867429924) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 96766553096206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44533509398537) (lf 113262583898190) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098981675319574676) (lf 1080973873812209736) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056403) (lf 13959323728) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 1062940782262845478) (lf 8523833459) (lf 8523833459))) (node (node (lf 4093861901) (lf 7379472327789397770256) (lf 4093861901) (lf 4093861901)) (node (lf 11953940559313576148996) (lf 8855446078252865290324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 7010555456314998652936) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 114360215797796) (lf 3408153) (lf 3408153))) (node (node (lf 126455045701766) (lf 1080962877219536926) (lf 126455045701766) (lf 126455045701766)) (node (lf 14832672909) (lf 1004393985898496014) (lf 14832672909) (lf 14832672909)) (node (lf 16846250155) (lf 7674611223571009454092) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 127555160834096) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597587) (lf 3244397) (lf 8781713131959281877052) (lf 1597587)) (node (lf 15772000427) (lf 9298086841542593069086) (lf 15772000427) (lf 15772000427)) (node (lf 131405532684431) (lf 950357387842568212) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 104463000387596) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 13087801512) (lf 11476885643) (lf 11476885643)) (node (lf 7449600015) (lf 136351522848812) (lf 7449600015) (lf 7449600015)) (node (lf 2023641) (lf 1062965521945559082) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 792721505279934484) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 136352865214536) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126004373065187482) (lf 138555109572732) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1040479) (lf 6936606350433440595976) (lf 1040479) (lf 1040479)) (node (lf 139105067180221) (lf 11812470832) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014031999119) (lf 1135012668878323728) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503777927) (lf 1004379691844468744) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 6051171644292049518604) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 7674638261661448142890) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 8781713156148537688168) (lf 13221568645)) (node (lf 33538393350157) (lf 98967590600748) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192721) (lf 116011094507580) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485263) (lf 747685508603494414) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 17043571204103) (lf 927848737165393964) (lf 17043571204103) (lf 17043571204103)) (node (lf 132504104607913) (lf 8265069181109560524844) (lf 132504104607913) (lf 132504104607913)) (node (lf 794713) (lf 14966718512) (lf 794713) (lf 794713)) (node (lf 136905641205973) (lf 7674638249566820237332) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 1144037463741677664) (lf 12013707411) (lf 12013707411)) (node (lf 139100905971885) (lf 1008922877649223764) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976714698912) (lf 738678308946083848) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443678942) (lf 1071971071261786192) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 303139) (lf 1135043455203901456) (lf 303139) (lf 303139)) (node (lf 128107668906181) (lf 14161084424) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915945) (lf 747685508469276684) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244349) (lf 8560226092389193351210) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11208351879) (lf 107213659176976) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 123158188589152) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206673) (lf 1004396186398179364) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695729) (lf 8781397854696597929998) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927828394321764486) (lf 13087801524) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915996995749) (lf 1135043457082949676) (lf 103915996995749) (lf 103915996995749)) (node (lf 614427) (lf 14966816828) (lf 614427) (lf 614427)) (node (lf 17114800375) (lf 792723705108496420) (lf 17114800375) (lf 17114800375))) (node (node (lf 86871553228934) (lf 774711504548495376) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305052832) (lf 9371900862525073948744) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892515) (lf 6272640657369000624136) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 7010555471708161441828) (lf 3195149) (lf 3195149))) (node (node (lf 125906229469349) (lf 7600833264370896437278) (lf 125906229469349) (lf 125906229469349)) (node (lf 15906513099) (lf 1004417075508805644) (lf 15906513099) (lf 15906513099)) (node (lf 9150666052578913616040) (lf 7010501415318493364236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440975) (lf 103365904662576) (lf 3440975) (lf 3440975)))) (node (node (node (lf 756683911430455428) (lf 98966986539038) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449485355) (lf 1144030864859971668) (lf 7449485355) (lf 7449485355)) (node (lf 102762974726248130400632852) (lf 950356289538883622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 8560136005003482988558) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10035389090457605750792) (lf 123158188548192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 417831) (lf 1080977172347093070) (lf 417831) (lf 417831)) (node (lf 2056347) (lf 15570985064) (lf 2056347) (lf 2056347)) (node (lf 16980599019) (lf 792727003643379754) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072875734843412) (lf 1116987275251908624) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 15369576645) (lf 1117024663211212884) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 8707655911099364409352) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 130852890460196) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824393) (lf 900825489194156062) (lf 97318121824393) (lf 97318121824393)) (node (lf 990906280788394124) (lf 1004400582968360974) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 68726792478765) (lf 6936768482219049484300) (lf 68726792478765) (lf 68726792478765)) (node (lf 3318163) (lf 130853695766576) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 7674728343549600366652) (lf 1204357)) (node (lf 128104447385737) (lf 136352328040478) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 1044957718626762766) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177963) (lf 9002803818478277361676) (lf 16175177963) (lf 16175177963))) (node (node (lf 900812294115631236) (lf 927848736225869854) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7449600049) (lf 136355549347952) (lf 7449600049) (lf 7449600049)) (node (lf 8117540287063797563540) (lf 1062965521677123622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919390896) (lf 8781532962685419290638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114908697059469) (lf 16644571299) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819341483) (lf 1080980470881976404) (lf 12819341483) (lf 12819341483)) (node (lf 8389369941) (lf 15839420524) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 1044928582776586282) (lf 2056435) (lf 2056435))) (node (node (lf 1288081174635470874) (lf 1008905282241953808) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 8412670170696942895236) (lf 9372081013107238862932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8560136001704948105224) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 8707655927592038826022) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 129755123646526) (lf 2483101701)) (node (lf 26941055131661) (lf 9371900839435329765406) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 1062972117538930708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 8707800028486463782924) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957189) (lf 131954482937968) (lf 1140957189) (lf 1140957189)) (node (lf 7583703085) (lf 954868685662224428) (lf 7583703085) (lf 7583703085)) (node (lf 1827015) (lf 950362887279837232) (lf 1827015) (lf 1827015)) (node (lf 13724936101522781798484) (lf 1044923084413141012) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114910844690577) (lf 136353267867726) (lf 114910844690577) (lf 114910844690577)) (node (lf 8389107757) (lf 1008916280579457096) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 6051171642093026263048) (lf 1826975) (lf 1826975)) (node (lf 1139548161054572732) (lf 882808891795603516) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140077751713934) (lf 9298086833846011674640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 1004393985495842824) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7674485122781442850828) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 7231970447087142141994) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 136350985945132) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 129756533358700) (lf 14027448465) (lf 14027448465)) (node (lf 1144046262788374734) (lf 1062937482520002574) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 87420906365067) (lf 1080971124496269356) (lf 87420906365067) (lf 87420906365067)) (node (lf 1080961228892078224) (lf 8855392013067104190508) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272265) (lf 1004407183125233724) (lf 15101272265) (lf 15101272265)) (node (lf 139104664330421) (lf 103364025614356) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 696341) (lf 139654621323390) (lf 696341) (lf 696341)) (node (lf 8523341855) (lf 1080987068757049440) (lf 8523341855) (lf 8523341855)) (node (lf 876611) (lf 846764700003172360) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 15973220462) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 105564391850014) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 950349690724188172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 855771899526365196) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 8781713122063677227050) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 107215269789712) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1008916278968844360) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353681) (lf 1004407181514620964) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 6936768483318561112078) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44531361898509) (lf 16644595892) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 123158188687456) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 1062965523690389572) (lf 1810635) (lf 1810635)) (node (lf 136905708437736) (lf 11007164452) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 221203) (lf 1008898685172187152) (lf 221203) (lf 221203)) (node (lf 106115489988768) (lf 9298113889528636407886) (lf 106115489988768) (lf 106115489988768)) (node (lf 7315726437) (lf 6936741458422261956616) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 7231970443788607258660) (lf 3440913) (lf 3440913))) (node (node (lf 8412526037914533249156) (lf 9297933719155262193694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832771269) (lf 14161117196) (lf 14832771269) (lf 14832771269)) (node (lf 16040960235) (lf 6494001588452941152268) (lf 16040960235) (lf 16040960235)) (node (lf 3375445) (lf 107763951239216) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 8560226102284798001212) (lf 1204359)) (node (lf 8560081976655523119240) (lf 8855337962174994251806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465358) (lf 116009215361044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 7231970430594467725324) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 1080971123556745246) (lf 9597722763) (lf 9597722763)) (node (lf 7449436199) (lf 139654621102206) (lf 7449436199) (lf 7449436199)) (node (lf 729159) (lf 14966636582) (lf 729159) (lf 729159)) (node (lf 111830139851395719213236274) (lf 8781713106670514438158) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 97317584773263) (lf 138551552901244) (lf 97317584773263) (lf 97317584773263)) (node (lf 16845889715) (lf 1080987067951743072) (lf 16845889715) (lf 16845889715)) (node (lf 1843421) (lf 15973638254) (lf 1843421) (lf 1843421)) (node (lf 68727329366077) (lf 11409817642) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521357615247) (lf 1144013271063314448) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302181895) (lf 1135043460572610656) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 104462731952136) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 104464745218086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 130855037943876) (lf 4630618117)) (node (lf 59926403964965) (lf 9371954882630858309662) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 116009483894820) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523735143) (lf 129751768203276) (lf 8523735143) (lf 8523735143))) (node (node (lf 11610988683) (lf 138551552704636) (lf 11610988683) (lf 11610988683)) (node (lf 106114751766697) (lf 1135012670757371948) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023575) (lf 1004410480854859824) (lf 2023575) (lf 2023575)) (node (lf 136905641320629) (lf 10738630676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7674638256168252850316) (lf 1080980471888609364) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980123837) (lf 1144024269400817736) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 7674485120582419595272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 1071960076145508412) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454609) (lf 9298113855443775946768) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877828) (lf 950357387037261832) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621353597059760200) (lf 720657313635139596) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3260721) (lf 9002857878166480322602) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292645) (lf 123157383282784) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 1310803) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 6493992582353198022670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113810124972175) (lf 1135001675037114412) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 8855446056262632734764) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 1044951124644003900) (lf 761931) (lf 761931)) (node (lf 9298276040563618382004) (lf 8707800032884510294036) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 116558232961156) (lf 810734804009205776) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117023) (lf 136355549544560) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 1098966279136378888) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 6494019616045590200356) (lf 3326211) (lf 3326211))) (node (node (lf 1315106069726666786) (lf 1080956280149770270) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1663051) (lf 950356287794053132) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 1062937482385784844) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342661) (lf 7010609521500759752752) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205138888510980100) (lf 1080953530431176720) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 1080977171541786702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1745107) (lf 1062965521542905892) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 8707655914397899292686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26939175837705) (lf 109964048269347) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 139650863104126) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 1062972121565462608) (lf 2056415) (lf 2056415)) (node (lf 136905574121688) (lf 846768000148668454) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1302683) (lf 1144006673993547792) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 9298239990318203011150) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8560054936911655288840) (lf 7315693637) (lf 7315693637)) (node (lf 3391763) (lf 103365099356196) (lf 3391763) (lf 3391763))) (node (node (lf 92370185240710) (lf 927840489888661534) (lf 92370185240710) (lf 92370185240710)) (node (lf 14832771213) (lf 122606285078542) (lf 14832771213) (lf 14832771213)) (node (lf 16846282987) (lf 6494019602851450667020) (lf 16846282987) (lf 16846282987)) (node (lf 3539285) (lf 114361021104176) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 8707908141265799938108) (lf 1335435)) (node (lf 1400875) (lf 7822347315643144585246) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 950350790772703252) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 9002857861673805905932) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403045515) (lf 94569275613228) (lf 10403045515) (lf 10403045515)) (node (lf 4228177935) (lf 954862088592457772) (lf 4228177935) (lf 4228177935)) (node (lf 1777875) (lf 1004410480452206634) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 738678309751390228) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316510998665) (lf 954873085252239432) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845791403) (lf 136355549446256) (lf 16845791403) (lf 16845791403)) (node (lf 2072797) (lf 720652915320127496) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 1044931881311469616) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014166282383) (lf 1008911879311720464) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512007) (lf 1144050660901109872) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 129751499767816) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 134151559610406) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 8781713142954398154832) (lf 9463472261)) (node (lf 33538393350181) (lf 1135043456143425566) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 122606956314666) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 6493920524759159963662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774698310208405636) (lf 900814488306286627) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607917) (lf 1117002670293975084) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973385289) (lf 1071979318672736304) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028069) (lf 6936741465019331723284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 1080987068958376032) (lf 3422724115) (lf 3422724115)) (node (lf 106115557138605) (lf 136353267843150) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714764496) (lf 6936642379230459625480) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884494345342271550) (lf 12751994942) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1008911880453079184) (lf 1117024658647810064) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 1062972116733624328) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8707529812508821061644) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277107) (lf 7674728333653995716650) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 139650057699454) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 950350791846445092) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 6272640660667535507470) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7600770206283894702214) (lf 12886376483) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602810945683) (lf 1117024660526858284) (lf 133602810945683) (lf 133602810945683)) (node (lf 1007699) (lf 1071979319478042684) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 130851816718356) (lf 2023543) (lf 2023543))) (node (node (lf 116560313360516) (lf 1116979578670399504) (lf 116560313360516) (lf 116560313360516)) (node (lf 106115691421857) (lf 139654621298814) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925351) (lf 6936714436824497684488) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 8707628904894762926116) (lf 3227913) (lf 3227913))) (node (node (lf 95119098552453) (lf 810742501530239006) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772278987) (lf 1004407179904008204) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 6272631652368769122316) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424585) (lf 8707709976285125509168) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92918464454789) (lf 1144021517400522768) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288686631) (lf 1008922876038611028) (lf 3288686631) (lf 3288686631)) (node (lf 1744981) (lf 14161313828) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 8781451897892126474254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035244958226898321416) (lf 113262785462350) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098977826827436180) (lf 136352865091656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 1062977070374420584) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 1071947981517602854) (lf 8523833451) (lf 8523833451))) (node (node (lf 4093812749) (lf 7600833256674315042832) (lf 4093812749) (lf 4093812749)) (node (lf 97926681115941660810297348) (lf 1117015867118059604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7231916385199915925512) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 8707908128071660404772) (lf 3424537) (lf 3424537))) (node (node (lf 97318121824421) (lf 136351522734110) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906414733) (lf 1004396184921784334) (lf 15906414733) (lf 15906414733)) (node (lf 15772246187) (lf 8707628891700623392780) (lf 15772246187) (lf 15772246187)) (node (lf 3473751) (lf 8781713125362212110384) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 9003074060844199149628) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 8265096195010743402526) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 950362885400789012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 7674728317161321299980) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624500363) (lf 109964250382408) (lf 13624500363) (lf 13624500363)) (node (lf 11142328842870677880846) (lf 1135006073687605292) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1777815) (lf 1071979318270083114) (lf 1777815) (lf 1777815)) (node (lf 68727329415253) (lf 801728704534691860) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114910844559501) (lf 1135017070347386952) (lf 114910844559501) (lf 114910844559501)) (node (lf 1126004373065121946) (lf 139654621200510) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 778271) (lf 7231754255613330292744) (lf 778271) (lf 778271)) (node (lf 139104664527037) (lf 846774597218435122) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191075032088930599054) (lf 1144019868133081104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 1004380791356112904) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 6124958620587021942796) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 8707655929791062081578) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 129757942218856) (lf 10000375941)) (node (lf 59927477755949) (lf 105564660367404) (lf 59927477755949) (lf 59927477755949)) (node (lf 12396716465226540187664) (lf 122608164274236) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140203773452495) (lf 765699907113009166) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080514063) (lf 1008900880973791267) (lf 2080514063) (lf 2080514063)) (node (lf 132503030800529) (lf 1117005968828907564) (lf 132503030800529) (lf 132503030800529)) (node (lf 729161) (lf 950362887414054962) (lf 729161) (lf 729161)) (node (lf 136905641205941) (lf 8707655917696434176020) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 136355549569136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898681516) (lf 1080980471687282772) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1013431976446263456) (lf 747685508200841224) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443547838) (lf 13959954512) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 352291) (lf 1144050654458658832) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 1004380791624548364) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 765699906978791436) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277117) (lf 8707800044979138199594) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355835527) (lf 774708755769425936) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 131954281611376) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948497) (lf 950356289404665892) (lf 16174948497) (lf 16174948497)) (node (lf 62129722499121) (lf 6936741461720796839950) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927828394254614662) (lf 113262785364046) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995733) (lf 1144050656337707052) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007643) (lf 1071972722542493758) (lf 1007643) (lf 1007643)) (node (lf 16712130791) (lf 846766900637040676) (lf 16712130791) (lf 16712130791))) (node (node (lf 172041) (lf 105564391735312) (lf 172041) (lf 172041)) (node (lf 106115624304816) (lf 9298167929425630068808) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990891) (lf 6494001586253917896712) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7674638258362913259556) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 7822194193255813709854) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027415693) (lf 1062965519932293132) (lf 14027415693) (lf 14027415693)) (node (lf 1925227) (lf 7231862344203410636812) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 104465416306736) (lf 3457359) (lf 3457359)))) (node (node (node (lf 900799099506311300) (lf 107214464598046) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259879) (lf 1080987067146436704) (lf 4228259879) (lf 4228259879)) (node (lf 119311307415701) (lf 1004399485067329574) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 8707709957593427836942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10035389090457605734408) (lf 123158390112352) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 516135) (lf 136353267744846) (lf 516135) (lf 516135)) (node (lf 9224371956932425629850) (lf 1071986467847127148) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 801734202898137130) (lf 2072827) (lf 2072827))) (node (node (lf 1279072875734843404) (lf 9297933711458680799248) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 13490495621) (lf 9298239993616737894484) (lf 13490495621) (lf 13490495621)) (node (lf 15638241445) (lf 8781442887394336833544) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 6936741474914936373286) (lf 3440925) (lf 3440925))) (node (node (lf 128104984289447) (lf 927847086958428190) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062963874826322060) (lf 950362884998135822) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 68727060930661) (lf 7231916387398939181068) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375457) (lf 134152230699056) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p35430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127c8c646058c0a1bf439151938afe078a8c6c527231945fe379917f030d464625d84390a59463e25484af231b0d2c82744898a2a12228c5c505224d46263148668a1bf11bc86f5141a282449a3c8c7c30f21461e287845d0a7146161a28732a30720e43bb51818dbe1b6c2b2517f863644b2420c84310821c5a8bec51122f71bfc3935179892a1dcc42787f0a2ef18ec20f51758a4a0d3c0d084fd0e7d45168a28786a2e7106432251718e061c042b2516f88e61c0434d516d8af2175a8b5c5250e0a0d443a25169819e10828b3c46f0a2612228b2c46f0911458e1bd8484a2c3111c1e883fca2bf15e430f515d879e100a8adc46f0909201e40488069f230e2c25d842b0a36140c2978f911fde1ffc140884f0fb610428acc51309fd455e38290c48efb05f43bad1070ee9021e0b2877c810b021400180868ddf16542bc86eea2ab147c05f8188a2a7169c37645b38b6628fa8a8c45b0a6d453e35786bf0ac9452e36e85250d561adc37c914aa21f051c235910e8b6716cc88b8a4aa29b445c51f514b8e7a452631986370ac9451e28c91412095450e28e9142a28b213c3ff51438a5e45063ff884f0f0e061a892c521224944fe0b680c7033d16ce2d98a3e8fd3132c2e586ec8b671fa42d99129948a28f629084c9223916ce2d989c32252290c51e86bb0fd6292289ec7ff226b213c42647e98b66270c8948a430d3a1fa489a513b8b961a2a3f4c51d0fd229143f5c6f320961ffc427884d22591fa60b2850908d606bc0a3895d097211f43f487eb108620e43c487750efe06140b0912f81c605ea2d9d129148611ac34e912f147e06b45228501096a051c2d951398dfe44de28b86130e5144d652486bb147944ce0b78527209e0c740ac82daa25f44bc898c3451e6d44be1a58a3ea25b147436c83470e6544ae1a48186a2531b0451e5127897a14ba892c4c50a1a14ea891c6290e6944462909110a2430e4c1e5511f9086210288ec50f0a75446e41c87ea8b6711f42d9904aa2331fa442187748efb05f43be88430f12061a88bc7050dba4456292834d0e7d444e3f488430f1144462649104a21f11f43f588390efe05f2886c5950e79442e35586b70ac94426404878ea20f210c3be51058a2214ea881c4af0dd1440603380fca1ff149436e873ea1fb1bcc38a50fb82fa43e63c3884f0ef5423e290908ea1ef1b0487ac4c50dd1074601a81d0a1e7144c1bd8486a1e3024c84850ef8b46168425850ed8be6190a875c093016d43a62bc85d4a18f041405b481f903e1e523dec599218d1e5e3de8796880b167c2f9840503e9439e33d85790b3207fc2ea50e58b0e1b32871c5e704e542062cc81ff2151208624d849d21011e663cc83290f7f20843df50e18b2a190a86fc50d0911437626585d10dd5436e04c821e86f30da41bc47cd8ffa1f3286cc3e507f213fa86bc3950795435601f814ca1a70e5c00f50d186d211e41bb50cf837a15d40e750cd8af6175a377c66d0bad1b9e373849d0ddd205641b8814a197179c30f50c982e605c400f50c780ba07d23aec83d0eb9431628b8726a187157c32147478e8e0002860c05d043e155c0fa50bf82e20c7285ec5850c3d1ef641b87bc833b067406a50bb8cae16aa85cc5f509fd42de418883d102542d61b4857308f20de2859c1c3008a0ba40f450b187e60f8427f47b590761ed2396c4f908011c9639284e90e5942be2ca85d6a15b16542ea46a786d20de435390ab8f9620ce41088328e971a34352c7cb0e9620cc35242678386010413381e0a15301740f9481f907a1eaa3a8c751103d429e0e180490b16079a852c5e90bd613fa851c1c30b121a4c0f4800705b5426e0fb81c3214207942a6854f21354286001800503e6155c10f509f8bda087a3dbc74b0f6d42761b680490b160e1a3cfc83b0f3d426e0f98405801a087a1ffc40509ce0ffa84cc3d508011d863fe87608f9320dc3e45097838601242c581e4a12b2074849c8370f2d42462f9821ea11f14342608538a11b1d8c845c84f0f0d35d62be85d281bb12543c588390fe9036e06d800d01b935a634982e50da1358e4c5806d15ed35766b18d5d1aca09fc6b44d639aea358c13c8d5e9aeb0a2c13b8d74a113084c105857f0ba5421e04f84fea10b1a4c2bd86caa107167c2f3864aa103148429a873d09f2107a3ecc8290fb1177629084c708c614e22edc5dd0a9a176a83fc2a9054a2aaa83ec52108de1304258507b8a42132429d50798a42110c1e88420a0c3148c83043bd8126094405b43b7877a0edc25850778be6191283ac5f5043d41ce8368640a0e31c243838564a0df41540d383cd82da007a1e3c3cd09360f1a836c5f10bde13fa2d9c8010b63210c3f445418b6615042d8506b82da0282834c50908f605ec833c7eb10721dfa832c50502f614b43f0c77d108620023a9c7530fc1417e26385210892417c2738536a0c7148c1c983d108821082830c3930849417e1c985210892108282ec7050e81416e29084550a1e14da82cc6ff0e5519261e883fa8c8f19242ab8646a0af1ccc18dc78f1012215a18cc31b09fa0c6282ac15902d6069a829c57b0ba5414630486190ac9413e0b781a0a09b19543289016a097146425a85010a5d412628c843d097a14c2823c091012a13fa6efc13d05b535660de81d09a3f356401680271a3d35666ef80231ab1) (ReplayFast.packedGroup 6 0x1d243af506f818a206a834c39307854196286853a909f05048b3484388ba2aa241ec7ff226a20c241dc6c1152520de41b8aa890730e0c8ad48378a1a14da418c6d90e6120b61bd83c69053146c8ae481b8a36482a043c51f010d2066284910e8d4f15cc353480f8a4e41ba406c46b20d1202628c90648ffb112c8bb47778a461dda3fdc519232107462bb81d08ff3071c86043798ade0de2202c1c7080914c60e390a085a3146429841c183820b4210cc1bf04310dd61b4837486ef0da41bb41cf837a073a206c51b081911f6235847c8e671474399418b8a3e062a0c2c51f0309062628f81888e6b147439a47318a3a1cc2209c51b0825104628d84108817146c205440f8a36103a0e9c1bd03a507360de81cc8f0720243c14749906e1d223abc8370ead1fde41e88308f8f20f43e34795907a1e523e9c83d10351e9641487a48ed320a43b447d190721f4209cc83902711d3e421874e8f83213c3e9476d909e1db23d3c84f0f4d1dbe3e0876e8feb1f0440c47cf8f821f3a1c8c7fd07211d663fe87588a9720ec2a5474790761d1a347c82d0d1d152e406854a8fe7203c2a544e18ff613823e9c7f909c112563fb84948fa31fd424a47718fe612521c8c7d107211dbe3e9839082731dc409c476d8eda04e23a7c76f027100063a780008e931d24000452b8a3214aa90cc4bd0a5b146429651638986144c8b147378a3a1cda1c0c51507014436292910ca30f14848c351a9835e46a285ac03321691ef60e287bca1b7071c86d50a9838a42a2878c1c721e135a62c48d68a1470b9485152178b3e41da83ac1c720e94176292905c83d3070c0f441e78386079a1c3c36d070d1a6e239869a827f11d409f41e38386078a0f2c1c303c907860e181e083eb07140fa453d8a4214f229dc5210a7514e629085388a6f148429b41f3838a07ca0f8c1c503e107be0e281ee891b11bc246448788de121a245c46f0915108629184208a7f148429f439f86de0e7a10fc1c7043d108e2918422883f148c20f44258a461092213c523084d1d1629287448e7b149439e47418a4a1d0216dc1c905b5377e0e48dde834b149c0d2419f8a4e067a827c527209d068629381a08347149c0d1473f8a4a1cfa3a1c5250e8547f626391fca42b1be487f516f8dc245ba840c1c52101426e127909aa0b7131c82d50558a4e4152909c5a70dcd48462659204a41f028c07f41a78a4e069a906c341030d449e2929126a417061426e840ca4130e4c22683caa40f0f4420052058b961b921c0c46f0d860e02886c6e32219480e2918393096148062d383b4a27f149c89f51ff88f232e28fec5210a1e115429c51fb8fda21228fcc69d0dcd47de2bf85d6a31714648c551f5818e032c00f51518a1e4542297c5190a5d47ce0b29128a3e30f448f7c50f08860fea8f6c16522fd47ae1a28a4aa3d311740d841878a3e061a8c9c1c32325474635d86e88dfb1bf437d85648faf20e43eb47c3a3a21b9a3c2c7c30f09479e2888a48a3cb14448cf51058a424412891c51d2245450e8a1849120ad292629081ab14914576331840b0bf645728b4c527072611348b451e38162007a23dc46b08f545462909150a3c30e2c1d951df8fb61d8a244c4c5091147760e182f2a3b71b7437451d9886e10c455190631549473617991cd05e91d3600087fd0e99475e28281652283147c8a05091838e42428eac5790ac9474e0b983d509fd47463368724a257147c89551cf88d6050423e5127885210cc8938aa4a39b01140f247878ffe213c3c391298a3e44a28bbc39322ed1d9688387648fdb20243f6476b8f861daa3edc84f0fb5472e37f83330d761c9a8e4c037016d427e0e3909ea38f137c268817c891311bc244516388de458a879c46f21e5471602180b6904f20a44135103893e440a8e1c5170c261c8a8e0c6df0b6a1b92242c5170e450e061c08484a37f145c27f44898d7212228dec5170e5146ee22590608f5320a43d451b9828e05f282bc51d20ad46de0a58149003d46d628a872aa3670f4427f51b18d621592525c5190a061bcc52551af8f0620244245057a0ae061a8cdc525233546b627484eb063946ae20c80daa353148452451a785820d9a3ddc84f0f7546961c587f1909e1fc424a51a38dc21b8c2b251a189be44b28cfc52108c2131c29b4a4790aa1f7e41487de8b6716cc523519d8d3a225a8cdc6f90e7d463e36385150e4d46162888896a29b059428f914ca2ff147c1a3917ea29b141429787ff109e1e1c894c343030d449e31d839307a2107a88ec5212239292e399913d0a5d2926233853c909b213c4269196948b149c1a8904e948714741a491228a5712ec21b852a948311cc27f4a3f8b32175a4e1c6270f1f191c626477788a610922d9d14d1496147451f91290eee29140d689c302ca0d1c0c3878f1012215c2d98a490de644b22d9c5b3147e257628b8897865e45ea3bbd14d149614743bb89c3231605948a68a4b0a3a466a3bbc5b30a0a28fc8a68a4b0a3a449c3ff8803109e20e4426877712ba1ba436b889714921bcc8c2495da25228fc0d4895d097a13142658a431482051c8cc48978b66225c2578527069605bc19786ff034e1c9418f85ed21b544a6894918f138605948a68a4b0a3a1414893919b8ffe213c3c3912aa33301b40b051978a3a1b648c2518f947e463c2d986e9232b)) (q (ReplayFast.packedGroup 6 0x68294bc5b30d3a2ab491fc5cd0dcd0ece1c580c110361f5c1d943b5876a11e40b047d5a47e203c0dd845b0fa94a2e27c8402a50700f403f525b817e061283fc4b9223647e423e47d5955a1f5491f925b0a6a14cc83f8aa70d72456c1f486ff0e4541fe92d922d247e11545518443154a0e2c28d84bf101e25cc036846b20fe1b5c8bc507fa4b61424916923f08aa2a8c407897300da14d494147d58faa2ab2549c35125191f569458aa324b648fc2218aa5071612fc407897300da2abc29a8533155610a483f8aa715261b04948915b0dae1b741b98ab107621bcc31387d4a52b01fc949c00f02994a4636086e8a0ff4a2c551925b247e110c552838b0a3648b4557850b097e203c4b9806d0a6a2aac235907f15621bcc31392830dae4a3e39887d110a54a0e25f86e90d3a48d691a847ca0ff4a0c40786dd20fe4a36382873ea0ff25cc0cb82c920fe030c73a528ba47e115492d52898fbe1e328e7c69d239d4a1e3798730a50b00f401b83fea507203c0d8528189f2100493fc3fb00860e1a8e2c3fb011e471293ec5110a6d1f5639891350fa949ee01f80b6a4f30f4c2b2527789b61cc293ad08b226a46868d0912aa4e712543ec83b2a47f48fc92d5179a2f20582938c5e10ace16b4937c60324db1f4c409526b862e13fa934c03900fd499e1a28732a4cb00540a65263806e0ff2930c5590d95497e04c909090371e2c3ee881aa4bb0e2483c525b901e06ea92cc6310e6d495e1b983fea4ab470437e8726a4a70f541fe525187161032927c2a901f949362c0861ea4970f4c27f4829a2120622407c8290852203c91fc50f155a48962648536a43b0d248eb520982ca0612407c80f155947660b781a6a1f3051c23d471d8e3a13fa4ecc5050a5e059445ac7ff21160612407caa9105210a42d988b51556173415f880f155e20ae309868a901f2aa4281880f1056019c9168503116712f4459482b8b6620a445a8aab057e10a40998131014602e44158aa5019e2764916816502f643e40c248b5886e10c45518aa500f64822407caa90a0612f4916880f00ce22ce909852e901f2aa4281882b154a20a42d991d915560f4415f84bd085222cc45a81b5019e04b42108423016212b41cd86210c76203c55883410de61cd489e852ea3b3476421b81091546482626585d1241120ae25e8829085216cc2158aa300f6443c90e8373154e20ac23d8ec98b622004297482b8b6601ec4148429243a48fa3a9c40b0cc61d4c415482990521174764519182b2007a837c6f30e653b2655484bd249645dc4019183248e2aa49258ec9154e2ab425e922510513b265568505097a20a48bb88030fae20042d885b308fa11ec34e837324622a8c2238aa507163b245569177100216c425e850508f616cc23e869d06e648c455183a90b662ab425e882922ee20042d8850508fa1a7423d837324622a8c2238aa50716117c2358805104e441c3ff87db211614643f8906f13b2464436c8ab0a3231b5c552838b15561a748c88aaf0df21b9c39e85bd0c8a179c24251918a0a4642918c4cb0ba248c41e4524b955a48b60a3922d154d49264228714a48f019c0b0524587a2107a921c5110a791b5631584108d9f1b542a886cea483132429f523f828e2a9a40fcd59103e0ab2414c8291e7d04fe0ac813ea47b167c0fa523ba0da1912414c829155948e6314873687230e443f95237898e14da91ad11902c1489e28684c10a6d43ce26190f2a44701242c581e89087422c3ff82d0906f1be439e4829906e210c9118829097a45dc4019183245a05828bbc505243120de41484c5106e20a49139223097a4864401918302c220a4913921910061f5c25e9223098a16cc0a091771526139c360848b06e648d455183b107120e2c6ca8aa50212108291ac07b0ba20f2c918c4ab0dd5488e9119231108548ce2e886e6a46320a491184bd244b141490c88030fae13142898459088e2a8c552838b244948be37583730b4e0eba916c51322ed48ae26d8716a45312ac37652239052489c03385b3243a2a8c25f9222a44f13142828836a44720a4262883700ce488a850d0a10155488e2d98829243a2a8c29481b52446486440187d70a261314912ca930d82456c1b983af0b4e1b04373522387120e2c55280cf24430f44210521f8c520d1439b521d86f6443a8bbc4c5028220ec8b24829a2ee20a455381470a1212e422e921b155145de8bb8829154e051c28484b924374864909c8032417460c0b04ec9a4260eca414caa7028e142425c8ec9023a117422c844708be2aa40da8aa3154a2aac90c838b100216c423d83a9028e142425c9219100216c423e869d08f60dcc4028827220e1ffc3ed851908d61fc436b9191155e145c9058ab10c4e20a2905c5170a4e485437c86e903221c8c24b83dd09fd464636b86d9156245ac310840b0cc61374387817c9d933b248bbcaa90992457628785369d93019c55381470a1212e423585b30a3214a490c81b50ffe20042d8847b06e6443c55183a322ba02c408187f106021b64558835120aa053c764515d828e12e42849219100216c423d85b300ce0dcc8878aa307520e8c1ff85fb0a1212e490c8805104e1ffc3ed8529036a146423585b30fe21b5c8ae812d05460afc3358aaaa2bb02e40678197154a104431086310e862ac2887c5d1078d43063798a42a143) (q (ReplayFast.packedGroup 6 0x2adc036919d2469061e0b284b9028e14242648711242a1dbc1a0869d030e444c23e485f8a2206bc42f886112fa260435bc4c90d6d22fe82d8ab88bff06b40d785ff117e232e56e91ed13c922fe25c846b099222fc4f386f30a1e416c29b89db0886277431388c387162ac245fc4b9028e059445f917f25761e2c82d918325ad22fe8bf897e8bff12e40a381ad035e22fc4be89e515be1c141a6873f093a143c82d8537156e10a4221806d0bfe2afa45fc4c9222e26044f487118a1e416c29b8abb0852110c0368ac30bff0e2c40d4169876a05a43888ac90bfe2a5a000c0a500011db602080b68e231db40b492c30e2122de1549188908b026400f4711876a1c4456847f981321fe2404d04b0ffe44d484591a113c91fb698192a88f831aec373476fa42a0d5c8ab476d876a05a4961871112ba1aec54c47118a12412c40085b10bca1a3e0a3847c8bff1aec4ae45e58d3a2572180d11715a905a696183010bfe2b241da8ad115ba412c40288271006460c40085b1220e1ffc28c850908d6051c23e847b13ca2324465869f0d4206a44be8161087a01ac036806902d220240be80ef0e1e1c341ba86670cd61f043e285e50b1e152a0b4c16702d2000600087cf06e917fe1da85ff0c4b2b1456592c3222e4b7c5664623883211a22ffc30125860ed43b689e115a606a44bc88c3117e051c284846b2586445c56a851d0de61b643b7869d08fa48d43f3911b0fda01b403491350fe2211439987310e220bec31286230c4e17fc34783908edf16cc4bc884d0ee61f9c0b0806d12e62aca3b6c1470a120ed48c58801100616c48c1847d0d3a44a43b6897f02c216cc036897315711db61da91170a12051c8c588010b6211f434f91070ede05ec0be870f028e14248c588010b6211ec017847d0ae60da434e8805104e200c8c187ff0a3211ac0b085b312e61db421e80ef00da199c55d88b706ea1894311854b0f891dbe0b4816709be051c284918b100216c423d836908fa1a7440191830ffe44d428c846b02c216cc01489730eda01b40348abb116e000436c87310fe21894313876e8edb26043b68974a25314240a3918b100216c423e869d08f6200c8c187ff0a3211ac0d481610b66445c4b989e913b61db636c83a30fe10c06961818303660c043b6816522522b1285ec2bb06bd1db6070876ca14317b485e476d95a2051c284816523ae462c3ff88011006422c88385b1230606140bd847b02c20224014804d06d2051c23588c905f61db48504301876a0c0456291d7222e0d245664301a5860c02981c32506bd0c061da91170fd60c02980c165225344a484587ff23151fae0b2917f068e475c5694301828e1424235851f03062b548eb918b06021ffc40088030b661fc42d8918308fa11ec0b0869d074625cc3f552ffa116496a97ec4c922a14a269448410a5f74bb42d952f98dfe0cbc89b47c38df2452c36e92150e7a0d5c3e152f78126087a97ad2750ffd4bce2228422a5e30cac1af52ef8b121b2a976c2bd06bd4bae0628184a5d30dcc1fe52e790161dac07e515586924552972c5010a594b8e31d841ea59b0c6c39b46b78df21b7490a873d06ae476c37687290d6e1aac2ca92cca5c3171c37352df8db247aa3f5c9db15721fac55d52dd8b2a45c28cbc6f3232d4b6e39f874323b61bb4381870125b316542bd8564a5af05840368ab8813f17dc04f821ea5ab214c8d052d3808207a2968c54f043d17262df85c90ac94b3e2c092cd8bce15923f9c7f30f9a0dd2965c70506392a8e0608aa3081d4b262e886eca58f03040c2497380ce057c4b99230a58b079400181f2a58712e425e8ac4a5831f3c3ce52bf9fce11e4761463f8c7e18f42b252bd8e7a1cfc31083410fc71f8c20852bb82ca44aa95cc165030d1f8e3f1879103154ade28891caa56b156436652b38fc214ba958c08f016d4abe25583caa55b0e4c20f52ab8dfa1c8a954c16502f94a9e4039218a54b13ec20052a380864a862c38386a53f033400f4ec99d9211f294bc3870b061002916c05d03e9480634e90858c2641fe28b86ff06661caa324c4450c9141be37c90658dba1cf2557c527095612843a2819109fd2ab636c906e9557171c2b24aa987a2109a36ac38b0da92a9e178908505f12a963ef8804954713740c2497386e611ea41ec45b0a7920ee2609064901f015c1064461898e118429f47d5a20e05ea1dacaad0faa28f455683b5154e203c41d85b30b9a1ae4373480f955e2ab44078973155220ec25e883d22ee200c8c18aa5154601b4916816090772ab4407897315522aac21e8aa5154601b41da8aa70a26141425e84c5107648041b9915a954b0ed45539163155a20ee1da883b154d0ed65549297076a2ab40a38505101e25cc2d985cd20fe1d9c40191770ff610a42198aa3154a132c30985170726418c1e8868b08020f2c05c82a30146019c07b525b82ca496a94bc1471552141425e8aaf076a20f48bb88010b624a5c23e43b5828e2aa428284bd101e25cc2d98aab087a45dc4008803155a16c43eb918308fa1a749198aa300da0ed42d3907ea53b1654322528f8d3a11f2893d1fb0e212ac628e86d9251d20f6214880f12e6140c21c843315462a94893839307a22ac420f86f30c4220f4297529b8816291c398481b818205848c1881aa4032aa429688030dce1f5c9005299895e) (ReplayFast.packedGroup 6 0x1be4197939327114e569ca8fdd1ec6090c7045395a72a3dbc11c8e18a72b08dc11e8de4a727145c30c8728a7234e447ac8dfb04863ec29c8d371046208ac6f25371a6e23dba6f0cde11ed208b47084de1846208ac6f0538f9f5237d41218f52a7130cbc8cd86f90e824e248d1536ba71e4dac6f8822f1bb54dae11a936aa71f384c7b6822d1f594e369c6823104863d5a9c6cdf70456378a9c5c23520214e262f385f3266a1ca29c3d3350e4d4e16082811f08414e0e0028015029d4e06001800f029d43a633690e8a6ff063c04b80d4a6fb46b4394537b8b0a07929bcc2af06bd4dde3b5880aa6eb0cbc18c5373888614da9b8ce19045a3ec29b7c58903c54db66df822b1b754dae1238f50a6d301040f05367a08e49ea9b2d10702f14d8e6ea8f45046a3c3a9b0c20303c14d7e00a8154a45b411c8fa80b68d8716140f141818b3e48b20bcc17909a60602306c5150c1a1b0c39144cf881e133c296535d893e456a9abc4ad02b2056c9ab8420a6b70d3c1e6535981a64d5e068801ea6ab01142465353808a012424353518ab61584322534f8b2a174c9a6c54f0c894d2e0fa86e30b3e1d129a4d2f50a5d4d1e1a091d682ff0c9c0bf534586320c740b9821ea687135420553418392071c18c533f8a1a1304243851f87d6489a206c78d0fbe1e2c28f80c107161f4426a840c8fab1f543c4533b89b6102a99cc4c10a1a4ce43498ddf26754cde8ad933722c94cf60b781b2a6771b342c38486a67345948ad813d266f011c0a6533589d213ac18f52cd868e4b3495d533388ca4cc62e783caa65f0e4c20c83caa65b43bc0fa532b90ae442495d5329854e2c3a993c21f0be617b434351f5807e010c24343cda61e0f3224ac7df09290f368fa81a5a61e06940d1815b07994c9603b8071003d2ad60208ab4a647023c06c5321897a14ba88ac70522294c7e3fa879ca63b05943c3904aa63705941a39146a63306a41b1531789f20fea98ac34b02de0c72989c16f034503361cd80cd08410d8e1a58362a623157c36851a180f64682525c6d914954c3e0b5815903413b262808ec8a61b4b041ba413f82d604fa985c34b03454b5e0ac918c814f145c96b4001814e0002984c5ad00de4c1e3ac8816a60b05ac27f530382e20b6a97dc6ff25af187439452d18d320b6a8c8c15b232147ee28791fa9d470d2c75152c3a31a127c88e529987160d0c3f15175a53214ec24e849f22e94a6627584e9069e4a64955c34f0e7d469628d91a4a51f1eac156483d8a1e20f2940c4c708c614fa939c51b071649ca909c1471d5d48362fd8716a3f7117429e47e3818a1f8a40dc38b10351d7e849875ea343173c23283c6a2af455c8fd91a11f32090c6f751fb844608e411b8df0a34308ac1168dfca2af455c7ad8dd904623d3a8abd1571bae08f47a8519d844608ec11b8faca31308ac1178fd6a2af089c1128dda9f433f6c70382311f4144be02291138b1207a2814c6292051206e036881a95b312f45bb4ac7845608dc7d14ab58b0a09ac0f448d591aa2892559c347161923561a38b8691a747ec87e48cb855e41d245dc31d20ea0c6245cc005043d217e227853c9013097484f47eb81264b423e1c2af04e9189610e8564830f0ed40b48187158e189497e8ac88c4b2b1c97c862515911dbe8f2851108b6184c94091368d6f184c3244187876a061c0d681af02d21fac40481ad0ede4bf435b89e48efb1df40b0476f8a2206b40d787c313ca1dbc4be47c38a2206b426492250f86217c2ff869d23821b9c8ed85c10cf2234c46a92aa90130ed440492fd1195202697e8adf13ca25f41a6905d0c76036c3f6c343017e3a123f5c1ad035e25ec4f185ff0d3a1fac8c28ad88fd717fc34e816515ae13248ed917f15b50c0637c9136830f061c96183010fda1faa0abc5170c260fea0a8c157000e05423f6c7ed15a22a642d986bb247d1fb61da87ed10122a742d9833910f30af4415c34b06bd20261da88090fdb1fb40d481470a1221e455988b90d3a11f42d888010b6614b415e85cd085220aa45cc6e70b9616d42e088bb11721bf48e14879956a1aec4b847ed83660b0455a869d0d761fb44eb47eb830e05a41da8ad712ba1aec54d47c393d221e443d87c2830f05a41da830125861fac0c34ab380da484c3fd49738996172c1e147eba58625cc96191130fd62a644f0834b156544ae15e85b2830f2b3c56b81470a12412c40085b108fa1a7423d880323061ffc28e846b0db21fc40b081870b650c06961816906020ed2894c59903e91fb60b281470a1211f440c87e7064a422c906835e86030c0456b8ad115be1fb44f2834f153a2ace19592fa8fdb060c3f682c103650c0655983012227051c284904b100216c423e869d156b48fc2d947ed828e142482591d710020d0488387ec9567445c56d4a9788be04b24b9cad125be2b720c3c3a312e62ad20b4c3b502d2061c5598ac90a22472c54b4ab3835a277c5598acd02ca45fc5654ab3a22e2b224bac00500fd061e1da818702d121863138e308edf46742ffc1650972051c284923508fa1f9c3f7908b0f0a44bc0c24187830e17fa388d2bb2212215c1a386d92471061e0d681870d6e279428891cb13ad1ade25c81470a2214240b2912b0f1216c49478896830f06b40c3887910f627a44f285110d6d061e25c81470a22142442f818720b6)))) (q (q (ReplayFast.packedGroup 6 0x15fc655c04103c931ee34681c098e3003410f4c69848631e262cccbd17d2089c6514c278afe309a61ac75d0155309e1038c1b80760792603cc07048e090c6694c158eb21e6a603cc65049231c2602c67b05992fe6171832097ef2e643188b6e975b167c0f84ba786b230da5d2c2d50d352e7e2cc81f094eb01740f749cb8bc2180a3dfc05703e51ebe2cc81f284032fdc5d289cb0442148c2928c7b04021efc3d78a75197908065d28b9f0442080417182ef1a2a0ca45d28b9f066213c4277870f174e3422100c20102ee30b25d3c2590641272e291852701c2272c9ed4ba597ee2e9c5e685230a4e0ad415b835901b62e944e58bee974b148c29286470a4e036c4b7894b12c625a431480c518152e7e5fb8ba70662080405182210a461494293826d173e036c04c80df27be03841858bad174a29d6156864d0c8e3444291852514e92e9602580e10f5a424c3ab93c118ca2e94011806f02ee30c460a811127020bcc6368483074e31a25d6c04b01c231846548bad005a4f043cd875900de05dc61d8c1b02224e041798cb109060e9c6574b9f86620804051826d04ea2fdc11085230a4a2e7c5fc8d110c8e4f2c3268c5927821e543d58cbd01ca0ab25fcc221014609d45cf828919792e7e5f98bf927821e543d58c2701e62e7c6028c07186a32ac6054c358a4614943378646984f148c29282ad0c9a191c6058a758c5629d25fbcbcd06620804051822103aa1f0c157826d17ee30d46138c0c973f148c29080e101de03cc5cf8c050cf233ba655c657055a03849f04c27984e0a246884c2798f24f043cd8761184d323e07180aa984f00b46138c3a98ff048c3444c35a77e02649ef820a974f2f341988201014631fc0ea87c3055e09b41ae8bf7174e026461a4c7f8a4a149c6728345068627524e5c5230a4e030c05f89ca98f70cc466e4c358a46149c9df820b02124f12613c08901562ff6290852701c206ca5e6cbb918a92e9e5d38bcc97ef4f5c9e5820c974f2e9c1438c26974f2e9c6554bcd981633841428cb69773148429381b4976f1a343514a758c5229d25d4c6f322852e9e144828318064efc6424b9d83fa286602b859f03e508061988c7f0402148c2938a1901c203a49ed4a19844231fc10093d5004e07343ca87ab0a46149450c86470c9a0ab250ccc7b1a21080663d8c7f054630d42918527040209bc1368a19011e097406f8ba900ba09dc5d34a198a46149450c9083173a2fdc13b8bf4973b09ec9e44a19993e09ec605425d8a46149c674420198f631fc100825d17c628645ce4ba3a7962f3250cc5230a4a149c8418bcd05022efc04c90ce840331ec63f82a327aa30d411085230a4209d40498bb70f2a1eac5d18bb91a024f7c60582010c9a197432f8cfb19e60f0408c846884030a0464482a30a46149c15680bf0186272c100868314312e8e04985230a4e4f2c5fe8ba705022e7c06d810317452ff69e593df191e0a0413f8c0306160bf45fe53df8a46149c867c05301bd33be1e08468992f148c292864698f731fc9ea93df192e31ea5dbc1bd03a207340e790cf006215b42b88bb6992f097464b82210a46149c1448c0d01b6038408382ad0cb2194c67753e18a46149c9ed4c7b98fe31ec9ef4cf78b1e16b263dc5230a4e09f4141828918f62fdc02e808f01bd325e0de82210f5a424c0e881cd039e009c018856d0aea15c45db825d04fa0fdc64b4bb7976e33da9efcc7f054630d4136828305122f349df8bbe98ff32f463f825117d131fe65e8c7f19ca148c29285271a0a0ad415b835901b61e3c651829518193416292852706a533a608080da98ff30d427884ef06820c7c67482ff18fe4efc9e58bf9053a32da674c25304a214942938345068627543e18a0a984f0a6463f93bf053a2fe25dbcbb7184e3414674848300794f7629185250ce2191a9edc0db18194f6608280daa7af148c292866d0c8d4f5661a8c78a7a7182c2b253cb8a4614949e54c5998b20a0463053cb8be64f2a9e7c1650a0a05ea61acbe9279e30d29e8c341063d4f3e2908527016606ca9e6c6ed0dd216d48a752e5896a4b929e5c59f0c954f261408c7aa78f1d5c3d653c580a6035a61ac1d5178a095c1308c37187609f46268c3b04f609dc5f78c352787167c85453c1805a07329dfc5230a4e02649dec05d01bd4eee179848305e14ee60138d58a76f018c02e8420a76b17b412990daa76715c49d89095a12a180a8b9c5e70b3e19bc8b953b1805a35629d7c06f275b1f3c3ad53ab818210cc421818aa75318c439a53a78d260b6a829c57b0b2a17cc82986ad0ac94e9626285150d72456a9d1c6390732107a9d0c51307a21114307838307f500f61df857d007a0e1a9cfc4bb085614b29cec4bb05a14e6602e934a954b10c431393990e621244249852d154a102a9ccc85510ae1f7c403840b091e14b29c4cdfd1eb6091c7eb53758b8e1baa463c11502460ff20b4c32f02d21be48de41698a2e4e649c485610032187410f861d0df20cbc393816921460c620b4c61d065e4e649c4800b003205a41b080b702360d7a0b4c6f9065e44dc292939927120dc48cd84a309fe0db42b086e30e820ff40b4915706c2049c99e84430c8905a69cc938923361be4197801d0dc2231c9ba82db06c2463c0b4539b8012005c05b5399838e0cbc0e48318a72f160c2c38724a713) (ReplayFast.packedGroup 6 0x449a9ecc2371ef54f560e181c704d94a3e1a6928f0a754f460ea87c2a79704f418e53c9856e0d9a1cbc39700ea0f229e2c05300f94efe2a7855f0d954ef62c4826119553aa6754815f1a994ece0ea8186a49f08349278214a757126427f52598d2649629c7c39707954a7e2c281e88193032494f537385820d929b0c58903cd4d1e2298422a68b160436552d58f164b5299dcfb11f4608dc7ac53118df21ca297ac34d20b9203e4078214a5c70adc1af52db83be09d2962cbe303aa203e407807ea5530d341b05291869a0d7a947c49d251949662c486cca10f14943829087063d493e02b81f4a43f153c98851ef83860bc28e8c5890e5546fe001800501a9448626384492241463e2dc85c522e146267b090e91f3d398e73f8e550456398a7edc36f08e212c2703ce0708f236ca75dcfd11fb611e475d517580a600dc040516f8dc20b6a8a4c49b0a71450e22885390936127c21084fb033d44be12393b2a2570cdc9bc51278db2487a874c223231111b628292a8827311b409c474f88da1d3a867c339193d2aae2c38aaaa067165487450318a1e4dca6f0c03b26c11ff626491da8e8b14943fe41d1837a07421bcc02f06f11a5e34b855f0ab2191434c8744957b130455e4d11835a45d2682c2ef225d340628892248703130c1c04cf38dfe33a6199918e99cb0b548b74ce18c4e4cec39a452b8a5610dc40288270cd5334e37186e122e245243a0440b88560e2c2054cc785f20bc434986ca995305bc29386ff237d328e036924e993f1aec3924c9b88be0ff264ac36d06e247ba648c4c10a1a456a634c3710ac20dbc2ad845118d132261b683710a1e11741fd4c85856a0cdc1b34c75a0623fa4329903298d3190c20f4c678c86109a630c20303c931766f0938e989b0af42e6821282af117c0ab4c4983964dac122938c98830c4427f4c378dfe1ca2618c44502af0db41b88156981b114c1b8836f25c525ce1b6836f12e5302e10291cc980f08146574bfd898a121a5f1c1d5055e08525e6d07106392ea619881d505e50f6606483d908412b0e283912708f92af628684869557120c1c349c38b7a2aaa40cc4b9103125e626486dd25b51c6615589788e271c4c268871892f31804333478f818a02fc4bb425d853a2ee41b38bfd04022f34292852704ba27a42908ad52286475a12ec25d053a32f212ec97904ba08045e6878f030e148c2778525231e270c3188c7917d234449e086470f2a193494749c38a4614846038abc92f308042938bcd0f1e061c2548499252227923c7c25d179a2ee414e82010a4a149c1ae834112f21e3c4f44979a3ae25e23c7c5230a4a2f146188c3b27821e543d582ad0c9a18a43c749798402148c292852115aa2af45e28c3118764f043ca87ab055a19344e148438a0a4d22276c1651751134e90c9145031509765f18bcd04ba13b41a082010a4614844218ac309a62af44bc8ad301821bcc0c4879110b24ea2271d2f52431134e1a084bd17de301c27184d30a064eac4bf44e389c614ba603c4bd1582140c9a44ac389da12a424c91d1180d210e29185250a42260456a8ac3097a030421988430311301e1008521268e2b42601c18917eb1e4442c925897df134426f914089db080429184a90a4a1484293849913d227844ee894d097a10cc27689e723a22792276c3410de6140c29684e38ffe44d49d4425d84022f342d9829d0a46149c271825d011e4ef410544e389c60a7410084ed21e230ec5f78289189913b614e8cf309c708045e68187020604742718be309da2fd4185880927760fea5fac29d197a30346514bf3870e0fea5f1c29d06be2ee25e6c29d17992f5e5eb8be3192608dc62e4be3844a33a25ebcca918c208ac6484bcd98f2337411b8cbc97732ee410083b5053a30ec61f8bcd044a08fc61b880918912f3661d8c3f047a2f125d3ccbd1946089466e4ba3993608ac666435380ce03fa14ec4f109de0a749e8829d174e0d4c5d18d0506b22f348678bee979b2f345e28231187d2f3610085230a4e2fbc06d8bbf857616ca5d1c5230a4e300c06d810f18810d4e1a9829d04022efc5d18295174f32545d38d04977f0d4c14e93dd19a52e8e64f8cd7051a08c4115823319122f8c63a8d0103ee32da1a9c29d04020ed41a98d11052a328a3ccc59903ee15fc96243538a4614948958646853b08042778353179a0a749da85ed27ba4d1410f82d5001a001400c809317462efc6338cc7180633845eb8243053632140fa81ef0a9a0af430f93c10e161e625e4cbe3048631d25dfc29d19ba0d4c8a1820127ba17b4277934505aa087c00280191746024c6348be897471614603820503c90a7666e8d09174633948a182010492091414e4ba386a633948a18bcd0402148c293809921b6036c06f90cf0a9e42f400181e517910a7614e8bf3177e426c8788bf50532302a14ec29d052e4efc8788ba2a77f31d484d8c8899cb0d4c672514384020d0c8a1537b85c60c728a1c5250a4e0d144f44c5596ae18c459b4c078bda071c25384a9213616142d2856486a714942938c5506b20d4a5f0c0bf018628725e4cc0717aa2f241228be0a19f148c29393d89a2b342466e824518f120260498808981b09ec6064cfb8bf21592679cc3b17de09ec61b4cef8aae087a674c22318c9334e66e8ca30466342265bc04126f532c62a781e4995f)) (q (ReplayFast.packedGroup 6 0x1afca86c5790dcd542e05780b5003d1fce1b487f2aa131b743a155078b3242a267dc47108e613cc27a8cfaa15715cc85555058afa0e1aa81c3a706e942ae23c90d121561aa2352c4790d4a434221fc651080e10faa80c5e3043153fe30b83fea9fb0efca7a54fb801a0014040538d801a001403e536ba6d64e3412482331bad15d632989ca83a715d401881d2a9f315b40e954f79e663cdc1aa8f1ca9eb15f42ec54f388c648daa78c34f02d153be0b5819e89cf114427346a78d1a1a9aa76cd8d07524032173c2e71bbd53ae007801501b1410e32b865d208553a631394d2a9cf059445a9218a28f05948a344d382ca134aa72c32d06cd538e0d585dca9c34ddc07d54df86a205bc946905d095e497c0d354dda75a0dd28d8c03b03cf15fc0f3472188ea11bc0aa471d8e421c7281ad0351fea19547f750358cb2195c81a460d8a2a18348d88722a7c70bbc9f154db809a008c071806ea9b3159c2c883ab0cb616b2a6bc05300fe376e00280d8993f376c64f54d582de1c148b5925f063d11860d58460a6f70ba49bd5399a6964e640ad81a6a9a71f6c89a9142a9a317b42f4831ea99f107c211839b01a91b363698bfd0d99533604480aaa713015c0fc80829bb7376c9c482370472384a9c4cddb1c06090c9c44ddb848a091c11d8dfc993f327c6ed8dd904924e226edc23f1bb5327e7b08de3047a3db219ec33d193d41a62209068a99704ec0a6545988de11cc3694ca38876328a93bc43928b1450e208840f092649da273c0cf228606ac27384eb084212b40cf54c98e0a1cf2a63c0230ace53161d48374a987096494f52a7a54e449aa60c0e128fa2c9c21d8b46a97f145435c8896a97b17b486d52efa5de0bd2a2ac147010d452e8a591c295471f6c8458aa2891f1e34a2a87df091e104241cc50324311af635e8838a80350043c64839898a20e28a1c1ab228545d60809174a45b11bc9165053838e414a206c42f081948d625c9234a2674d048995431a8620ff2a5dc68907d21a0aa5cc3d30bf152de03394b58ba20f22a59c2e5017b1a4c36940bb817602f2914c49b245152c62cf90eca82b0264a0a539d88724e72a57c61708ae1002a56c5bb29570e541e154a980da3652a53d08b22a9376e1208ddaa28b1b7c3764cd7a4b6451490c4bc99792335aa52c5bb0dd9528e3838709138641c436f86eaa9430dc41b68402a93f1bcc38b549d8b9a08526d3cda701de39aa42bc34910ad526e90e8b9aa93325ac0368a68a92f11d423982da8a97152c3514ce18e6e124c67048578de620a2403c807281920a69d48857018a20a2a4ac0672461513e1cc8420899f18c421984cea79f513c9e78b28a89f10dca27549393860ac410a54918db2415aa47c6010e2d52362629166a54f4a9c42b548b8b0e0feaa44c01300320dbc06a8420831303040c454858b865212a43c1d505e152162db8564a9070f54050548184623e8aa3fc61708014bbe97782f086a7028c1a9547da8fa264421e8b28999716743224c99999608ac64c547d887210dc4cc547b8c26115c1fd547988e61b428f7c1c923dd51de223947587a2108aa39c61d0e5551c63009020a5e70f44979540788de148c1e884452746501a8d9c523236551be1c28486a8db148c1e88445274619243078607148151ae15b9290934f03144d35469a0c6174aa33c4ab00c951962d6946386ea51863e38812a8bf019c5f1545d8c020aac335545b87a21104956545980da03f2a2bc5232746290297fd2ff0ffd501e9d09406948315948388a40a8ab1e3484587df0ffe133aa29c3d10e891dde1cc8776a8a3102c59a5443886e1e1e0b285050f0e14b29e7c43728854ace28292b3279d513e2188b22a89b0e64258544b8c3a02cc19e942ea893051c572401b8012006c0a6541380f60ac4a0954478fa2200a669ccd30e7d51161e880cca88710ac59a5441845e3c02555c047155550fe828872aa87b0ccc89c541388b2504a8dac6c72369470e37c91c2a877185c15c8274a873148c1e893a1274641c427f9437819a4322a1ac349031550ce01f814ea863160c30f542f83aa0ac413a5221888e4882a16c5570c3d50ae2b1861ea85318ac1505427870a0ff2a12c45906f60ff28a0c5032281508e153852aa843014c00f541f88be04caa0ec3310b654a5e94b83fc905f1174847454b8a9620ba658c0410126095c658821e87b3111c1ec541b88be0ffaa0cc43901fd505e03d8132a82b017406a4821904218ec22784e709d2107c255873c80e70dec26190d300e60f12a09c0b302654526287844322924912a08c4430a71503e86484fe87070e0c648540d8a0614ba872c48721ca4592423c827108d502e232868aa81319c439e46c58d8a1acc2b252bd818a4af2a03d07109fd02f605e8746a1bf130486f540599b232e411f8d02a807131c1c984490789434e1b790d2a80302fc3b48ca290bf1d743aa48218c76113c42f88210a6d4ffe22880cca7fb173c34253fb84463dba9fcc5790ba54fde17c8581198d442642b910925714fd603d83caa56b153495a53f383ea0e642cf8426a7e3167c10953ef8aa6156c2e953ed84161ef410a4c678ab60dbc2b0837118cd4fae04793e6a7d3080c9de53e780a603529f2c2af06cd4f8e02281e6a7c3011494f53df811e03529eec80f00ea0852030c1ef03e2018487753dba26a) (q (ReplayFast.packedGroup 6 0x55ec76d837907421fdc781856f06ee2edc78682212ae23c04020823f0e1e07940f08efd0a9a1aa474d82e31dfe1a3435188350f9a0bf4774837500521efc6a046a980661aa25dbc2211a9a16243a581e5008255c21bbd57b1db617ec8688f01047e3bf40fb8ee906ee2edc6a64377aaf63b6c8688f01047e3bf41028f0703ee3ba42c887f71e06080c6a083790bf63c3491883770e1e1c9458e50d18fee3c0c2b78379074255ec76d82210e96434498589af03ee3c1c6a08ee92acf1644ac650d1aaf63b6c3fb8f030ade0de41d0874b0bf60884ab48efd2ace0104ab58f0d25a615fc783865d0a82204c3e38dbf1d36458c0a84dbf806643423a5c74b05d200cc74d47f7aaf63b6c110858b0092425c0f487f71a8231840fc8efd1dd208fcac88f008fef55ec76d82210b16425c3fb8ee903ee3bf411f8f01216655f23fbd57d2af63b6c11080490b161fdc0f44379aaf63b6c11083791a82562c6df81f71dd2563c781858b009207a4abe87f785c61fdaac8c2dd0fed563eac5957b1db636fc1028f0703ee3ba42c883790ace563a5dbc2e50fef0bf477f43778752159c38783770b5e3a6c40982e30fee2edc77f558f9a820ea4ac6c5af298f204c3e38e8c8e970ba41758e9b1e1a1d2c8684dbfab1655ec76d85fb0442425c781856f1b7e3c1c2bf930b195e0794ab8804505d63a6c786874b216936fe1bc8d412af63b6c11090971e0617ec1d48dbf008a34140f08f0d05d23c04387872514d536fe1bc8d412af63b6c11090971e060ea4014856f2b1617ec74d86a92ae236fca63958d0e964dbc786847915e2144c9aa474b85d61d2aac6d0971e060784ab5874b9e1a11e43a546a9a12e3c0c2b78041277a0784786847921a21f2c419874b1e021c3c354474b85ba1d2c77f558b844255ec76d8efd047e3c041bc8d412b1642cc2bf858b1e0e3c0c1d4865d2adb55b4746c0291d19562e1bc9587aafa35021bcd57b1db617ec110803b184e3c1c2b383792ad23bf4ab3823f1e02561c0fc8ee9050238fcac4c1012561561e110803b2ad63c3484b81e11e060b741748eff1d3611e4ac2c74b21690de6abd8edb0442309c7838567007617ec6f08c61040616242c58f0d1e0655fcab88dbf05ba0ba41bc557f822e55faac1c07f2b03003405b557fa9f602da51fc1ff147d31ee09b8c7aa18f023c863557b845e3c3a6a6c2211a0a162488992d3007655ec6a68ea9046a55f60af8e9aaaf736bc0af8d16aae355c46e28dbf0466373aabccedb1dc608cc76f5441aaf20914a2055799e1208ac79643799d363bfc23c874b06f135366a682351a81318601d8c60aaef3c3c1168ee6aaeb55d476d82431e0155d6118822d1dbd55ce2af86d2aae355c478482311e5955c612482351e0155be6ea8f1d044e3c3aab6d4610a8155ae1759112aad355a412082351df955a678482271e31559e6e08dcf045236faab2c62b1e8d450e3c888590f1a1f7c060862722850c6ea9c831b1485558e02e80d8a6ab01249aa5561a32212c2a8bc38b085e1042972c6312a2e4b92aafc0130032036263ecca505fa31f267cc6530cba33e2aaed1c70e6550961529424aab7145423786b9274a42c439155598682555e36e928caaab06bc83d5553835e20eaaa8c2b503520d72aa7c16f09fd553615a9318a4d70c54935554b8a121a3a924d11b09be4922aa4c6c12919551e287844307f95516284814702f554c62e89530aa8710bc9285541a36e4592a9fc51509fd54f628b861d2a2554ee06194d2aa7302fca1a553786320c7c0b893a6aa6b538490c417f815205fa551c1d51545509605480fea83301b4a0c4073aa6613ec275845921e6509409d94cb015a01cc8db553389f613ac22c837f01620ff2a98c4cb0795531620c8646a7c716249f18319266a0b9434990a70d993ede2c493e29d1b15aca624e8782de1c141a8831e9a633a3474383a91a6135b67db83a91ad9347e0148d1eaa5f408c7d8828f1f1944261a49109148554b619c86c7244e3244a95c3e90e4945f6199917caa5307240e38322aa47266c1548b4ea91f297c155895e8137026c06c542d8e1e19aa91ac2351e9d43a62a6942ca09b4efc9264ccb896241b466546e58716146c25f846b028e142491a81610d3a1dcc3bc87f10fb21b5c8f085a70dc9407680e904d201e193c808501da026406432d901c9edb046c082819e9eb73d6c8ce90e91f313d6e7ad8f6d04523d42a08c4c50a2a54529a5c16529214c2e1029192a3d70d340b44aa3855e2f8c1068057269518d631a92ac936310d45514377804a15a41d4847906ee51842d749af84be37824d6c571048e4ec24d5c1ad261526a64b289ac932b143ca0849858a160c9ca47496590d226a425e8995222e26c436c898512ca1b9c35d91eb135d2596a9189ab0b9a2592a91c8691352141425e8995222e26c4a91852e92a7145c8e5486b8da61baa403c807109121a64c284c9223a21a443589952a4e26bc88b89b1035a254a3f1c38b0fc5549e26485110672433c35d950f2a2954968c59523a7b61ffa90ac3512429185630a833c92a747b44a95521893a2a4aa8fd24b0ac954762219474aa371b7454955198dba5322a8bd4d30ffd545639386e70dd2165c37e548ba0423dbc1178fb08edf116c30985110e521c943b784f92915544e37f83350e5154463078564aa1f) (ReplayFast.packedGroup 6 0x82c894821495970aec1ae4ac98a2e46ca55cc34b065e0d824f3d13d2315232615f85cd0d150dae1b588bf0dee35341da48378db22b7a37bc1ad0769152e37f955a86d722fc1b583b5035e279c54e81af13ce0d540c3436ba3f60daa1c6d40124b50dae45f9105093a144429e9111106e2b7c4f283470db2059482b86f70dea134455b88bf18a6313c88284b325aa1f441c6836b24ea1f9c41d91111192152c5644837906e46ac4f28e4b017e25f254fc3cb078e0dfc86949e7836254b40c3454baa9643e42b9854a92ff051c4194417882e191a467c4fb07f522fe45f89e7119e2a7a468c1ad1075233e4bf88cf03520ed2467c97f11a2233c1da48d191a2052caa48adc91a325fc56584b9028e22fc569918b100616cc8c183b50576058403388cf0162076c9f68128919f2344467834b079925fe56e88bf15a612f44bf85052316200440185b1230616cc7208acb028e43e4347883302c20dcc34e94951571390656e88bf15a625fc8c58803230613143608e411572213c4194e4195ba1b0491985b2917f22fc56e47e18fc205e24f3c9e726022b4a6efc0bf13b13736a6a91d8917f22fc1da4ac1899240c245fca3d035a06bc4f3818712fe489c6e688bf085212fc40d8443158137360a08147153e2b2c6e3c6c121bd338689a87db0c4e10d46704189a28606226e1c50f088614f255bd1fd156d353e0a88eae956f28f455b4d4da32a44126a5c38b0c4e030494492c6906712fc8cc418b817e20cc0c54d45a6a6444a1d9c4bf00da0eca6a0c509237134fe81880da9a7b059440c4d25a44e32442be83b908b6175a68bc47526091ade28b86b685cf1a4c1734c0b8dbe1b6c34592cf0d111dd63ba816086ab145423793a50d72122437390f506da15f4023801b09521b7c36d94cb0aca1bf41aa4bb798160bca37dc6fb218926be16081a906c920d601c9294906742346514817802600740ae8fda9023131437647f780da0e2c061842f01fa477c20847cb88b210023e2c6dd2a124b7439f47bf9f06399c1468f988e97144ca034747a74a1ae428a939724a916860f88bad0b421d0a391c57b0d9615642ec46a98d864dbc39246a5a6de4d540f0454188b6489a1bcc50928a90dde03686e486ab429439142e9809a0ea403793070a8104d62f3867124990236a6780da804355ec77380211e7202341bb82292af63c7402482210b1607a416e9097046a07dc09a82e907d6370c17e8dbc85d33c8417e8ef0826b088484b81f7040a162c02481e905ba04d479182fd1de504d6110909703ee162c630804903d20b74ab590b30cb604d43fb8e991df23bb41d5854110221ed463d4135826a0de46a2413585fa057c74f408d80420ddc11482330bf60884ab88f271e26162c84b8c6125a607dc6a38eef05fa3c7c171815f1d410086abd8ee7011a00843528377046a08a411081351e2e37341aa90b305d2154413381f71de6377c17e8f2286ab057c7534135811a1a941bb8235045208842bf90b3026a057c6d74135844215fc8598caf040a057c74e408d80421a941bb82350452088440b808d1a86345c6038d4a811b0884613803b1e2e55ac4d78f4105d20b7475383551e4500863528377046a08a4abd822100420e841d483a5011a1aa476e8dbb1a7a04d401f80b7256253ec71d828d0fed1aa602286a91b82350c78a81192b051aa61748045135e345c09a8543a4ca02da046c02107520e843528377046a08a4abd808d1d2e34cc6d78e9d040600ec4d7811701020b7402b8e9f05fa3a621bcc2fd0fed0236abd8ee700420ea4352837306ee08a42fd808d1a9a0de423c85a70a861b9c58445a98dae1fc22a1c51309190de678d89af1a9d023601083a907421a941bb823504520884175808d1e36353c6e98203007655fa046c4790d4a0b7401083a507520e842b78377046a02341bc95851b850de609a83551a8a080c042435588f215bcac24135822e047c6a4408d88f215bc1bb82292b0a3c42010c6a506ee08d4114957b044200840468edd1b820104133956b05d23c6c2d48e9c811b00843528377102e0dcc11a85fb0442023413393bd05d20b7409a832b058504d608b81351d5a057c6a741358b5234cc74f868d06f1023604683ff1b8e0d54161845f058902361458293052236f46e893c31b3500861bb82352af608840468021005204d43fb85431b7634f408b92b1051a38ea2a1c1350fee08d41148203051a1efa09ac23504523b746a181f90f960a34775408d8d4a0ddc11a82292af6088435485430b22023476e8dc11dd601040fc956b1066350a046c6a90b22150c3528377046a55ec11087f7011a07dc6de80412ad60de477c408daaf60ddc11482350d4a1aa43a585910fee013404685430ade06fc6dd837506d21f143a3813502be3a5c01f814d05da0de4772474b906a3b9c2c8822103ee36f43a58e3c906b150c1108edd1b821f2c02087bf2ad620ce1bc8f1a902f55ec77346a98ade518c35447f78fee34fc0fb8d3c8fef07f41018ed88f97088476e8dc11c8200ecac447bf844234f46a18d171a4a1d2e02090c68d5315bc2d746a58d520dda2d4c0330ade36fc85586a50f9a18042a188170b511aa61198f3286f315bc01483750f961f3441988170d4618042a043778fee3c0c2b78379074255ec76d822106ee1aa43a581e1008a00ecac346a98bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x460c40085b10ffe12f428d8885028e245c470838b00da546c73b86d917761fc2442c8331236245c44f954b0b9a47e243dc37108e2061440b8ca9097a221c219852906da0dbc26588ed1256203429687ff100644d48c1887b110a0584a5b88a690f712f44438433030a14a443d892b0a5a200c8c188010b621ffc06f81bb222e203445a86272a7522d625e836d126a051caa5869d02c25254458487b902e0dc42388ca9097a221c21980df0a52002c00e892b101a14b40a787ff226a21ec442c8ed028e24cc49788fb222e12cc31386d9250d21ee00c801301b2221c0618e34902f037c29488870016007400c801301ae24ac40681b3029e221426588ed116a22240a3887b18221b7440b48b58182392a442c4bd086614b43ff908b001600740a785290366004c03f888502ca4b1a442c885111201b445a48318c4e20c2386c70d238d247607e8657082123b622b8972916b051c699489386824ae243fc0c5286921ee44a88870ac2156c3208ab9111d10260a3936481bf102406f887b243a252428b91cb11d921ee20485291256037c443885712860314a7344098a5224ac06f8409110e146c44a86d910f621fc4478ea308be22141c584bb08564e7c67a944690ff189c4f3928690f7224c28b91cb10fd20361b6800b003a1314289915b124a055e2898bfc81bf1c14204888706da158400c855b002641940fa864501be3c5c0ab86712836046c40680c51c95203600c8561043e21ec01088b482af156c2b0870520ca1914204888708be055c751870520ca1884aab83410026156c0fa91d711263e444424409910e15842ad84092a36192c1b8847119522474406890f06960d143188f34923b244c1a588b111da23361958aca901b1bcc1a289e7275110262b0855b101a102436e864522d5102640681a90a5224ac1b884711952221c2b0855b0c82243c4898903231612f437984310c4e2a943ff8d0d29a61024558480daa36117c1b68f17035214a4495837108e232a4489890f076a1bcc8c583271002441c88f87170bf6506c1fd80a30a2605e40a388fa896739dc4764185830a12cc448880d03522422406c185110e0db44068f17127e4d44ab248ad86da0dc422e850f07f920362598891030a203445691fb127122b600c8561043e2334009855b03ea0dc42388ca902de149c01088ad116b3c2477a828d04ee391c0828f18915b251423890d90e0a3bbc4a3480d830a0dc4443836d101a117c1fe850f12723cfc215891d234222b2406c1850966224400c8561043e2334009855b03ea0dc42388ca9128a221c1b68553127e187c9a8862b0c020a9c1ff8f931f8e3fdc22c8113051a049448e93ef1a6112ce82b818506da002c1b8801d02ca22d449c845d230e143c41791fd09660ff4498814f123a028c0a3880d2a8a3a943bf83a72415415e0c2888720ae24e4741c5051d0621ca82bc1af121122d628288b51d07422c3ff9320916b221c439c16525d506164848013003203644438873116a3a0c4d5889102ca06143c687df1dfe415c4a3905b25ea24743109516a0af1cbc0b28873116a221c2b0855b127e190421a86271a96415c7444e838172030444889ab82de26aa45ac873110e030c00c801301b222d444888871d0622d444888ad1212239c1a5832b25da4d42741c16f215606ec1a581a7095e1d0c4a38631068a3a0a855d3131c920d4485548b590e624e444384330182059445a9176a15718c44a3508d82ca10cc060848f891e061282bc45512393f6e0d791fa9e8314148dc4e3f8166187a64dc36d06e2326a499c141028e43cc4994c9b8a26326a71ece3d1c7e0a3c7244f239f523e7411b8f5290e310cc21888709e430db4005801d157a3244363814c9e3f06ac8fd4f1b9f623f7411490209e2f117c05994fe9e2306ac4174f07957a341464847e38c561f8a77fc36d00160dc400c850f22a2416c22d84c1252e0fec30b80b69dfb01b477e84cb11e53bf61b6836f00ce01b4a5a88f29df301b444f4ef389964b22778c6c122c539de1b68141028e122c49a4943885610c44908ea3128526be1a789ae9cbb39dc17e8e5c9d5731249b5492b8a0a142c284892a86ef0ddc4794ea388ca25ca495c36d12552ae63138eaa925724ec9d2892c92531a743fe492786da002c00e8abd19222496360814c91ef1b744924887910e23da245c4c50d82122a492ca93102d221e443892692470cdc9e848df840e46c2443c88711bd2456a209578917b0d3c1b04887910e254c49448a183522ae2443d11712560cac7788923001600740a78147122a2494450869d0972552c3f3908b028e4aec4438345035a3a8a450c2f91d8e0c9c45081d51179245625c81470a3a1424235836d23163b243ff880110061a742d8918321f21b643f881611142019c1d1923112293bc61b693a5098a24a446f86c11922476c492892b1ddf12f496f44ed869213b2776c4f509de12c203cc0b100f204ca5b8c9bb146a03045b84eeba9c214b2774c6ff26f93b969bb92769db718ac59d4ed9a14a457a6dfc569075236fa766d00d1d9a05dc7114ead8b1252ca753c35f06ce04240cb93e69d3f197c07982ac9d2f093c630433986720d9a6edc0031bb51d1e3a3836d27491d1e26287469c8312f45254c53a3ba4732627c6170d0d2b7617e9000917722ec10f855f05b51a5e34b82da95a7) (ReplayFast.packedGroup 6 0x9ec3da81770a8d1ed6641818117fd1e8e016802b18251e863b080aa8bbf177c615479f841a08543a4c0572479177e0bb8cda826f04dc661454984fa343a09bc21709ee13d41678137064a0c822a3cc1704fa09ec614818117d515162398471259d08662fd85e719bd07060af8bbc837f065c0da4137859e089c04581bf18961e7c3c993c10f6a00ac09b854718f607042a4854505fa08643d08749009648f48434547837e1ee43db87a32a0208642ef854704ee1d340258c8d19bf11cc23881c50b3e07cc2b281dd05ee160463747b598960bf460b818104f62faa3cfc79f0f6a086413d854504ee070409b8beb0302305a625c27d044e022c6148cd5026e312c63993c10f261e7c3da82190a8a0702625c22701160bac6858c7b0f6e1e8ca808c4b19fe09e41348cdf06ae0ed2843cc8319160bac62b505789e6100a822c0e517d940e617e8c86a05f51842d64fd782124f127e3c4a1092e0f241f583ca9f3315b42c885ac9f27051c5834f918ce23e1e2f386449e6b00dc2508497010601f408c83c29df30134074806e8e4300fc3904e778e3e39da77ac0391c0d327601b847108ea023ca104c5b993a31bc1198c5a993b09141158c9c9d9311bc23a9432976730840af8bb29d4b307c0af8bb0975730640af8baa9d47125c9d5443f81d610fa709c2251c25378e6f18ea31bde08cc6fe4ea3849208d47cc4de39c063e7c1188fd69baf375c11c8241044e3d5a6ebcdd71bc6088c6fb4dd7845208ec6eb4e8f84720904637431b82ca1bcc18d4e778b025162737c54d0a9e190a72dc0130032035220dc5230942106c27f489f913e06da723ceb902be35c271fc64321da438a71ac197021e0d640d84c41862631023f2c02301e201ba21fcd4b074e1f243f2843e9c0f04f40a74e059c0e37fa6f5c16f2595269e05f89a691130aac4444de7811e041c20c95629b5706a49ad41d1806a0742436c4b510d901e622c8078903712fc40d4d9f897243e26a6cc312295352e2b795029573145c55c4d3384b24282698c1ad1a99347e0338d1e9a1b04049f546358972552a1ebc3d70c6933d601d938892cb0dc44b24c6798ce035a634cc6901ad301e1308c06996f09ac65b46bd8a261af2606cc0d01ad325664a80d6986330c406b4c89854a0ed2608d0a90aae436a5f9c2af2589133e06184ce80030da40004bbb80064f7255cc32f25f52a960b99086948f02cca1d49e78a2e51ea4b2d48901ad252603d933292871cc45239516902315342ac86df0b7a2044369493782ca05fa49ac037256124ce123822d1f3d07462bb930d03a11d7e499875f135924ce01680e7015524c6289946e925f4afc7ff492da23a11a20d0c52709fe12940d049298a9e55ca492c571277124867149039048e3dd248fc91f1f260a2472d491f85060a04747491d8482247414182811b5524766f582891b3d246e6f38e050536368a48ccf871fee0a6c73749179e8e3cfc3288f4491ef20bc28791fd17e5134e28284d291c32914257916a918b0d2c067931290530d2441448b583aa2a9a456c6f3221121a62b0855310d1206e217881a913f144444ac1b10a79223ea9e836a911302a407d4887893e461a259d045096640ba442c4af152521de17182e5091921c623c8db890db051c76446418352469a259c4791dad0dde0dd9312830b0dc42388ca881bf0cbc39240d786ee035c0c280df110e15842ad92fd10da190444a92fd111e189c2594869991238fc45644b38016007449388711111035e0c280df0992148443480d711ee244a06bc185222e21a406f8377110e002c00e80190026143caaa80d710ee249c06084b3029e38e2434c0df0a1e21a242ecef910b921a60c280df099214dc22e8869110e219c060801306ee006406b80df030a4bf439788870ac2156c48186410c4e3a4a434c18501be132444395550a6e249c214888510d2059497e905b125e352c48b488581be061400983770032555406b8887028e002c00e8927029e031471c468f897214243c485b112521a3a436c1850ac2156c36e86452991037e06f818510da24f488b88fe90db037c436837723da2232436c0df030a24ec4a988e490c310d48a146e580423c621bbc885030a1b944308867110e4bf44818435124e23ec82d886709920dda430c019002603644d546e581be23fc1a586e5065a4b8c06f8185222e24f4443800b0ac200742ad89370c82189c406887112591b9606f8185222e24f41a5888510da221c00585610032156c46280b70152227c8ec86e5126e190443046e5895e127c06f886d030a221c3f48919085e01b4372880d1259227eaaf888581be061443a88ff069606a445182bb06ba0cac472487b8356461a43ac50f035641ea438c14f028e3b5a42dc4cb0785205e0548db88a5b0cb497140df830a14b406f836d102e21d49d2896510f6216c44380c510ce445c97c887710e24b9240bc01301be006443d80d710b614a444380c510ae21dc40b8e4a90f7037c1b88471195221d425e8867281a1ffc89a9117232e21da40bd117036d14b60c2887b097a221c2198529125614b4405876b10061f5c3ff87db101a037c1b88471102e32a4442889f122e0e2c03691e10186247244fc803230620042d891070ffe44d40a3954b1066247c479870d222e20c449048858016004c03f84bd086614a4495852d1006)) (q (ReplayFast.packedGroup 6 0x22f631482b5055e1b648438e4889a722f418d833706c20d0415b82af21422a2c542843d210e275405f84d2a1430c6c19b836106820adc15786d91e1642841a589cf139a272491c913d27394286157831b066e0d8478582b70696273c4e68629087a3d1c79f84410c8d3c2e36c8341017e496c725879114ea216477d873705fa0a3c792830b1e1d3bde21e92e720913a3e21e94e1209139264b792cd129538f621e866a94a3294414d8e3c94a33c2c77b828d1c9122f615a82af117a259c41d82af056a0c6c4d48a5119be252a528c2af056a22f44b382b712d20c6c19b92a912de0d2495c87890f2216c442c863521821a748be896c917b12f415a82af056e25a418d83370a0a2944218843712c6258483180b90a5e1ffc84591352412252c45e912712dd294625e82b5055e29443c3894a94a3141415a82af056e25a418d8337254e22f44b7431b855e0adc15a8e8f210e0d34a9e90a114a2271452b831b14a942864b4894b12de22b44b6508786963a3a822c55921853ede41186669f3f0c64968831e9dcb1bfc424c51728e51e0e424878302f13a3e19683609c0737540bb8eae9bd71c148864d598a2613148ad4cd38e0a334a685c0031a15343e160941e9a170aec0ed8ad299ff01ec9184cfd8356444267ccdd71ec23e7c1168e0299e3054470382f299db087c04f817309fd1d7e123875e99cf132c36e920499c7128c836918099bf0d2c1958360999f270c3734cc586a237aa661c0530832043462b4c7b85ca4d824e5c64f139500be2b7802f06e931ce327927098af026406c4c4b8b0a098c63083e904c6427484b8205079530a62b68d5898471d5c3f24c1d8962043c628473b8a2e10021dbc1052645066e2628386812f00846e78f09045a3b8a02dc5950bce190c39d873927ae066c02d80972161066e2be83b70962174c2628387237e066c8584c178a26481a0cec57f040a175a02dc05b0339300628b83fc97f7132c1e242698b0a09a48594ad989722b625f5d2b100064c8a206c40d258d2ed67ee8e8117630a047c64af980064a4a56bc617129b02cc20042e99f6e0ba23dbc00524c915ee2be857b22b51e8e25d94428e3f3b949ce46cda0b62be22efc1b51e6515d636e84c90ffa15ec376454589824392298c59d073d11c602e932c85d706047c642e9a14e1624366425b9f060a6c7ec41ed88860f4493f920683bf065c08881b6826f04dc329865f19e104de67f865919d900ae2ef802b0f4607b417481df026e328423882eb185614c412d85ed039a1e6c3e685451a260ccc30f8583216a33aa2a2c71f249914c668781cd0f3a1fd42988cfd0b1e15b485d45318b720862175c1df00561e8c0f682e9039a1e743a882ea88e307b4a0e42eb9a1e341c2b8857485d300ac63b41ed847200ac09b8ca11d1e08840ef8c73297a11c2015c1df026e3284175802b03aa07b411e85310f6e33520f6c02b03aa0bac2a281df026e32840f68cd505d21edea5e828917fd07b601581d509ee028c2a281df026e328415184f308de128425184a50f6e0bdc2d281ed297a07e49f98187033e41140948ad712991ede0ef8bb10a8a33f2015c2eb0a8a077c09b8ca1005616cc12c82e90f6e077c2a282eb026e328401585b304b20ba45d8c177185230942c785670aea49b485d42e999a233546678cf90bc2163c2b3926f0b5500ae25084a3044208f42989097183e3354667858505ee3324015865703ca169401d8c1117622ffc07782e895af04a43c78bec8a6308f4184c24119a10bae56b84970a8a0bac25186eb026e328412a81df08de1284184909714f22a5c2c282f703ca14c42d24a97984a340c23c8ce686132b5c09b8ca106122a5c6128cc105fa321c0fc8bb382be2ed254bc4970a8a0bac25186eb026e328412a81df0546028c27b84a1094a0bdc2d294bd03f20ccc19583071a66069c54b81b1208a266a56bc4970a8a0bac25186eb026e328412a81df014613cc23784e50bf609045d9909d0802115c67c8ad6976717ec051854789e613942014545814613cc27285470a891ee60fd90388a8f04dc65080a309e6139417b82590a8e16e433c909707f9151e2a387b8975f0bf466147b9826e3284699833319b5151e09b8ca105ee166412c85ed02ee305c86d85468f6f05dc611447185122fc210cc1c708e611c410c4545880613cc23784e5213a0ee420042f7838e11cc23885ed0b0a159210cc5ed23a9077e09b8ca10be60bdc0e581df044208f4120925f0a8a087c183830b001a33445ff82190502320a3dac2e50639151609b8ca103be088492f8545080a32320efc2f7026e32840ef825506560ed20efc2f7026e32842f981c708e611c40ef859f0aca07745d641df8f6a0bdc09b8ca103be497c13f828105fa30041858bfa83bf04dc65081c708e211d40ef821b003e1edc029827f17660c2c17e8c1d02be2eba3dbc54702ee0a045ff454785022faa2a2c27f0502300217bc1371942071c15180a305ee151c17c82750a8a167c178813719420c2c3da827f198a05dc61047b5990605dc60b454786620bde09b8ca10be6071c92f87b706120bdc20287b50546151c11c8bf10502315a3dbc137194217cc0e382a305f210143da8547047208f463147b588e611c496c45498e1e344a2a3c20d0b650c1619883b4826f04dc2a38279060a338a2a3c54904ee) (q (ReplayFast.packedGroup 6 0x20f451e850f251e2e0c5be88ad1709062650f850f035e06b44d4818908b64be48ae905b093a445426a81870bae289450689f1015201b4193832b12f2386449a8d8c8baf287c0c4845b22ba127488a92f925fa2c145c144d58c2e0adc155cfad0d0e175c1e891e28313287c0d6850f0312135415591b9160d135651191cb13e10aae50f81892a7a061c82d81af1352143c05482ab23d61354578806d087603fc3b1908b15664ae226ad1cb239a2d6c036843b24ea1d8c07f4189943e06b40c48a2116fe2df488b8ac48313287c0d6850f03122894511911720b62b049128a27141a285c214840d8de60e3625f838b0c4e1b6426a4189943e05941c681af135206b42878b83081a2b049128b8711aa2d9c2148188871b05940d789a90a1e1034582905b244a10a48f6838d16b92c168f68b84881b06bc4d49117069a1c1439f905b093a1b5c5ad9031097e10345b24ac5a3da2e0253bc5950dd9287e2d18ac516ea4be45bc8a1f160a0d2c1958a77057a0d7250fca1f233a47b45bd4ac5a426168c5ba923d16f62c141a592f916f20cac29692f1158a0a8c19383452465484e2d18b7525f2287c0b28b79246a45fc5bd4b75a4b6168c92a8b77160a0d2c0b79261158a254c5ba921316f149868958a76a4270884193860120425344909525b8b462dd491e8b7b0b462ddc58285a324b6254c5bc525b8b4622b450f525586562c1291ec5a3246b445c5bb4f0b815237524bcd0151d0203b40758fdd1b1a0af404245d78d160fec78584008aeb13244bc86dd0aea00442ae81c50012070c37685d700fe082a423c985108e1c623b2c1790eca03fa919cfdd06b240124a1c6271285484ea87861e99af10f466b520b89d213e41fe51e387a6192a86dc45f0c2e3c5c01e868a9def0cac1b34ef58c0e5442772c0b525b5302e34e83351dc92da69ca8b0d90122b1a585c45727f92c2684e8a46959b302c3734a7b8692021a464c45f119113b628284ec8b47436c58485a314f52a9e05691e294f7482c5a184bd25be29ec5a29557168129ee1a88b4494f3109c25691d88b472c2c1a5816f065629ec5868ef514f22b2c4d485a3170a1c147438cc527322a9ca6f45a3a316200488f91070a0a445c5c085a3055e2b34554c17f09be26122d1d18b087a484c2d3880b0ed6200488f91070b462b341939425130a057c8e345a3855207545f1924f041a019c2cf85a31dee02e40618aa916d1484e1548805104e202c3b5945d0cd219ac56686210c5617ec5b4892328b6028c5ae8a7d80da03fa53cca79222e29f277ac34b06564bb477a51f987d609d277aca790696445c97882bd14f92c365c39117170529ee1a5918b0ffe44d425e92df224e29ec5bf82bd25e12c2e8c587ff21162c2c77791f3144e445c5114b0ba3e62892553c2af03aa2a8c5538ef504152b2e0d48aca9613436c5858ae51dde2c3488b8b08a3c34f6c41f50dba1b64784a1e91f9168a482c90a8b40a417462c3ff908b240b47cc50051f9a3161ffc89a9127167d478657290dba1b6145c8e6918b0ffe44d428b92f9224e46e28efc43d254d436e8f58b0d23be0cbc1a586ff02de0c74a4b8ca907a60c7c28b8ab9112e4e9c86d9054a3bf48744f851dd865a537a8ead4df1d0d47368e591eb170946e68e58b7ca36318a4966519d8686134a8ccc5a728bd22164428a44a32b10ec1c644d5a5361354558441b8c5218ac5b9409b8a1e46ca02fc05f094213fc20d809aa313149c16d94970d32553a3bbc6390eed456e5778ae71dde2bb20f3c04103cd452e0e281c30415450e70c9021046a3ec27adcf8f057e4c9409848c5835223127abc6ff1ec2225a791cf231eb608ac7ab4f5b9eb63da289ed29f22261c92894c04f0b224c2288ecd730456359287cc49b093a16926d9cdb302be346a872c6ff06413e866fb8fdd290238227c7c3711f413d8627583209bef37dc7d8823d1bf509e67b08f8f04f23e027b0c27704fe3ed27adcf23044a3d7a7abcfa904463f4a563d33b158e4fec7ee4ac7958e08947b1441f86de0dc420f80d69e9f3d6c8728f4f044a08fc7ab4f4f9ec208cc7a750e59eb646741229188a17f0b4c85f50c58be6192a7d7c8b903c9224e2dc85648fcf18d43f3835f2116224a7d6c6870b2a1a2a7d0c36f218a035a709c32f186d37e67d08df91c2e089c7d74df9847a08946fc4df7844e089470c4df189f24e8c37e4de39bc637c46fb82271c2537de6f88fad047a37da6f8c23f048208a46f850e385023dfa870c54d0a9e192a868c46f2a7d431622984209e1300847844dd7819e4d1a67ccdd719f1430e0a89212a18300ec61391130dcd42ee28a848c9a8b35148ad50b3844608e46fd4defa1663d8a6ecc5e70cda438267cccf91bb2091c91a4dd99bb208bc6f750b5802a001c05b50b39f4608b470450ad800a4d7a855cde51ec6089c7ac50a1822a02da843c57f21653cde2c492d29e17010ca824e49854603d40748da6917b153493045d5a22e0d342ea90ad0dc61d0a269c34d1e6d0c6e18d833706c20d3426982b5056e0abc45e896f14d2421c4ea80bf1c96036ca62914894d3143c29e48bd86360cdc1b082b5056e0abc45e89691e160d2c4e748bd89a60c6c19b8361056a0adc15786291e8e191c45e8a69298a11241a58e4b010a02fc6a889c980da2722534c53f24823cfc263843b14d1) (ReplayFast.packedGroup 6 0x2bb49abc48915c94d4655c8752a59b47b45c547538ea62c4a932c165235e49d43bd91c6a4b702fc7408ac101b546be1a39490911f47b445f4861a94e1dea1c7d1af21f90d5643092c6866b0e3c19a888f15320cec49883551621430e13d8e80911f1c2c4474335871e0ed44f590c302a22b940a383351d8d430e2a58aea984301b452c4afd8c5218c459a487b855249921c7c38f10f62bf44f94625a0e2189257ecafd15320d2c9bc8a4e95fb0cb454c49ed8282051ca46818891a3000c0eb925a90f7234443d838d93f227ec37984c925fa27d482d8ac122ba27b44f78429071924c60c4815124e121ee0d6912510f5235e314863115f923464fb81ad11a221ee8618188871f2bac1c78ae6872710b41c6438f93d613241c7887b13050e3e97e8ae90a1e2bbc57686f30a16235c46c88dd09921484498815115ca051c40c86a1259a0e848fe838f15c6516c1c990631cde065c0c78193068a338c61084b0871f051c25c846b0c4e20c45588851071e441c2d8817902fa4d446cf52cda7522b82498d05b25fa2ba43798ae108760e34571893102824ea2498c3d108861af4237850f11b22374264893126ae4b329d4c83327b61dca966c4c90a4205bc96653a79d8e20d46c6539f8efe214caae52578146495a87ec50b21f9373625284a31b994e2684f82471ff548ae0ec922a85d7408c1758e80a6fb425ca0d4f8f81ae033c7c78c66a45b144c9165353800a4d4a9b5c45f0c261a129b2c6f313094d8615c80b3283d315e6f88a931cca3e0c06786e3043a1912562cac5148a23840ad863b18ad4d7e73781eca6b716c49aac3731b3d4d4e1ea9296a6a3059c00046258c4a0c7a74fc2411d3d4bee05692faa4770afc91d49cb8ace272a21fc029087d30a608192b08ebf02243af4933847224ca5c2c70517092e960138c288e0f1c1c5d24935820224d292cc2e524b1367e2848d9e9a9700a46a543d788960f5a9a3c6370c6618ec06b8564a677044c8d553338d72504247bc45d11ed3a9e04c8ea698e7163c63943b3885e0eca49bc50b126d0bb687982ed22c5287e0a08a1ea65b05cc1ea8a40a61b3a041408fdc9437488c78342e1817e030c50d42df85be0b8486f53098d920e0a8fac31509fd174e169813e8af715ec2e9414b829624c22a1d1f50a864cfa983c4c116c94c1622e850d08de0f4404d93ff02e22a9ca1390c8a60711449134af18c622bc297dc45f21314bae13d8fb0a5cf33cc511489386a21c140b79529181a0cc47c18cc50436087416982d5264a54a410985c5112547a65c88a2b23da2e3a521c3e92041181635c86048de31bc45214ad7907647a4913460d80f6443a302c4c52382145430286130dfe1832420c45f15ad209618c9303063d1d4e8f68b148cc7198c3a9882509b62102972d14f247d4156a759054a5bb0e6483c52db898a1b04aa052d98cee405296ac63b20c94b4623786bd0a264b3e838951ea4971b7c8c0907124954b368d9870920e24604a26505986661b040b7846f0a4e1bfc28a93a521624162965c049078d49de2e692770dd54b161468fb0a57f0a347c652a78842035a19ec61d0679152e293816f0a954a6e22c94aca52b429430f506b8166031c1ea821b20d54a3e1b9928e96133c5c8fe8b08960b143c5825293893e4762947c3cf07f54a2630b845f0572291c78b86850b96427293fd1812799473e19891cea4f3091c6e252778dbe285e1598a16a4e3051c763526f8146506a936d09d07fd49963148ffca4c31b64966525b80ee2b4a839c59d20e5495636c86272599458628b9160a0ff17ec83f524982c203c4aa24fb787fe10041be927883db143c0f64ce1886a189c6708fb6a39f07545d491cf05e149162219244929747b44a548198a12206291ec0a90f06261240cc819249218d2866c6e9219a1bb2469c8d308f928fe2bc8a3e81bb1b6428e80dd25753b467688ed70cb23b0a91dc5cf281548d631d91ba8c37186c9e9522b8a9a17149275221836220f2909c621170d478e2878443240d2d6e1598b5aa39b1a7443651b98242042c989519d910a06ec0878df09e633a8479384791e61461e0dd8884970f2e1c8b54fcf9bee3f727c1c3311d0d3c2e8d1916a84b7096c7334e6586a241726f8ca93170f0d4425791d8970b0d440b78322970730cc61c828117d9079e13781e704e12e068188afc96ff0bf47324b7da2e241925bdcfcf05fe3e0a5bcc0cf28ed2dd6067922096cf13245b2c45d22b9102e315840a96bb1aec3fe4b5b8c2217143454b0588b651fa578c0c32a2d2b161a88376956705bc288852106a2466c82e849d09461b8c818923a944b06245124a27885a3cf2443c1ab110e2912512c5a31679288e0c48b40881f199c41188250fb6447c915840e944354cc8644a1f8662521a50bc5cd03aa493a506c4bb0f0d27c67048dad01da38a22e1c6110b861a2a07cc78d0ed203e24efc1af190926ae89a919692f30d14765494389f213ec18e48d58656469a2ebc6e70db61b4a26ac4450d6e4e5c6f8418989aa062450f850f0bae34c437f832f23f6490c394953d13520fc478589de8baf135450f8189107a47f451e850f251e2e0c5be8b8514462d6c379918d1356127c05c86d9230e14e44d4844312862d9226aca1f0312143c26a870b0dfe0cbc8fd92430e5254f44d483f11e160daa26aca1f0312)))) (q (q (ReplayFast.packedGroup 6 0x12e0e78f6f04c250dc7d8804b1b1a2e747c6828d1b91012e0e78f6f04c201040258f8d286e3ec414690c71d010edea6c88130f8e3a340af82fd201a3b1c80082e32445012e033859f03ee4f0c0f990971d02012c80694ed1d1a00a43e7875b00de038407592d9058d073ea1b8fb10bc608bca2a8d8d173a3e34a1b8fb1045e178c2b3828d1d02014c1db8419202a196c301881d2126073aa2ac567174a1e6c3ce87cd0ea23a34301900d0cb60fac80a544d849e17cc7d7544787421f243ab802f0fca40341dc9014a88750dc7d89165286e3ec4a20cf331c6a50ee1459004a86f17cca05543585363a049da952ea05f163c6c683f107ee405480694ed0caa15ac8178e8ca84b29d47405421a7a6507c9ff541d820a024ca0e541f8086431aa0ed27b02be3b1a9e9cd8d27a64032a08c203049e16caa05c25125ed501e01b83bca80307fc5cf53ff85363a029fec1091e65372649a8e80943337247ee8a191f1a09dc7d893fb84ae43c26e4cfdd2046372408c803b00ae07e403e408180a602028fbc3c123ed4fbe0cb8d0ca7d709fc9f3d00506162b729eeccc327714096141902324be4ee21bac0f507ee32dc80683a706ea406c330956c86eb00a40fd8f8d009e01bc3aa87c706ea15cc81282fd214640029ebc1fb173d4f2e13f93ca8ff31fe474053d3a9da3a34a308cf6a7a309dc7d853cb988240126dfcdbf1f614f060878f32a7730a0474051f78ce647da9d4c1111e654b0686193c30ea71d4c7ee4dbf84ee3e320e9c1d3258236fa67bc64f19ed4c4698886029f333e6498f89aca74f16141318c60a653093c92f410d9396408a040c10d010128660fc8a18a3ef165410391f6a623178c7d84ec3811602247618fb0a51f496c80a527982063cca938c2892045499614a9022a4b7049c799524d8ea63ec28f0c2cb06b20c6a8b2c28d1d0144c614b8e80a1fb25441548a04a10f036c5338e809d874ed47404dd3883241da6e4c2831f190b3611082cc9b5f0a6c8114cfda9da406a5fec5112621299e53380bf018a264a533c951018627fa498c06d14cd239671a8e80906b0a5474047f3845a3862175c27704f609f4175475384fa408a353cdaf1b9211e46e9459399220dec5968515a30620ca270c46b1b3e4a3c2704355a26a147436c87f102c220cc398859300d61fca19dc161106629940339231165d0cd60b2835480370cd4110838d0a861c2c66e8cdb06761d4c0a887b715f2006c23b8515260e2b9c4728bfd007e2a9c89e94cb027a3dbc8008e1307ee4364806871b006a1a9c81247538676150c1c68ec7028e1d4c983848916211d4e4988ae48677150c1c6833504421d4c0a081510f6e49ec70c80a90676261c913905b07d24e9c9d28d628ea70884763814719fa24c43a9898701523864879883499fb2b9c3a98ae497fb088470c833b27c218247b7822d043e3ec219dc22120421c94123833a95e70534a6593ca94870084796497984723b7a471cf2d24f23b7a331c2210591150e1c683350a8624c4331955311c63f74994838d066a150c49886632aa619048d948e396262c5411082c1161e18a43009023204239bc86546638442198c4c380a91c3220d492d90f2906b261c579880f80da36343c1c0372b05198e110922714363dbc3a987b724f63864123822d0cc640847d88c9108b617b492647538442286c7b79227157a198c99f8e188cc7091c5214543871a0cd45738543260e05449388ae48a8708844c1866301523b1c70c814715ca143c2a146638442054450d8f6f244e10a426087b724f638640548247133e267482d9151206240842858835132226644c983e929da189c1c586628b0f00dc407438f8de647821c6c335071a0cbc5778ae70dfe1444290838f02a22b940a38c2b15d6340493289eb02de33f427f898307be205a1c7caeb0a96122487e89ea871b0cd4110833f071e06240a3838d162a05448d9834b12f10e36110833f0312051c28484b902a21d4c2c38eaf035e0d6c1c68ec302ca05f43bd877f2116460c904816101d24ea44c747538312051c58f875324ca27da3a9c189028e05442c3c1ad1d5d0e3e19a8221067e0e3c58a875313e60d2c898822102de0cfc2938b130de60d6c0d4898701522c44289858702821edc843927b1bca1e0c7044587898a238c472846f17fa45942c386ad259e2044527438f84420cfc41d9553035a0d5c1c7838d27724ea4054834724ca38740a0933ea7730594aa98b21131e24dc3bd908b258e2b04581438f907606b4aa989f7163e4ea487e90df0d3a0e3c58e53a9a3da26328f0d1e11309421e8438d050dcd1e0e285823b04721e0c38b538984423d8c70493891bdd496e3db927aa3671d4c4f9517fa4663cca430c861126d43f60a0926497eb111c1e89437236529ee1a48bf510fd150e2608542871f0e3c49b433b9a0a3dba19ac33506762a8454c816522fe0daa19dd3a9066a0cec53d8b1106920de40c494bf0ea529ee53d90fd065a24c4a5f89312aa626340c1925aa1fb29eca9e8b1c94f7142c53d8141028e062486f869d21fa49d441f50fba1f6482219dd3a9066a2c549dc8b21067624c42609553131e060c05f8d3f1d014ee69dc832d12614ee6aa9898f0982142c0b280bf24121e24883817d028245448798b1b232a2bea9d5c34906f14ea619a8aef15d647b49328141028e) (ReplayFast.packedGroup 6 0x1ecea3f8fd28b5b0ea4ab643ad9f524e2c708408186b20d2c1a680810b3a26cc894895508520eb43c340898112323a2c8c6f9014d0bae130876c810716546e940819b8a038c721402d82be3ac2012c02d20423e347ee8083004a406c32e8a5f05d6164401d85ad0b661ecc13887cd05023a04661808120460e8463947cd9fba3864810865d202a03cc140896927fa3a023d9cfdd203616cc04190210cba297c17588130b2116b60168f8d0106009480d82eb1fba408432e8a5f0b2200ec1108f1b048207943f58e188b233f748108f6f047616cc13a83bf84fe0a048028e8106963432175cfdd204219744538a5f114a159c2c88d8d05d60efc2d9828320461ecc70c827101de008c2f9828122523a041d594ed202a162ca6291a322290efe7ee902104423c6c1208e190fd632aa175cd8d2042159c7ee865d1ede16b411d802720024052012c02d1f1a020c7ee90210fa616cc0128d8d05d60efc52f87cd04e23a9c9dc47cd94be0d7c1b385b304ae4fbc3df43bf8cbe194c80a91f720450bae0128d8d20423f743e985b31ede09d43e98a1907420efc0e8900c804b020c7ee902105d6009480a828320464edc1d083b9201a1f3470c80ef29a24eb401747cd8fa61ece40985b2804b013c3e9865f01ea29fc14182ad20461eb49db8757288e0e8403780250fc2462a175d0211fba1f4c2d98f6f04de0bac49283a10f361f3414190230b2a42bc2be900d1a9640542d5cdd327710f06141902285d7013c7ee90211ede09bc01389250f361d64141806f1df2408c07a8e810b2a374c80a40839fba408432683c10106406c34586830b22159c14085ab1d021fd43d982eb19864f42175cfdd0b2236342d682eb1f624fec92f8e19044203bc15640839fba40842e587d30b66233c6c68add04ea00ec1408e8100a6020a56ecfdd143345d49dc48cf8b961f4c3268283204619cc80a80f5055a1eb484987c9124a352c7b7900d213a429c360948d05c62b721e0cfdd20420f043458683119e438c50c8e19048216cc9ee8270a1c73f748108f6f047616cc9ee826e919f0f04345845f0c9a0f0480d868b0b223f742d68d8d119e3864077896a919f01047ee82811d02204c95845ad9b1a40842b38fdd1ede08ec5d285b30f3a09d43fa85ad07d653b21e0cfdd2042233c6c683c105023a049fe90211fba1f4c2ca94fd201a438c01d93c4a1c716cc7b7827503a20e848ba43c1a0423f743e985b30d0e0f041408e81010245d401d8274919f1f4c2d9864d009e0a0c8118673202a03d415687ad212624947b785d9288e3864409c25727a11f4e1108241047638646578f6e8f7f438c3df475f844202da354c4eb119d00b68b290211f1a3864a6487d3102600b47b786a9056a425c92d83fe8d5340840168f6f01c2297c52e86a90442093c7d8808b051a3a040858d8d0046478461a87548d530ed4354860114c500b6123802d135a16cc3cd82b50eb2297c52e91e11b1a042c0928e810ebe40528f0c0e1009e01bc21b928e90271f4c8b28e191f1a408494587d322ca38647c690211ede091c8f085b28fa7459470c90210fa60ae416083b5048e4df47b747d38c9a53248b28e191f1a4084a698f6f299e52dc80d85910ace16ac40987d32622257c15b94b2a623159c05494112621534e32682471f5616cc80d82b70cfe172c52e895f202a10e452c54c994c23e341518f3305fe48ca945c2a32516093c7d882cb29920c6a945c5b3212e02a44b48601251646f44b654d1809e51728f0d1e105fe4012a67c64d1c323e348108d8d0046533c80d856729a20adc2d99097015253b489454d192be02a407885b3202a093c33b952ea99f386433f94cf00920ffaa67c67f0afe40540f280f1056e257aa64c28b246552de33a857f1d2e54baa59cc61184e16243735491a5161ca22cec09f0c8e43b492f859c9173078c0f0854f117150ee26284cb21391cb6274872ca51713a494552a589d64a92354c7250d761aa28b2d49122ca50dc7c69023296609441635165a8763e347d8810522c950eea488f8d1f620b1c8f0943aa96b06ec79954ad8376068aa48d491286e3e3481194ad296704149ff54ada86e408c810809304a21db405b8f6f008600dc2b8900d1b1a4f4c80d867f202a10fca0e8e80a92354bc33a90210096406a9dbc57f215d48a6a1b92f4997f0bf465f4eb19d6e3ac41178ec48b3b1674210501787a24eda808d2292a61360e8088d82a0131abc9a34d83a0120eac6c15011874a0e9c6c34f6b9ed6405a7b4cf6920214c7e0f881ef0a9a000c0f24fab8b2215b42d5931f276139fe73f8da5048e3942706c2471c1933be0f781f1001a33ba7b5cf6b045e3eaa7b4cfa9045e3da2a44c5f32539521e9df88bd0c9552065b7881b16c151fe0758e66982f305c84e547b8d5a43d2a3bccaf03c2079435f86e69023204437354738a4e5582a37d191034d518e2cd864aa1c7438c72f82771cb1438e13d90e28bb316542bf85d88d2b1a5477652d9a5b236140768d2c8b0f161c10a5461a48a126c818545f80820124201545d804601ba66cc02b17a533260368a6a983f33646648479183d42562b8909512494b6607a80e91cf5400607a881e9b93040c1b34b9d838e41c240ec0e9103d1f1e2f3867104a633b437f87051cde187a301c28d28823a020e7c6772676374ca62859b1525)) (q (ReplayFast.packedGroup 6 0x92045c2471c31018e811802500963dbc81083db2042408c2f08a5f00c61a0404583b504a210968978e188117088412382c3023e3862031d02321021ebc33f8e8100c64054212840714b5012e81080250116012c2f18fdd0cba4f5c80d45e38096022c3268fb12042009415181f70bc6408c9e18b9f1d02406c32d90150c4619cc2d9831b052248ca311c1f724b60b2a2f1c1f707b7193c5cf901a8097022c810802500963f7432e901b179a1ef4740404b9ede022c810802507b607fc0fe901b1b1a193c811804b1c3216ae3f5875281173ec401285ab0c46178c0fb81f91fba3c6c6c6836706be2f34740805d1c32022c0778023055a30d43d5405d820601722f1c62320423ec42f180251ede08bc3a88fdd04fa408c5e6875383023a023a8c1fd212a3632311c6231f6200949608fdc8c4700945d686228ce708d40258e188c473ec42d586732046188c81190211f62088411a8e190082431c41a4673a0423ec47b7822f0ce609bc2d946739f623dbc2d580250ce62eb48114673a04208bc311c2a30b66180e18d8293852648ca2d5cfb1004a16ac30181f703f607e47ee8f1b1b1a0ed45e682711d021d4c6f3868b202a03d493c89988c0716ac8108fb10bc600947b7822f076a09cc13781ff03fa406ca2a8d8c8b573ec401283db1fba16ac9e190c28b570f6c9268fdc87b700945d68fb120463ccc149829511ca40121dfcbad25e9017602e819727bd04360cb941482034b643d98d72810315342a78c7103e500be4d18631137500b60019580804b00948108f8d005a02047ee8101077e3864017901b0ace19741408e8107b63a9c086402fa0423f7470c824105023a041ed82071b1a0d7c14180ef204616542f9834d21da192c32685cf0ce60ab480a8c170f5a40343e483a7005d0f6e7ee827510250efe7ee8f8d07b60a0474088a71fba3e341df820e87b73f7481083db0c9a194c32f9023202a16546e9930c88d3088410f43db9fba0a0474083db1ede24947538d8c87b737243e64101810236fc7ee4081805a3e3481080250546040480d814d1f620204327865b204640540e78e81052e45fa1dbc5171c25020615782bb03be38642b382bd05460edc7b7820301024ca4811829922fd020670c8d8d00463a0414d82972046020480243b7848e26b47cc8acf12f61e741d084390ea2405479989cb08d248cc81184192261077e2b390f1077a408c021803727a505367c682a3020f0a2c8bf4101805a00941578f8d204208141048f6f1b1a180c7d881011c321fac740925f20460a649f34101a1e2408ca0e93fe805b3e348108025005a406c2b381071fba19740808e1904820a041da8e8104ea09c40ea810d029a2ba2086ccdd19b63634077802322520e84a7683ab213a405428983db2795040608681071fba3e341408e81020252d20a6c68b19861a0a086c02d020e3f747c68025041e286412b9024820f4084016901b1f1a00940838e19021a080c7b78247076a09cc0a6864f0cb6408c80a8cc31d020a5c9f3414d848e3eaa086c1071c323e34016901b204200946c6810d029a1934327865b204640540ef8fb1051a3a0499d8e872989077e80d90210cb64054326824f24b60b220a6cd8d029a3ec412783b501520edc80a81df057e111433b8993210e408c3188e65133d077e92d8998829b08d41da828d05660ac47408999051603c480281df202904360838e19005a406c7c690211ede091c4d683b50f3a09cc3a887f50fd653647409015039e0432083c02d203640840128107022e00dc1de804b2a5d041e7c6810704c2010486387e0820f406c7c68f6f020e05347d8943704a2408c14d8e81020a0b220a6cd8d045e178ca2a41078ace0acc0259421204500b67c69021004a05342e685bd005a3f744b486530cbe408c80a81071c3209041da85ab04e1041e810802d1fba25a432f90150ca6408c012814d0ba2173456e93fb179a3a040838622979b4bac7ee4969805a3f74012814d0b9a40844b48e1904820ed413a88cf83aa2ba2453c2571027497c1e0402d804a05342e885bd0b9a3e348108205041200b47b78d8d1c32091c4d6804f076a1e6c15882730eb21fac74088cf102640546e988a6919f26640368b28829b3e348108025119e3f746398e1904820ed413a8271040e36340778283204616540a687ad1d3e0ab480a864d0b5505364678fdd1f1a40846398e19048200941da8275040e363414190230b2a013c9ea81d703aa0764a23908902be19cc7998ec7037606d4a65814d025a065c00e813d179931ce467896895bb16547ee8f8d20423dbc11d83b50b5609ba4b4cfdd1f1a0a047408969143249e43e64a19a7a23f724b4d0211f1a3f747b7823b076a4fac13749258ae208ec0138283103e408c07a9015010719cc04148cf9f1a4084012820504123dbc6c6804f005a386412389ad076a1e6c15982b104e61d645a787eb1d02204c80a8083114f408c14c88a5a00a077e0ef8f32902703c43f28437132d1fae4d6879b0ec2091c0138088805b3e34016864d0fc204143f58fb104a20b223f5cf8d28821f863f08e80805b028c7c6802505461fac7408105005a2d1c4cc8505288654d4a60843328b62cd2016c08f020a08246c6820505660ed493d941d00591fae7c687e1a88636ba3e9c4af28cd1f3604982570ed91cf639e94b92345) (q (ReplayFast.packedGroup 6 0x15e40a69015050610c48118a5b0bce165481983d10aca1bbc8c082771bb20fcc3808fb0829b4ea44af4107829a041c80a8fdd203619840178d8d07562ca48088b4e829b02043de80811fba00bc7c6827f200a06fc799410781020094083917320463f7401782871149041e3f080819d023f749388fdd1b1a3a04074802f004a4c347c68081202a2f3490b8809025a265c831947c810300947ee8cdb179a52c490b8415050a40141f686fa805f36340128107029a00bc16086710cfa0af433d82b72046405480d83ab0b6602049da87ab1f623dbc11686aa8103408c74080eb080e25848dd8962805f0534151810719ba336c012802f01023ec40c093c30f56408c7b782890c060b1a144c105056a386411685b28303009466d8cdd020e0534017808103023ec2040c5ed04a6020430f851707b506067409265005e2eb4083402f829a0a8c0838025005e4ed47d8818120460a4c799402f9b1a0094740802f04fb03ac0718288805f3a046c68107029a07dc7b7802703fe406c15782bb04fa408c14a8fb1013e4bd415690150846195401742ad9b1a3a04026802507d24034a76875084fb3a040a6810703fe406c0fb8f6f0ada0abc6c680250bce167c32284051f62022480b81f48113009c01283f11c3208b49d8879b0ec202220a6c27d020e509413e814d1fba041c6c682ad24e1175612c9096855b03a4026864d004a19bc336901520360eac1ba87590f620ab413d8221080a3ec213ecfdd1b1a009413e83c181de03d4144ce1907e2405213ec5d520460a240a6864d1fba363401283c104fa406a2eac2890302041a144c14d1fba041c6c68e8124e23a047ee80e90512406c32680250cde40541d585d51f62202470c94db0eb21ec4156822108091756740827b1fb90a26012866d0511077e25e89d8829b009408381df0302408c7ee8d8d029a406c2ea80ef0d5740bc70c45d59fba00940c090230cae09f613e8fb1297a1e7411086ab1edd077e7ee8e8124e23f747408107004a179c2cf82850fea190a0a6c1070b3205340ef90a90783041c0fd93ec83bf408c0ef8e808513077c811414d804a0d7c1a68dd8820f00947c68107029a19c43e1414d9f1a3f741e08f8d1b1a041c7ee814d2036193402780250cde405407a83ab05023a0414482ad04ee1eb47d8875710121faa0a6c0250cda0f02083cf8d004a05342ea81070f8750d48114107854600943e193b5020e3ec23e1c2a3004a3a043e1828d052e3ec4919880904a604ac16347c984c60b1a2eacf8d1fba0f047c6814d261a36347ee804f004a175480d82890f92405407a866107560ab49e383748f9309fc3fa94c48513088492f8ac7051237da2eac0250af217546ec4375804a1f940378e19004e32dc7b7414d8f920dd401293b5029a3ec23f5c7e51c310dd63e48d8d1f1a013c0128fdd0fd6405407a828320460dd43fc901b041e19841d58289055a386461187ac8ff33f740128dd904fe1fd61a6900486eb3f74012822124be2b1c1ba8df68fd71f243f0cf8d04263f7401283c10bce106494e47c99f1a3a045da82af0f921f8414b828d200a3ec41a6859c8fc336bc74047c99d023e346d78f8d176a3a043e1ccdd19b600943d9c3ed0f8e4b123d7c5790b2a51a47c847ab83ee098c98f45e19b0617823cec25929791d762f682590b0a3eba3a9ce5f045a39422d5c5ab1a391c0623987010df61cfa3a8d3af1d191bbe2f385950dde191420e8bfa8e9347bc8a746fb8a4a31022f0d00f1b0a0ea480345ab9ace08b46ab40e58b5603942f046ab8ada009c40f4673806e02dc2b887b721e5188e0ac94ee8bc70dbc1b892a68b5716ac6d245e19cce039c7e943db8bda0f6a2d5cdfd01da38422b8c00d12e903ce2f68fae81cb03cc0728e7a884b318c653823917a50f6e37f8cec877f33646534289842632da086cdb51c1e11e470b40638d561bea02ec5812a19012eaba8dc4804b0094810804b00c6426c7ee83bf03f607e480d8d8d0cba01749fd8e19048203bc15687ab0eba060474080231fba03bc8108241299901768108063004a0efc0fd901b0ace012c84d8fdd0cba07e46c6902307b60d9c1af82891d0201740868e1901c2044412082ad202a1eb41d5881519ed0f6e0318025077e07ec80d90210096426c3418fdd0cba0f6c74088cf076a3224120899924f238621dfc025175a0094031804b20460efca1243dba0460efe84d81df85123f72031c04b004a018c1ed83bf0b3e077c94890ec83bf077c7b743bf87b60efc0318fdd004a408c21287c3050e0a248028e8100ba0d9a212c063004a012c7ee902305121fe21edcf6f00c6012c01283db0b3e077c87681811be2177a0efd0211fba08ec2b8864d03023a043a481de87b7018c7b790211fba08ec1da8275004a408c1438289200a3a0402e8f32877f018c7ee8025175a408c144942483bf3634013881c80c73dbc03190210096077ca1b8e19004a07f42d58d8c83bf00940ff901b0096408481185e10c9e077c3a882af0576178a0efc02503fe406c81090230c9e178402583bf084a408c327825103be027c082811f1d024054211840716690efe15f82b303be022c1da4063804a2eb4012804b1ede408481185e100c60efc1ed901b0c9e188c545863114de109412881df1822027c08f84228c470adc16085b30bc7077c04543db973e) (ReplayFast.packedGroup 6 0x15d42d385c70a8a2ca459f89031e8218fc26e94508aeb1bac24f904f23b206ec0878109042515b626286eb0b4e16f42a2890325a1151630082a70cc9146e262922f1ab10b7622f8c4e84f30cac5aa832b0e0a02ac16e851b140e46741a8816f273209e4442451b865602ac9808b4885bb2d244cd81bb05ba221450342dd892a2d3c0b289370ef6441c845880124124b1c9ce80b9166e48d4595427986a208846f894df04f2040c0638b8505ba4e2224ac50b092913860108f44892b41244009107223e2aa2203c63503110ece1548d8086af489c0c442df82ca43ea055c0ab16ca132422e922714462d94264849d23f606ac0d78325080e2d9426491fb035606bc1928b572756281a0dfd153076502ae05581bf0a1e132429d835725fa416c81880d706b615d416f441d911e2aea0dfc50f0156132429d81b12a3606fa1aac2a90c561fda0dfc1bf064a14a41c641bf81564adc28780ab099214dc214903125fa416c0df83551322264c4cf840d13310d5628584c920624bf482d8325083a125459d8b2f06aa2d1428d838b097e01b40b0877d21ee1dcc26c85a8892b416c264903125fa1074285827d0a1e132429b842920624bf482d8325167e2ca459a95490d8212fc036814121ee1b9c36b85a724e613643be441d864a107424a8b2f00da0dd40548304892b051c19286f3247a0c1220ec147097211ac5a983c196522cd419bc51d00da0e2c36c9178837f143c2648537085240c497e905b133a2d4459c8b59165a189c1c584bf00da06fc5a195490d82050487b86e70b261b5c2d387dd268649ca0dfc32507820c12055c50f0a5202ac0df8443206214f424e841d066e0c941c6441d86ae4a3219bd031093641e428784430a7a06b491383d120b60cdc8df8c29252d06fe055841d1a22143c82d849510760cbc1ab832b0e0a1cfc3708545028206fa24ac0ab083a344482d8189028e0cac0df441d81560b7e294832506560e32069d151093a4452055c50f20b6148405580d305be518422183d1206214f4913889f092e126c24e9079032e063c8cd871d26bd0b7e16f81b11076288c82d814708390b7e16f80ab0a520c94199801a85bf02ac55980d381564544260850f064a288c30995130dfe0ed4242869d028e18d43f7878502f202a44cd40ab8a1e02ac06982de883b266c5958b371036281a16fc0ab0a1e0c9416f81b1107614ec511849d080f4a341a08379140d0b7e0558705080e143c82d8521152605bc6f88e65093a128c36b86e309fe02e429b8dd3079e10a45c282df144611ac25c8b2b166e146c1c5849524a1034e221903101a614f2207c06d0876365216fc2df2671101e055883d22a2034ea9081b08157143c82d8521080e518422190310a7a489c24b849b036241e4069937f015639bc0f6929506622baa203cb570156416c294832516aa1bcc4cd8b4f16562cdc21d86270036211c18240ab88b6489c05543c1933a2cb403683c0880b4a0c931405980b241e21f6c07f00aa016483e43c181520dd625c81470eea05e21aac141028e371c5a2432393220e4c4c942c98972051c0b042ad8bf642620c0cd9302be3b3a0a6c14d0c4e0602149caa707fd0a261a18378850f4ba46cf428382be350a13fcafd1db509f6198838f076909de95a864484cb115441641bf931627dc57b881b15fd06064d88822829b189c21a8718820f10d4a7440af90522cda055c50f08b614a4192854316ae14745aa86f3168211ac25c80ab140e0cc40578b570356139c2ee8b3718aa230c59540af876a1bcc25c850b028e234c34f86a108d624144cd80a902f21dec3bf87852306446c4258d9f0e2e17f41aa40ab828e142c0b2817d0efe1e1488d884b241a1382044c3d5015e2c12040c2d90645016e0788da2804f10bc59b402581020094011802f27820b2a012c023010200bc1628d8d00b64054044901b075602047408027009a008c012822104c63dbc5d28c1506e902260408023005e0b140128e8104a63ec45cf92be80b736347408027004600bc4af925b0101008e01180e1005e52d2013c27d0049008e040802f1b1a009404493b51f62008c0ff81f720363dbc013814d059208841328ba51c321e6c76187a0804702040128089276a3e34a978107202a36340278089010200bc012805b20360eac9e082c90442099470c8ec3004602ac42f945c80b700942f393b51f62336c2bc82050b2a37647b78645083a0534433899910ca265c16491a322e210dc110873f03a2016c806414d856204143f983b4820f02040128089276a3ec40178113132e1414083828f2045041e0898999085202e415185fb0c42106416489930c3a103c4ce4089810200bc6c68e81020e3e340ff901b0112408c0a690150caa0eac2038b2920c22cd20a6c081020e3e340ff901b03ee3dbc6c680270559022604081071f1a07fc80d81f71ede15b46c680271d020134012814d1f62022480a83ab00de1d543ca94f8829b094c202408981123632083ce811b5e3a04040802f004a041c1468fb104a650dc2ce82c9025637c40da41079d0202040128cdd19b60a6c3d99022810336340128fdd0782041c7ee802f010205347c693c32046060480d865714bd06060408107029a541c7c6414d8102041c7ee802f14be257c0a6901b0cc24ea480a414d805e041c7ee889b14ba297c44e8081004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32221c6c3330719159e2b38cf68f67132c94d44a78156129a3d8d44500591eb61998aca8f5702ac95447a181564f223cec33327751e5619990bc8f0b0624500477d8db651ea3bac33323691dbe055876e85eb0ccc17a42f986660be2179c33305e50bc619982f0867f0ccc19f4761866639da390c3330e411d6619991ee84cf0ccc133425d866609723abc33317710a76199829c8eab128c9254751802e4cb23a1d4a11f6d1c7e19988b48e3b0ccc5db44d59862135238cc4970dd91c4e2548ce284f309e4977470186664fda334c279198d129e4178b0880bf129c02f45e58572436a2d4c32f1ead05fe285817e8047008c679857583121794436446d855238f2203d1cd0311008e203802308da16a42ba88be8ccb0ccc0a081470cca0be22bac575151116a623680230b51199636081888b533bbc56d8a8b0aeb0d2c895446d804611b445f85750666462c3ff880b100a44d43b588270cca10f42d4912b055e07541a986452a4a39d414a8fa317360c2c36b82f28aeb06a415a8f1c88db008c23686691dde2a3c1a5912b0ae919a68c58805104e202c3b583330dae1b9c88185a706963bbc8ec80b90f7a1c4c21e80fd0cd219ac03380250e021c3c14c902a8e272604895896e8e031b9c7cb85a7285917761a581d5055e2b4c9f685dc8c8b02e488093ec86a719a433385a70bf608541a982748c0729d40f785dd82b64762236c023066606a41b38c85177d008e0118407854607f6199882a80470884199846d03fa101c01183271729101e2368407097a462c3ff880b226a1dac33280a9087a191407f80b900da449c0618b6320c62dca203c22106660c9c011cfdd058e008c79941fd88da149c1998603069605bc2b68cdf06be17740118327137202a40fe8801101616c43b5870101724764257910321ee1a742034701897a1414775871f01ee10a45b080670ddf174480841fd92824d049ce917716c210cc7798b6f0946492c8c0945b0be64cd2011c023246607f417f8f8c8bbb11b42ee84bd0696462c36b87ff220644d48ec86650172191236bc69d0d8221b40c44665a24e27022eec3270c02462c4009107223e26142ee87128c8b1414054843d1dd5180e236822106660b1c1a58061064e2a242d4d18b0ffe44d48938a9080c3149c6538b7b14ea4a4c030446d83520ccc462834b2632191c8dc8025064e3d1c215c41b17ed0cce199827886570f442209063238a481a182c0c328510bb623581471b3e1fc41d1816084f302ac13c82ed0cc909f631887f684f309f4176827906562d6213ec2ed065609f490e8a0884fb0bb419583450db209f4192816f121a243c8c587ff100244d488387330e6e137c3188d4116721d2c5a142ed860a0bb413c80ab0c890c1619582ed01560c145a443318c2e02cc22f92a4860b0cc4195830486630bb413e80ab06560cc44cb842b10c2180a215c0a9015623fc47e842b167a1b04204442b81560c9440c814706ea1a740bc806700da1dfc52e8b2722364d54918433186560bb4379827d066216a4301433181560c94198869d0d82206459e4331815623fc47e8331167a1026262846f02de149c28986bd24961c1c37585b525a10cc60a386d90a160c941a28aad273e214488d91070ddd0bb613c8eef06562d5c13c832b1dde0c941768a0b0a0611b2176c32b1dde09e45ab82791dde0cac215899f06560cc41da80a9064a462c17688010812168a215c32b1dde09e45ab827906563bbc36b8b4505db1b04237827906563bbc25e8913122205bc293827d2316200c3eb874b0a260bb435e8b3b249610ac59746d784fa0c9428dc1470a06462c40091070b62447c8e386d70e2d10ae215838b0a351bbe88f949f0daf17ec0a38d9f02f20dcc937407780ee342a355cdef216642aa34fc59f0d11164e22f86870d1216d477a427d8156164c13e866586562d2a13ec59304f202ac13e864586562d32301c0ab140509f60558593065609f45a3459384f20cac2c98b590656164c2fed52516a1164e19585928bbb17748e3459384f2180c2c9446d82ca4c8440091071a8217f423646039dde180a31fc4b525bd180e281832516a60cc41da860123162004883911f0e2e137c8e38d410bfb0504aa485a28bbb1a744f645a9868e4d2a2c9c32b04f22d3c25e8503064a2d5c19883b50c02201ca4f457595be12544df456d8d7e4b82144cebf1fca11e47fc427986560a2413c80ab14b909e62ba8279064a164c504918b1002441c2b645938aea09e414484bd281a1ffc845955706824ae44e34575aa3609e22a2c86d0b4509e613c830485130cac2a280ab16922d2c192857514060a2434e86c11a7a2cf2144c50b01560c942c982891679164e19284c50686213c043457581561514a8d8b488a8b0cac1988325076a09e42a2918b1002441c2b6951b141115b60b2846d1e820504aa48b428a8b12f419883b504f20c942a2869d0d5e1afc360856d2a3650343ff88012116447c38986010aea4d1ca8c456d90da23e22a2c331076a09e491f86dd21ba12f42818325281a1ffc40088052116441c88f88270ada15d430085450e2e169c26f86eb098a3d049024575a3e628122a2c5030c02151438b86210e860d045f7942313f915b625e940d100a209c40091070ffe1f6c91f86dd21ba3394382852501560c941a8816f22d64e64a9486210ada) (ReplayFast.packedGroup 6 0x2c6c24a8aa1065a008c1a5937914ad0cee03c80231dde263a198cb8523ba3312181d0550d2d09de31f818880f3008c13b8aeb2a3601e213bc02300f20d3caab89af03524c3ca7887050a4e05bc4708a45118a134c9cc849f094a09dc0c48151028e0bfc74c42778a2641b413b933680f3008c1818aef066201e436c8aeb11b223748c58803230620042d887ff097a14643028ae51b3e0bb4526837323422b82198c023060614a48ad43298c2e44ea181c07903520d2c9b942858c624b7c580407980f2008c577952515d1068e0a0814726ad01e60d4802302de0d2c46281a300f2191c1428f4680f3191c0d4918b00f21ffa14fc34520510a1646b8b1a80f302e406b87db27b623ac58183cd0c5610c42088f3d0716044c03c8afa841b22ec7cf412385723034199861701663c5c22f868b1f5a4f541b494f506fa0d446694061898a11bc19882dd0d7a144c389906d2799008e030812300464854106402380c2048c0118615041b33cc5118c0b10d9008e091870b231620042d880610442008c1998529041a06ec19e8cf314c23ccc51181d51dce0ca46cf80350f2e0732106c0610246462c3ff9135004608346798b4f224e0e42106c061067a048e01183330a52048c743820d050a06ec56242858a52048c011820d233a546c030870502de0d449cc889314c1083609180230a52461c0308c570247008c142829f0046048c030820d133e299419d8b450d82131493b420d853e008c091918b1006460c3ff87bb097a018436c8345081217340ea82b3041a2eec56981eb00ce0c0c0b082cf143d0a7e01182850a52008c09181bb06663ccc8c58805104e0a7c5ac8b53133e0cec5a286c11e921b9c38785a708d90cee8c58803230620042d884bd10da051c6cf869d06e60cea14fc0231dde17f2091c023050a01841eb80231f1e0a7c36084c524ee10244888122881312f496f8a62853f0ae48c58803230612f41c892df14c60a7c5a143d7897a018401183d70812244496f890c88133e3c09143d7a3161ffc89a84bd00c2008c1c892df224e2d421c8d18b1006460c25e8b4510da051c34e816114ca019c0ea82b115a64e0417c4123898a1b04237816f0a4e41aca4686bd0a26052c09191b70eaa0e74a394369866650ba14fc5cd03aa051c923821480c31fbc03041238d8211bc28986bd0eaa1c1c967406182460184011828525ce48044364285897a2d5496f8b5682470184199913900c2008c09186c1050a24444898408850b1b04777890d121e1022091c5a300460ed42a2869d2316200c8c188010b6212f403081471b3e0dcc0918b59064e146c19d899e8247008c1da8545231620042d88d9f0ae60da40a3846b1006460c3ff9135097a1464091832712160d1436c873705da05843f887330c5e18b431880510dea0e42091c1472316200488391c7109a1ffa030c06100462d3c091806106660a14743809f19520d446e642858046462c3ff9135224e2d5a091c33323aa048a030c285242a416435d80610046146425e918b0ffe200440185b123060a7c5a98b3f0db2051c6cf816105da0dcc033923116510a7e8c58805104e200c8c188010b6212f435d83b52a4a2d1415381471b3e05841b9806724622cbc21b83a920fe19aa142d51b024712f4011812316a64b7c5a84123804601841da833302460c9c1424123876a14a40128f330376042403d81230242045480a8fcf279e1674a3a4061804629840118a5f23161ffc89a8061242a008c8938a6483fb1be4674406183fa008c0308b5106a20a16a928b5880c3008c25e81fd076a5034400911f00c20d4453241fd8046298c01183b5058a14a41998327200a00947ee8f33291e04241428e8080c34d9452f40238666008c43c806082d30ccc3204061804601841a5852c80c301840b488bf19e6061c66f4169804650f40118061069607f416084bd05460ccc9a08505151a25b40548169115e29ac3f485cb095e1b7c37391d9229e02e41eb8eeb02eb10cc5394169a73a4ddca0c406186660d2c01192ed0666008c0fe82b723aa0b041a593411dde018454788b10dae1022030c529031221b434e8061151d0296054832702f1018619986e706c2172c030406b8dae48fa030c085030e0c9c017402380c2008c88b8a87097a1c141a783332682445c0b4918b1006460c3f78aa30bba019c49f8161028201aa030c023069e05a419987e5087a1fd43f58061151a0abc0ea9049101620143b58827014904e69348ad280c31fd43f2843d00460ccc41c880b100a1dac4138061055e0754052c2a906a501ae7c1821d0666331416a85c903aa0be438f86c920a63c2a030c7e5087a20e43ff87a70fd61fd41108023069e05a47c1821700c20a8c6f8905d0172188414f82ff054101861548333198a0b3c301870502de10f441c880b0ed6200c8c180e100c219140358069293222a445587f71d1e02940af817502721d343cd81cd0ff249649bd875d1d821c3c75f47f99eba0bfc7a547f78172030c8318a708c8b12f421e80ff02ee05821a9c3530c8a484a3f2c7f500461f941a7912a8fcb008c3fa87f70fca25aa3fbc333069e55423fac0230fdf0ccc8ea47eb80461f961a79556804714a4011430585520c1213fc64d04fd1f8602094768fbb16f440844d589aa44da38cc4a30e311f0e1998c5285bb0ae416e47bd8442)) (q (ReplayFast.packedGroup 6 0xdbc1b683c28c4b01d49c742d9a0e2432416c801e863b416c18d42d9863a0b64312470d856e0c6c05593e48d930d0c4ad469785f204f4179431b86360adc157832d10550c6e15b82af0366539215bc31b0d2e1b244b682b7150606b44e981650eaa2a4436c92610c4229eca308a72856f1414011875513a62a44271842908720adc5464707a23220ca364c69706361b240d6875525fa1d32364c6970eaa1c3401186410e0d1a5e34b896d15120c6c38a8a910db21ccc54181ad0d911cce2828023087a138c4e94715a22e2a3434bc7150f2e0c6c0d687330d2e06b43cd89cf13aa449c4299183138a1d3c82d818913920b223cdd1ed1516416c8ca8a6c8f2f0c6c38a81ad0e661d364e891ed151d1cce18d8715222e06b41a69115093a27444b580bf068634fc7424715863606cc01187970a3619045428a7f12ce228c1a2933d06961c5414f8e6f0e661d3404289311b1d1e5e88b831b0a3606ca26fc34d09bd1d56196946a8e9f1b0487b86e70dbe34923a6c6df09965292399c34b268241c431282d526291c560118a4e8e1b06cc18d470786964b8a37ac78b0daf460c16446c9a362274a34bc96d129625ba18dc31b29c90d76320835c8cd70d141a18a2e8c8b02ac1b34641864a0e3231fc70521920c7a31dc06b145d18be260814a8c5b38c40bb8ed68c2b1084211839921d91816701801a8c0706b496145fd9b32364423c8d3a8557416c22d86170a1e0aaa2eec3e923f1172e8d1928c8b47154416d457583e207bc2ac800f05b515ce664896c8a8b38bc3878e328a5f47b4515452d950a27348f68a828a574c044e8451b80462a0228cce5b18cd137e196835e88db059423644d39c063cca236c3432281106617191668653319c088832888131ad467243d787f620241fe4391897a377a030c45f066602cc10093d5148e185c78b8c9b00c207543458fad06f653d21a9c57500d50cf69a48ade86731aec3e090cf05f20ce410287c885db3bec725829b1e8d05160a2874e80ef051c3c4878b220e460c924406b86a614a4011805101c2062403b81890a0a12d4294802300a203840d9852f100201ac1c8833305da0d9c157840885db441c0118147014a2792035c1890a52008c02880e103660ccc88b82ed00d60d82176d1170a0a008c02882ed067a062425a802307ae104696f8a3487af062401184b500a2051c282852f1002441c436870d06662014413880323061ffc89a852901c206cc1eb870f06360d741a0912313aa11b48cc816087af062401184b500a2051c282852f1002441c436870d223e05e438b80a30bf6248c8ef89d485db008c028850505da0cf651991df14750bb60c484b50a0a01442978801220e008c0a380a513c6477c4f442778a2e50fa03bc147067901460c4931d00a201dc01189f680a3445c03b8189004601444fd407783124c7417683d700ee0bb41a982c106664a4497c8023147209dc51b407783120bb403b931d07af008c4ab407785da0f5c0c4931d004628c42048077031212d4011850514720d3438291eb0a5e051c43688cd080e28dc400869d029e441c88f82f90e1a26149d9440980462742203c333217d0f5e02881888723008c51b42ed83120bb41c884b5263a445c011895b25be4be44ac439185da445c0c482c125f24bc4035c34100d50df63f485cb159901ae8a3802306fa01ac4ea437d80460df403589d286fb12d45254369a26a2ab2176c18905da4c74011836912a625621b4d117004618fc4ad42ed83124c741764353a63a0622198c6bb03ad0bb61a991170312008c28286d7231620042d88d9f06e6014451a8a3b066227543e090cf054e33fc2d385fb0a562852028d18b100216c46cf88032306051c25a8161005221b42b987ff08d6146436c82ed0fe20144a6e806e86a7062425a85050a5e200488f85b1220e445c011814710da1b5c386863f146a27544c2807713d2473c0ea834f9c0e0be219ec15103663aba19dc06717f50cc619e89e88653156c2b08643083d0c0e1998ee481fb0aa406180fc84a710cc59a41d78392070c17941a39e4a0bf477d417f8c9e3fb2011c17f0046068ca8d8aea834705fc0118aeb004605fc29480790376462c3ff8aef27b62ba446c88dd22b6068c3028d4e82ff008c03c817f0e0a075c1a792ab0e8218ec82a916f0661075e011817f069e555ca788b1d0046462c401918302fe0d3caab8253100a209c405876b0e0a05bca948079162e239c529843d092a2a7419682af198a3a1c9cc830304360874154835316f6095c0ec81d70c8a468c579946f00ce45ac6d9841902ee3af2129c02302fe0d3caab8079131505fe0bf92f923161ffc89a834b02de05fc19786ff063e008c19d837d065e0ca4129835e86530cbca5f832886770cec0bf807900460da48c587ff226a0df658b9127163d0da61a5832f02de1bfc18e94bf00c606240a8913305b6051c0c390b5102d0cee8c587ff226a01e4011898f224e2622194c4070e490ade15b832914d50a1691f85cd057a493c2c481e92182000c0fa8c4c82ff008c0bf8b2102fe0cec0118b1d23161ffc89a84bd0db20d1439b8a550c420a142e682bd088a1a2219dc17f0046462c3ff9135224e2c620bfc0231dde0cec1b48b1f0696462c400911f220e141452b82bd247e0d7c34e8325065a1c5455084df02fd0da60118eef0676) (q (ReplayFast.packedGroup 6 0xed41a9833515aa0d1e66f8335076a27848f686d9068e4aec45f879125f2216491c8ace867b07f41d786c906790ebe0fe93a5117e0dae011846d1dde27a219eca99066b07f41da833d224a554c0d68ac125fa0dac64885b30d820cd21b5c3b503fa416c97e8ac1067a489c2149125035a554c1b5837307d216cc19a8dc70d82050437385a7075e1bdc4ee89e3081a276a1d7c50b0e16059420e876f02fa1dfc3eb83af0a2a25da1d7c38b097e0eba3b7c0db0f1e3a543878e90866b25c44eb8aa115360cd454a45b3876a445c0fe433d83fa061c51e41fd953a0ed42d98ad100460d4c28289e50ede07f425e833c8edf11b445f475593c247b456a45b38ede061c3aa836b076a16cc4f291ed0f562b7a2d9cab7076a0d2c688918d106e127c0a38797106625f43d685b28f2f2adc25b846b0ee646944ca8abe8edf1e5c1da955312fa0dac8f6876f15bd1e5e41d83b5035a279237bc6f713d11dbe1da834d25ea1304070850d0a6e060c8d587ec8eab06241da46578546195c372474f9e36089411f8fc88e9b522c3a68f7b04663d623a6c22b048a3f2239ac0ad07aa1cea330d0351ffa4104330903a8deb0c2c5eb417f82fe3fa47f886511fe505fe0bf865b0caa3fda0bfc17f1fd51b9663a86590cbe40f232bc6570cc240da366c6cd1b3a092472a46cd848a090c6d446bd8d7a09141218dce8d7b36ec1248ee28ccb08946d884791be5191611e82311d6a11e47cd463b848608c47ac462f8dca0894784462d9dce53dc1118f0e8c17182c11b82451e31182e76e823f1dc517e61248ffa8a5f37046e282371b7514b604c809f20ea13fa26fd22308be506c34585c525a5106623785130162503a1b1c315013e3a8a196cc9f21d63d3a194c2e508310ad69118d44843b04e4163404baaea4db402542019dce3d141238dd482730cb410092f909be04e410e836315050876196820125f2137c5c78139865208741998139056a080494892f9065a05a426f83630a590ca6196821d0666137c09c82b525220ca42978b9086c7080410e83330272469c15a81d50b9a0d8c5f1432d843a04e410092f9056a0cb21b1c79f18fd0cb6030806a843b0ca41b1821d09be4d444f9421d8272080497c82b50bf20cb4948821c8bf304e401184bd065a0ad494893010bf10d760d4834b06b90876011821c8bf34b7c4fd44df840204e40d787a086530cb41944411963e48744fb420195720802194d54d027108061968139056a4c64100421b82ca1f5495c4201840204e431681af09be445c10d8a2d17161c445c9421b89be445c09c862d08220ca410082b501664f540d785f903aa248c13686650bf6182c10d862f05e61a74360818909721f9c56186f30c7517e609c81af0a59080620881390166137c035911708de1314360880d0a261af46ac82010c8a17e425e884313a508061008139056a4f540ea89231752528c13683e123e919169808645068a2752317c1d505aa0b4c992949288231bd409c862d035e104458a862f17161c44516462f827206bc3668b1488231bd410e86f50c5e4c048c587ff226a12f489384108c1b0dec22c860c8deb445c26f421d843a2c822fcca3b068617e236dc37b0f651b3637989f322122c3a364c6c11ab119169808e4113a918be98089fa8c5b04e415a83668bf3475c51d45c78dea4ae226fc36302720ad426f81892aa647a41af84bd0682082c52591d71471137e1b184df08ee01ac2e391e88baf143c20045c793be04e226fc139056a0d7c1b381af06c60d048d991d713ed0d8e09c82b509bd0c7636f8a76863715043b742b786a624f2157c3450d9104e6a9e8138843b48744fc420ba93628da09cc139056e08740ea82af222e0c6c1b184c9041644aa10ec31b043a0adc1578363063a26344fc85c725fa2c622e3d1950d990d8e05581ad06c5165e2ac85bd0dbe21aa2c3c65b1fa9087618d80ab056e0abc94881390c8a13240d6835f043a0754105c57b142e1464264857b041645722bdc5bd2289087618d813925fa0c6c09c82b70fba0abc32281ad01564a4428c821d0efa489c15780ab06be4a442908ac10d7a082c32381c325a2186c838856509f60c442fc421d8b0e0adc157831b027202ac1af87dd252219140d685190992457410581d9038641c456086470a1e05440c485210a52087413883dd0c36182c52086db061a15ea10ec58702720c6c26482b7055e02ac1af87dd252219140d6851922ba082c0ec83ed038641c4560864702a20624294821d0616270c8c0857b8d361a742a1862d11ae15ea2c3c2b7055e0c6c055813906be1f749488645035a1464264915d041607640e190710a1e14841358ac10c8e095c67d83df09fe0c341f685f91386460434d869d02c6028c0c483410af61bcc2c388d70e69161e42891072a8915ee3f389fa87db175c376420b8a1e02ac290924f0b8e082c13a826d04320f74620420b8a1e02ac29083f107be09bc0e3821d0622290209cc31b056e0abc18e81d5041648ac82d8541027219a2105c2b703aa0abc82d8587098214343178bf30af6165c2cc83ed0415161e15b81d5055e1d345f18bbb0b0e49a438089228e9b075438f8139a70204e2386cd1319d611e4615431d86360c742a0831d056e0c6c05582af25220aaa18ec31d06361c340d6898b162e2bdc8ca89f68e67250c1eb83188e2b) (ReplayFast.packedGroup 6 0x1fe6005927e8fef002c97247f580164b3a3a8c00b0ea11fce00593048c37002c30d47f180164b6a3f7c00b25a11fb60058a208fd7002c55347e580163bd23ebc00b23011f560058cce8e27002c38947c98016334a3e2c00b26491f0600587c48193002c0644073801601ca362c00b0d891eee00591908f67002ca9347a7801636aa3d0c00b29091e7e005946c8f37002c52047978016515a3a5c00b0e951e3e005918e8eff002c86443cd80160f320d2c00b0349172600585c88dfb002c37e476f8016453a3aac00b22151d3e00591b68e2b002c8d146f7801645c2374c00b20e11af600590508acb002c2b2401f8016007a355c00b08be144c23794388cdf361432a8d868c7f02ac799401b864e006a1a3c341068d18be2aa942a8c5b18b47bb822b1f8518b612282331ea9178e4048d6e8b670c9c5af456d801618fa2b0c2251aa5156e09c92f68527002c14943af8272061c19383ae8aa742441394519a79e2c9c599842d168d122ea3e94c1132d11b665691ff1831112e7d18fc10cb23f2a224c353162108e663c8be9047232f220fc92f083e089c71988711c45107e7e68eb908f23eea20ecca11976089c5f341a19c563de41168fc483334c4c0d08199209d103624c84a90dd10dc6130909686df09840fb8caa86db0d041b5c139068e061a1b2c00b21d2187c2b185e716f90ade15b822b0fe50ade7b782311bc9022e0458f6f1bca09247bd408b856e022c81042b7848a0ada1a3c62d06733b9c1158f0e856f090c717426f8d7a238a10fcc6b18da13fa0e2c0211e7506e67878ee7045a3752008c01111b106160b790e481f354f40c340d7838e070c9ea9157030d03561378f4f030d004600880d5113204e4008914b01ae03e41b2834103860c940c381c70c5903e600480172141035e0e18139030e071c35540d586b607140e481a28023004409c8187038e070c56382bb11310046008834b2681004606b8863002e004443e80d5017e03e406b806b0272061c2b181c703861554474861f0c02398a07cc06b0ac607142ae81c923d623ac32186291cb9035e09c8187038e070c06b82c1158d035e09c8187002e07240088863054a4d041a5887d01aa02fc06b8899057a2dfa06bc1c70386071472b8e5904563932035cae9018227d40358b0f035a20ec698806b161e03044fa81ad0272061c58c806b161e02ac0a88f93064e3a82060cae900d62c3c060905b15e9030606b806b161e489c21484c10272061c0b28185131202a40368b81018203e496340d78272061c0c289890152035c58d8b071f2614241a4821a81af035c58b418580d63f6c58740d7a22e2ba203ec54d269901ae011930113e901462749316803b002c0e3884480331b0c0f0804104e1004e005872500ba144426495148017004c00580511271002e03e8139003a002c00c9553016e0d1a028c01300a22514011846d11210146009806b00a224e2035c01300fa008c28291eb1122251c27192610852188420f40519e42007603e801d027215842a980510c3e3254035401d80d60d1c41e801d1dfd01ae035807d80262422035c05100d6004c49c40518026014449c8353121101460288c3118d20612028d1eb01ae002c1b788fb0a2e01f464a8347088641e430e8051256101f647f8023263a220a028c53d003b047408185e28027014400e801301ae15842ad8447083e445c3214051803a004c06b844700a2340443440518026035c22385e301720dbc5ba88ff03be220a00ed2fd002630347c780e100fa007409c818725f220340c48051111a24ec1a4832706f1007600e88fe80fb004c6068913101a0ada00ec88309da087a009c07d002623fc97e801c802701f44338023003a23b403e88f3087201b4294800b002601fc06b81b9088a352210fcc31121d007603e8867003a05041b6814711f6122c46e401d803a01f444e401d80fa035c0058013003a019c03f84cb0ba21c54214844911fe24ac25e921a803b01f44818efd003a23fc49588b2803b01f406b836d001600744939403029e23cc21d84431a7107ce1228f6280fb203488b807d0a32319c09c800b003a154c0a781f303d20794199821f06721f040cb820506bd087e2a9813900fa158430f81f30aa604e42b08019043e002c05b81e90666445c03e851929420d2c99a41f380fa158409c8019043e154c1b5861f03e50dae88b807d030b061428c41f38272002c00c80b7030e07cc206407d8272002c00c80b701ae0dc42b0836f043e01f44b28e5b083a109a03ec5610272006410f800b016e061c2a9834b00fa103415e81e503e70dac1ad809680fb01f433e8671083d01f62b081390032087c2ad92f1050a035c005855b002601f40f98d5d0ada112c42e456d92e6217220ec66f0cee103609c81870016154c1388cf9066607a21dac62f14850ebe1a9801a86d7158400c821f04e509c66f18271030d0d1e06b836d06e2551a19ec74f1e363e8c1198ffa866b0fc48ae427384e63aac0c341fda47e54642b69008830f0cd40fe833d06d623040c3834702de2a641b690f70efa12a436f92d0868f0cd41b581fd030e0cf446085b30c820d1c3aa88be868f0db49cb9332830f0cd41b58a99030e0cd41b585b315aa0d1c1da436b876a07f41a994bf117e445c1b5433d83fa0ed488b833d075e0cd41da835315310ebe19e8187067a)))) (q (q (ReplayFast.packedGroup 6 0x61a461c22121d1230611091c8811302240c3459d8442167245cc221117122fe11094b2917708849cd4673844219ca016c22100590f6e11083da916b088460d48b1844232aa457c22119dd16462c8818691570884a0f47e184421f82454c22124f5229e110922c914b088450d48a3a6c2061a44eca17030d186e30d81869137088494a44a7894e061a44cd289030d224e110909e912308847d7488f960a061a0f3c1e7030d170e2e18186911b2d6c0c340a7814e061a445c22122791ec611087b08bcb17940c3488384424d9a43ec2211e0d21e61108f368edb08843b64871844233b2437c221126921b611090b490d708848af48699c7e061a433c2211851218e110943090c308845f5471f8e3e061a42fc2211db121761109192909f0884a5e484d9e2e061a425c221218d21261108c60826b088409a48478442488a38ec2210e392116110930a908708849b748398442413241bc22125a520d611094de813f088404f482d948e061a415c2212225207ea098186903b512c0c3481b84424a7a40bc22127c1203e5d481868f3308843cc47c3844230123d6c221184d1e961108cae8f03088492f46c38442424235cc22125611a9e1108de08cd70884361466584424c9a322c2211a0918fe11087c28c3f0884878461d8442425a30bc22121451846110907484d709ac0c3426384c6061a0f4c22103d1097e12f818684af095c0c3426184c2061a05ac0b5030d096612c818684ab09540c3424f849e061a128c251030d07560ea818683c708840f141e5844207920f0c22103c10b0e11082c2858b088416242c784420b1a15cc2b9030d0ace15981868c17185c0c3427584ea061a0ecc1d9030d0f06308818684db09b40c3433f8442187a19dc221067d0ac61588186866f0d6c1ae8b3f06d20cdc5a98b51078214745a786d9232e12e40a3846b10a2214c2d891830fa2367c419816107120dcc19d8b288c07473c0c343c18972051c235844308aa0f0219bc35d167e0d6c1b48b53066e2d3a2ffc849030d134630e8186866f340422a8b2909920cdc8188b34866f051c25c846b066d106691380ab0d7254ac9d2436986d20d744cc8b6706b50e369aa910e850f16c414340b38166061a1b4cb4f06bb0d6c1ae838d00d610643018a33172a132482d903106d2520220cd2b72a5a34c48be8a230d3a17fc518438d80d63f6c4dc886f0f6626da1aec06b06b63f6c1ae838d12aa06b466f438d9fb647b44dd435d9fb60d741c691ed015604e40c383270152416c70c880f141d0e360d68139030e0c9c31f435d86ba28d40d68a3d172d0d767ed8139030e060c49b877b211648245b88ac1172d0d6e5a3837d06ba28a420c835a86bb0e345a38139030e0df45c5832709a22e341a28a7f22fe0d7415289b289a32d1c09c91d4871b2d1c09c818706fa2e2c193838d0833445c5c4438f85ca0b8c086437d8a2e01ac8e58b8886b74b345c640b7805a02dc3bf8093063d0a463eb86ea849b328412682250446318a126cca70456317a125c117239108d6126823d044a3462079c291049604e4079858926de32ac60d86c70d7635a41978187046a00bc1ad82311e1e3e941ac82fb1f690d6e6ea8e0b06b20bec70e423582720cbc079858919560a449b7824b0d8e1aec6b482351baa0d6418c4235865e04e40798d050b12306c1258291030e0d6c7998fb1035e08d4163861320410d6e09c81870462391a150cd8d1ae208c46914291827203cc2c481e5000a0a44288909f1c250a46197813901e64dbc36386bb1ad2162460d802f049607940028cab213e04e40c38ee906b20a266ea82491e89093668d82311ac9092e1db813901e60cbc2c481e5000a32ac0c3909f1f4103ce0798139212e037c2c281e5008a42ec0028cb7065e061c0c4909f021903ce09c909701be16140f28045217632dc19781870dfe062407981cb06b24e1a079c13901be1614079417d82fa092c11e823f1c4238b423c8db683973cc435382311e063a6c23c8f0c821b37e40e58ebb021a089c75b84791f4d092e14482491c09072e32286651c0905f675d810d04823b148058479203d006645c80188183182c7968edf04763c4a04bc5f30ac9021e0b48fdb01822e4404383691629021e0b28139030e3f6c5c682a717261804193850b010e0b7c0be80b9052203143c08b6d0f4a111c1e89475049a092c30a8e6f2196028c0e58933012e0d6c62440c182d23f6c1a480c1171e2e2c31482a109a24422150cfdb25721e343d48139030e2e2c153837d064a2c4c1b4821b014608c412482a1017203145b5844707a251d430a8e6f219655c413883591f650da60a0814706d10df695c8789220e05941bc817d031227b43608b1281830d2409c81870a160c9c93a883f26ca021c1bc8b89018205041b4d549031105a67ed8169145e2c541a587ad150905a63208fdb06d2117c1be838f02d22c4a1c7c1a9058204e40c38ef700350df61608139030e28ac4f98a2d11160df446a83271fba00bc08a8109272a3a0467a8bb086d30e3c7ed8139030e0d745168a2926ca19ac1b4883e86bb0aec1ae438f8272061c7ed8a83071e29fa005c00b08310b6600582d8902b002ca854277801609da409c00b26b1172e00585ca86fb002c1be45938016164a3a4c00b0e911cf6005873c9023002c5ce480d80162fd2403c00b16f9) (ReplayFast.packedGroup 6 0x187422f941b274e04ac0d580718046297202ac00b057e1874040845f0386056c0ac82930fd609543ae93a70cd61d3c0958333031a065418f400b8102117c0e1800b0352188c097813100aa031a005c1231e3e188422f808100e2070c293833b00462d345a586f30a160c9c0b786d90e62214488385b1223e527c2fd8a5d02da002c59e81471b3e495c0bc400b88de002c289906d08d2192c2cf87be82db117c0e1800d002a02b497d8293025a144c06540c788be020409f81c3018e067c30e82550d5105ae056816d2905015602a87ea8247117c040813f00e2070ca3a8123018e06ac0d486870bf605ac09681f900f60cec0118149169a2ccc593850b064e527c36c84bf107e469489a8c8105fe2ab20b5c0810386117c09f812302de1a1c30385850a4e0fe41f2879b0b721a22063c45f025e02b4063413f808200ec096412384aa07942bf8684818f188c7ad407181022e1c0638071038602c43d380ad0c6611a419d833c80e302c4056808108be070c293858507f209541f280710c6e4d1c3e486f708e60a5c27f800f03223d6a038c1c304aa1eec22f812300e21e3c34440718102117c0e18297001e01c40328aaf1eb5048e22f81fb0d11031e41a80c6819701ec84e40c788be020409781a906763a1a040c0c70196182c44980810a2e048c0d4833b021e0fe47d04123818e032c305889301020fe42c2845f02460afc099803b03d20ccc7d041238102032c1f983f90c161614287845f03c6095445a8333008a04cc687867b02d5032e04085130246117c0658517027e0a04081810f283609c430e909d0f022c2a140c1230102144c22f828107ea187484e82bf282d0a0622f80cb0102145c091813f07fe04143438781076905260118b4a827f070c199833b108e06a496b829282470204289884d213a48ec06380cb03862134024801f0102144c84e858b01660ae428b80cf214e0ccc2c78271027e048c15c845f05ba3eb4862413fa42222642f987d68103020409f82811082213427c90a7080e174c0cb81490bca228a140c081027e001c12a845f0c3a07941ff857f020a1a2a12ac58503ca182a09fc081018e032c22f81c3003e1fac0228049007621341ff866b066604fc160867b021e29240b5c3c70046380c7668f2b164e0e9480a413f88be02040e180cb0fd6031c00f8049109a0ffc3358333018e224c7d04081818e032c22f81c30502020400f8049052502060e18281057e117c09f86850b7215fc0b5839f07a6159427d84f9040e031c065800703d2228c0cb808082d7032c063828103aa076c0e1801f02d6149c23a852d057e0754199827102060ed209fc48d05020afc06780c70196117c0e182ef04aa0ccc0ea81dd03b61e0400f827110de0b6432585650e2a1bdc18082d7027e1a6a16cc5b927e1095622f8281057e3eb4140845f05de13340ec82bf019e070c325868b0f92237c0cb88a281030b6412a8080899b0afc26f448d850223221cfc45f10820e5642383fa85df031c06585f10bde0a5a140c2bf018e032c0e1861305020bbc26285cd072a076c00f858f0dcd0e56063860b1126184c22f839485df031c30588930c260afc22f82ef072b2ad440d803b07290bbe30980c70196070c0ed801f027e0a0417783f7020646841cf848d107a13321cfc149073d0bbe06383330c16224c34a413f85de496409f439f94921332140c0c70c16224c2c280cb08be0a0414b83e5073e00ec0f483330d2b0afc7d0458f85de3ab409f439f81960a04063860b0c0e11a422f82bf0c260e7c14b83e507290e7e063860b0c0e11a422f82bf0c260fe41cac13303520cec7d042978a4e345c0e1801f0fd61a52140c2bf0c0e16140e184f9050245a48d085cf12920e5437b864b29750a0622f874f09f20afc30581c3050219b43d685b91bae0e7c3dd80ad018e04b2140c60b0b0a117c3a781e906660afc0e1858f0f7602b4063812d025e33d40ca8bb505023f7c73a82971f110a0611e8dad050237b22c7c60b0b0a13f427c84e90c0e070c293879b08be1d3c27e84f909ea13a415f852721de163c05680c7014231040d3474f89f213a4020869580920ff22c7c4fd09f213a40e181e9003e084c2c7909d252e231c437819e8b1f070c3a78329027d0e7e3f2839f0d29114e2b583a50b1e51921b4c1b5025d002e28993a108a60f4406693a30a461ba4355800b284d0cde2528870844308841ae813906a6008c19b832706d228cca5f8a3086d308841ae921d04420d7409c8337064e0d4c5cc94bf172d0cde110835d260208841ae8023146a1b648c587ff100244d488383370282471c933433784420d74011806b06a65524518422195d22d3c5a98221140a0da490e835b08320cda1b4c221140a2d4c9958b5316a21bcc1108a05225a2d4a110cb5300460d6c1b483371b8e10640a08b5120b62ca441989ab0ee502de11080b6849708841254019844200622a9c2210aa5234611090ca86cb08841b2462f844218ba467c22126d114b6110852c8d4b08843524187929a061a1b1c22106c52336468818689bf088426f42b584420ad2196c22106592316a57818685b30b640c34815902a061a181c303030d0aae1558186908321040c3406180c2061a2eec5dd030d04e609c818686570884195428584420a12106c2210419048e09181868f0708843c142dd85ba)) (q (ReplayFast.packedGroup 6 0x70c84e87cd005a162c423846f0982229c194874b0dd21c2418c85b9032a1a0c29880b480130384287845b0156001416a8009032e12442028400801302ac22d80e125fa0c6c03b82df20b60b54181808901ca29840b78009000a143c290860f0c0e224c02d803f0082010c1f28abd1e461e6c2dc88bd027e074c0768235a23a355202dc05b04690c0e0028783250a00ec449915685ab182c18184de83a7074c69540e581c203943c18100855732841558225046632d2155cca7045233420cbc3d5013e1242044c0d101120acc07bd15101a6130415540b5a8c612c2044c07701c2116c97e831b01a60b7c068860b05aa022405a8541077a0a8c051852f032e063c05c850f01561484913853720b6125c61080f70ec61f6c1e7868120da163c0f6855506320b4c409458f8c9622f42afc32f1b2a2ce42178b2c879f01dc16f92fd0636416c610845b244e143c05586752a0a1c8ca3083fb065e0f3c59c95431659150606980d108b6489c15542d5a50a3f5a044d05b01a201dc0cb80890c16116c1ff85412139022644783d30c16116c1ff850f240e14bc04480e1015609cc0e394eb01b2000c4a182d50abe489c9c092a105f1157e22d84c70f422a7a283c1c70aae157c2f6874281a302ac070807701a21ae40c781970a82143c22d853720b64a5c27c894306c60c7a068c077031e03440708dda892309c43b680d486eb0c9c57640d188b6489c03b80d101c2143c1ba80090922010c3cf449187a2143c22d80ab240e0ff4449837f213a455c338946086eb0f44287845b0d72416c94b42df835a20f203bc0e10a1e116c03b83d120b60dd409c9151244e126c83c91bf05bd0dd6070922085bf1ae494b405387a2143c029407786360b7c5f080e101b601dc069850f08b60c6c5b9919f1d1610bc5b1407786360b7c5f080e101b64bf422d850706ea12448aa8b5506ae059403b8e8a8a0f0b7c287831b1412287409c919f054a09f4509437588b60c6ca53877b06ea2ce40b2813906ae02a4aa243758692300a16fc0e125fa116c913905b0b1e0b84511850706ea28440a3832705bd0dd603680a9064e0dd22c7c83d027206c2069c58f22a21274287845b01a62a4c44a459f80ca007a2ccc2e3102d163e22d922725fa288c055850f233e163c52491a910420c6c5aa8b37140e142c1938147018a0b7a2c7c84d213a20b22a1d0470ed914be26f850f25fa116c18d80ab0a5e3f6c8cf922702a2288c0428a55064e051c6b18d368a5f4bf457544dfa5fa04e457544cd8b321a7a246c48d18be31bc11f8c62891b123411b824519691236668823b194d101e62d8ca119a208bc631439f990e322c3878c828677143c22d809f07ae0cec049839e880b024c22d850f013e0f5c1cfc0430ebd0cee04f850f08b610044499151098e13049a9432f9b1a36643878d96864b267c8f6899c860f126c8a841d3846e349a09fc0ab027e03ac0748fff1d7a3d7c7f481d31fc104fe09f8e371cd239cc72781d31cd904fe07a92d9046e394a02dc13f00b50bbe183832505de3552192c23b047e355a183cd7d1ab608dc6c4430187a2183c3cb42ef848a35ca16ec2dd0a5e08f44bc42dd8a5e3c4c1218edc85b30b647f083f71c010b661f883e91bfd00a6014845285af1dfc19042b980462d2214bcdd51e8a090478e40978b2a025a0c1c6db030601cc3f742858046265a140c0ab0375099e427812c80b33ca46e582431dc1014e029840500fd014e029805884a71494836906483533e241478ffc827f03ac09f405b9b4e03d402d419989160664a2d819f831a094c4cc419986b6516c0c6c18d166610d44cb418d887a10c44c941838d5a458a0adc3330156056c0c18ae6830b1d1427c92d483070cbc0ad833301560c942a191171621056e011930102b505fe423840282db00446a6416b8fba0a120adc33313d60ccc19789f9066602ac4f984bd25be27ec88b89f682b319b4a44413f9c92369c0718e008263161419f40cd906a3a1a040c02510923f7203cc00b0046190403c8081088e033c1e88b75019a45a425683990c2a190c0b585e70bde0a5c2758513033e42741ff80b302360cf2040c0790016191a03cc0791e3e002c1108023169a04c4320808120460c9c57381d514b904c6310862716f22cca095c58511a1020678f807902923c7c03c802315ce008c32080810a2e1bfc39382e50309032e66d80c797ce08f465d408181f2145c04f86ff1952129404087270e52336c3228809185605dc5f34081813e0ccc183884723b2066408883d680f322840c1807902d101861ff83fd0b0a0f4c19f405580462cf2028c17f0cae1974372400b88be020400582b90c1602cc096805100160ae442690a700aa018484e4055801602cc15c884d0102117c096837b0bc90146103868a8017020422f800b0c260154028812d28361cb4423861d0eea032a028c00b0dfe002c028884708be184c0408055027e048c1f181c30e6a1eec06381150eea42742e78fc71951014622f800b0c26020402a813f0246070c39a87bb018e045428b86b707f601441e9812b0e56470c19981e90a9a15fc325936a825701540e188790d8a16e416c936a8247145c30e81e504ce01448e840558a2e184c22f82bf0c3a0ffc02893bd04ce1caa005c45f00160afc30e805502463db465b86a88247002c1608081057e) (q (ReplayFast.packedGroup 6 0x8462345e59012328211bc2370849174e09c802f274e4e421c7c333071e02222d9cbe707b516b663b8c7909fd08de5e78237178d168e0ad93948b3f1a5c00c458f869a0c622bac61f0845158611a82370ac235521b6c36d06c10e5640d8394894f155c2a684a68abf04e40c48353171e0c9c40c455385f200622a0c30d21b114c637f80b68a5f311c61782451879140e2219149211e4d7a22dc45b087a10ec2d9445b88b610dc19389b489d31dfc27f44df9ee2386c121900289b32f844d3895889af11d409d90b089ab04ec0a744cf80423aa20bfc09f060205fa253c4c50329127e14e83da892303cc69944679e0a3ca41158ee088b70c9c4d04453894a128423a859e8823126c24f8064880b3da42028233048a3d4a202cfbf04563dca1e7ce2704623efa1abc75306ad0e061158c2e86d7161402281e486c733445ef824318dd0d5e6d08d9d0456369215bc13926e20adc09c433ba0ba1cfc36184a315490ca60558511186d0c9604f8c40863b18b47b5431b8a223a8c93e42d5846638ba15bc2d5056e37ea16ac63b0271078e2888e1283c33f6c16341d78bda03b200cc009003105ae3668e7e803702fc06189ee80330c6c16a801b02d604e400c80e102b60af418e83190aea001c0f08699063e13ec0b981e3122a19f4338808d03ae3bea0f1c2d502b60c7418c81e10d320c7c00c80e12679078600d801901c206cc0ad82d5063a0c6416d816b02720af4003801901c221b4025400783c2078c00385a2863b05ac15e82d50272056c1ac831d0cd6233cab8431d82d60d641a082d506d50c6e0ad82d502d604e4181c303158d0c1e04988c08603224c00294c285ab006c00c80e103660b52170c5a50dd10b667ee85f91c110b560b5813905aa202404984690a9e20dc0b581390523056c14842d582d604e400c82a502b60b5444980050132206c16e82bd0ce222bc16c8dbd1b360a6c6e842d982d604e4054801885ab04e413788b9057a3c4c6e082491e31061619c8f32803705ac09c815b019a4be4011801a82db19fc33c805a82d70024573816b00122b9c25e801902b600440b68aef22aa1e3484587df0ffe50342678aed09aa2b8a0b6c01925fe00245738aeb02da2bb428180190ff648645708433030a2b8a0b5c02313d5006600c82d502d62bbc16c89eb05c2119c410922715c62b94439868f15d50b8600c8ae705b227ac0b58aef23ae556457542d9803205ac57782d50046221c573416b803205ac0048ae682d700640ad8011004627ac2768aed02d62b943a38aea82d70064011931b13d5006616a82d91fb60b0497c813902b60c0400c929102d60b8400d4303867a2ad47d04301858204e40ad8b69058204e40ad80d500b60474049866485b30b6416a401b80362c4a170c02308210b660ad91a685ab002416a894f0046261a16ac2d905aa26344c1815b0022262c3a3835285bf2b1c41b8fa085ab0b5416cc009130d0b564c184ed131e445c4c542919e663d141228ee684fb024c2344275898e40c2129d06f23b60c7431e875484a30dec8b189e707021ac41e9856483d744fc31187c483af07ac52841d38e06094a0cbc65508a50656074829082cf0c5c1b141458562233207ec43501f904fe0b38144821b10b436a40f7813e04e207ac7e10271025e0e3809681db11a409c40e983ae0042072c7590021037633887ae81a722ac12840b583ae1c72057c3330e9102267d0826c80ff1bf4394407781ba136426b91ae80b7327c13a403385c226940628956805313a47b0400980124bf422d831b015600a44cd89bd02720d5c16f832712ae0de41a092ed12d500a628791a90052034c97e831b16aa1bcc0198a0729c63c442738b2b14462cdc25b838b08d6139c62a8ab080674bf428791a906362d54019832700521bcc48380d30a524eac51184c10036052c35580ae8067143c8d492fd094e06ac503860b0166478c59b80290636215c5aa40298012034c28792fd137e46a45ab4027864a2542004c83d0112002401982a320b601dc18d80d305be009c59c8b5904fa2cb2013c02908b6489c044800900660a8c82d807725fa0b7c5958a23064e02a40368147004e1d92014c05b08b6489c04480090066416c03b92fd06360b7c07080ab0c160acc340808518421c8c1978b39165a10bc0148d2e80b7143c22d922701120024019905b00ee4bf418d80d305be0384055867100b6521c03f82b3010a30842af407f87a6143c29b922707aa13e424b80ab0a4221c403f926d0aa501fe1ea80e105d61d3202dc67108020fec02190e1070d00ce18390788053030c59c400981ee038419d80b508b601dc05592fd0112416c072816f0052183c00480e100b601fc0078033244e0e1a019c0ab22ae143c1fe887d09f2053c1908d69021a288a014d2fd00ee0b7c82d8a6101c200b43c18ad308b64bf403b82df01a6022482d80ab01ca298405a86070a1e148430780e100121d7c3a885b902de22ec18083f70f062024051864d10fa4e0c07a80291b2a03b469a8d771afe35ec0198452805303a401480eb05b216b47f440299ce239b473580291cd103d6841813f01d239d40758f9d051a3e12074c0e901ea0894730413f9b2a04fc076c22501da34a209fcd2b1aca0a346af40b588b64bf403b82df01a6416c0558a6102de0024070850f0a42065c196840107f6) (ReplayFast.packedGroup 6 0x19204bc26127d20bd4353405789ee13d4a058320807b19ac131402b89ca11bc00e909d20ad00760a984f709ea00748538333007a17545fc8153003a00f41fb80b50056429a01ec01d02a6187409c804908de11d405380b300ae00f482d814f0376025a02bc153003a187405381c308ea205405980b502723f1c64e805704b22e0a053c15309e613943e584010776115400e81530c3a04e405340b582a6187409c846f09e61284272849718960dc42fc401d803a1c2c0a9846f0b1611cc2508497016a032c625820504060efc1e5845708aa069c33181d50da600942a48d06834f0ccc423825e8197056c06541378126007a065c1370196183a09bc0b5003a1c2c0a9846f0b1611cc25181d50da6437457540cb816a0074385815308de162c0e18473092e032c0ea861b0b2e2baa065c15307ee032a05ac01d0e1611bc0a98473094604e44238333016a04dc11381a71a661fa413c830b06bd069e0a98139108e0ccc05a8137044e007402481c308ea125c0d383eb0126007c312807504ee5014752870f030f2ecc612413782a604e44238333003a1c2c237858b08e6128425184971896212410282bd1f8e416c77980250d96061a05ac1530272211c199801d08de162c25084970c8a0b8c09b8c4b016a212415e8fc720b600940c3c1870e1e341a0c3cbe50492340a09bc13902a6211c19981870092070c23a8227026e084c03a801f0126032a09bc153108e0ccc0c382e30c8a007409b9405073e07e43878cbe83f3054c4238333072e32d20c3c01d02a6128424b81f703f607e47e383cb07d2061c09c88470666069c166864504522f7a0c3c4a1092e07ec0fc83cb08aa0efc053c1bb08de054c0248475029e025e5d0815f181d00760ad846f02a6162c0e184f308e6139424b8097003a0ee413b8139014e1b2c2dd915d0c36061c1e1427782a611bc01e88470c8a187409b82e5040a3a9413b860b196909de11f8396814f13d4053401d812e054c02481c309ee13d42798475092e0aac17e801d09a21cec12b88150c4a31ec190401d8942125c1e581530092162c0e184f308e611d425184e50c3a21241df807503f2089c00e87cd0a0e418c20085650c2616948ae862d04ed0bf624b809702a611bc2c5847309460bf2155c09708de054c2c584730946125c15582fd8dda1b2a155c15307d213d48de42778376179212cd05b0375069e166830904d504de250846f092e054c625861d044e16fc17b409784b213d4a4b80970bfe075409c8a62812f0964a4b82e302a611bc0d3803d077211cc2c581c309ea18742e785bf040a09dc5d5822705ee0c2c04b813706be2d42113cca105560fdc11341a784b2128c24b86eb05fa069c1d043bf8942125c22c93f4834f070c0a9846f0092525c30e84a508ea11cc27b84f50942128c27284970e561af48428c4b07ee0fa411383cb0c4a32840fc807b061600742d281a70b3a47ac0d885e4874311bc5aa835320b62e3a17ec4a3092e1bac27a81390bfe2d5212cc4f709ea0e8412c815309ea0e842ff813905fa13cc27283bf0f9610041dd8bbd17ce03bc4ce43bf89ea0e8427b85f08743054c42382f5009211bc23a814e872f054c30e82a30092070c23a849719820aac1668bdf07d6024c00f87b90c490bf60a9846f0942125c17e83bf0c3a0e8462581f7072d0e860a982fd077e18741d08cb9194a32d434683f7044e328417b858d0b7e32cc2b485af216e1a8a1dfc4f709ea0f2412c8cb485fb054c2c583bf108e187430580b5109207dc7e382fd0492336a17ec2fd17a1182e0a9861d0bf601240e18475092e0aac1668bcf07d6024c00f862503f631f21dfc4f509ee0efc65d45f98f96231416545f184ae0c821e4c4f709ea0efe1278320816b15fc05a4397a072330217ec2fd17950e061668bd306132f7c11f8bce859b0b341848ca6859b08f41248cb484f70b94199832084b30964190426b86660efa114cbd30e1e2f920a9c1c308de11d4250849704d6116422a85f104f60b340208ab510f2233c41b857f07920e5c353801f02a6024c6508229031206ec1c04229952e08a423642cd84f617c41358457038613cc23984a109ca125c201881b0cd600ec1e488450b9218242fc427b8be209ac22a84570882116427984a10946139424b83330c16100c2c282cd07924e9c45a822703f2328417b8d330b4a09ec316d1eb0c8d0b36199862d040a0b3424885d3194208c45f3462d8b0a089c65082f70bda16fc448460b866617c4135845907e2182c3d282050f9a0aaa305c26b07e2010419985f108b2070c23a84a1092e0f2431682ab0126182c00f462d840600b479a460f9a0e336c11f8cba8c170e5c6584227844e2f4c1128bce844f08c41138ca68bf334cc20e402b997600ac5f345f1827209ac22a8459078706ec628427b8376070c23784750076053c60783c30be21f341308c9d194230e413d8bec8be32f0c0ad817718790f0e27984e50702100c2f28333103509ae27984a109ca125c1fd83fd078a0f0c3d6826a8bdf081437645e588de128424b8bc3187a0924118823d188e328461c858518963a5c9da8ba117da038c2f282050f8517965d08c430942125c62283c9075226421c0c38100821f342f786b91942161455a8bed066630f41128c3906de0a34619438182b617c42f28381187917c629785ef8f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec3ea425b872e247412d824912350e5e48f8918871f0e3c32f8586871f403c32e8fd282af055c6ac86c121a90dc61a58318834b1ae40d24365978630e411e8c3c867747f484e43338f4e01e2198cca1183e08942364323864604e2197c23d18750c8e184838f03110c262898876850b024c929420b84162e3a01dc03b1035067e2b58284831b067c0c6835a85fb00ac2a142f78d0a0882128c4c304a20dec2db94aa85d7046c27042e988de51e2166c0410afe07a2035c01900d509061668241047a0b460ad9020859b38bc11f82b582b6386210ac2b1103a075438f82148557144c15a42858752559a140c1bb09c109de6848cbd047631e20ccd0d5267d052e31a90672a89032e0e181c701a901de59c842d1659009e4cd803912a2009c4cb850500ee26a44cf815b10ca032c2719261133a18843a3819880ef009c4cb84b50a02267c9a4814a804f009c03b8277135101de01c8951133e266c560899300ee26448f29255133101de4cd8ac1132600e44a8899f096e0e2c03b42778832266a0a5c03912a1009e013803980720a144cd92b7130500e60a589a904ee267c01c899a84ef0a1400b899a8297260c14089990c9a0a14260850d08de02ac29388652612052c13b899f08121c140b783510fea026c55286e30f76332c8b54277850a130413b899d0de640c482d8322850300241424039850a00e4004899880730a1423b895f097211ac4ce89830de60a042d8911f0c6a367c9b2869d06e6075440782f91c0e00e491889910c52449c558885307461b5a140c6f30db214744288771250e20c41c48621248a264a13bc6c7050a09dc13cc15b0e4909de648846f07c232a2134c6fd0d7a1ca2130c03b2595097e34585d90d0d09661788018846f3dd41218e288453336c63b82451a0d089e0db818483f317b49c841e7864e2d520e9c4df03a609241228ddc83a738347b241c1812622a42a941bf84862f9a091c041024506be1798018834f00140f241919efa3f2c1168e3082ab445424e86e302aa00248188f8725e905560c88139002e02ac382834d23d60d7c0aa9229067646b492c808a82ab02ac1a69341034e05520c8c191222a1b842518139015614940d78705069a4bd40df8273266a209444182f8837f1c14055833b0d8614348d6801527060be416d41af8a1e03a409c80ab0e0a0d3419d81a781560d341af92f50e0a064488a86e1095612bc24e8d110272209499a85370cee4cec16381f70406076c032856c832306bc3d54187865e2a320aac13901561d320a9c2311e1d005e88b84c920621b740048b67002e0b2c0a9951b0361054e264853f259224b2041c2090dd9005e2878153099202ac29b8187002e035402d85252aae0f7c620401789921b7437687fd0b12061c83d84c90a6e054c88b8b67002e002405585250f82020c2de88070dee055413883df032213fa0aad489082a1bea041c1a70ffa162400b84c90a6e054c0aa80090dba02ac174884303ce156440390cd2912020c82f41a78ffa005c2c486af16ce445c83d8187034e37ac2b241a78f82074c0c8c1910361061e88b8b6709ea43fc1a881b120f505560558bfc82a72b0438284c90dba1bb40049065221a3e1a06bc237084a08f41218c5e81a31f7c20940af8be6179c06a4017a0b6071c0e184c90156005c06b833501a9005ea8d801116ba002436e84c90156005c5b3903101a1005e0088563038e070c00b855d0aaa1b7409c91db06ca43340578273057622a2068c86511ea22040df88f08197008c8f68950816b0cc43d940578be61a0a015c46f0056062400e80b500ae080c08b94fb05d5015e05a80cb02360a04015846f016a032c08d89a904c2301c02080a300ae0a8c00e909d038613cc25184e5092e3b2475281530466328484d809308a60fec05c842901f6198c3b480d10dda201456c82d116ed054e05a8ec900ae061a065c05708de007484e84f309ca0fec05a846f08ea047ca1980b504c2010402b83bd099d02d600e846f213a015c2a34097840a0b1202bc26300ae0dac40b81f705c62ebc6464057a74e0704615402b812e00ac02b876108de007484e870c814f046c33140a1824e198a04bcc510056098c0e184f5012e19c40508041023602dc1ac8662814300ac131858508e6070c04b85e70aca19c4461846f003a427427b84f509e6139405083fd024e0c0433183590f6a225a04bc02b04c6025c00280411126028602b802b04c61614237801d213a13dc27a84730946125c650832101420b9436888450dd9028660f823117b2032c5e0409780564e9c1318585038613dc27a84a10946125c0f2820503ee169417b831f06b238d404b811b066a06ea02bc0570055025e27b84f30141015e2518263102e0b8c1b581f7040a191413484f709ea1284272832105ee169433887271a6500ae237847500ae025c01540a18142114a015c05708de007484e802b05ca1c32015c153014e11bc00e909d0056098405a8837183e153c119940b1941054e02b847308ea0ccc16d40cb88f22f92053c05708de007484e847308ea029c54b82e505b502d643c8260814f11bc23a8097808a0b8c0aa405789e61394237801d213a100c0e184f709ea01041308057012e056c190909b0126212c229405784c201040e184f709ea11d425084a50e420c8402b909b0126153c00f88491096) (ReplayFast.packedGroup 6 0x32821a3c359068d00960ad80248097056c025802489bf046c267c15b272113160ad8e868097045c090804a8987008c573428ba3fa0024281424f849e3ae40fb8eb3051a38e41458ecb1c6a3aba127c15b185a30ac76394370be6093c6dc82491daa1f1c3388517026112de0ad8b688967056c9c88893013a027c28b86ff0b5a090c5f485b282eb05d4541419f840a07dc0cf830182720c041248ded1baa0bfc1ac8e1c833f04e42c2819f04fa145c24f419f82b60a847dd8f81033e3f141188e2a893f00ac2c2827d093e05fa241c48309660e9c6b882251b0112d624184b3074a3fd41128fc489673f9c1128fba89073fbc1128fc08903056c017447982b6363223bc15b1fb911b60ad8f8c88cf056c7b7403382b6036c0198e80885722441274425813e4ab220cc3a729ba536a20ac15b1bed104e0048d3286ef056c18c800906ee117c005868906d31e041b4437782b60ddc0db81e71e650dde0ad8319109e0dda142c48309020a12204c15b0c8a4e540ad864516190ba60ad8bff19aa0a6c641422b82b631dc1158cda814302841744401820a045c20843fb82b617ac2f685e9043e0fec5d190a487f7056c64c428385063a721f6c15b1e0a119c11282051e290f7e0ad8f75202a08ac7e043dd82b62b1a1e9ca810a3614aa05ac3df02aa006c09c800920b608841e980b5099215cc19a83dc87bf006c09c905b064e15cc05a83d287bb056ca3843d3a0b652621e1c15b1e550ed60ad83b4875f0c9c0a4436382b60cf2060c15b036e0302137c15b1a2907060ad826e8117056c0e0808a84df0d8c1228249178d07060ad81c10e9907c630f8684815f02bc373416d82b61d3209bc15b018103a60ad8914815f05b42e687a50aa600fc2cf80e90b6a1704206910304de131487a877d09561f5c37488a7015e19d4425811703e252e40328136815f056c057859284df17340b687a50b3e50cc2a9416d82b605b41e185c10b9a09bc1e983af04e60c2c1ee43d382b60f0c2e085cd04e20f4c02d416d82b60f0c2e085cd0cfe05b413883d383ca2174022830b05e909be1e9826e87bb18fc00c43d382b617042e6867504e2016c2f9889084df0f0c2e6868706b2056c1ff861d04dd0f0e0ad85cd07860d7c33f83c9079f18741ff43cd9bda09247ca43c387860f260ad808a87870e7c1d7c5cd075d0eee16a8fc9049237ea1d7c61d28360b0a16ac23105a90e7e0ad8240834b0f340d24329a71a2302180cd97205a40fc0cf8f9485df049c27042df9e1e3b9c1118f1c856f008c1ad42af844207e60fc9041207e194c7fa4269800a0bba131c51702fd08660da8079037508362f985ca83f3410c7fd864f0cba3ff20f0ced51dae193c7694097812e098a0d8c49d255d02ae1228f7481430ca426480ab16ca0282055c3f11a0102860508d01222200241ee8301003602ac0a6866301ad053665481b081433404888800900360284055830281bf024c106405780ae09c2031c58104f9006e00d8a3d003605340318037107605440aa85290c09018e03180de829b006c41d81550785018e00d883b029a004436786d10ab2018a0ccc74d027102f600482c6806f0fc4534401b803614342608009017a49f40cc83e9090e1edc01b8139114a02ac4499390817b04e400d88a5029a02ac01b80bd0331074e00a809f0c2205c427f4199803604e445283bb006f006c7ed813910da066200dc1ad029a05547ed81390312054400d884703d200248df81d303c200dc259951d03f107868c281d3829a04e400d81d301560b7c1ac8845106e211c0f0851129221c6ca9b41e18d9e13241f641d3829a04e40f48005112611a4287839e80ff15ec3aa403782aa053409c883711a2478c323401b827205547ed80ab029a06240a880370036154c03f81d303c20ef4a1b804328c212cc0fcc3af0855078609c8fdb015605340c481510036154c03f81d320b61e0c287874d07e20fdc91283c883a7022c05ec1f9067d01fe8c2801b806e0d640a680ab0036143c82d92a300fe0fc491286d10d261cca03fc03703c604e42878359029a02ac29089290da602f4a2c869110e20c62031c0ab0a2201fa00dc14d0156143c00d86cf05d2487c61b871b0a1e04e4055852110e20ada00dc0090a1e00dc1ac81ad029a05547ed8139015614842648ac100c607842de826900360c6410c889307b6027442f401b81b6074c0b5801b055d09a60a680110d2602f435e832883c3002401b81e10271018e00883ed0dda018c36f8268806f04e40559395006e04e40558b0c806f00dc7ed813901560cb406a80050a1e384c177c92908d100de7ed813901560f3c196805b006e0bbc287905b07a648946b143d3827202ac02d850f01aa123429083df07a617d427f831106bd0f4e055805b0ab603521e7c14d0012143c09c80ab158e04e42f68897067d09f62f6833e829b055413e80ab029a16242c28725027222941e143c99ac617f213ec14d0b1215fc373414d84fa017413e80110a9a15443f28619079206b40aa852906ba153c7ed81390c8651840a643c982aa09f42c083830c3228f41e1c3af1639053658e8b1f13162bfc0a689f684fb153c09c80ab078609f43a643c382720eee055808a85b30fa4913424184820b621d6c3ad079e09241198df48773081437343a19e86197478e439f87a6517a1cbc60900c6)) (q (ReplayFast.packedGroup 6 0xa4c20b90ed0d8617cc2cd800d10e2057477642939c260a4c213839907361ba4274429382720a4c300832705a10c0e09c83bb013e175a17fc50f2062110c1e884c1252d0b560e1812b0c8e411496e86bc8527136420d8e9284830a4c37f91eb0272090430986090a2e088435482a7054332ec65e887084830904149c3b701e6080c15e819f0272145c44b849f0c8a0c64150835902be3aba0cfc00705ca25740cf4185830a0bfc1e6419f833e01841498023171d0a4e149813907760c2c1b0839f03660aec09383ce8527001c1718293053a4e9c184848106060d8433582d4860712041ac8e02852704e41af830b061a0c3c20e8c5921620c8a0cfc3030526001c172819f0272426c1848501040610aa280c06107a510ae24081850a8a092417f8f948613161469985ed057a10aa181c00705260d840cf829d05c604e433583bb0ba60b5616a84fb06064e9c09c83fd024e19f436782c686070d8409c861d0f2a4cf216ac5850cd600ac09c831f113613e415e867d0c3a0ff2149c00705ca067c015829d05c604e41ac830b061a0c3c1dd90b10612072c0c44061800e0b9417181390dce15fc3d6848105aa0794001819f015e380c09c82c70c3a001c16981c306b2049c14984910cd60182057c6e70cf602ba0cfc19f02710b5609c800705ca0ee40cfc35f06161aa2003c501033e001c09c419f8606140409c86a70902211c15e86d1033e166416a45018a020c0c09c86a70902211c2f086cf02721a9445c80288bc304e440b85e08da30c0c09c86a70902211c3674501860604e43538481108e140407986cb008a1b3e15e8139033e085c11882a102be36e2280c30302721a9c24083530a01178618181390d4e120442288470776426c180415b82b617821b2c15b06c90e3e0ad838e84b7056c12d433182b60cc206fc15b01bd0e5e0ad839680af056c02b437182b60dc22efc15b0bbd0d5e0ad835686db056c1b640cb82b6032a11ac15b046915860ad856081af056c06b448d82b61232114c15b04510eb60ad83ac830f056c0c345d382b6174a2c7c15b0b1d01660ad805885bb056c16e452f82b614ba203c15b080d05ae0ad816a8a63056c298410182b604022d5c15b0b550c760ad831c880b056c202402982b600a216bc15b05ad1b360ad91bc8d97056c445424d82b60932040c15b0101072e0ad81ca8d8b056c67e417d82b605f2066c15b01990a860ad82a0816f056c05b46b782b620b2009c15b002515b60ad856c8cdf056c33746b382b61bd2196c15b06591ac60ad93148bbb056c2ee44d382b6134a2c8c15b0b211ab60ad8a428d57056c4a146a982b63e82351c15b25d91a7e0ad90e48d37056c3f3469982b633c234bc15b10d109c60ad82708d2b056c791469182b64f8a347c15b2039016e0ad805a8d1b056c89c468582b62f22341c15b26811a060ad92908cdb056c62e466b82b64cd2044c15b011119960ad91ac8cbb056c6f4465782b63d3232ac15b18c9193e0ad8bd48c97056c393464382b6383a320c15b1cf118ee0ad900c8c6f056c7d3462d82b63f4230dc15b1e4d18660ad8f8a8c1f056c395460b82b61ca2302c15b202517fe0ad8fd88bf3056c6c545f582b640622f8c15b1c2917ae0ad90228bcb056c79745d982b6318a2eac15b1ea1172e0ad8f6684e7056c13945c182b6355a06ac15b01a916f60ad8eb68b77056c75045b782b6324a2dac15b199916ce0ad8cdc8b5f056c66d459f82b630fa136c15b04d90c7e0ad831e8b2f056c807458d82b63f4a2c3c15b1c2115ce0ad8d1c8ad7056c6e2456982b636122b1c15b1ac115760ad8f128ab7056c6a3455582b635ca2a9c15b1cf915460ad8e508a9b056c6d2432182b60c8218cc15b063115260ad8fa88a8f056c780454382b63dfa2a0c15b1f6114fe0ad8d668a6f056c696452b82b6390a1b0c15b06c1146e0ad90148a1b056c80d450782b63a02281c15b20090d7e0ad835e8a030c9c589430382b604e4120881b000a075c181423b84760b42279c15b060508ce0ad8f32805f056c09c802f1ae208cc6cb436782b60d9a272c3bb027109060ad824102710e060ad8380867b056c19e81388333056c0cc44018dce00ca0f9c23f03e50eee0ad83bb2285061681382491c39058e7e082311c5103e60ad8ba68143056c28b86fd01421acc39340a182b61bf435e91bc8097056c025818501f1012e0ad80f92722056c05085170096139444b86ff04ba03e41ef8163049a1504978416382b6028428b804b112e1a7467981890dfe028c1ac831f0297058c0a543df82b60bc418c835908110f160ad81848143012c4a980a0873b191c87c434780462c9a115c1b50371029e0118b328143056c07c8ac7120e056c27980a70c120d1c025825d01f2145c37f87270d8a4e4411583f107ca0fdc05080b1022e046c86c83df23f61dfc1ce850121ce10041e285188a030f7c1e3851889e7056c1a380f90cc62b1a271c11b01d1029e0ad834701aa09cc07c80a702b6138a1a3c15b01f2184c3a6433987a2513a113c15b1e510286058938509422032025c15b0a2e45ec0ad834701f2145c37f91bd2726012c0509391158e0fc41f2853d1952046c44f404b868e03e40ad80190986089c9c88ac70096046c19c434781f213944ae871b02b62b1c1a3953689cb056c3a680f889c7245407c422b8456) (q (ReplayFast.packedGroup 6 0x184404802904ba000c02583f707ca0fe409c807f01ca0be417887010b021ad42378487267a126c24e8ea311361fd4187835f026a0af433d85a5005a07ba03fc06110120fdc1fc81391152023c03f409586b20f7203fc1b327060d2c1b891d905ce4d72030c0291012012c1f883f90272006c91292270e0221b4a19405d80ba018411d846680c307cc9ec405d88ee07cc7fd40359e7e3d0c79c8f471dce00d40cb4003812a00a40308003057a04e403f805d04fa230c31786e9016a02ac1fb83f90dce1c6401f886d005a055c494825d208e07d44608210816b01fc04a81390006018415e805d04fa00a4267806100060824240809502720af403f803f00ba09f488b802907f20fc42e8822108b60fec99e83ec815f00a4055c4cf02710256014809501aa016c0498139000600b44608ad2812b00a409c80ab012a02bc293816f013e0f24114940b07de42e2057c0950272027c0558029079209bc11483ef18820782055c003015e0af403f9117005204e4055816d0792024c11088c10dde116a057c029027212040b69407079102ae28d8139005224842028093118222a40558180812b00a40cc407f800600a437f86cd027218240258517038e225c03f849709320f6a001c0610006087201fc05d067d000e014813900060d7c01f86b306160c34187824d01aa4364044403f84b206bc204805b007e0cb2030c35f069606cc1b3400380060062017c1c7099d000e09c80af0d5e00bc33d86710c0e017401480610ff2159487c88af03de000c006875f099d01860178139015e00a40e481c707be0db201bc13900520f22017d2f9005200bc019c3c9027100be01780290272092c049816c805f04e4057848100321b0409c8353064e2a0a014c139005e03cc30e8029012a02d4019835901ea00dc03083090d56199420140578dce1bb436f876e806f00bc01980bd027100ce0178139006615fc0f280b5000a075c3d2839e806702d404a802f006600dc02b8255000a075a01bc49102720d7c373834d0b12079400280370be60aba02bc13900ae1b9c01b8589034d02d605a8009012a00bc07a802901e601841b881b2816b00bc09c809501e603d401480b502ba03b205ac0b5012a00bc0798139118603d4014905b22da1b9c348835903d903b60308318816b025401780f509c9025609c802f01e602540768cb711620ca42c480b5030d03b604a8139005e187443e818901da03cc0be81730c3a09c41b58839083d05f604a8139005e187443e80ed01e6104c1638189027218740c2817d008a4e0c0f2854f006d061607981390b124efc0f28005006d05ce09c802f01da0b1a0aec3590d5104c635881b281db002404ac02f07a500de0768270805300dc0198139005e1874079956f26c60dac04a819f00520b1c33e83fd241613ec190409582724d8c43e8009147a062441c81ca806f00bc3ae8139005e00cc30e83ff06c20d9c84d88b9058e337c1858009088a115c33f80370c7e10042a780ed29f60c0201bc367006604e4017861d0b1222d41808480806700bc07a83d3005e04e4458858901ea32dc07980b520b602140c3402f806e0d9c01780330309023609c869f0c2e225a019c037011a0104017834d027214a4290801b03ba1ae43b68095012200cc287905b00124e0c0c48783070e0d7409883f1066a0b5424b80b71da2057c2fe41318272023401b87cd06c500de098801b03ba00bc1ac808d006e14840fb82bd040a0d340e181390a1e0a2c29d82fd0c8e126c24e82e0826300bc1ac808d02721f3409883f909c104c609c808d0eda05cc0988095040a0bf475184a9053a1bb41558448826300bc04681390eda05cc0ae87cd06b20af4384813109c1057601580410272145c3658e130dfe0a7486c408d805e05740468203090209040d2c3590272375412482311e8a0c24787415d805e02341ac815d057a04e441d8203067600ac290850f064a006c0ed83bb03ba226c151834129ee1354367415d80360774017835903ee0af4102834d0386441492180a108860e72046c02f069a04e40d285210036023428781ed2a5a04e4354809f03ae31049c1815c83db104c35441a586ce00bc0c2c34b03650266354809f08de144c27f82a117d208f42d9408d827209c404f8381005e14a4290832506ce14cc0d6800906ba16740fc81fb04b60264046415d818e09aa05bc4ff0e36226a019c51f10f900be3518033005e001c0ee813906be0a8c04081f70482067c18c8d33030900be0178041038604e405b8705044100be09c81a502ba00ba0d2c041038602dc298870902610576603835e805f1f340d2802f02b907860d98360805f19ac09c832b10da00b402086b9038602dc27c83190066462453c878327e60b8c109802f02be093a0d2c139038601043e680b70e0a13e4335831902ba069482a91890c8e219c0ee81f923b20dbc37484ad095e16920aec361036600ce0e181390a52148400d815506ba07740ed835f0056081401987cd0eda0c64335853102e6416c171889b267e06240f68647028e0782019c01b06be080c1028361035a076c01980db22420bfa019c01b06be080c1b081ad02aa04e40ae850f20b60b54a30849f06320b8c30b83b921be4274367803282bb006c1af802b06c206b40ed81dd02aa14a41ae8521038604e418185350a660eec09c809f03a6) (ReplayFast.packedGroup 6 0x1a5c7184131800602d409588f115c2004e35d80128257000c59540ed800602d426080f5165e20ec0049031165203b413f8647018621ec7498e35053d03d600180b5002e2caa05ac003016a27f498080f481f3000c56b40f78e0a203207ac003164d03be001866281db000c5914085800606ea038c003010a01c44e3930114b90216004905b000603b452d80f7010903b600180ed14b2000c4af835501dd021600180ed01ea02144af8c2114be0b2c1548d7881ef000c076808512be30842278a5f05960eca07ac00314b2257c21d80ee81e7000c16582a90c8e3fb2077c00914bd03b600180ed08ba340453040ed800603b453186f30012143c22e8a5f0a7a06ac88489c681db000c5328003002e2982072c6ff05ad017e396805e81bf19e405540c78b1a15541d3862c817b000c0a440b580060d1a04ac003012902be23b80ef056902ae31d8479074e146a04cc003037608ca04ac1b70465023600185de810f000c162408182360a42032c2f91ab21a62031c06326ea09f2028c00306e900fe0018518806b168c00180350eae1624354839f04fa17b428b871b10e200de06385ae806b13cc01a851302fd00d6279826304d220aa019c1771785001e7328351041a1312001c037006600d40cf800309f213ec07b8320800700fc01b8033006a090409c80510b0a000c69984150d520694040400380a200fc1a68037006600d41208003033e001c09c82c10c0e1aa4188831303ae02640c4938305ea1a741a9869b02d1014601a8139073e00fc1a68037006600d4120800302720aec160861d00ca100c2898352807f00dc0198035033e1aac18c86650482001c001813900a234cc22f803f07f9014601b8033006a067c332813900061aac0038403007f1e5430e403580660104001803519624fec40482bb06ce045408e803f222e021c02882f6810f00cc09c8035012611a42a788371012010465893fb00060aec1b38115023a040c01f90cf222e027c21181c30666028c2e685d1044201941a986c1291a050409c8087231614143ff88010fb6441c0bc817b064e137450e840b1425021e25e92b280cb021c001403f876e000c01981c3066600dc97a808d090100d60018139006a0bac19e8035806a00cc0e18037000604e465b83f907ca2ad41fb83f105760d9c463803f090201948e580950d5e02ac09582210cc2112c0fd8225035102ae00182bb0c0e164c3fb8c4d0c72420a04ac033156a0fe48e58cb707ee161402081391ab20bd491f840d029e3b2409d889a80cb00dc0018033196e0aec1b383e507f20fdc4638035007e120403c80650b520232032c037000600cc65b82bb06ce0f941fc83f7118e00d42408ab500f20194679808d806e04e4193820a80cb1a7401983f901460624032814b0119019601b855e807f000c0198cb705760fdc55a83e507f204e42cc82e510ee0d7c0c4830d061e0cc407c84fe806b000c01a82c10d0100d61a680330082070c2b68705063e13dc001866b101a003c2c7834d000604e4946905d22de01f43ca88b08067000c01a82bb00660d3438291eb251a41742d08683095e12ac371803f2452045c082831f00ca05c43f5403f80060b0409c803f04e60c7c33585e71f2213ec2238862807f000c16081390d860f6483b4033827200fc019807f8096145c404801480c32f041218c128067000c01a82c1044204e4019811b023e03a4a1b8916807f000c01a813900fe00fc148811b079100fe001803502720b0403085ed007d01fe001813909be0f12030c003006e00d415d83d2806f3f6c0014035827200a625b805c8037145c00ac015096616ca006c6ff10121b32001c029027200340b6800300360034014813903660a42001c0350036000c00680290272149c1a5816f06be00dc11483c9012621b445482c71196027ca0584ff0a9e144c33480de806f006c1a5835f02de04e4293803500060034014808b013e0f24049940b0c224efc2379158806b0034016c6ff0d99006e00681e3001a00a409c816d003605542908529001a00a409c80090a1e0d7401a80930c3e027c234861128c2155c01b806106c206b4454802d10c24cfc17881f503120c5427f82e900fe30241228bf080ff13640a3860118490186290813906b20c9424b853a806f04e41af848d064900d601b800d805204e4030800d0036002401a80af0bda018c13e846905f20e0c9c14035801a00a4030850f0a4204e400ac095009500360308029027200341b080150096145c25985af0b660c9200ac00d06ce005433d86710cfa0d840018061005204e426781d706160c4c18880b504b206bc12e8285268a11cc8588034802b00341b0800300c200a409c84cf0616018c17980bc801b01840148139002a02ac072807f0bda03b4461806310d60be4179821d005204e4234800d000a07d41088e0722c615c2076c061002a02ac03f93b50bda00a409c867d057a19c49798469271a120411b832702ea25b2072c015000604e405ec06b16222c7424a898a816b17b409c8259035e19f42348285215902ae01485a30271005637f81310a2e225c014804b002a097409c8061012b0f6c25985ae802b00a402581390d260b6c00a889280ff02bc030c0ab0052202409c8061012a0c62030c0ab00fe01841f283f9027221b48c481b2815704e40148809078901fe014880906da)))) (q (q (ReplayFast.packedGroup 6 0x76005801d0d520fdc1b1401d89fa13c427b84eb10e1002e066800b005e000c423801d0eae42c2017c0cd001601ac062400b819a0fcc30986070b060fa4038806b0012002c03a84b7013600bc00182bf0fae1ba404181bb0372015c028809880af015c0b382f08107011c05a80830115026e005806b005e033403585830016184c26783170dd200640d7879d117901d633d8074801703342c183e900e201ac004809b057e002c07394bb0b72204435440e780060afc1b486a8813703342c183e900e201ac04d909d0006173c0e180fd0d12041c3548781004e27c43de8e7501ce3fba07ec1c30b9e07dc42486710dd243e486b409b908e03341f983e10b060fa4038806b00120dec000809b040a212400180fc8137000c00481c309de13d408882e50d6a1f9426686a9109e0c9404d81b7034504460e181110b721ba2088c0030c2648fc27784f50d520c5c620837681fb06ec7a18d5107563cfa066c003019a211c07e800900d601c422f83e7003a1d5c1cf867703ee06ec9b1852d05d9041e39c87c881fb0334076c07100be211c2e6943b247e1a2c2f786c1117e06c484e40cd80d60f22062c0c517d231e412185b2818b0f8405dc3c907e642c42d681bf0b5d02d6265819a8117470486b8aaa80eb12dc396406b87ea0fdc035807525f6022c30e80b502361844074408b80ea0fdc1f582bf0116162c2be81f101a902d630880d481170fdc03a806b07d60afc34585b910220d8a03ac3f7001201d43e680030501009e001802680eb0fdc021832d07ee010c039c3bd02d901ae00183f707c60fac02183f51d4601ac250847508de0074246840700e6071c049808b0586007c9518075266101ce0358073003b11bc00e909c80e70fdc246811b0a5d01ae1f183f509fe000c3ab8018808b000c0118b4c8063000c11980451dce00c475781511076130c57389eb097a141495981df1166028c12180b901c6019c4c182b1025100c600180451dce236c03581bd028200c40a3815f0286134c5728d511076130c57389eb03be01cc4c1867301761e4c0e64073823201ec79f843700010116022814100d6134c0af8ab51aa23d1410182070741011600180111d5e054457c87b7008a20ec00f813d1e4a130c57389eb05f6475a02fc00300be266c03980b5140e117415c40bf8fbe215489340b5800602fc066807300be266c05a862b08be2d3a05ac003017e0334062816500e610a402f899b01da02d4231811081db05942474073800602fc06680ed16ae315403982b901ea281a039c003017e03b462a8073019a017c4cd851101fa281c0d591e729c62d3c3238a27000103f600180bf01da31545ab80cd01eb0594068c0c5105221fc53d84db0f1a124c06840ed800601cc05f80cd00be266c37c80ed0a2249f429e94f3093a06ac0008009140e0e2c5a78165085a4af2039c00300be266c0768073140e06ac5344073800602fc06688730f1a1f7c57580c501da148402f899b120e00242878b4f021a0004038807b01ea11bc039826522c64c242df86b50fe903d6001805f133602fc06680c510e61e343ef80ed00122d3c0868001068601c403d87890b622bac5a083790c6a079c34e8145042a075434c40ed800602fc06680b505723a0c50340bf8006017c4cd80f5017e03b450384510a1e0f446e1915d0936108405c810324120ff49ad8788817f000c0768a07017e4c0405a40bf8006017c4cd80bf000211349138b40817f000c5a08003097e02fc0768a0701fa1e1c05a40fd8006017c981899a817f000c0768a0700be266c05f800101ea03f49838b4081fb0d0c95c85c70f120e9c09840f5817e000405a84bb000603b48a68a06817f000c0768a0704ea02d405f906281db000c02f899b09ce0ae205fc0b903bd017e001890700be02d415c8a0702ca02fc0768429087a10e45a7800128a62d5c276953916aa422c12887ff20962d02076c00300be0ae450380b501da000c05f805f057203840db84411e7d02fe001805f0572281c05f80e1036e02d406680db08664234722862b169e115c00180cd00be0ae450380b5086603b6506800080bf000c0708009169e548c07680f5019a030c315812b16ae191c0838763104603f407d88b70cce019c05185a70bf6017c1aa800080bf143c263845507963a24952805e8257000c0958a0720b6001a098c5b11b3d04ae0018009169e03d4066862b01da059482d8111a532000207ac0ed20b6110c070800100a652a2076c00300122d3c21d905b000103360018b36816b000c5a440a78dfe182a052c44300a615a204dc003295901a600180a6800f01a403e8a9300e20d443418007019a07642628e65094612bc8ec8525093a11c405a809b041e330c052409b86a21a0c0038e650946005c0b787050b8a026c9a740b59cca0d4425791d9093a13140e7915c814b083c02994d680fb2a4c0018351095e06ec8274069aa3637c4001888700d246741a88683110a0334003810302220f04446825f00b501a61a8868320ba37c400380cf00f90006001800113fa02d40048b2902622cb445680f5165d0006001800113223c7c05a4001800604c405a80f5165a2b8409584c901da2c942848b2f11de12e40a3919714b22144429857b220e16c48c180a508fa11ec301816103aa227434e86a1059e0b4c0348b2905f204fc31494330002) (q (ReplayFast.packedGroup 6 0x2064c00b004e00140648116815f02ac04b800a815702bc01280af000a02ac08b800b01ae000423180ee81af02bc055800b01de001408b800b0193049c0c340af800a02ac08b800b0cee0b4423c81850c7614342f594c70acd02ae1dd80ab001615fc1028129289a11b42f5829b02fa141a055c00b03ee426c09480ab015e049c35640af801600143cc81168157002c0fb8005010e1e6433e811680a3049c0cf4047825a0f6a021c0eb01e21532002c0ab00160074002800b02d2011c021811f0236009406b80510afa0f8c47b405185a21a3ca1b84050cb60c72023c0050792009482d9307213900be0938200800b00bc02380050b06002c1c2804b0c1207940f482050d8e014423f819500bd0146244805e805f02ac0238005005e0fdc2c1800b11860f8431788d1067e0fa41bd83850bd2000402880df033a02bc33684d701920b6401f40c98192108a06fc00b01be00940808605075617d2080c169105e043ca8e805f002e054206fc0df00150146002802f070a0fa42c188d10156011c1fb800b00a2037e2d585f903ca0814337816880a30014017837b00020e141f485831186011c1fb800b00a2067406f405180a207a4aa4805e80a319b41d581a0808f00142c1800b005e0dec1f083e904fa04b49da846f07b6148429283db0c2a00fc2da4005805e0fdc2c18051213a0e1c002804707d2224c06fc001001619b402585ab075623440d08191147e037c0808543045a1972080c28f02be16f206fc5d5051e195a028c3e900a102be32785b7045a1952028c02f07e60142055c02f011d007e00f8411153d023e077800a80ef128423985c90795014691b8024805f0074005c0af00160fdc0478025011e01dc00580af0156014408b857901be09f41fc802f29e6000206fc0ab001602bc063c809009502ae00580af07e202bc0058cb700ee023c0b48117015616fc2ca8001032e031a055c117011e002c05584c709924fe2055cb6500ed00be063802f0d2a066c1d382230b95023e03b800b015e037c0008465034600a203bc00b015e009c0288101011e1db425b405180160fc4057400b8016009c152847680170b440578199001606940b48179071e165405880ad015615f4a8283f51aea01dc166805080ef0b441c781790b2a180406587f10d821ec40d38077054e1632055c199034a02ac00041a5801606920d3c6fd0909069682d802480170664057800b015600a400081a3822e46843d2419988be06620cfd1fb0049066e31b83a70a9102be057839e831b1e04212412d8a220092057c6a9015e099c0968199015d04b60cd80af031a04b43c08688833702bc427812d0cf2066622e8024832f146c32c85ea815f009c05780a90ae506361f486790313115c3628000830f156c1e183a90c35061600e86c48303158c2fc829b0a6d05fe2a983a90c8105ee0bd846c82fb043c119417b8cea17ac14d8507046638d414c850282f305e432f86510bfd05e62c686530c09056e29582950a8d037e06f86c4829f3aa411f85bb02be156a08bc3c702b60002031d2412502176a02cc1170216049409082b102f2080402c809f007e017c21086150dba126c129806281af423c19d40898752000201cc0890472035c1ed40278072009c083c01700bd00e608380392602053a0a4c169029104f60038351027a05a4230812b02f6017a09ec68302d214a423284c5027a1f2441a85c282f7006467386bf0f9105a60b4814b8442005c0a5416982d205fc512416982f60884292816902f905fe15b808b263a0d6a0bec183029505ee1ad800109760884003914d011503d607a81528007000c1d74179800608aa060c003018105d600184c2812f000c04b414d800605320b9c003289101de00180768073000c01c4171800624320b6c00316b10156001805482d3000c4804167800606320b0c003091505760018a0a82af000c5a8415580062ce20a9c00314110546001827e829f000c4a8414b80062d3a0a4c0031331050e00190fc827f000c533413d8006467209dc0030ead04e600181b6826b000c52e413180062202095c00311f904a600182c28223000c0da41078006265a07ec003166103b60018ae281d3000c59d40e7800627fa069c003166503360018b44818b000c59e40b580062d2a04dc003168502660018ae6812b000c48840918006280a045c0031409020e00189ea80eb000c577407380062d32035c47503a6095a017c2350ac21704111853e801700bc30383f7003a002c27e84f109ee13ac43886a8805f0074017839e80a3187c06a402f803a00bc06a83eb0c3e1a1a017c3eb01d90076005802f0086024400e80510c3900760178043003a0204039402f803a002c00492a508be000c0b781b70512025200ec01d001613f427884f709d600241fb860710e200bc30e82bf0006086404c805782a63752017c4f109ee13f42758871099d0076001801d005e070c0e3807504e6015c0354075805e071c0e183f7099d00be00e800b09fa00bc2c186070e2a5022017c01d001613f427884f709d600bc95286770e820c94139858b0e7901ae27182c280af002c048804300a20072017c00b0122010c00e802f00a30afc3af402f80060074161811b0c3a03a4021801d001613f427884f709d60ef419280d3022e0afc3bf873f115e1f4a00ec01d0c66002c27e906500bd) (ReplayFast.packedGroup 6 0xbba00ac015013601c400ec39700bd006e0038078802b003402593a7001e211455a8847003a000400d8015001a012c018803c803b00340258845103603241304015824e03ba006c00d0a2e00b424f85170dfe00b400f8005013e224c04e85ed01de05a400a801d001e00ac093802f10e243449c1803300c100be29281510d0900ae449809d0dfe027c28b821f005e090c5ee83da803f027c449809d1d4617b49da808701de071c0928121040601ec29c80590a4e0cdc0f54015801e145ca1b85f3192e1bfc43880ef0056005449081c1024a001200acc970a2e1bfc2f98871005650dc00a401d81de111c077801d003e1bfc043800f0a2e0124087810b276a06340028921182e081402782491e75012604f85230c2a1084211863d094221c200fc09f020a047c2ba401d810e03bc28b801d020a047c04d83d10162012c19c839503ba028200ec0ef088e021c007866d0406058c002401b800a006c02782311ad9006e2cb8e2504623ef2007c01b001e0024077400f801e000400d8027085e10ec21c851706fa184c00e864901a5006e01686ff001e10a428b8057003e13dc27884fb003647ec913811b252e300402480508037026c012800f0a2e006c058880d007d006e00784291802006c84e86c7108d007e02b809b0852007c2918ac9288a0f4423a802b0fd60224600401f804a003c02b8429007e340418d922707aa007c04f8d690641015e28b864a80a30f6c025401f9126012a007c429011e00940b4808700f6025c03b800f003e012c10283c707c2162c0158517016e014200fc08f004a021c03d842900ee012c10283c7001e0fdc0fb800501361fb43128411021e015a007c0770096023c012808700f610a410283c7108e145c39a800f0e5a4a9413d860e801f01dc025808f004a021c03d8429040a0f1c423826103ee026c082801f001e0b4c0724077811e00940b4808700f6025c04d84290a2e027c1eb837f0156125c25284a309420efc03b8c1d03fe17b439a8452815710a428b809f07ae0dfc047802502d2021c03d80970136074c1ed873521a654c402f40978a42148c09d80968137070c0e3804a812f03b42188098811f10a407781290c2600742e789e707fe0f1c1ea88c081131c6c05d40818dfe21c2037c11b038901461dc805e809f387c6908e25078e0222023c04f00de002402f84c90a4201440b8850f08aa29a404781530102516c8318e6f031e064c389804708ea204c1bf90691bb247c2040c081004e01bc22a850f0012055c02f84c900a205b40aa8627086a0aa4061864701e653a474485d10c4a208c06c9323055a199a047c0510012055c0b68165011e055431380d0811f01bc028816d28b61884930408180de11540288a6900be1324040815528b6418c0818109265e37648f1406f8012055c028816d02e201bc0aa808f09ce11440a9850f07a20d2495c80970f22026c42c86f10fe5025e0a385092572086c3c480a3050d023e047805102da00249ed8156811f00240ab8027055201440b68629000210ec03781550ec6208c33385fb14fa028c8f1406f800200240ab805102da02040378026810300240ab805102da189c02f887501e901be05f8af080c700241104051820e013e05e8153260202d2026c4bf0e0e11ea023c4b1240641ca021c16f018100be5ed8243043d009615f807080173f841d48fe8800b0014005802f004a301c0214025801600bc0129437008e19d402686ad0236002c012867501dd01362bc804c808f002c0178025000a045c08f867701dd0096005802f000a0094021c117023e062407740258016009409481ff02f603ba012c02f001600940558080804b002c017811b020a047c01281ff0302010c005802f023e046c012880903fe04140028047009e190414d8618809f0b4408d8105023e089c21f852a808f002c027802e808700bc00580430156011c077804f82361792023c0430156002c077802f0016041408d815a804b018c012404388ce0b441178540805f025c027808f0aa200bc2ea8043051a195a021c0050086045ca00800a8087023c04b802f008611e4027855101c6009c037800a805f010c23c804f012e023c2a880e3004e02bc0058051005e17b404b808f0bb2195400280af022e011c435408f815e002c043808f015e001400580d700a2045a06bc0d7005e002c0478893013e17b402780af000a21ac0ff812d0dfe45846008159024e0ba42cf91d281af010c23c804f012e0d5c0718027045a001431b85771a3e002c20c866d00df049cabb404f805e002c9da8043015e025c077810f2aed010e00580430a9a02bc077810f0ad5010e057800b00860384077404d80962342021c00b004e037c23c80050c8600bc057800b022e161c1d380010172021ca0085d10cba037414d85f0805f02bc23c8005012e347c00582d101ae00bc08b89211a960e9c3e7875b01d6013c021816b009a01ba027d08101de1974070804f00dd03ae1688d4b0f9e1d6c1d3824701e203ac0b5908129a2195a075c56f083100be04b80af001600bc077408f815e023a06fc1270ad5035e32182470b9502be04b83c901570014057800a812f001400580ab012e02be33e867b022d025e15a800b08f202ac0578097000a002c08b80d7011e044c0bf40d78002032622c80ee815f11e400280e3004e02bc08b80c908b2))) (q (ReplayFast.packedGroup 6 0xacc02f85cd113a527403382c9018a1b042534011800e1cbc0068220801f001c39780628003001c39782210002003634680468003002c003872f04420d1431886d90e6e21543ef800d00022bc40138079004a00a435b400d8016001c3978221001a0064778805e801b008c37983450c621b6439b807110a216c402f85cd25fa031423584b91b3e2ac41b983890716000422b885a8017001c02f800b002e018a005c05f000e002c0238007001a0d6c095809123da01cc00c81fd02690036023800723161ffc845800f029247cc25e800c801f12f400383910116003609892df02ba00640fe807080171a340a4808b07220df2003c05f0016005c0088007001a1e140ae846b0972147436c912710a2214c2d891830fa2367c007800107460b22007c50900390036003800b002e00440098001001a4ae400787912236216489380cd0b8e18d400d8d9e80270594003800b002e0034008818b2572003c013879122362164893807500e2033404a80130c6a0de46cf80470d3a0c9c1b981d5028a0192008c00b000e03e2007c78b10a647cc893815c801b0d141a1815c800f003c02380070a96017a003c00b001a009c007804720b60004003843b05520d5402f80110ee644d489380cd0a12007a008c833256e05ca007c00d004e0aa4005850b002a003c008800100da10ec1aa801f224e214c42a91830ed220cc16480ff01fa05dc052401f80da03340748147059201343bc83730a1e110c1e88769241e0ff200ec1470972214442985b1230618d423d82c900371a741b9949500e1003e00a800d0016416c013800106aa006c00780ec8037017c1aa84bf087601b46e386c902820dcc41985150ef21d9c42987d91946449c1d880b924ba03a200ac1070015004682d800a801b3c7c005c05f001a008c09a800d00220114893834510a221543b487a9104e005488f800b004e19340b088b70b4e16c401180990dce1a74360863500a9002e00080450c9a006c00580470de64d941c982b1016601a413680cf07a2111c30a400b8016134415880b300b500562d8801500f6183422c838d00a900562e884cb0b62009c15480450046193400a80d302ce030c6708305111203ec2fd8217014609cc0ea8174802b41a41b9837b1b3e0152008c00d004604d400680070ba2132c36e86ec800b0c9c002400d803a0d0c00a8011144a451c02f801f008e47cc3c485b10132171c1bc86351b3e019c193869d06e601c40ea9231001a00040a2806d004d004602f801f008e142c292802b0d8200440168cd70f46009c0c18000805b1b0404c402b8a2611bc02f834302ca458c6ac8001070a1e8c095802b031603dc013402b8002059432680d3007e1f8a00ec071002a007c00e8046803f002c2c8401d803e02e400e81310122044425e918b0056207c3ff880301660ac400087db230610dc08680e7088e372c099822702ee491a00fc111003a017c098801f001600ac023401f8122007c04182b103aa05142ee86c900ca4734512402b8c9a0c9c153855d000a01ec1018058803f02cc158812e803b02440138139087a3cfc00a809100be04e403880272092202c3b588010b6219340a18f1d01de007c0158a25010607546cf8373003a00040e8844101b638ea015c02701063bc46518000803f02440139049100216c429280b9027e0f4483180010106075400e837307ce0fac1f482731b3e1e14237926b0f39007604890491006460c02f897f0d921e1200ac01502ba549404840158e220d0c8eb8072801f110c013800100a6103a006c34f05e5002e016800b00fe00ec09d802b1012002c04d804b0076007465b400b8a2e029c00680150016145c1f883e5066a14f424b814c801b005400780c70dfe003c005800d0a2e123406a8277003e17dc02184fe803f003c00680d504ee123428b8080802b003c0068032801f002c00a87cd0d1a00340074015801a1aa400a8cb700821b2c0e1800d03ba0d8c1f883f70c12028401785590002007c1e3400b805a184c006800b001f145c01a86ff0c95002e016800b07ee00040078115023a0034404802f89060012005c02d001600bc2df8cb7018d00be016800b0af2026c01780a1156900be063802c801700b401883f7001e00c408a8005001a04740058225078e0004016802f006e00e41d388091f7900e64048fb8806f045400282250bc500be08a8005044a04741e38001005e0e941d588091ad500be08a811d101235b2005c3c7000200bc01b800b1af100de1d283ab1aed00be1e3802f000100ce28b8039005900c6018845d1a02017a018c02d001e0444293802a805f3fa46bd83a71fc5007e2bf85c903c900560068362801f0054006800f00ba09e4322814f05050056007800d003e017400a80ad0196046409187c5076a003402e813b0a2e01aa00fc015001a02c40078279105604da007c015015a224c00a83f7015a003c4378119013600340258cb70f5a1f1403d8623000247ec25a808c801f00540078015003e0fdc0008005001a0fc4241401f802a0fdc00a800f005e15e400a801f038632dc55a85bf014100be00a83f1078d007e00682de802b003414b8015001a145c00f956f06ca0f6a015c00d0a2e00dc1ed86a8803f003409d803b000a0cbc5e24015801a0b72007c0931125003634680ef002a0034007801f00de0eb200fc015001a) (q (ReplayFast.packedGroup 2 0x340058001001e01a40028027019e001c39782210eee00941a286f3155a00644288071223e000c44e805e8007142c38580030e2e17ec03c805c800b002c00783450046038404280110e16142c3798aad10a2447c00980a90006001438b856b060e0082009c345155a214c8c18071000e1cbc110801903aa) (ReplayFast.packedGroup 0 0x3800102960024000c0010016001c022813d00f90006003872f0442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35430 : (runProg 6 (evenMask 217) (s35430,get4 s35430 0) p35430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h28 h64 h76 h78 h87 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u28 (R u27 (R u12 Z1416 12) 27) 28)
  have u32 := (R u28 (R u27 (R u12 Z1419 12) 27) 28)
  have u20 := (R u28 (R u27 (R u12 Z1421 12) 27) 28)
  have u60 := (R u28 (R u27 (R u12 Z1423 12) 27) 28)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s35430 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7704 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1025,(R Z5271 u32 32),Z1025,Z1025⟩,⟨(R u102 Z1993 102),Z6138,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2749,Z6976,Z2749,Z2749⟩⟩,⟨⟨Z190,(R Z4214 u32 32),Z190,Z190⟩,⟨(R u23 Z1154 23),(R (R Z5409 u20 20) u60 60),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2200,Z6365,Z2200,Z2200⟩,⟨(R Z2887 u128 128),(R (R Z7144 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z380,(R Z4574 u32 32),Z380,Z380⟩,⟨(R u28 (R u27 Z1367 27) 28),(R Z5636 u26 26),(R u28 (R u27 Z1367 27) 28),(R u28 (R u27 Z1367 27) 28)⟩,⟨(R u45 Z2330 45),Z6692,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R Z7323 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z4812,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨Z1771,Z5859,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R (R Z7500 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z7793 u64 64) u128 128),Z35⟩,⟨Z1095,Z5299,Z1095,Z1095⟩,⟨Z2044,Z6202,Z2044,Z2044⟩,⟨Z2787,Z7018,Z2787,Z2787⟩⟩,⟨⟨Z244,(R Z4288 u20 20),Z244,Z244⟩,⟨(R u23 Z1172 23),(R Z5442 u26 26),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u107 Z2232 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R Z7179 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z396,Z4620,Z396,Z396⟩,⟨(R u93 Z1517 93),(R Z5652 u26 26),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6725,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3204,(R Z7347 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z773,Z4874,Z773,Z773⟩,⟨Z1837,(R Z5966 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6888,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,Z7576,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R (R Z7847 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1111,(R Z5318 u20 20),Z1111,Z1111⟩,⟨(R u102 Z2076 102),(R Z6264 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2834,(R Z7056 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z309,Z4350,Z309,Z309⟩,⟨Z1247,Z5492,Z1247,Z1247⟩,⟨(R u107 Z2269 107),Z6518,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2988,Z7236,Z2988,Z2988⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨Z1572,(R (R Z5776 u32 32) u60 60),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6766 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u128 128),(R Z7390 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4903,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1882,Z6034,Z1882,Z1882⟩,⟨Z2665,(R Z6920 u16 16),Z2665,Z2665⟩,⟨Z3613,(R (R Z7622 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R (R (R Z5379 u20 20) u32 32) u60 60),Z1133,Z1133⟩,⟨Z2092,Z6304,Z2092,Z2092⟩,⟨Z2859,Z7101,Z2859,Z2859⟩⟩,⟨⟨Z353,(R Z4448 u26 26),Z353,Z353⟩,⟨Z1340,(R (R Z5608 u26 26) u32 32),Z1340,Z1340⟩,⟨(R u45 Z2312 45),Z6620,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),(R Z7301 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R Z4790 u20 20),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5812,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2516 113),Z6797,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,Z7430,Z3378,Z3378⟩⟩,⟨⟨Z930,Z5217,Z930,Z930⟩,⟨(R u102 Z1975 102),Z6088,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2682 49),Z6940,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3686,Z7667,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7777,(R u65 Z22 65)⟩,⟨Z1034,(R Z5275 u32 32),Z1034,Z1034⟩,⟨Z2009,Z6154,Z2009,Z2009⟩,⟨(R u102 Z2768 102),(R (R Z6981 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4232,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1158 23),(R Z5413 u20 20),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2204,Z6392,Z2204,Z2204⟩,⟨(R Z2891 u128 128),Z7160,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z384,(R (R Z4580 u32 32) u60 60),Z384,Z384⟩,⟨(R u93 Z1497 93),(R (R Z5640 u26 26) u60 60),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6700 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7328 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R Z4834 u26 26),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1784,(R Z5863 u60 60),Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z6852,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R (R Z7511 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R Z7816 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1099,Z5303,Z1099,Z1099⟩,⟨Z2049,Z6222,Z2049,Z2049⟩,⟨(R u23 Z2796 23),(R (R Z7026 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4301 u20 20) u60 60),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u23 Z1211 23),(R Z5468 u32 32),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2236 107),Z6460,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7184 u16 16),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z400,Z4668,Z400,Z400⟩,⟨(R (R (R Z1541 u26 26) u29 29) u32 32),(R Z5757 u32 32),(R (R (R Z1541 u26 26) u29 29) u32 32),(R (R (R Z1541 u26 26) u29 29) u32 32)⟩,⟨Z2435,Z6735,Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R Z7364 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z811,Z4889,Z811,Z811⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨(R Z2649 u60 60),Z6897,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3540,Z7599,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R Z5325 u20 20),Z1115,Z1115⟩,⟨Z2080,(R Z6280 u16 16),Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R Z7065 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z330,(R Z4357 u60 60),Z330,Z330⟩,⟨(R Z1251 u87 87),(R Z5496 u60 60),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2274 107),Z6574,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2992,Z7266,Z2992,Z2992⟩⟩,⟨⟨Z495,Z4732,Z495,Z495⟩,⟨(R u23 Z1592 23),(R (R Z5780 u32 32) u60 60),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2502 49),(R Z6773 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3321,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5199 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,Z6044,Z1887,Z1887⟩,⟨Z2670,(R Z6925 u16 16),Z2670,Z2670⟩,⟨Z3635,(R (R Z7629 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4026,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1139,(R (R Z5387 u20 20) u60 60),Z1139,Z1139⟩,⟨Z2100,Z6324,Z2100,Z2100⟩,⟨(R Z2865 u64 64),Z7111,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z359,(R Z4462 u26 26),Z359,Z359⟩,⟨Z1350,(R (R Z5613 u26 26) u32 32),Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6640,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7307 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4795 u20 20),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5842,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z6810,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z7455,Z3395,Z3395⟩⟩,⟨⟨Z934,Z5221,Z934,Z934⟩,⟨(R u102 Z1981 102),(R (R Z6100 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2712 113),Z6950,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3708,Z7673,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,Z7783,(R u65 Z26 65)⟩,⟨(R Z1039 u92 92),(R Z5282 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2021,(R Z6172 u16 16),Z2021,Z2021⟩,⟨Z2773,Z7003,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z225 65),(R Z4244 u60 60),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1162 23),(R Z5417 u20 20),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2213 43),Z6404,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z388,(R Z4586 u32 32),Z388,Z388⟩,⟨(R u93 Z1506 93),(R (R Z5644 u26 26) u60 60),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2358 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R Z7332 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z753,(R Z4859 u32 32),Z753,Z753⟩,⟨Z1807,(R Z5867 u60 60),Z1807,Z1807⟩,⟨(R u49 Z2579 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,(R (R Z7556 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,Z7833,(R u1 Z43 1)⟩,⟨Z1103,(R Z5307 u60 60),Z1103,Z1103⟩,⟨Z2057,(R Z6236 u16 16),Z2057,Z2057⟩,⟨(R u23 Z2807 23),(R (R Z7035 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4312 u20 20),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1239,(R Z5472 u32 32),Z1239,Z1239⟩,⟨(R u107 Z2241 107),Z6472,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2978,Z7193,Z2978,Z2978⟩⟩,⟨⟨Z404,(R Z4684 u60 60),Z404,Z404⟩,⟨(R u93 Z1550 93),(R Z5768 u32 32),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6745,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7368 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4893,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨(R (R Z2653 u20 20) u60 60),Z6904,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3550,(R (R Z7604 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1124,(R (R Z5348 u20 20) u26 26),Z1124,Z1124⟩,⟨Z2084,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2084,Z2084⟩,⟨Z2843,Z7073,Z2843,Z2843⟩⟩,⟨⟨Z341,Z4364,Z341,Z341⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5500 u60 60),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 Z2300 45),Z6586,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,(R (R Z7282 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4774 u32 32),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1614 93),(R Z5784 u32 32),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,Z7414,Z3328,Z3328⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5205 u20 20) u60 60),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6058,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2674,(R Z6929 u16 16),Z2674,Z2674⟩,⟨Z3649,Z7653,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,⟨Z1145,(R (R Z5400 u20 20) u60 60),Z1145,Z1145⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6336,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,Z7115,Z2870,Z2870⟩⟩,⟨⟨Z366,(R Z4554 u32 32),Z366,Z366⟩,⟨(R Z1354 u92 92),(R Z5619 u26 26),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2321 109),Z6662,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,(R Z7314 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4800 u26 26),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5849,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3405,Z7464,Z3405,Z3405⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5241 u26 26),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u102 Z1985 102),Z6110,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2719 113),Z6962,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,Z7678,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,Z7788,(R u65 Z30 65)⟩,⟨(R Z1067 u29 29),Z5294,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2032,Z6186,Z2032,Z2032⟩,⟨(R u102 Z2777 102),(R (R Z7008 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4262 u20 20) u26 26),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1166 23),(R Z5438 u26 26),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2227 107),Z6426,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R Z7174 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z392,Z4604,Z392,Z392⟩,⟨(R u93 Z1513 93),(R Z5648 u26 26),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6718,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3184 u64 64),(R Z7339 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z761,(R Z4864 u32 32),Z761,Z761⟩,⟨(R u107 Z1827 107),Z5871,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,Z7569,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R (R Z7839 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1107,(R Z5311 u60 60),Z1107,Z1107⟩,⟨Z2067,(R Z6246 u16 16),Z2067,Z2067⟩,⟨Z2819,(R (R Z7052 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨Z1243,Z5479,Z1243,Z1243⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6486,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2984,(R (R Z7226 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z429 u11 11),(R Z4700 u60 60),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1558,(R Z5772 u32 32),Z1558,Z1558⟩,⟨Z2483,Z6758,Z2483,Z2483⟩,⟨Z3252,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z828 u76 76),Z4899,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1875,Z6020,Z1875,Z1875⟩,⟨Z2661,(R (R Z6916 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3560,Z7613,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R (R Z5373 u20 20) u32 32),Z1128,Z1128⟩,⟨(R u102 Z2088 102),Z6296,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2850,Z7086,Z2850,Z2850⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4430 u26 26) u32 32),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1299 93),Z5504,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2308 45),Z6594,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7293 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4782,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1659,(R Z5788 u32 32),Z1659,Z1659⟩,⟨(R u113 Z2512 113),Z6786,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R (R Z7422 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z922,(R Z5212 u32 32),Z922,Z922⟩,⟨(R u109 Z1931 109),Z6074,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,Z6934,Z2678,Z2678⟩,⟨Z3656,Z7657,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z180,Z4194,Z180,Z180⟩,⟨(R u23 Z1150 23),(R (R Z5405 u20 20) u60 60),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2175,(R (R Z6348 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2878,Z7138,Z2878,Z2878⟩⟩,⟨⟨(R Z375 u16 16),(R Z4566 u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1359 u92 92),(R Z5623 u26 26),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2325 109),Z6678,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),(R Z7318 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4808,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨(R Z1756 u38 38),Z5855,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2549 113),Z6823,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3436,(R (R Z7482 u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z1018,(R Z5245 u26 26),Z1018,Z1018⟩,⟨(R u102 Z1989 102),Z6124,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2731,Z6969,Z2731,Z2731⟩,⟨Z3733,Z7683,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7772,(R u65 Z19 65)⟩,⟨Z1027,(R Z5272 u32 32),Z1027,Z1027⟩,⟨(R u102 Z1994 102),Z6140,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R Z2757 u38 38),Z6978,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4216 u32 32),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1155 23),(R Z5410 u20 20),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2201,Z6366,Z2201,Z2201⟩,⟨(R Z2888 u128 128),Z7149,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z381,(R Z4576 u32 32),Z381,Z381⟩,⟨(R u27 (R Z1386 u11 11) 27),(R Z5637 u26 26),(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,⟨(R u45 Z2332 45),Z6694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),(R Z7325 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z724,(R (R Z4828 u26 26) u32 32),Z724,Z724⟩,⟨(R u102 Z1774 102),(R Z5860 u60 60),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2554 113),Z6849,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,Z7503,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R (R Z7795 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1096,(R Z5300 u60 60),Z1096,Z1096⟩,⟨Z2046,Z6214,Z2046,Z2046⟩,⟨Z2789,(R (R Z7021 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z247,(R Z4296 u20 20),Z247,Z247⟩,⟨Z1201,(R Z5464 u32 32),Z1201,Z1201⟩,⟨(R u107 Z2233 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7180 u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z397,Z4652,Z397,Z397⟩,⟨(R u93 Z1518 93),(R Z5754 u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3205 u128 128),(R Z7348 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z774,Z4885,Z774,Z774⟩,⟨Z1841,(R Z5968 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2617 113),Z6889,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3522,(R (R Z7577 u64 64) u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7850 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1112,(R Z5321 u20 20),Z1112,Z1112⟩,⟨(R u102 Z2077 102),(R Z6266 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2835 u87 87),(R Z7059 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u23 Z310 23),Z4351,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1248 u87 87),Z5493,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2270 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,(R (R Z7237 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4720,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z5777 u32 32),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2496 49),(R Z6767 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3262 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5193 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,(R Z6038 u16 16),Z1884,Z1884⟩,⟨Z2666,(R Z6921 u16 16),Z2666,Z2666⟩,⟨Z3620,Z7623,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3998 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z5380 u20 20) u32 32),Z1134,Z1134⟩,⟨Z2093,Z6314,Z2093,Z2093⟩,⟨(R Z2861 u64 64),Z7103,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z354,(R Z4450 u26 26),Z354,Z354⟩,⟨Z1341,(R (R Z5610 u26 26) u32 32),Z1341,Z1341⟩,⟨(R u109 Z2313 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),(R Z7303 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,(R Z4792 u20 20),Z618,Z618⟩,⟨(R Z1675 u128 128),Z5816,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2517 113),Z6798,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R (R Z7433 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z931,Z5218,Z931,Z931⟩,⟨(R u102 Z1976 102),Z6092,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2688 49),Z6942,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3688,Z7668,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7778,(R u65 Z23 65)⟩,⟨(R Z1036 u92 92),(R Z5276 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2017,Z6160,Z2017,Z2017⟩,⟨(R u102 Z2770 102),(R (R Z6991 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4234,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1159 23),(R Z5414 u20 20),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2205,Z6394,Z2205,Z2205⟩,⟨(R Z2892 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z385,(R Z4581 u32 32),Z385,Z385⟩,⟨(R u93 Z1503 93),(R Z5641 u26 26),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6702,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3158,(R Z7329 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z750 u11 11),(R (R Z4835 u26 26) u60 60),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u43 Z1789 43),Z5864,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z6853,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,Z7532,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R (R Z7817 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1100,(R Z5304 u60 60),Z1100,Z1100⟩,⟨Z2054,(R (R Z6230 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u23 Z2797 23),(R (R Z7030 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4303 u20 20) u60 60),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1217,(R Z5469 u32 32),Z1217,Z1217⟩,⟨(R u107 Z2238 107),Z6464,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2973,(R Z7185 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z401,Z4672,Z401,Z401⟩,⟨(R u93 Z1546 93),(R (R Z5758 u32 32) u60 60),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2456 u64 64),Z6736,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3209,(R Z7365 u16 16),Z3209,Z3209⟩⟩,⟨⟨Z812,Z4890,Z812,Z812⟩,⟨Z1856,Z5982,Z1856,Z1856⟩,⟨(R (R Z2650 u20 20) u60 60),Z6898,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3546,Z7600,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1117,(R Z5326 u20 20),Z1117,Z1117⟩,⟨Z2081,(R Z6282 u16 16),Z2081,Z2081⟩,⟨(R Z2839 u87 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z331,(R Z4359 u60 60),Z331,Z331⟩,⟨(R Z1252 u87 87),Z5497,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2276 107),Z6578,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2993,(R (R Z7271 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z505,(R Z4768 u20 20),Z505,Z505⟩,⟨(R u93 Z1601 93),(R Z5781 u32 32),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),(R Z6774 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,Z7399,Z3324,Z3324⟩⟩,⟨⟨Z883,(R Z5201 u20 20),Z883,Z883⟩,⟨Z1888,Z6046,Z1888,Z1888⟩,⟨Z2671,(R Z6926 u16 16),Z2671,Z2671⟩,⟨Z3637,(R (R Z7631 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4028,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1140,(R Z5388 u20 20),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6326,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),Z7112,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z360,(R Z4466 u26 26),Z360,Z360⟩,⟨Z1351,(R (R (R Z5614 u26 26) u32 32) u60 60),Z1351,Z1351⟩,⟨(R u109 Z2317 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3102 u92 92),(R Z7308 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4796 u20 20) u60 60),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5845,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),Z6811,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,Z7456,Z3399,Z3399⟩⟩,⟨⟨Z936,(R (R Z5237 u26 26) u32 32),Z936,Z936⟩,⟨(R u102 Z1982 102),Z6102,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2713 113),Z6956,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3710,Z7674,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,Z7784,(R u65 Z27 65)⟩,⟨(R Z1040 u92 92),Z5283,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2022,Z6174,Z2022,Z2022⟩,⟨(R u102 Z2774 102),Z7005,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z226 65),Z4248,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1163 23),(R (R Z5433 u26 26) u32 32),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2222 43),Z6416,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z389,(R Z4588 u32 32),Z389,Z389⟩,⟨(R u93 Z1507 93),(R Z5645 u26 26),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6710 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3180 u64 64),(R Z7334 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z755,(R Z4861 u32 32),Z755,Z755⟩,⟨(R u107 Z1815 107),Z5868,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2587 49),Z6870,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,Z7561,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,Z7834,(R u1 Z44 1)⟩,⟨Z1104,Z5308,Z1104,Z1104⟩,⟨Z2058,(R Z6238 u16 16),Z2058,Z2058⟩,⟨Z2815,(R (R Z7036 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u102 Z289 102),(R Z4330 u32 32),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1240,Z5476,Z1240,Z1240⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨Z2979,(R (R Z7214 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z405,Z4688,Z405,Z405⟩,⟨(R u93 Z1552 93),(R Z5769 u32 32),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2476,(R Z6748 u16 16),Z2476,Z2476⟩,⟨(R Z3234 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4894,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1862,Z5998,Z1862,Z1862⟩,⟨(R (R Z2654 u20 20) u60 60),Z6905,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3551,Z7608,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R (R (R Z5349 u20 20) u26 26) u60 60),Z1125,Z1125⟩,⟨Z2085,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2085,Z2085⟩,⟨Z2844,Z7076,Z2844,Z2844⟩⟩,⟨⟨Z344,Z4366,Z344,Z344⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2301 45),Z6588,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,(R (R Z7286 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z509 u76 76),Z4778,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5785 u32 32),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2509 113),Z6780,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,Z7417,Z3337,Z3337⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5206 u20 20),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6066,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2675,(R Z6930 u16 16),Z2675,Z2675⟩,⟨Z3651,Z7654,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z174,(R Z4040 u60 60),Z174,Z174⟩,⟨Z1146,(R Z5401 u20 20),Z1146,Z1146⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6338,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,Z7116,Z2872,Z2872⟩⟩,⟨⟨Z369,(R Z4556 u32 32),Z369,Z369⟩,⟨(R Z1355 u92 92),(R Z5620 u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),(R Z7315 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4803 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1731,Z5852,Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z6820,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3432,Z7475,Z3432,Z3432⟩⟩,⟨⟨(R Z985 u87 87),(R Z5242 u26 26),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u102 Z1986 102),Z6112,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2720 113),Z6964,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3718,Z7679,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3811,(R (R Z7790 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z5295 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2035,Z6188,Z2035,Z2035⟩,⟨(R u102 Z2779 102),Z7012,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4274 u20 20) u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1167 23),(R Z5439 u26 26),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2228 107),Z6428,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R Z7175 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z393,Z4608,Z393,Z393⟩,⟨(R u93 Z1514 93),(R Z5649 u26 26),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6719,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,(R Z7341 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z764,(R (R Z4865 u32 32) u60 60),Z764,Z764⟩,⟨(R u107 Z1828 107),(R Z5872 u60 60),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z6885 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,Z7571,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R (R Z7841 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1108,Z5312,Z1108,Z1108⟩,⟨Z2068,(R Z6248 u16 16),Z2068,Z2068⟩,⟨Z2821,(R Z7053 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z302,Z4336,Z302,Z302⟩,⟨Z1244,Z5480,Z1244,Z1244⟩,⟨(R u43 Z2247 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2985,Z7229,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1560,(R Z5773 u32 32),Z1560,Z1560⟩,⟨(R Z2484 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3255,(R Z7384 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4900,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1876,(R (R Z6025 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2662,(R Z6917 u16 16),Z2662,Z2662⟩,⟨Z3572,(R (R Z7617 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1130,(R (R Z5375 u20 20) u32 32),Z1130,Z1130⟩,⟨(R u102 Z2089 102),Z6298,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2852,Z7091,Z2852,Z2852⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4431 u26 26) u32 32),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1304 u91 91),Z5505,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2309 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3028 107),(R Z7294 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4783,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1665,(R Z5804 u60 60),Z1665,Z1665⟩,⟨(R u113 Z2513 113),Z6789,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,Z7425,Z3359,Z3359⟩⟩,⟨⟨Z923,Z5213,Z923,Z923⟩,⟨(R u102 Z1970 102),Z6078,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2679,Z6937,Z2679,Z2679⟩,⟨Z3680,Z7658,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z186,Z4196,Z186,Z186⟩,⟨(R u23 Z1151 23),(R Z5406 u20 20),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨Z2879,Z7139,Z2879,Z2879⟩⟩,⟨⟨(R Z377 u16 16),(R Z4568 u32 32),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u28 (R u27 Z1361 27) 28),(R Z5624 u26 26),(R u28 (R u27 Z1361 27) 28),(R u28 (R u27 Z1361 27) 28)⟩,⟨(R u109 Z2326 109),Z6680,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4809,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u102 Z1768 102),Z5856,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2550 113),Z6824,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,(R (R Z7485 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1019,(R Z5246 u26 26),Z1019,Z1019⟩,⟨(R u102 Z1990 102),Z6126,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2734,(R (R Z6970 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3741,(R (R Z7684 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R (R Z7775 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1028,(R Z5273 u32 32),Z1028,Z1028⟩,⟨(R u102 Z1995 102),Z6148,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2762,Z6979,Z2762,Z2762⟩⟩,⟨⟨(R Z192 u76 76),Z4220,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1156 23),(R Z5411 u20 20),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2202,Z6372,Z2202,Z2202⟩,⟨Z2889,(R (R Z7151 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z382,(R (R Z4577 u32 32) u60 60),Z382,Z382⟩,⟨(R u93 Z1493 93),(R Z5638 u26 26),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6696,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7326 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R Z4832 u26 26),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u102 Z1775 102),(R Z5861 u60 60),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2555 113),Z6850,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,Z7506,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R (R Z7796 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1097,Z5301,Z1097,Z1097⟩,⟨Z2047,Z6218,Z2047,Z2047⟩,⟨Z2792,Z7022,Z2792,Z2792⟩⟩,⟨⟨(R u14 Z249 14),(R Z4298 u20 20),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1204 23),(R Z5466 u32 32),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u107 Z2234 107),Z6450,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7182 u16 16),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z398,Z4656,Z398,Z398⟩,⟨Z1519,(R Z5755 u32 32),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3206 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z775,(R Z4886 u60 60),Z775,Z775⟩,⟨Z1849,Z5972,Z1849,Z1849⟩,⟨Z2626,Z6892,Z2626,Z2626⟩,⟨Z3531,(R (R Z7587 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R (R Z7852 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1113,(R Z5322 u20 20),Z1113,Z1113⟩,⟨(R u102 Z2078 102),(R Z6274 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2836 u87 87),(R Z7062 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 Z320 23),Z4352,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1249 u87 87),Z5494,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2271 107),Z6570,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2990,Z7261,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z466 14),(R Z4724 u60 60),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z5778 u32 32),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2499 49),(R Z6768 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3263,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5195 u20 20) u26 26),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,(R Z6040 u16 16),Z1885,Z1885⟩,⟨Z2667,(R Z6923 u16 16),Z2667,Z2667⟩,⟨Z3632,(R (R Z7626 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,(R Z4010 u32 32),Z139,Z139⟩,⟨Z1137,(R (R Z5381 u20 20) u32 32),Z1137,Z1137⟩,⟨Z2094,Z6316,Z2094,Z2094⟩,⟨(R Z2862 u64 64),Z7107,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z356,(R Z4452 u26 26),Z356,Z356⟩,⟨Z1342,(R (R Z5611 u26 26) u32 32),Z1342,Z1342⟩,⟨(R u109 Z2314 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3099 u128 128),(R Z7305 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4793 u20 20),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5840 u60 60),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),Z6806,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,Z7453,Z3393,Z3393⟩⟩,⟨⟨Z932,(R Z5219 u60 60),Z932,Z932⟩,⟨(R u102 Z1979 102),Z6094,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2693 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3691,Z7669,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R (R Z7781 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1037 u92 92),Z5279,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2018,(R (R Z6168 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2771,Z7001,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z206 1),Z4236,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1160 23),(R (R Z5415 u20 20) u60 60),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2206,(R (R Z6398 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u49 Z2902 49),Z7164,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z386,(R Z4582 u32 32),Z386,Z386⟩,⟨(R u93 Z1504 93),(R Z5642 u26 26),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2356 109),(R (R Z6705 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3165,(R Z7330 u16 16),Z3165,Z3165⟩⟩,⟨⟨Z751,(R Z4836 u26 26),Z751,Z751⟩,⟨(R u43 Z1792 43),Z5865,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2575,(R (R Z6855 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3464,(R (R Z7538 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R (R Z7829 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1101,Z5305,Z1101,Z1101⟩,⟨Z2055,(R (R Z6232 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u23 Z2802 23),Z7032,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4304 u20 20) u60 60),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R Z5470 u32 32) u60 60),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨(R u107 Z2239 107),Z6466,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,(R Z7186 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z402,Z4676,Z402,Z402⟩,⟨(R u93 Z1547 93),(R Z5759 u32 32),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2457 u16 16),Z6739,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3210 u128 128),(R Z7366 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z813,(R Z4891 u60 60),Z813,Z813⟩,⟨Z1857,Z5984,Z1857,Z1857⟩,⟨(R Z2651 u20 20),(R (R Z6900 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3547,Z7601,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1119,(R (R (R Z5342 u20 20) u26 26) u32 32),Z1119,Z1119⟩,⟨Z2082,(R Z6284 u16 16),Z2082,Z2082⟩,⟨Z2840,Z7068,Z2840,Z2840⟩⟩,⟨⟨Z333,(R Z4360 u60 60),Z333,Z333⟩,⟨Z1253,Z5498,Z1253,Z1253⟩,⟨(R Z2294 u76 76),Z6580,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2994,(R (R Z7277 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4769,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1602 93),(R Z5782 u32 32),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),(R Z6775 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z7402,Z3325,Z3325⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5203 u20 20),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1889,Z6048,Z1889,Z1889⟩,⟨Z2672,(R Z6927 u16 16),Z2672,Z2672⟩,⟨Z3639,(R (R Z7632 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4032,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1142,(R Z5389 u20 20),Z1142,Z1142⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6328,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2867,Z7113,Z2867,Z2867⟩⟩,⟨⟨Z363,(R Z4468 u26 26),Z363,Z363⟩,⟨Z1352,(R (R Z5615 u26 26) u32 32),Z1352,Z1352⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7309 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4797 u20 20),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5846,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z6812,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3401,Z7457,Z3401,Z3401⟩⟩,⟨⟨Z972,(R Z5238 u26 26),Z972,Z972⟩,⟨(R u102 Z1983 102),(R Z6106 u16 16),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2714 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3713,Z7675,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R (R Z7786 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1041 u92 92),Z5284,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2025,Z6176,Z2025,Z2025⟩,⟨Z2775,Z7006,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z4252,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1164 23),(R Z5436 u26 26),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 (R Z2225 u11 11) 43),Z6420,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨(R u113 Z2930 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z390,Z4596,Z390,Z390⟩,⟨(R u93 Z1509 93),(R Z5646 u26 26),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2361 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),(R Z7337 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z756,(R Z4862 u32 32),Z756,Z756⟩,⟨(R u107 Z1818 107),(R Z5869 u60 60),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R (R Z7563 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R (R Z7836 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1105,Z5309,Z1105,Z1105⟩,⟨Z2059,(R Z6240 u16 16),Z2059,Z2059⟩,⟨Z2816,(R Z7037 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u102 Z292 102),(R Z4332 u32 32),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1241,Z5477,Z1241,Z1241⟩,⟨(R u43 Z2243 43),Z6478,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2982,Z7215,Z2982,Z2982⟩⟩,⟨⟨Z406,Z4692,Z406,Z406⟩,⟨(R u93 Z1554 93),(R Z5770 u32 32),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2479,Z6752,Z2479,Z2479⟩,⟨(R Z3235 u64 64),(R Z7374 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4896,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1863,Z6014,Z1863,Z1863⟩,⟨Z2659,Z6908,Z2659,Z2659⟩,⟨Z3553,(R (R Z7611 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,(R (R Z5350 u20 20) u26 26),Z1126,Z1126⟩,⟨(R u102 Z2086 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2846,Z7078,Z2846,Z2846⟩⟩,⟨⟨(R Z347 u87 87),Z4368,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1287 93),Z5502,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),Z6590,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2998,(R (R Z7289 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z510 u78 78),Z4780,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1653,(R (R Z5786 u32 32) u60 60),Z1653,Z1653⟩,⟨(R u113 Z2510 113),Z6781,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,Z7418,Z3352,Z3352⟩⟩,⟨⟨Z920,(R Z5207 u20 20),Z920,Z920⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6068,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2676,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2676,Z2676⟩,⟨Z3652,Z7655,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z177,Z4044,Z177,Z177⟩,⟨Z1147,(R Z5402 u20 20),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6340,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2873,(R (R Z7117 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z372,(R Z4562 u32 32),Z372,Z372⟩,⟨(R Z1356 u92 92),(R Z5621 u26 26),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z6669 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),(R Z7316 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u14 Z679 14),Z4804,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R Z1754 u38 38),Z5853,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2531 49),Z6821,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3433,(R (R Z7478 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5243 u26 26),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1987 102),Z6116,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2725 113),Z6965,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3719,(R (R Z7681 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3813,Z7791,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z5296,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,Z6190,Z2041,Z2041⟩,⟨(R u102 Z2780 102),(R (R Z7015 u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4276 u20 20) u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1168 23),(R (R Z5440 u26 26) u60 60),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2229 107),Z6434,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7176 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z394,(R Z4612 u60 60),Z394,Z394⟩,⟨(R u93 Z1515 93),(R (R Z5650 u26 26) u60 60),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6722,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3193,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z767,(R Z4866 u32 32),Z767,Z767⟩,⟨(R u107 Z1830 107),Z5956,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),Z6886,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,Z7572,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z7843,(R u65 Z65 65)⟩,⟨Z1109,(R (R Z5314 u20 20) u26 26),Z1109,Z1109⟩,⟨Z2069,(R Z6258 u16 16),Z2069,Z2069⟩,⟨Z2827,(R Z7054 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z305,Z4344,Z305,Z305⟩,⟨Z1245,Z5489,Z1245,Z1245⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6492 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2986,Z7232,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1563,(R Z5774 u32 32),Z1563,Z1563⟩,⟨(R Z2485 u128 128),(R Z6764 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3258 u128 128),(R Z7385 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4901 u60 60),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1877,(R (R Z6026 u64 64) u128 128),Z1877,Z1877⟩,⟨Z2663,(R Z6918 u16 16),Z2663,Z2663⟩,⟨Z3601,Z7618,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R (R Z5377 u20 20) u32 32),Z1131,Z1131⟩,⟨(R u102 Z2090 102),Z6300,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2853,Z7092,Z2853,Z2853⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4432 u26 26) u32 32),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1338,(R Z5506 u60 60),Z1338,Z1338⟩,⟨(R u45 Z2310 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3031 107),(R Z7295 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4784 u20 20),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1672 u92 92),Z5806,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2514 113),Z6793,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,Z7426,Z3373,Z3373⟩⟩,⟨⟨Z924,Z5215,Z924,Z924⟩,⟨(R u102 Z1972 102),Z6080,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2680,Z6938,Z2680,Z2680⟩,⟨Z3683,(R (R Z7659 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4202 u26 26),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1152 23),(R Z5407 u20 20),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2178,Z6354,Z2178,Z2178⟩,⟨Z2882,Z7140,Z2882,Z2882⟩⟩,⟨⟨(R Z378 u16 16),(R Z4570 u32 32),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u27 Z1362 27) 28),(R Z5634 u26 26),(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,⟨(R u109 Z2327 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3139 109),(R Z7320 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R Z4810 u60 60),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u102 Z1769 102),(R Z5857 u60 60),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2551 113),Z6825,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R (R Z7487 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z1021,(R Z5268 u32 32),Z1021,Z1021⟩,⟨(R u102 Z1991 102),Z6128,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2743,Z6973,Z2743,Z2743⟩,⟨Z3756,(R (R Z7686 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7776,(R u65 Z21 65)⟩,⟨Z1031,(R (R Z5274 u32 32) u60 60),Z1031,Z1031⟩,⟨Z2006,Z6152,Z2006,Z2006⟩,⟨(R u102 Z2763 102),Z6980,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z193 u76 76),Z4228,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1157 23),(R (R Z5412 u20 20) u60 60),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2203,Z6386,Z2203,Z2203⟩,⟨(R Z2890 u128 128),Z7155,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z383,(R (R Z4578 u32 32) u60 60),Z383,Z383⟩,⟨(R u93 Z1494 93),(R Z5639 u26 26),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7327 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z4833 u26 26),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1781,Z5862,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z6851,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7508,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R (R Z7814 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1098,Z5302,Z1098,Z1098⟩,⟨Z2048,Z6220,Z2048,Z2048⟩,⟨Z2795,Z7023,Z2795,Z2795⟩⟩,⟨⟨(R u14 Z258 14),(R Z4300 u20 20),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1205 23),(R Z5467 u32 32),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2235 107),Z6458,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2971 u26 26),(R Z7183 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z399,(R Z4664 u60 60),Z399,Z399⟩,⟨(R u14 Z1539 14),(R Z5756 u32 32),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6733,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3207 u128 128),(R Z7363 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z776,Z4887,Z776,Z776⟩,⟨Z1850,Z5976,Z1850,Z1850⟩,⟨Z2628,Z6895,Z2628,Z2628⟩,⟨Z3536,Z7598,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5324 u20 20) u60 60),Z1114,Z1114⟩,⟨(R u102 Z2079 102),(R Z6278 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R Z2837 u87 87),(R Z7064 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z328,Z4356,Z328,Z328⟩,⟨(R Z1250 u87 87),Z5495,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2273 107),Z6572,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2991,(R (R Z7264 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4728 u60 60),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u27 Z1591 27),(R Z5779 u32 32),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2500 49),(R Z6770 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3317,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5198 u20 20) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,Z6042,Z1886,Z1886⟩,⟨Z2669,(R Z6924 u16 16),Z2669,Z2669⟩,⟨Z3633,Z7627,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z4012 u32 32),Z141,Z141⟩,⟨Z1138,(R Z5385 u20 20),Z1138,Z1138⟩,⟨Z2095,Z6320,Z2095,Z2095⟩,⟨(R Z2864 u64 64),Z7109,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z357,(R (R Z4460 u26 26) u60 60),Z357,Z357⟩,⟨Z1343,(R (R Z5612 u26 26) u32 32),Z1343,Z1343⟩,⟨(R u109 Z2315 109),Z6638,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4794 u20 20),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5841,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),Z6809,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3394,Z7454,Z3394,Z3394⟩⟩,⟨⟨Z933,Z5220,Z933,Z933⟩,⟨(R u102 Z1980 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u113 Z2708 113),Z6947,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3707,(R (R Z7672 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7782,(R u65 Z25 65)⟩,⟨Z1038,Z5281,Z1038,Z1038⟩,⟨Z2020,(R Z6170 u16 16),Z2020,Z2020⟩,⟨(R u102 Z2772 102),Z7002,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4240,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1161 23),(R (R Z5416 u20 20) u60 60),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2212 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2916,Z7167,Z2916,Z2916⟩⟩,⟨⟨Z387,(R Z4584 u32 32),Z387,Z387⟩,⟨(R u93 Z1505 93),(R Z5643 u26 26),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6706 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3176,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z752,(R Z4837 u26 26),Z752,Z752⟩,⟨(R u43 Z1802 43),(R Z5866 u60 60),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R (R Z7545 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R (R Z7831 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1102,Z5306,Z1102,Z1102⟩,⟨Z2056,(R Z6234 u16 16),Z2056,Z2056⟩,⟨(R u23 Z2805 23),(R (R Z7033 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4308 u20 20),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1238,(R Z5471 u32 32),Z1238,Z1238⟩,⟨(R u107 Z2240 107),Z6468,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2976,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z403,Z4680,Z403,Z403⟩,⟨(R u93 Z1549 93),(R Z5760 u32 32),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6742,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z7367 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z823,Z4892,Z823,Z823⟩,⟨Z1858,Z5986,Z1858,Z1858⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6901 u16 16),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3548,Z7603,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1122,(R (R Z5347 u20 20) u26 26),Z1122,Z1122⟩,⟨Z2083,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2083,Z2083⟩,⟨Z2841,Z7070,Z2841,Z2841⟩⟩,⟨⟨Z335,Z4362,Z335,Z335⟩,⟨Z1254,Z5499,Z1254,Z1254⟩,⟨(R u45 Z2299 45),Z6582,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2995,Z7279,Z2995,Z2995⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4771 u26 26),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1608,(R (R Z5783 u32 32) u60 60),Z1608,Z1608⟩,⟨(R u113 Z2507 113),(R Z6777 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z7411,Z3327,Z3327⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z5204 u20 20),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1890,Z6054,Z1890,Z1890⟩,⟨Z2673,(R Z6928 u16 16),Z2673,Z2673⟩,⟨Z3641,Z7652,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4034,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1143,(R Z5399 u20 20),Z1143,Z1143⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6334,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,Z7114,Z2869,Z2869⟩⟩,⟨⟨Z365,(R Z4553 u32 32),Z365,Z365⟩,⟨Z1353,(R (R Z5616 u26 26) u32 32),Z1353,Z1353⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7311 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4798 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5848,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z6813,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3403,(R (R Z7460 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5240 u26 26),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u102 Z1984 102),(R Z6108 u16 16),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2718 113),Z6959,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3715,(R (R Z7677 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,Z7787,(R u65 Z29 65)⟩,⟨Z1042,Z5292,Z1042,Z1042⟩,⟨Z2028,Z6178,Z2028,Z2028⟩,⟨(R u102 Z2776 102),Z7007,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4254 u20 20),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1165 23),(R Z5437 u26 26),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2226 107),Z6424,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),(R Z7173 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z391,Z4600,Z391,Z391⟩,⟨(R u93 Z1510 93),(R (R Z5647 u26 26) u60 60),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6715 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3182 u64 64),(R Z7338 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z758,(R Z4863 u32 32),Z758,Z758⟩,⟨(R u107 Z1819 107),(R Z5870 u60 60),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,(R (R Z7566 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7837,(R u65 Z62 65)⟩,⟨Z1106,(R Z5310 u60 60),Z1106,Z1106⟩,⟨Z2066,(R Z6244 u16 16),Z2066,Z2066⟩,⟨Z2818,Z7041,Z2818,Z2818⟩⟩,⟨⟨(R Z294 u78 78),Z4333,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1242,(R Z5478 u60 60),Z1242,Z1242⟩,⟨(R u43 Z2244 43),Z6484,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2983,Z7218,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z414 1),Z4696,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1556,(R (R Z5771 u32 32) u60 60),Z1556,Z1556⟩,⟨(R Z2482 u128 128),Z6755,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3236 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4898 u60 60),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1866,Z6016,Z1866,Z1866⟩,⟨Z2660,Z6913,Z2660,Z2660⟩,⟨Z3559,Z7612,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R (R Z5351 u20 20) u26 26),Z1127,Z1127⟩,⟨(R u102 Z2087 102),Z6294,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2847,Z7082,Z2847,Z2847⟩⟩,⟨⟨Z348,(R (R Z4429 u26 26) u32 32),Z348,Z348⟩,⟨Z1290,(R Z5503 u60 60),Z1290,Z1290⟩,⟨(R u45 Z2307 45),Z6592,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R (R Z7291 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4781 u60 60),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1654,(R (R Z5787 u32 32) u60 60),Z1654,Z1654⟩,⟨(R u113 Z2511 113),Z6784,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,Z7419,Z3353,Z3353⟩⟩,⟨⟨Z921,(R Z5209 u26 26),Z921,Z921⟩,⟨(R u109 Z1930 109),Z6072,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,Z6933,Z2677,Z2677⟩,⟨Z3654,Z7656,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z179,Z4048,Z179,Z179⟩,⟨(R u23 Z1149 23),(R Z5403 u20 20),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2155,(R (R Z6346 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2876,Z7125,Z2876,Z2876⟩⟩,⟨⟨(R Z374 u16 16),(R Z4564 u32 32),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1357 u92 92),(R (R Z5622 u26 26) u60 60),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2324 109),Z6676,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),(R Z7317 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u14 Z688 14),Z4806,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1755,(R Z5854 u60 60),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6822,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,Z7479,Z3434,Z3434⟩⟩,⟨⟨Z1016,(R (R Z5244 u26 26) u60 60),Z1016,Z1016⟩,⟨(R u102 Z1988 102),Z6120,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2726 113),Z6967,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3721,Z7682,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3817,Z7792,(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),Z5298,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2043,Z6198,Z2043,Z2043⟩,⟨Z2782,Z7016,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z239 65),(R Z4280 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1171 23),(R Z5441 u26 26),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u107 Z2230 107),Z6440,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2952,(R Z7177 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z395,Z4616,Z395,Z395⟩,⟨(R u93 Z1516 93),(R (R Z5651 u26 26) u60 60),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6724,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3202,(R Z7344 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z772,(R Z4867 u32 32),Z772,Z772⟩,⟨Z1833,Z5960,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6887,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3517,Z7574,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R (R Z7845 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1110,(R (R Z5317 u20 20) u32 32),Z1110,Z1110⟩,⟨(R Z2072 u38 38),(R Z6260 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2830,(R Z7055 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u23 Z308 23),Z4349,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1246,(R Z5491 u60 60),Z1246,Z1246⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6498,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2987,Z7234,Z2987,Z2987⟩⟩,⟨⟨Z455,(R Z4712 u60 60),Z455,Z455⟩,⟨(R Z1571 u78 78),(R Z5775 u32 32),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2486 u128 128),(R Z6765 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3260 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4902 u60 60),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,Z6032,Z1879,Z1879⟩,⟨Z2664,(R Z6919 u16 16),Z2664,Z2664⟩,⟨Z3602,Z7619,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R (R Z5378 u20 20) u32 32),Z1132,Z1132⟩,⟨(R u102 Z2091 102),Z6302,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2856,Z7098,Z2856,Z2856⟩⟩,⟨⟨(R Z352 u87 87),(R Z4444 u26 26),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1339,(R Z5507 u60 60),Z1339,Z1339⟩,⟨(R u45 Z2311 45),Z6618,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3033 107),(R Z7298 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z4789 u20 20) u32 32),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5809,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2515 113),Z6794,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩,⟨⟨Z926,Z5216,Z926,Z926⟩,⟨(R u102 Z1973 102),Z6086,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2681,Z6939,Z2681,Z2681⟩,⟨Z3684,(R (R Z7666 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4204 u26 26),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1153 23),(R Z5408 u20 20),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2196,Z6356,Z2196,Z2196⟩,⟨Z2885,Z7141,Z2885,Z2885⟩⟩,⟨⟨(R Z379 u16 16),(R Z4572 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 (R u27 Z1365 27) 28),(R (R Z5635 u26 26) u60 60),(R u28 (R u27 Z1365 27) 28),(R u28 (R u27 Z1365 27) 28)⟩,⟨(R u109 Z2328 109),Z6690,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7321 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4811,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u102 Z1770 102),Z5858,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2552 113),Z6826,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,Z7492,Z3454,Z3454⟩⟩,⟨⟨Z1022,(R Z5270 u32 32),Z1022,Z1022⟩,⟨(R u102 Z1992 102),Z6134,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2745,Z6975,Z2745,Z2745⟩,⟨Z3758,(R (R Z7687 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35430 ok35430)
