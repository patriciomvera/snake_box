import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s24623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10603487262) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 9371954909019137376334) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323533) (lf 9002749779680795328532) (lf 130306155323533) (lf 130306155323533)) (lf 16846250155)) (node (node (lf 13490004101) (lf 918817891967795224) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 17181696160) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 936838887815643172) (lf 132505178546321) (lf 132505178546321)) (lf 16846315699)) (node (node (lf 44531361882121) (lf 1008916274136809500) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001528610995) (lf 639585917098639368) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 1062977062656868400) (lf 761883) (lf 761883)) (lf 1157564758318907584)) (node (node (lf 10330573028832560988168) (lf 116560312827956) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 125907840344261) (lf 6789167508031340363788) (lf 125907840344261) (lf 125907840344261)) (lf 1876163) (lf 3539277))) (node (node (node (lf 7158066364012550996100) (lf 927851487487967304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880969) (lf 122606285062156) (lf 15637880969) (lf 15637880969)) (node (lf 131405532717255) (lf 765702107344224292) (lf 131405532717255) (lf 131405532717255)) (lf 13503521126143666995278)) (node (node (lf 7453250302387237781643) (lf 8264979098121896673304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 122606955397162) (lf 3557187605) (lf 3557187605)) (node (lf 119311307415701) (lf 1153035864822644772) (lf 119311307415701) (lf 119311307415701)) (lf 139654554599654)) (node (node (lf 720655664502898824) (lf 7527082316872943042590) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 532533) (lf 140746615554056) (lf 532533) (lf 532533)) (node (lf 2056403) (lf 8781695118660283990078) (lf 2056403) (lf 2056403)) (lf 3408145)) (node (node (lf 3959660571) (lf 8265096210403906191418) (lf 3959660571) (lf 3959660571)) (node (lf 15503843527) (lf 1071933684510490636) (lf 15503843527) (lf 15503843527)) (lf 6778560549) (lf 3318163))) (node (node (node (lf 13221666949) (lf 900799095143366672) (lf 13221666949) (lf 13221666949)) (node (lf 7315218469) (lf 1098994316951322636) (lf 7315218469) (lf 7315218469)) (node (lf 53331750412305) (lf 1044928582776586282) (lf 53331750412305) (lf 53331750412305)) (lf 62129856946257)) (node (node (lf 112159850864772) (lf 123155503644696) (lf 112159850864772) (lf 112159850864772)) (node (lf 134702322573461) (lf 122607894986800) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 8707691958588081111082) (lf 1777875) (lf 1777875)) (lf 17248985309)) (node (node (lf 46732801155093) (lf 109961766567966) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114341567) (lf 6272559594774731063308) (lf 17114341567) (lf 17114341567)) (lf 14832804045) (lf 3473695)) (node (node (lf 10551960982613777367054) (lf 8265060184905422045248) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769540) (lf 9002947933666353479692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449927719) (lf 3482023))) (node (node (node (lf 13745036271623) (lf 7527136352371890192400) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819193999) (lf 122606553661476) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 1062977066146562152) (lf 132505178595533) (lf 132505178595533)) (lf 132507192074449)) (node (node (lf 10671480971) (lf 954862082686615580) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 1004407182856798264) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1062950674377408560) (lf 6510288981) (lf 6510288981)) (lf 141304358953199)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (node (lf 106115624272032) (lf 6272631652368769122316) (lf 106115624272032) (lf 106115624272032)) (lf 1585320401457315920) (lf 3350935)) (node (node (lf 123708011454617) (lf 139650862661696) (lf 123708011454617) (lf 123708011454617)) (node (lf 59928820162573) (lf 882783596853985294) (lf 59928820162573) (lf 59928820162573)) (lf 16175145191) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 12080021539) (lf 1138821) (lf 1138821)) (node (lf 1324114368157466630) (lf 9371954912317672259668) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898132676) (lf 801722100888240148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584194637)) (node (node (lf 13490135177) (lf 7822131139562495524888) (lf 13490135177) (lf 13490135177)) (node (lf 133603213615283) (lf 116009482977316) (lf 133603213615283) (lf 133603213615283)) (node (lf 8855446076609906933904) (lf 1098968476816900132) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13724904574675183108148)) (node (node (lf 10035389090457605750796) (lf 1008919572671741980) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 138001260109995) (lf 87970057420808) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 1099008059235991600) (lf 614427) (lf 614427)) (lf 3318163)) (node (node (lf 119307817394325) (lf 131953475846196) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377247941) (lf 8560054939110678544396) (lf 125908377247941) (lf 125908377247941)) (lf 1892547) (lf 3211601))) (node (node (node (lf 4630585349) (lf 13691805772) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279761125512) (lf 950352989259120652) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8781650092566125297806) (lf 936838893184614436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192058063)) (node (node (lf 42333143965709) (lf 7600923333064909127704) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639445) (lf 1004407181917274154) (lf 3825639445) (lf 3825639445)) (node (lf 9003002018649834406036) (lf 765703199339659302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056435)) (node (node (lf 936836693155217544) (lf 7084387480700872769566) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362592315) (lf 7674728314962298044424) (lf 4362592315) (lf 4362592315)) (node (lf 2056347) (lf 1153035866970128452) (lf 2056347) (lf 2056347)) (lf 3293461)) (node (node (lf 10671579283) (lf 8855446063959214129210) (lf 10671579283) (lf 10671579283)) (node (lf 57729259987013) (lf 9002812825677532119052) (lf 57729259987013) (lf 57729259987013)) (lf 15638241445) (lf 3473761))) (node (node (node (lf 2617319431) (lf 9663905808) (lf 2617319431) (lf 2617319431)) (node (lf 3288637453) (lf 950352989393338382) (lf 3288637453) (lf 3288637453)) (node (lf 44535388905489) (lf 97867272699952) (lf 44535388905489) (lf 44535388905489)) (lf 62129856716849)) (node (node (lf 9961593097067841052682) (lf 864777994168942620) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702322458773) (lf 122608700391472) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 1153035865225297962) (lf 1777815) (lf 1777815)) (lf 140754267570412)) (node (node (lf 99516071190675) (lf 113260301500446) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200551866527) (lf 7674512144379207122956) (lf 140200551866527) (lf 140200551866527)) (lf 778319) (lf 3162407)) (node (node (lf 8191210140627843104918) (lf 7822347334334842257472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769480) (lf 9003074034455920082956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638257831) (lf 3277173))) (node (node (node (lf 79791760533807327459983364) (lf 105562780467216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583335) (lf 14161281072) (lf 16040583335) (lf 16040583335)) (node (lf 114912858284177) (lf 1153012775078117412) (lf 114912858284177) (lf 114912858284177)) (lf 141303419314385)) (node (node (lf 113810124955783) (lf 1144013269854748700) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953542169) (lf 140752455139384) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 1044939574134423600) (lf 6510288921) (lf 6510288921)) (lf 9445881521099197104318)) (node (node (lf 10268893331) (lf 7600923348458071916596) (lf 10268893331) (lf 10268893331)) (node (lf 140750441873568) (lf 7010501415318493364236) (lf 140750441873568) (lf 140750441873568)) (lf 141302345441441) (lf 3522881)) (node (node (lf 1008911880453079192) (lf 8265069196502723313736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 100344827939109294114947084) (lf 140747018207246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638241481) (lf 10939990040)))) (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 131956428636256) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898083468) (lf 140747420860436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726093)) (node (node (lf 9597722763) (lf 7379508360984463310872) (lf 9597722763) (lf 9597722763)) (node (lf 1089970077883973778) (lf 1062965521542905892) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728707) (lf 1153019372147982372) (lf 1728707) (lf 1728707)) (lf 16443547861)) (node (node (lf 88520417992845) (lf 14227767324) (lf 88520417992845) (lf 88520417992845)) (node (lf 1126004372998013082) (lf 7674584199774221926408) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810643) (lf 9002839868166017318962) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 7969822190145161576596) (lf 9371810782835944980538) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670170696942895236) (lf 1153014972490792972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1925283) (lf 3424597))) (node (node (node (lf 9463472261) (lf 1008922877850550356) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 950357387305697292) (lf 15772115115) (lf 15772115115)) (node (lf 44535523156041) (lf 765703206855852070) (lf 44535523156041) (lf 44535523156041)) (lf 17114718443)) (node (node (lf 81000833945388945089052676) (lf 8265042148516679974936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852171301) (lf 1044951123436044330) (lf 7852171301) (lf 7852171301)) (node (lf 729159) (lf 828755793683021866) (lf 729159) (lf 729159)) (lf 17114816747)) (node (node (lf 10403094675) (lf 9371783745845017919518) (lf 10403094675) (lf 10403094675)) (node (lf 4228341791) (lf 9002947931467330224136) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 1153049061915164752) (lf 6510321741) (lf 6510321741)) (lf 3490073)) (node (node (lf 12550627467) (lf 139650460008506) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 9002839847275296391180) (lf 57729259970569) (lf 57729259970569)) (lf 16443547845) (lf 3211625))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (node (lf 7315267597) (lf 116009215361044) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192777) (lf 127554087092272) (lf 62128917192777) (lf 62128917192777)) (lf 62129454063665)) (node (node (lf 9731956875) (lf 954849988058529820) (lf 9731956875) (lf 9731956875)) (node (lf 1098977826827436180) (lf 129756532932656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 1153052357899960362) (lf 1827015) (lf 1827015)) (lf 140753864851676)) (node (node (lf 117108257235077) (lf 9371900839435329765406) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592313) (lf 765699906978791436) (lf 4362592313) (lf 4362592313)) (lf 1827023) (lf 3326247)) (node (node (lf 88521357598865) (lf 9371873836529263165504) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893214411) (lf 666610813397794830) (lf 13893214411) (lf 13893214411)) (lf 16577781927) (lf 3187075))) (node (node (node (lf 9731907719) (lf 8265069165716397735952) (lf 9731907719) (lf 9731907719)) (node (lf 130853293572238) (lf 122608298491966) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085556937) (lf 7674611236765148987428) (lf 123709085556937) (lf 123709085556937)) (lf 1153054011731804368)) (node (node (lf 1187857) (lf 1008908577555300380) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 5239505895649074839560) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 936856480001851440) (lf 14564368537) (lf 14564368537)) (lf 17249067233)) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 8781388846397831544844) (lf 1630403) (lf 1630403)) (lf 9445746397716005191840) (lf 3260741)) (node (node (lf 303139) (lf 131954818023496) (lf 303139) (lf 303139)) (node (lf 114912724082829) (lf 801728704534691860) (lf 114912724082829) (lf 114912724082829)) (lf 8255299691) (lf 107214866432028)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (node (lf 15637880999) (lf 116007603929096) (lf 15637880999) (lf 15637880999)) (node (lf 100948774286038799349235726) (lf 9002839851673342902292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906676941)) (node (node (lf 10403045515) (lf 98966247473176) (lf 10403045515) (lf 10403045515)) (node (lf 3825639475) (lf 950352991003951142) (lf 3825639475) (lf 3825639475)) (node (lf 64327135043605) (lf 1153025969217847332) (lf 64327135043605) (lf 64327135043605)) (lf 1103514964915290292)) (node (node (lf 88520417976457) (lf 16107044892) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362559517) (lf 765686706665242632) (lf 4362559517) (lf 4362559517)) (node (lf 1827019) (lf 8707908139066776682552) (lf 1827019) (lf 1827019)) (lf 3211535)) (node (node (lf 1269787) (lf 8855337977568157040698) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 882782497342357516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852597349) (lf 3424599))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (node (lf 401451) (lf 950367282910494732) (lf 401451) (lf 401451)) (node (lf 53331750412361) (lf 801734202898137130) (lf 53331750412361) (lf 53331750412361)) (lf 17114718415)) (node (node (lf 918813498284261508) (lf 8265096191712208519192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 140751649718314) (lf 101716973740181) (lf 101716973740181)) (node (lf 974919) (lf 1062942977795948586) (lf 974919) (lf 974919)) (lf 17249034485)) (node (node (lf 7748434236364146507923) (lf 7822284265248361283614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575611) (lf 8707502790911056789516) (lf 12953575611) (lf 12953575611)) (node (lf 6241755165) (lf 8781713156148537688168) (lf 6241755165) (lf 6241755165)) (lf 3522845)) (node (node (lf 1302559) (lf 8265042170506912530496) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 8707745985290935238668) (lf 128107132035269) (lf 128107132035269)) (lf 7449944167) (lf 3309935))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (node (lf 892941) (lf 122605479002132) (lf 892941) (lf 892941)) (node (lf 101553901283135817486237712) (lf 17181179952) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192107241)) (node (node (lf 113809185431687) (lf 837768490630152220) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228325415) (lf 134155384815664) (lf 4228325415) (lf 4228325415)) (node (lf 1630359) (lf 140749434142768) (lf 1630359) (lf 1630359)) (lf 14093884496544365527102)) (node (node (lf 954846693886673028) (lf 139648580960286) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691389089) (lf 1044923083876270092) (lf 106115691389089) (lf 106115691389089)) (lf 12986944728738600517712) (lf 3424567)) (node (node (lf 123705863954577) (lf 8855446067257749012544) (lf 123705863954577) (lf 123705863954577)) (node (lf 8634004080183119200394) (lf 1062937482520002574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1621357445551800420) (lf 3383707))) (node (node (node (lf 13490004103) (lf 9371954874934276915216) (lf 13490004103) (lf 13490004103)) (node (lf 7583834161) (lf 129756533358700) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556881) (lf 1153014974101405732) (lf 123709085556881) (lf 123709085556881)) (lf 16577896691)) (node (node (lf 26939175854089) (lf 1008911876090232860) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341811) (lf 7674476113383164837896) (lf 4228341811) (lf 4228341811)) (node (lf 1008925627771322520) (lf 1062963868517138480) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 17248952545)) (node (node (lf 10330428896601853558792) (lf 112162266251316) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681079912863791333380) (lf 8707610877302113878028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 876647) (lf 3375437)) (node (node (lf 1368227) (lf 8855446073854818779212) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 738671705970737172) (lf 130306155323589) (lf 130306155323589)) (lf 15906726059) (lf 1597468))))) (node (node (node (node (node (lf 90117) (lf 13087522846) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 139651802185806) (lf 15369412773) (lf 15369412773)) (node (lf 130306960629957) (lf 1153011674492731412) (lf 130306960629957) (lf 130306960629957)) (lf 15772246187)) (node (node (lf 10268844169) (lf 1008889885857382424) (lf 10268844169) (lf 10268844169)) (node (lf 3959857203) (lf 950352990869733412) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353681) (lf 1044925280483147812) (lf 132506252353681) (lf 132506252353681)) (lf 9224480056519836713138)) (node (node (lf 44533509398541) (lf 13422362652) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015911211163) (lf 1152999579059339272) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007699) (lf 1071984262045827120) (lf 1007699) (lf 1007699)) (lf 3187075)) (node (node (lf 10330573028832560971784) (lf 9371900851529957670964) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 112713432342661) (lf 7010528436916257636364) (lf 112713432342661) (lf 112713432342661)) (lf 1876131) (lf 3359055))) (node (node (node (lf 1089541) (lf 954873085252239432) (lf 1089541) (lf 1089541)) (node (lf 101166211170440) (lf 950349690724188172) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813078204559) (lf 90170691289124) (lf 113813078204559) (lf 113813078204559)) (lf 13503584177088541573198)) (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 950357389318963242) (lf 7852171315) (lf 7852171315)) (node (lf 134704470204565) (lf 1153051257985663012) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 936828446616682632) (lf 7822230222052832739358) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 532509) (lf 7674647250169005228040) (lf 532509) (lf 532509)) (node (lf 1728667) (lf 1153049060707205182) (lf 1728667) (lf 1728667)) (lf 3457297)) (node (node (lf 2080595987) (lf 8855392020763685584954) (lf 2080595987) (lf 2080595987)) (node (lf 13893165191) (lf 1098955282677366796) (lf 13893165191) (lf 13893165191)) (lf 15906709733) (lf 3375457))) (node (node (node (lf 13221798021) (lf 918813493921284112) (lf 13221798021) (lf 13221798021)) (node (lf 352269) (lf 1099000914021089292) (lf 352269) (lf 352269)) (node (lf 62127843434513) (lf 1062942981286101034) (lf 62127843434513) (lf 62127843434513)) (lf 62129856946225)) (node (node (lf 1171471) (lf 131951596797976) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 116011227922480) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827033) (lf 8707718980185845383210) (lf 1827033) (lf 1827033)) (lf 17248919773)) (node (node (lf 46732801187861) (lf 7822338308443889827870) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117023) (lf 666609713886167052) (lf 140200686117023) (lf 140200686117023)) (lf 1810645) (lf 3490079)) (node (node (lf 88521357615247) (lf 8855355995265201438784) (lf 88521357615247) (lf 88521357615247)) (node (lf 7969930299079227113608) (lf 1153035863212032012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040927463) (lf 3506545))) (node (node (node (lf 13745036271621) (lf 7600923328666862616592) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040583339) (lf 122606687879206) (lf 16040583339) (lf 16040583339)) (node (lf 114912858316945) (lf 1071984265401319528) (lf 114912858316945) (lf 114912858316945)) (lf 141303419347177)) (node (node (lf 113810124955787) (lf 1008905279020367900) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543157) (lf 1004417078461595704) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1071957873766367280) (lf 5973385289) (lf 5973385289)) (lf 141304358887615)) (node (node (lf 2080579607) (lf 9371783757939645825076) (lf 2080579607) (lf 2080579607)) (node (lf 140750441922744) (lf 738667307924226060) (lf 140750441922744) (lf 140750441922744)) (lf 123709890896033) (lf 3375425)) (node (node (lf 123708011454609) (lf 7600977402648716738632) (lf 123708011454609) (lf 123708011454609)) (node (lf 100344827939109294114947140) (lf 936826793187737614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638257865) (lf 864780748316999696)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (node (lf 1368199) (lf 131955623329876) (lf 1368199) (lf 1368199)) (node (lf 8117504253868195217548) (lf 828743699055116308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13429734148749317144652)) (node (node (lf 7379382255801213173892) (lf 86871619387416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133602810945683) (lf 122606552743972) (lf 133602810945683) (lf 133602810945683)) (node (lf 8855446076609772716176) (lf 140748494602276) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1675403389523623988)) (node (node (lf 10035389090457605750792) (lf 13825064988) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 855786745484361882) (lf 1071944681372106760) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 140753326932016) (lf 1007643) (lf 1007643)) (lf 3326211)) (node (node (lf 101715631349897) (lf 139650057355316) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747289221) (lf 8707628891700623392780) (lf 117111747289221) (lf 117111747289221)) (lf 1892515) (lf 3293521))) (node (node (node (lf 1409392645) (lf 13826023502) (lf 1409392645) (lf 1409392645)) (node (lf 127555698213000) (lf 1004396184787566604) (lf 127555698213000) (lf 127555698213000)) (node (lf 8781650092566125265038) (lf 1062939682751217700) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194343)) (node (node (lf 5167521805) (lf 7822284261949826400280) (lf 5167521805) (lf 5167521805)) (node (lf 7852204085) (lf 950367284923760682) (lf 7852204085) (lf 7852204085)) (node (lf 9002984002601856041108) (lf 1062940778772693030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056427)) (node (node (lf 1204243) (lf 7822257243650597011486) (lf 1204243) (lf 1204243)) (node (lf 4362592287) (lf 8560226073697495678984) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 8707908152260916215888) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375385)) (node (node (lf 10671579275) (lf 123157785346106) (lf 10671579275) (lf 10671579275)) (node (lf 40136939708425) (lf 1153019370537369612) (lf 40136939708425) (lf 40136939708425)) (lf 16443613413) (lf 3490145))) (node (node (node (lf 1543626759) (lf 1143993478645252112) (lf 1543626759) (lf 1543626759)) (node (lf 7315267621) (lf 116008006582286) (lf 7315267621) (lf 7315267621)) (node (lf 62128917192781) (lf 101165807632432) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761)) (node (node (lf 9961593097067841052678) (lf 900806791724777500) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 828761849185206420) (lf 116012436029488) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728711) (lf 1153049059365027882) (lf 1728711) (lf 1728711)) (lf 140754267570396)) (node (node (lf 117108257235091) (lf 8265096195010743402526) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325151) (lf 8707529812508821061644) (lf 17114325151) (lf 17114325151)) (lf 1040479) (lf 3211559)) (node (node (lf 8191210140627843104910) (lf 8265069192104676802624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443753096) (lf 1153051256375050252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577847527) (lf 3309941))) (node (node (node (lf 9740205138888510980100) (lf 8265042144118633463824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583311) (lf 14966587440) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353743) (lf 765702099828031524) (lf 132506252353743) (lf 132506252353743)) (lf 1153054011731837160)) (node (node (lf 13892706439) (lf 864793387331960860) (lf 13892706439) (lf 13892706439)) (node (lf 1405158271937314840) (lf 1062972120357503038) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5973286937) (lf 1062953972912341040) (lf 5973286937) (lf 5973286937)) (lf 9445881518900173848766)) (node (node (lf 10671562903) (lf 7822284277342989189172) (lf 10671562903) (lf 10671562903)) (node (lf 565315) (lf 7674584201973245181964) (lf 565315) (lf 565315)) (lf 141302345375905) (lf 3547567)) (node (node (lf 1008911880453079184) (lf 8855365006862502707272) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939109294114897932) (lf 8781587005880947834894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175145161) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 139654083887216) (lf 12416508069) (lf 12416508069)) (node (lf 61028331806735) (lf 6789203541226405904404) (lf 61028331806735) (lf 61028331806735)) (lf 16175177957)) (node (node (lf 10403029131) (lf 7527082313574408159256) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 1062972118612672548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990867) (lf 8707691955289546227748) (lf 1990867) (lf 1990867)) (lf 16443547829)) (node (node (lf 114908697059469) (lf 1144030862041055260) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126002723126591642) (lf 8707601867903835865096) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 1153055656971763762) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 7969822186296669536392) (lf 7600959380553625829434) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670172895966150788) (lf 801717702841729036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1990851) (lf 3473749))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 950360685840629772) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412365) (lf 91270202916902) (lf 53331750412365) (lf 53331750412365)) (lf 16040943823)) (node (node (lf 112709673787531) (lf 8265060162915189489688) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852171285) (lf 1062965521945559082) (lf 7852171285) (lf 7852171285)) (node (lf 974937) (lf 855777391849898026) (lf 974937) (lf 974937)) (lf 17114816699)) (node (node (lf 12013707411) (lf 7379562407478526738462) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 720654015100207116) (lf 8523341883) (lf 8523341883)) (node (lf 6510321693) (lf 8781713142954398154832) (lf 6510321693) (lf 6510321693)) (lf 3522841)) (node (node (lf 837756402512576650) (lf 7527172407557188288576) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99135754527527676485877828) (lf 1153022669072302092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443547813) (lf 3195245))) (node (node (node (lf 10134560903) (lf 7084360451406527102992) (lf 10134560903) (lf 10134560903)) (node (lf 303117) (lf 122606285127700) (lf 303117) (lf 303117)) (node (lf 53331750363153) (lf 129753110380592) (lf 53331750363153) (lf 53331750363153)) (lf 13577312605488510795824)) (node (node (lf 113809185431691) (lf 1008893184392282140) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098979476296204436) (lf 129757338239024) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023647) (lf 828760191729549360) (lf 2023647) (lf 2023647)) (lf 2089087)) (node (node (lf 117110136316053) (lf 123155906297886) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592305) (lf 87970325856268) (lf 4362592305) (lf 4362592305)) (lf 2089183) (lf 3178801)) (node (node (lf 106113677910169) (lf 8855392024062220468288) (lf 106113677910169) (lf 106113677910169)) (node (lf 15772262603) (lf 87970460073998) (lf 15772262603) (lf 15772262603)) (lf 15503777959) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 113259361976336) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782286) (lf 116011631378500) (lf 130854635782286) (lf 130854635782286)) (node (lf 132505178579145) (lf 8560054952304818077732) (lf 132505178579145) (lf 132505178579145)) (lf 1153054011597586640)) (node (node (lf 9346855575561) (lf 12482723868) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526425) (lf 720652915320127496) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 1062957271447273520) (lf 15101272265) (lf 15101272265)) (lf 17249067201)) (node (node (lf 711652314142883974) (lf 7600959377255090946100) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1663171) (lf 1153011673955860492) (lf 1663171) (lf 1663171)) (lf 9445746397716005126304) (lf 3342661)) (node (node (lf 319523) (lf 8265069198701746569292) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 936836693356052500) (lf 130305886871749) (lf 130305886871749)) (lf 16040960235) (lf 107215269134364)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 950340894631034892) (lf 12416491657) (lf 12416491657)) (node (lf 100949364644900102929465358) (lf 1153025968144105492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1080994218402152652)) (node (node (lf 11476787339) (lf 7379535382582227583000) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 116009617195046) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 8707745998485074772004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1040503)) (node (node (lf 114908697043081) (lf 17046683676) (lf 114908697043081) (lf 114908697043081)) (node (lf 483381) (lf 7674611221371986198536) (lf 483381) (lf 483381)) (node (lf 2056415) (lf 8560226103384309628990) (lf 2056415) (lf 2056415)) (lf 3293455)) (node (node (lf 2080612379) (lf 109963645616186) (lf 2080612379) (lf 2080612379)) (node (lf 13893181639) (lf 936825693676109836) (lf 13893181639) (lf 13893181639)) (lf 7047258181) (lf 3490135))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (node (lf 3288686605) (lf 1004410478438940684) (lf 3288686605) (lf 3288686605)) (node (lf 62127843434569) (lf 828755800662409258) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017742)) (node (node (lf 918813498284261508) (lf 8855392002071987912728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 140752455024682) (lf 134702591025331) (lf 134702591025331)) (node (lf 581655) (lf 1071950177184907306) (lf 581655) (lf 581655)) (lf 17249034477)) (node (node (lf 1220629) (lf 8265006123018195828766) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 1152999579327774732) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 1153051262549065832) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 8855337980866691924032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455598217) (lf 1153029266142167052) (lf 114912455598217) (lf 114912455598217)) (lf 7047274535) (lf 3342703))) (node (node (node (lf 13356032135) (lf 8264979093723850162192) (lf 13356032135) (lf 13356032135)) (node (lf 12819194023) (lf 1062965520469164052) (lf 12819194023) (lf 12819194023)) (node (lf 101553901350691461298487312) (lf 1098976176351641650) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 141303419363565)) (node (node (lf 10671497359) (lf 864790088797028380) (lf 10671497359) (lf 10671497359)) (node (lf 4228276263) (lf 17181597744) (lf 4228276263) (lf 4228276263)) (node (lf 2023575) (lf 855785088431358000) (lf 2023575) (lf 2023575)) (lf 14093884494345342271550)) (node (node (lf 954862087250813074) (lf 7084387492795500675124) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 141300197744825) (lf 1062937482385784844) (lf 141300197744825) (lf 141300197744825)) (lf 12986944728738600517712) (lf 3506487)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679437) (lf 1071944681774759950) (lf 1679437) (lf 1679437)) (lf 13282160193960349040712) (lf 3441023))) (node (node (node (lf 84122371432581) (lf 131951059927056) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703057) (lf 129757338665068) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579089) (lf 828752495148138532) (lf 132505178579089) (lf 132505178579089)) (lf 16443662515)) (node (node (lf 44531361898505) (lf 12885426204) (lf 44531361898505) (lf 44531361898505)) (node (lf 3959840811) (lf 8707493781512778776584) (lf 3959840811) (lf 3959840811)) (node (lf 778333) (lf 1071971067906097200) (lf 778333) (lf 778333)) (lf 17248952513)) (node (node (lf 10330573011789929414664) (lf 8265069185507607035956) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115941660810297348) (lf 1153012773467504652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892581) (lf 3391821)) (node (node (lf 1400995) (lf 139651667968076) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 6567779561946705330196) (lf 114912724033677) (lf 114912724033677)) (lf 16846282987) (lf 139651063988252))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837768497676632116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 8855446078252865290324) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 765693303735009300) (lf 130305886822541) (lf 130305886822541)) (lf 9224444023324234301610)) (node (node (lf 110511187435657) (lf 10200776728) (lf 110511187435657) (lf 110511187435657)) (node (lf 92487031319405306755432466) (lf 1004396186398179364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8855446076609906966728) (lf 1062939679261065252) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2007157)) (node (node (lf 44533509398537) (lf 1144024264971190300) (lf 44533509398537) (lf 44533509398537)) (node (lf 138001528610987) (lf 7674512142180183867400) (lf 138001528610987) (lf 138001528610987)) (node (lf 679963) (lf 140753058463792) (lf 679963) (lf 679963)) (lf 3195139)) (node (node (lf 88520954912905) (lf 123157382692916) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377215173) (lf 7231889365801174908940) (lf 125908377215173) (lf 125908377215173)) (lf 1925351) (lf 3457359))) (node (node (node (lf 872488965) (lf 13423370312) (lf 872488965) (lf 872488965)) (node (lf 127555698213028) (lf 1004392886252634124) (lf 127555698213028) (lf 127555698213028)) (node (lf 8781650092566125297862) (lf 801730904363253796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13503584177088541540430)) (node (node (lf 42332338626571) (lf 7379562404179991855128) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412501) (lf 950360687853895722) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 1153052357497307172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833403)) (node (node (lf 936836693155233932) (lf 8264952079822667284510) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 434205) (lf 7674674271766769500168) (lf 434205) (lf 434205)) (node (lf 2056395) (lf 8781713133058793504830) (lf 2056395) (lf 2056395)) (lf 3522833)) (node (node (lf 2080595979) (lf 116560715481146) (lf 2080595979) (lf 2080595979)) (node (lf 8486430125394151096454) (lf 140746883989516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443580645) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 927820693310242832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 892971) (lf 140751649472524) (lf 892971) (lf 892971)) (node (lf 53331750395977) (lf 1071950180540858410) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913489)) (node (node (lf 43432789811215) (lf 139648178307096) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025317) (lf 122608297689136) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 8707746001783609655338) (lf 1777863) (lf 1777863)) (lf 16443613405)) (node (node (lf 83418980840616371454885892) (lf 112160789856286) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819325087) (lf 6567707499954620760076) (lf 12819325087) (lf 12819325087)) (lf 1810637) (lf 3522847)) (node (node (lf 105014166282395) (lf 112163071557696) (lf 105014166282395) (lf 105014166282395)) (node (lf 8560226109437932765320) (lf 1153049057351761932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577798375) (lf 3178869))) (node (node (node (lf 40133852274697) (lf 8265006115321614434320) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040419471) (lf 116009886548010) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 1071986464424575084) (lf 123709085573321) (lf 123709085573321)) (lf 132507057856721)) (node (node (lf 13892706443) (lf 1080962874132037660) (lf 13892706443) (lf 13892706443)) (node (lf 3825639449) (lf 1062965522885083192) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 140749836845104) (lf 5973385241) (lf 5973385241)) (lf 9445881521099734106334)) (node (node (lf 204823) (lf 7379562419573154644020) (lf 204823) (lf 204823)) (node (lf 140750441922720) (lf 6567779557548658819084) (lf 140750441922720) (lf 140750441922720)) (lf 141302345474209) (lf 3440961)) (node (node (lf 864779649745617040) (lf 8265060189303468556360) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 100344237589254090412032012) (lf 1062927584633159694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132506789388489) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 1892519) (lf 9372026969911710318676) (lf 1892519) (lf 1892519)) (node (lf 8707854109071898132620) (lf 936830091722620948) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175177963)) (node (node (lf 1006739467) (lf 6862999526919656341528) (lf 1006739467) (lf 1006739467)) (node (lf 837768498751226002) (lf 1004407181514620964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 696403) (lf 6789203550022498926628) (lf 696403) (lf 696403)) (lf 16443662549)) (node (node (lf 10035389090457605734408) (lf 1144027563506122780) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1126004372998078634) (lf 6272631650169745866760) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 140753461166128) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 8265006138411358617658) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412670172896167502018) (lf 8781415867995595816972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990891) (lf 3375445))) (node (node (node (lf 4630683653) (lf 1144027568137027662) (lf 4630683653) (lf 4630683653)) (node (lf 127555698196616) (lf 116007872364556) (lf 127555698196616) (lf 127555698196616)) (node (lf 8781650092016033906830) (lf 1098968479770247204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114734831)) (node (node (lf 5167489029) (lf 8855301930079440338968) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864341) (lf 950373881993625642) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 140748628820006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056379)) (node (node (lf 3422724115) (lf 8264979101420431556638) (lf 3422724115) (lf 3422724115)) (node (lf 8523358271) (lf 8707800026287440527368) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 8781695128555888640080) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 12550660251) (lf 9371954898024021098554) (lf 12550660251) (lf 12550660251)) (node (lf 57729796874309) (lf 7010591487311040937996) (lf 57729796874309) (lf 57729796874309)) (lf 15906676933) (lf 3514795))) (node (node (node (lf 2617368583) (lf 7084261372214724771856) (lf 2617368583) (lf 2617368583)) (node (lf 401421) (lf 122605076348942) (lf 401421) (lf 401421)) (node (lf 53331750395921) (lf 107762877497392) (lf 53331750395921) (lf 53331750395921)) (lf 62129722695729)) (node (node (lf 9961593097067773902854) (lf 918821190502694940) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098979476296319140) (lf 122609505796144) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023635) (lf 9003074050948594499626) (lf 2023635) (lf 2023635)) (lf 140754267504860)) (node (node (lf 117110136283283) (lf 8855392005370522796062) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019871287689374) (lf 9002677717688710758412) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 778271) (lf 3260711)) (node (node (lf 8191210140627843072142) (lf 8855365002464456196160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663051) (lf 1153052355886694412) (lf 1663051) (lf 1663051)) (lf 16040911047) (lf 3342709))) (node (node (node (lf 9740205143286557491204) (lf 109960827043856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 104465014505614) (lf 122607493185586) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085573265) (lf 6567806592340562624548) (lf 123709085573265) (lf 123709085573265)) (lf 1085498367919587536)) (node (node (lf 13892837519) (lf 927843783054671900) (lf 13892837519) (lf 13892837519)) (node (lf 12953526453) (lf 1071972723750453328) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 1071961172301299760) (lf 15101272277) (lf 15101272277)) (lf 9408965512754617893054)) (node (node (lf 10268893319) (lf 8265006135112823734324) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 8560027917512914272268) (lf 581699) (lf 581699)) (lf 9445746397716005191888) (lf 3178821)) (node (node (lf 8265006124671624741008) (lf 116561655005256) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912724082885) (lf 738678309751390228) (lf 114912724082885) (lf 114912724082885)) (lf 1080992019110461640) (lf 98966985670684)))) (node (node (node (node (lf 1597575) (lf 954870336271843392) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 950352988990685192) (lf 11208532105) (lf 11208532105)) (node (lf 61028197523471) (lf 9002812830075578630164) (lf 61028197523471) (lf 61028197523471)) (lf 132507057823949)) (node (node (lf 11476770955) (lf 7822230218754297856024) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 140751649669156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 9002839860469435924516) (lf 1728659) (lf 1728659)) (lf 16443416757)) (node (node (lf 88520417992841) (lf 15033171996) (lf 88520417992841) (lf 88520417992841)) (node (lf 9224227823600260169882) (lf 1153011673687425032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 8560226100085774745656) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 7969822190145161576584) (lf 7822320309438543102010) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630279) (lf 828739301008605196) (lf 1630279) (lf 1630279)) (lf 1597603) (lf 3539285))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578863022218) (lf 950363984375562252) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 1062940782262845478) (lf 62127843434573) (lf 62127843434573)) (lf 17114718439)) (node (node (lf 112709673787525) (lf 7822347312344609701912) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 1071979318270083114) (lf 64324987297813) (lf 64324987297813)) (node (lf 729111) (lf 882798990016774186) (lf 729111) (lf 729111)) (lf 16846315707)) (node (node (lf 10403111059) (lf 7527136360068471586846) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705567) (lf 639588116121894924) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1153051260938453072) (lf 6241820749) (lf 6241820749)) (lf 3391773)) (node (node (lf 1946329101) (lf 7600959383852160712768) (lf 1946329101) (lf 1946329101)) (node (lf 128107132035271) (lf 7674701295563557027852) (lf 128107132035271) (lf 128107132035271)) (lf 15369543845) (lf 3211631))) (node (node (node (lf 11208302727) (lf 7527082309176361648144) (lf 11208302727) (lf 11208302727)) (node (lf 892965) (lf 950352989795991572) (lf 892965) (lf 892965)) (node (lf 62127843385361) (lf 130852622024752) (lf 62127843385361) (lf 62127843385361)) (lf 13577312605488242360368)) (node (node (lf 87420906365063) (lf 1080950779503951900) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228325427) (lf 130856849883184) (lf 4228325427) (lf 4228325427)) (node (lf 1826967) (lf 1062947375842476080) (lf 1826967) (lf 1826967)) (lf 14093884496544902529118)) (node (node (lf 117110136283269) (lf 9371954882630858309662) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543153) (lf 882793497290637324) (lf 4362543153) (lf 4362543153)) (lf 1826975) (lf 3162419)) (node (node (lf 123705863954585) (lf 116561118134336) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758980235) (lf 855771899660582926) (lf 13758980235) (lf 13758980235)) (lf 9076870068535266164902) (lf 3416479))) (node (node (node (lf 10268778631) (lf 116557896908816) (lf 10268778631) (lf 10268778631)) (node (lf 130854635749518) (lf 122608701145156) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912724066449) (lf 8707628904894762926116) (lf 114912724066449) (lf 114912724066449)) (lf 1990771)) (node (node (lf 26939175854093) (lf 1144016568389681180) (lf 26939175854093) (lf 26939175854093)) (node (lf 105565532881048) (lf 6272523563778688778248) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101272217) (lf 140750642249776) (lf 15101272217) (lf 15101272217)) (lf 141304358904001)) (node (node (lf 1253401) (lf 8265042163909842763828) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 6272640659568023879692) (lf 1613893) (lf 1613893)) (lf 9445746397715736690848) (lf 3342663)) (node (node (lf 417827) (lf 8855365009061525962828) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 1071944682177413140) (lf 112713566560397) (lf 112713566560397)) (lf 16846266603) (lf 113254932439068)))) (node (node (node (node (lf 1335443) (lf 1144021520621748288) (lf 1335443) (lf 1335443)) (node (lf 15637880997) (lf 1004384090159480844) (lf 15637880997) (lf 15637880997)) (node (lf 100949364644900102929432590) (lf 7674728321559367811092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 11476885643) (lf 7527109335172172431384) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 1062965521677123622) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 8707800041680603316260) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783987)) (node (node (lf 114909770817677) (lf 6862999530218191224862) (lf 114909770817677) (lf 114909770817677)) (node (lf 3959857181) (lf 936823494652854280) (lf 3959857181) (lf 3959857181)) (node (lf 1826971) (lf 8707800055974254477374) (lf 1826971) (lf 1826971)) (lf 3326223)) (node (node (lf 1946378259) (lf 8265069188806141919290) (lf 1946378259) (lf 1946378259)) (node (lf 15503794375) (lf 1044912086343614476) (lf 15503794375) (lf 15503794375)) (lf 7315693637) (lf 3539287))) (node (node (node (lf 13221601413) (lf 711647907975233552) (lf 13221601413) (lf 13221601413)) (node (lf 7315267627) (lf 1004417075508805644) (lf 7315267627) (lf 7315267627)) (node (lf 44535523123217) (lf 882798996190953514) (lf 44535523123217) (lf 44535523123217)) (lf 1974385)) (node (node (lf 112159850864778) (lf 116558433779736) (lf 112159850864778) (lf 112159850864778)) (node (lf 99517816152213) (lf 116010422517808) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 1098971775351783466) (lf 974871) (lf 974871)) (lf 16846332141)) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117051) (lf 720657313635139596) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 1153052362060709992) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 10551960982613777399830) (lf 109964048269376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668971721) (lf 8707800028486463782924) (lf 128107668971721) (lf 128107668971721)) (lf 7986864231) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 102264245534736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 1098994317488193556) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 1044939577892864062) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107217)) (node (node (lf 113810124972175) (lf 900818886352863260) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570687510) (lf 17181696048) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 9076798002143725928598) (lf 936849882931986480) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 115457101795695841518534718)) (node (node (lf 954862087049461892) (lf 7822257255745224917044) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 141300197744801) (lf 1098966279404814348) (lf 141300197744801) (lf 141300197744801)) (lf 1585320401457348696) (lf 3277113)) (node (node (lf 106113677861009) (lf 9371954901322555981888) (lf 106113677861009) (lf 106113677861009)) (node (lf 59928820162629) (lf 140748226936846) (lf 59928820162629) (lf 59928820162629)) (lf 1621353597059760200) (lf 3473791))) (node (node (node (lf 9731907717) (lf 139647641436176) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446929) (lf 134154579869812) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 855774093315014692) (lf 132506252353737) (lf 132506252353737)) (lf 16846348531)) (node (node (lf 44533509398543) (lf 1144019866924613660) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015911276715) (lf 1152998479547695112) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 1098992666072973360) (lf 761931) (lf 761931)) (lf 17248821441)) (node (node (lf 10330573028832560988180) (lf 113261777895476) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115943859833552900) (lf 765688905688498188) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925349) (lf 3457357)) (node (node (lf 1466531) (lf 116562057658446) (lf 1466531) (lf 1466531)) (node (lf 130306960662733) (lf 6789140490831622602772) (lf 130306960662733) (lf 130306960662733)) (lf 16040943819) (lf 878307491057238046))))) (node (node (node (node (node (lf 1106053) (lf 878304193998700596) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 8707628896098669903892) (lf 130306960629901) (lf 130306960629901)) (lf 1941613)) (node (node (lf 13490069641) (lf 7084261376612771282968) (lf 13490069641) (lf 13490069641)) (node (lf 102816485367955) (lf 90165523906596) (lf 102816485367955) (lf 102816485367955)) (node (lf 8855446076609906966672) (lf 1071946878650023972) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1675403390463279156)) (node (node (lf 10035389073414974177288) (lf 13690830876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816351084699) (lf 765699906710355976) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 1071986461069115440) (lf 1007691) (lf 1007691)) (lf 3219847)) (node (node (lf 101715631349909) (lf 9371954894725486215220) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111478853765) (lf 7674611223571009454092) (lf 117111478853765) (lf 117111478853765)) (lf 1990887) (lf 3539279))) (node (node (node (lf 1409359877) (lf 927853686511222860) (lf 1409359877) (lf 1409359877)) (node (lf 127554490237064) (lf 950350790235832332) (lf 127554490237064) (lf 127554490237064)) (node (lf 8191291231262545068174) (lf 882795697656070180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194347)) (node (node (lf 1946296333) (lf 7527136356769936703512) (lf 1946296333) (lf 1946296333)) (node (lf 3825639461) (lf 950363986388828202) (lf 3825639461) (lf 3825639461)) (node (lf 8117540287063797563540) (lf 1153055656032239652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2089211)) (node (node (lf 936836693155233928) (lf 98966650126366) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1564735) (lf 7674701293364533772296) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1153055657777070142) (lf 1663131) (lf 1663131)) (lf 3277077)) (node (node (lf 3959676955) (lf 9371900854828492554298) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 6789203536828359393292) (lf 1646665) (lf 1646665)) (lf 15638241477) (lf 3440993))) (node (node (node (lf 1006706695) (lf 1008885487810871312) (lf 1006706695) (lf 1006706695)) (node (lf 401445) (lf 140752454778892) (lf 401445) (lf 401445)) (node (lf 62127843418185) (lf 140748898172970) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913457)) (node (node (lf 9961593089371192508422) (lf 810734797835190300) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025301) (lf 116011630624816) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 1153029268155433002) (lf 2023641) (lf 2023641)) (lf 1153058959936815324)) (node (node (lf 83418980840616371656237060) (lf 8265069173412979130398) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 17114325179) (lf 6789068428839538032652) (lf 17114325179) (lf 17114325179)) (lf 794719) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 9371864829330008408128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262138234951729288) (lf 8781713105571002810380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638257863) (lf 3195253))) (node (node (node (lf 9739988966106397196292) (lf 8855301925681393827856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819161231) (lf 122606956314666) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595529) (lf 140753327358060) (lf 132505178595529) (lf 132505178595529)) (lf 141303419347153)) (node (node (lf 10671480967) (lf 12080021532) (lf 10671480967) (lf 10671480967)) (node (lf 4362543129) (lf 1071979319209607224) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 936853181466918960) (lf 6510288969) (lf 6510288969)) (lf 9445881521099733975230)) (node (node (lf 253975) (lf 7527136372163099492404) (lf 253975) (lf 253975)) (node (lf 1153027620231119008) (lf 6789140486433576091660) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 123709622460577) (lf 3506497)) (node (node (lf 1008894837821472912) (lf 8855355999663247949896) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827885064449117683724) (lf 1098956382188994574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175145189) (lf 1144021517400522768)))) (node (node (node (node (lf 1597573) (lf 12482723875) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 139652204838996) (lf 15503515783) (lf 15503515783)) (node (lf 8707854107422429315212) (lf 1062930883168043028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057873101)) (node (node (lf 1812062219) (lf 7084360455804573614104) (lf 1812062219) (lf 1812062219)) (node (lf 1089973376486105250) (lf 1004417077119418404) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1745107) (lf 9002812838871671652388) (lf 1745107) (lf 1745107)) (lf 16443662517)) (node (node (lf 79724190736521) (lf 1080980466318344220) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004372998078618) (lf 738665108900970504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827037) (lf 140753863868464) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 105565599039546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412634141899923931268) (lf 9002776796880513089548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925315) (lf 3391829))) (node (node (node (lf 4630814725) (lf 1008922875703066708) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 122604942131212) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 140748495519780) (lf 1712209) (lf 1712209)) (lf 16175194319)) (node (node (lf 5167620109) (lf 105563317338136) (lf 5167620109) (lf 5167620109)) (node (lf 3557072917) (lf 1004417077522071594) (lf 3557072917) (lf 3557072917)) (node (lf 778329) (lf 801734195516145706) (lf 778329) (lf 778329)) (lf 17114816755)) (node (node (lf 10134659219) (lf 102265185058846) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 8781587002582412951560) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 9003056057440805912656) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 12550627475) (lf 131953878499386) (lf 12550627475) (lf 12550627475)) (node (lf 44535120437257) (lf 8707691942095406694412) (lf 44535120437257) (lf 44535120437257)) (lf 15906676901) (lf 3539297))) (node (node (node (lf 4764852231) (lf 8264852992934283558928) (lf 4764852231) (lf 4764852231)) (node (lf 892977) (lf 1004403881503293454) (lf 892977) (lf 892977)) (node (lf 62127843418129) (lf 114359947362352) (lf 62127843418129) (lf 62127843418129)) (lf 62129722499121)) (node (node (lf 87420906365067) (lf 927828389891653660) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098979476296319124) (lf 127557509644336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728663) (lf 1153051258388316202) (lf 1728663) (lf 1728663)) (lf 137455329968348)) (node (node (lf 99516071190661) (lf 116558836432926) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581121) (lf 738678309214519308) (lf 1581121) (lf 1581121)) (lf 1843423) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 113262583201856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302231115) (lf 1153055654421626892) (lf 5302231115) (lf 5302231115)) (lf 16040911015) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 112159850332176) (lf 84122371432583) (lf 84122371432583)) (node (lf 130854635782310) (lf 122607895838776) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178595473) (lf 6789167521225479897124) (lf 132505178595473) (lf 132505178595473)) (lf 1153054011731837136)) (node (node (lf 7600770206283894702214) (lf 954865381221548060) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115288703129) (lf 1099008065611399276) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368585) (lf 140750239547440) (lf 14564368585) (lf 14564368585)) (lf 17249067249)) (node (node (lf 10671546515) (lf 8855301945472603127860) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 8707601870102859120652) (lf 1614019) (lf 1614019)) (lf 8302034753247350751392) (lf 3195205)) (node (node (lf 1008911880453030032) (lf 8855446071655795523656) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 130306155323595) (lf 87970862727188) (lf 130306155323595) (lf 130306155323595)) (lf 7449976939) (lf 102265520603164)))) (node (node (node (node (lf 1204363) (lf 1008913531800387648) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 74772361117704) (lf 15637733541) (lf 15637733541)) (node (lf 100949364644900102929465414) (lf 1153019371074240532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175177933)) (node (node (lf 13624254603) (lf 8264952076524132401176) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 140752454975524) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8707718976887310499876) (lf 1744981) (lf 1744981)) (lf 134705544077493)) (node (node (lf 114909770817679) (lf 1144037459110920220) (lf 114909770817679) (lf 114909770817679)) (node (lf 532539) (lf 7674593206973476683784) (lf 532539) (lf 532539)) (node (lf 1810587) (lf 8707800052675719594040) (lf 1810587) (lf 1810587)) (lf 3195149)) (node (node (lf 7969822190145161560200) (lf 8265042167208377647162) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5302198343) (lf 855760899175481356) (lf 5302198343) (lf 5302198343)) (lf 8929278100447367282850) (lf 3359063))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (node (lf 3288686629) (lf 1004407179904008204) (lf 3288686629) (lf 3288686629)) (node (lf 44535523155985) (lf 93469226172458) (lf 44535523155985) (lf 44535523155985)) (lf 16040911055)) (node (node (lf 79174300680324) (lf 8265069170114444247064) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740197) (lf 1098994318964588586) (lf 101716973740197) (lf 101716973740197)) (node (lf 680007) (lf 936842186350526506) (lf 680007) (lf 680007)) (lf 16846250171)) (node (node (lf 12013756563) (lf 7600923336363444011038) (lf 12013756563) (lf 12013756563)) (node (lf 8523341855) (lf 7674485122781442850828) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1153052360450097232) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 10478164980977407000588) (lf 7822320312737077985344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595147913) (lf 8707718963693170966540) (lf 128106595147913) (lf 128106595147913)) (lf 1892455) (lf 3285391))) (node (node (node (lf 13355786375) (lf 8264952072126085890064) (lf 13355786375) (lf 13355786375)) (node (lf 7315169293) (lf 116008409235476) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192721) (lf 134151156957232) (lf 62128917192721) (lf 62128917192721)) (lf 13577312604388730732592)) (node (node (lf 9731956871) (lf 10603446300) (lf 9731956871) (lf 9731956871)) (node (lf 3825623079) (lf 134154579509296) (lf 3825623079) (lf 3825623079)) (node (lf 2023623) (lf 1071954575231434800) (lf 2023623) (lf 2023623)) (lf 14093884496544902398014)) (node (node (lf 810731505810817156) (lf 131951999451166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1441187619047669808) (lf 936836692819181580) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1843297) (lf 3359031)) (node (node (lf 106113677910161) (lf 9371900858127027437632) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893197963) (lf 936836692953399310) (lf 13893197963) (lf 13893197963)) (lf 1908841) (lf 3359103))) (node (node (node (lf 110511187370119) (lf 123154966773776) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477585) (lf 127558315409512) (lf 4362477585) (lf 4362477585)) (node (lf 132506252353741) (lf 8781415881189735350308) (lf 132506252353741) (lf 132506252353741)) (lf 7852679219)) (node (node (lf 44531361898509) (lf 954868679756480540) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 630578717843881992) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1044949469739221040) (lf 14564270233) (lf 14564270233)) (lf 141304358772929)) (node (node (lf 31337759285257) (lf 109963242962996) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412161093) (lf 747674507178983436) (lf 46734412161093) (lf 46734412161093)) (lf 843877) (lf 3408201)) (node (node (lf 1351843) (lf 116561923440716) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 140748226986004) (lf 130305886871693) (lf 130305886871693)) (lf 15906726091) (lf 1335324)))) (node (node (node (node (lf 1597587) (lf 918844288233209928) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 116009215295500) (lf 15637717129) (lf 15637717129)) (node (lf 100949364644899552838074382) (lf 8781587009179482718228) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574799)) (node (node (lf 13624500363) (lf 7822257240352062128152) (lf 13624500363) (lf 13624500363)) (node (lf 3557187621) (lf 116009885630506) (lf 3557187621) (lf 3557187621)) (node (lf 102762974726248130400632852) (lf 9002947946860493013028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 114909770817673) (lf 7084360459103108497438) (lf 114909770817673) (lf 114909770817673)) (node (lf 483357) (lf 1062924286098276360) (lf 483357) (lf 483357)) (node (lf 1728715) (lf 8707908142365311565886) (lf 1728715) (lf 1728715)) (lf 3375377)) (node (node (lf 1946378251) (lf 8855364999165921312826) (lf 1946378251) (lf 1946378251)) (node (lf 13490512007) (lf 1062926485121531916) (lf 13490512007) (lf 13490512007)) (lf 7852564549) (lf 3391835))) (node (node (node (lf 11074183301) (lf 810727101253779472) (lf 11074183301) (lf 11074183301)) (node (lf 352293) (lf 1062965519932293132) (lf 352293) (lf 352293)) (node (lf 62128917192783) (lf 936842191719497770) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281)) (node (node (lf 112159649513604) (lf 9371900836136794882072) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702322573477) (lf 116010825220144) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 140748897255466) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17248985325)) (node (node (lf 46731190542357) (lf 9371810767442782191646) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575583) (lf 6051198665889813790732) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 1153052362329145452) (lf 1843421) (lf 1843421)) (lf 3440927)) (node (node (lf 10551960982613777399822) (lf 7600977398250670227520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668906121) (lf 8781587004781436207116) (lf 128107668906121) (lf 128107668906121)) (lf 7449927751) (lf 3457393))) (node (node (node (lf 1122313) (lf 7379562399781945344016) (lf 1122313) (lf 1122313)) (node (lf 16040419495) (lf 116009483894820) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 1071964474192019524) (lf 123709085573325) (lf 123709085573325)) (lf 141303419363561)) (node (node (lf 13892722831) (lf 918833285130780700) (lf 13892722831) (lf 13892722831)) (node (lf 11437512784544167936022) (lf 1062965522482430002) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777753) (lf 1044936275599491120) (lf 1777753) (lf 1777753)) (lf 141304358985975)) (node (node (lf 954862087250813060) (lf 8264979113515059462196) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 141300197695649) (lf 140748226920460) (lf 141300197695649) (lf 141300197695649)) (lf 1585320401457348688) (lf 3326265)) (node (node (lf 123705863905425) (lf 131954281152576) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 738668407435853838) (lf 44535388872717) (lf 44535388872717)) (lf 132506789404873) (lf 3506559))) (node (node (node (lf 10268778629) (lf 810731499300290584) (lf 10268778629) (lf 10268778629)) (node (lf 1369155863667154960) (lf 134155385176180) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 123709085524113) (lf 882795691481890852) (lf 123709085524113) (lf 123709085524113)) (lf 16577880243)) (node (node (lf 26939175837705) (lf 927851479636181020) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015911276699) (lf 720654014831771656) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 140751447654448) (lf 1007709) (lf 1007709)) (lf 141303419248833)) (node (node (lf 84628054252196339615170568) (lf 8265096207105371308084) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 117111747322053) (lf 6567806579146423091212) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3490125)) (node (node (lf 10773348927598900822020) (lf 8855446074954330406990) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121510062301325) (lf 8707601874500905631764) (lf 121510062301325) (lf 121510062301325)) (lf 16040943787) (lf 927848736225869854))))))
set_option maxRecDepth 524288 in
private def p24623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba23dfc7c10f7d39561c284a48e1f123c2a186950e1d38b671687a28eaf1d5c3ec8e538ec60d5a70ec4e51c39054e247854302a5394601a82d29c9f15143664e4d891e054a725c335061b152c1864e4982aa05340104e478a861b3a722c6fb06c5390e1e8852a9c83181c3674e3f8d221a342cb4e3d8a6e04fc71dc1631b6d0c3618681bc9c43154c3798e209c73145428b830e9c6f035c0934da3837a368c1ab4e358a9e1bfc70b406f80f601bc0104e338df60da2718c48d06ee126a717c031017538b63ec87569c5718c471447978fb21e5c25f4e298d3a1a7c2cb4dbb8a1636ea254c4f10951389e2a7847d09e615b23b4c76b0ed138963ee87858f821e12711c61708f61032710c6a70dcd387e34a85430d95387609f817c9c370bbc1b44e19867a0d9270bc4830ae535966b28dde9c271bf47094d558aaa0d246aa4e158de2384e29f857082a7054c2544e11892614aa707cd4500413836237842a9c1714f423b856c9c1301940bd4e078c1a1aac3634e058aaa0cec6aa4e0381be35c26dcc5331b71380606d81ee9bff145c29486ce9bfb05240104b17891e2c5a6fdcdb902c61ebc0de87458ed61d126fcc53d08f215ba6fbc2b119211d663e787589beb14cc2748db902fa37ce3d3872f8f9e1cba6f8c53f1bdf1ab43654ded85461f643ab82dc9bd715541a28d549bd315546f3c3451b3137962a98343039214a43734dc982ca0cc46f2473b9b921cea6f2c4e90a8e069c6b081bc9bc700e40ab8de1802e02fa357c4930d5e1a0a6efc5530d660d243764ddd81ba109a6edc48f0a8212a26ecc48f0951375e1bf84a49bab123c25247ab8f5a1eaa594c5f30cb22ca26e9c1330519374639a872c9ac335840be4dcf8a7e1b2a6e6c61d0ca9372e31886350b2d36be2a58dae9b931f643d14daf8aba1e8c3ec873b0fae36ba6e3c1ab019e071a6dbc4e5091a36da6e2c7a31b871f643eb4dc181e606da6dfc5450c2e1b326dec54b0d360cb436b4dbb8a961a6c19b86d69b7313a42ae478f87360f223bbc78f0faa1dda6dbc49f02fa36d63c787d50e5936be0de84bd0dad36ae1a386e68e871eb43a147358faa1cd2085c05f0215368e39d87d90ec536660b58d54963b153c6cc45d38a820dfc25345d18ba6174426e4b1185b22c441238b1c965f00e405f47318f5a1cc2596c095016d2cae26c83c29653168c30d4b278bf2025411a40c1813a14aa05ec0bd00120302592c15902ea0baa58dc1fd16352c8e35386ca963704cc1608da0962f14ec2544b0583fa0aec33d82908fa302fc3e6c3f7080e14aa3e3c1330eab00e40ab4733873e00821bdc36b09320dea38bc5a3044d1c3638687cc8e0f06c40d780208e0b0ce418547038fa61c5a344c1af061d1766382800485b32c746d78b1d03ee093411c8af9163600ec10282d916620b1415f8b250f8e2c8a16ccb1d049e2cb411c8b1b0bf207dc1268af90076081404a823505ee1f2c5948dab0b3e0b645928213043a0adc1618b17078a2c8c58281f31b4619dc09682850eaa1c0c3e2868885b302542fc87cb1652167c0fb8235007608146d587c716460af417e8b05164e1ccc16c8b170bb21c1c3d845d9963a085c12f8b2b165e16e432385d88f9700ec20280be8f8f0b5416b8b2704b62c5a3a9c7c70fa61ec213fc75304fd1cce24b849916520e4e1b7840507250df61b5859f09320df2387c4ef0951100e20183f30a551c263e887548da31c3c39941458d12051438487ca8d931b2428a86d09b670dbc1c94db186d60df434487c98ee21edc3e44d9d83ee36726cdc1f71b351d263e887489b570a5c58e81f71b5608146d7c5af049e2cb26d6c5f50bee14aa3a9c7490fa21d4a6d5c03b15f2093458e4da983ee16cc33d820500160a426d3c36f008616d41c74da58dc61c026d1c49709322ca4394c36f008616d41c847078e0e1f1c34547098e121ca2208c5450821368633d82929b3f180c04f82349b3b16cc33d8293001608126cdc28d051e002c2bf82049b3314ec276856e9b2f1c7c6cac7d90e75364e2e18d5c9b23170c2f64d8f8b5a1b1a6c6c859113201944bb4d8b809216ec1044d898456088c2d485ec9b0f165c314861a9b0b153c279847f0add360e2a7845f07a2109a68cc5511ad928d651a8a3709b9337e33f81fd052a0bf417f80a08d631ac4328864f1a311ac666f864b19c117ee2fd863a8cfb1374295867d0b2e1ac435046b58d6e1ad42cb45fd9abe073c1e5c1ab00410f161e584c5078917ee2fe85fb0a55360627b81929aff13dc0ca4d7d8f4a35ee3ea878e8f2314dc24e81b70f221f3c39b4d798a6606dc2ad8d778e6a1f543d24d75879e0f926b9c3d7085935c62a8839b07a211742134d6f8a9e11946b6c39b085535ae35986e89ad3153c238853d0ad9359e35686ce9acb09941884d638302358639d87d90e550c3636b81978e861eb43ef418d832e13240c6430b861a14a41854d5f82de06a40e74d5d8b4a17b26adc6110c32165a6acc323062e23c26abc54d0336353a6aac1ad0391354e0b2814102fd3546406880b0b2d353e1958d4a89f70bc40c944af891a12bc27d849e9a9b151c270852f0ab90b8e17182e705ca25c2171c8af05c622626a5c16703793526298844d07c9351e2a3845709d215822acc4e90ab1351604980970a55350e2c8857d007e08126a0c1330521) (q (ReplayFast.packedGroup 6 0x3cc606281ba9ddb069c7764f2f99ea12646084f2d8b5a0e3a795c19b1a953ca60cd81bc9c97059c7254f27818a3afa3ddc7bb07d13c0e78181ba9e4b396432183e89aef35dc2ae4f23812202da790c6b30dd93c7e1cd84249e3b1eac2af4ea78a5e138422283771d4d3c6e06c80209d533aa424f4f19872216b42064f17839e3c5607080e700411ede1cb87b69e2718bc36e4f1184160172787c73b0ab53c36041818c9e17131426c81929b9b030c07c8dcd08593c262da8db29e0f136c0ca4f058f0a1ea2781c4bb08313c061ba83c69dff097c11782230402008277ec331034e3a3a77dc50903753be62f9861a9def01541124ef58e6a06da779cdf31b613bc626b842c8f9f0dfc3e74eef8f0a1f7436d4eed866a39fa775c03d071d3ba631784249dcf136c0e4446788ce3b0a6dacdb5093d1ede06287b69dcb1acc3734ee38f0a1d02770ce7d0a553b7e20080ba9cbf1a1472f4edd8a4a1034204803d072139460198e509db700e405b4ed987a6165a76bcd5b0d9d3b5628386d49da706f428586d69da308bc1884ecf9b2a370c6ddcdbb1a951f0627687c09d9b06b40e74ecb8066022a764c01702ad1dde3bb849a9d8f00c405d8ec58022022a761c39b084d3b061ea840a9d7f0e5c20c4ebd8992073a75dc091017d3ae606f84289d6f037c0934eb582c6066c0dd4eb38c5e10a2758c5330aba066c757c7a31d5b36540dd4eab9b8a1572754cd7b0f4a15723c9c377093a0f8c3bd87929d4f12746bd87a50ab53a0e29a83771d061272752c16f00413a8e2d8838e983b0ddc60e4ea187a2109274fc397079e106274ec509083135f62ad8d7d093d3a6e0b781389d3312b46d382d29d2f181c3644e959b2a352a2d3c5a7071d3a4e31f84169d23059470e4db59b6a05ea745c095017d38662ff82349c1b010c2da82048dcb1a9c3724df58bae08b26d8c5331d19361e1e884269af30fbc2954d538c3e105a66fc5a707191f5610182011b651f4e3d986708f9f0e6c1e04037806600dc253405780ae13723e0c53b0ad91eee3c187788f6f152474544a5891e12923d9c5f31b0d1eb62a38df48f43167c6d845fd8aaa17f23c8c48d0f211e7e2a38d788f3b005c66f479b89ca354a36ec5511c1915863798e18837f15340df42858a8e15820fac1f5050908260f9820886f30dac1bc44198a92106224fc48d093d126e246849a8abf151c2af46d78a961b5a0ddc54d037507062a681c08db3152c36c46d58a961b5220fc54b0db910762a4841e8837152420e44178a92105a0ffc549083507c60f881fe8e171eb438545d98fa617623b7c7d30edd1df63e987b28ef71f043be47238f821c8a3bac7cf0ee914363ea850c8ec31f543bd43998ec20e623ccc7610f751dce3b087728f171e843c5471b8f421c6a389c7a10e251d763db875c8e4f1edc393450d8f3e143225fc79d097d1dd63cc84be8e171e6c25f43998eea0e62002c70b0009392e35281a71c953a3e0b381bd8a9a06f2746c4e90ab7151c2ad4dd789de15046eb46db8a961b6a6a7c54d1a9d39562a18e549bf3153c6fc4e178df2385a72bc4f71cad36be2338dae9c6b078c71a4dd383fa374a70ac5531c29384e2a78e1286fb00b41be4da183fa36826cec2bf1b3936a615f8da89ad7154c6b54d738aa235ca102c1f704090e361b7838c87230dbc1c8468389261a0a09cc495027115ce2a785728ae3153c2b8456f8a9e15ba2b6c54f0ad912b624784ac894f123c25344ab891e12aa1ecc37307b10e3e1b7838e884f154421345758a9e15d21d2c371074908d60fd82348853154421444258aa21092215c551085510b62a8842c8ddb154c37646e58aa61b92374c5530dd10a4e0fe8292852b07f414a429183fa0a42146c1fd05190a3e0fe828e9a8307f46a041cd8aaa07320e3c555038d07262aa81c8839715540e546e78aa61b9a375c5530dd53a162798e848d5f1a743574b2783f62c9a6cfc1fb1b3d35a62798d689abf15546af41cf8aaa073a745c1bb0a1210622acc4e90a8e06046f985589d1311d41e14e55891e1a4472a4dc78aaa371a743c49915ad3a162a7853d08e215ba3bfc7ad0efd382e2a78e0a9b57154c3598daa9d071ddc1d94db98a8e36e2067c0cf01aa0082740c16b1aa915762a3855c9b33153c0ea8d989cff15340b181bc9cfb1aac35485969cf7118c204476b8c2639ea39cc76b0e71397629f8e5c9c2f14fc70b4e7b8c1a165a72bc16b03a202140c74daf8c5e35b23ecc6a70696395a3ebc7d90a961f5c36b44b58d4a152c199869b0dad068629986a503420cd46d784b509660c3270bc54f03b2385a73cc11d081137762aa839b08d237720a9c4f102a535b62aa8d6c9cef02d40104d6d81da35b224ec48d093939d62268bc2894b12946eb83850c3539ce2a785710ada120c0f24e71827e36da6d1c54d1b4539be2f98e289cdb077c6c24e6b83ee0b32734c03f02b139863568e609ccf14cc0cd8dfb8a9a37ea0a9c69502a539962d185969cc7058c0be44a9891e150c2544e61868e395a6a5c54d066e352a72fc48d0276127a392c76b0e491e0e3ec8782830700c405b4179830612d40bc4e5d8df2389a6f3c54f03aa379a72bc5531cad396e22085330a8e0f3c72c871f0e461f643e087830f521064258855a9baf123c6eb4e59815210dc08445d3891e174a72bc6ef0c5a) (ReplayFast.packedGroup 6 0x78c3e0842f1132239c493816510b2066c3958d6908ca0f944bc897d06ea031425381bb02763bd2395c859124e22644bb8d8d09d606046b1872b12c236543c18d4b0f6e262c7eb897c87cb066c2178d6908ca25e44be80a90a720f3c1f280c51d5a1de27ecc1fd03f60c2c4024fd78c7235aa77ac73d015214e477a4fd58a0e105a7e9c17d1fa313b47094fcf89da14ec020cdd5008237627e6c1ad03cd010602081569f97145428b83109f67075c7d94fc98a86388435384c70dd2376431886911c51065e19b81971e553f1e24085eb079138fe2a18e3f1bdd3ece7d980ce9f8b0bb44c24fc389123ef42434fc19abe3f040e785fd0a4e0e8c2134fc189b205c421383d700413efe215842909b2149c0e74fbd89de174a7ddc44f01522e6a7dcc5850bd93ece19f80db1dce072c7d984c90a2e3ede01c803d094d033e6f980ce9f6b082c13640cf819e0f2e6f981cd039605c41e54fb39be63b9c06d8171039604840d5807d00413e7e06880d700413e7603e807100413bce01d8f7c9c573bcc70e46e78dce38ac3744f9b9c1a089a1dec4e90ab905f61de82f305da05f444c4f9583ae3b9a7c9c1e71f231bec7d44f4982ce066c19b8f4903793e3e0eb8f9a9ef31a943eb4f3b8a4a102274dc33b035a0c3a0bec17d077a0bb474d89849d5306b40e54ea5899213641e34e9b877a0bb40b2898105c23db447340d9874603642134e97810e0f0a749c58d0d313a460438f8e984b12d44894bf197e20a847c94bf197e20abc6124de58df636fa6dbc4b512a10ef619289111b6e0c9417983bd1bc937ce0d4816f0391379617988850a5e13841708de49bdb14bc7544de582ca37ca16ec69b05b936de192817d12292fde0d48e9a96470cec0e547e989c214dc22680a90ab61e7c3d285090ec235ec1f48e97093d1e6e0d4852a8eb704f40bfc1650f5905f67c882f305da0b840bf835906be05f2398c6ad061d1cb629286e88da3187c36d469d835e0a420bec1e303b605f444c898111ce3a44493885902ca14dc09f872b0e5a066c6ca8735037606dc06280f7015203d44be897908be30320bec1db077a14fc25783251222221448d88d702ca139434d833702fa1d646f6872a895f3884353869d0d963cec36643bd877a24440a08884877b04f40a188bc82ff1bf40bf428382e23a920bfc2ed05e61fa41708bf71222239c24684e502ca05fc342853f1bde15cc7bc88f312062c8c141891b0a961a6c19982dd0eb61cc4385879b072e0194485846d109105fe48888e7028213940bf88491f2e3e7c48389030a6a0ef43c68783095e3e54217848308da3a0c48c8793121512be7cf8903072e3e74485417f82ca2444473814109ca12346db890300ca05fc395872d0da21e0c6bd84af093e0ef429684fd120e15cc217845f12160e5c25f84190d3603146f24db79222239c0a08db69bcb246c6f288d69aa7111c1e783971aa51e4e22383cf1d261e4a7cec46d1f292fde17682f31f221fa47ce8bf713013ec606d81ca9f3b0bb41798f911f3a1fa27cbc53d1f2d3eae18e892e9ed7066c6b047e9910a3ebc37e8fab110a1bf444c88bd028614dc3f487eb0a7e384c6e084c909be2314702849f11163dac3c64faf91320c744514fad88da15ca7d5c6851be13ea619c83649f4f1bdc6f24fa59c0a13247094db79ef214b46db4ee7867e036c0e64de59dce15c426384c91bc93e8e170817c9dcf145c28a83431dce0d0c3734bf7827a2fda7d0c33f03993e7e279847f0ae93e7609f8bf69ce314dc0b28e709f370cec1b24f99833639fa7cbc4790ae53e5629f85729f07163430d4d63924e22647c18d8d1ac63bf27c9c29f17d93e4617982ed02b53e3e2f5848107893e367c68247047e094c5be4f8d9f1a2d8c1218c6a9f1b08e41268b60825f04bc0b94f8b9746090c65e4f89807e3e1e2d982049c7714bc71d4d6182c6358473f4f8589fe15727c1c16702ca222a1dec535093d0ed61de83b509b93e062e385c509b93dfe45e84e9140d3dee31b84289ec71d841f44df78b4a3d8a689c23f048e32fa653cca7054637da653cd13194d316e7bd8c5a8faf1f5c2ad4f7b85463dea7bec5af0409316e7be8c5a9be705f46f9855c9efb0a7c6164f7b85623092689c29f1a253de627985709d233a4444c4f7796662bfc07f8bd29eeb115c2af4f738d261b227abc13d1ead3b7672e853f08ee185c76e8dbe9ee313cc23e85eb07811f5e3eb87a29edf1cec7a5415f8a8a185c204415b82be002c0ad4f6d827e1eb27b5cd951e553da61938f689e7b11ec0914dc18d4e0cf479e8dee8f2b0024045473982c6066c272813f0a6e36d424f878d0f2a365439c8dc103753a5e3428e969ed30b841b14f67807602da7b2c09b00413d8e2d186c89ec303b42164f5f9dc6106a7aec5130ad93d6e17683629eb31cbc0bd4f5785ca05f27aacecf0f453d4e1b9852a9ea33a542ae4f4f8c5a35aa7a6c33906c53d2e297855a9e931cec6a64197832e1b6a32ac5d70ca93d1e26d81ce9e8b353474ac331034e1e8c6ca8e8e8eb3058c0a082e502fa36dc39585011d291d0e3ad87590e861f6e3ed8dba9e8700ec1024f41810200821ccc5e30bd2165a002c39900093cfe10582229e7b1b342d58e211cde1ba279dc5ab0d313ce62f985969e6f1acc1874f358bfe165a77dc0c51df607fa799c2310621))) (q (ReplayFast.packedGroup 6 0xc3a808c66d023e064a807c04700d53c1604d8f049c971a6c725500d8a1e130c15e82bf1bb13c162a8855504ba088c08a8f04a01703c40f34ff98d7e0b32560c2251ff209d21a8c35306a22b02804c54f0aaa401e17881e892630cb42a9855506520cac4984ae995d20d5456e500594d60d545374ae795aa0d5457350038aa615541a64929866e0ccc494500180923fda4c8c33113213ffe2a9854f0e013ff62a885550122043c7824ffb809a3fda7fcc5c30aa2154c2f986590c753fde2e082089feb02440774ff3809a16ec1044ff1833614cc0db4fe1832607a27a5c4e11e953ec62a7855503d53c1602880ee8e8713d42b842df82ce0cdc3a182de9deb357c1ae81c680b7016c02c842687771bec5b2437d8776369a013c027075e0df403587730e29304e77a8c13055e323277ac2a1053e2ff2710c33f1c413bbe27a81df1bf13b861cb8439083138860eb8fb09b8307741b049f58cf60a424f5c031021e3bd24f3c9eb13ce10e44fa49e38896278a4f2c435087627924f1c43f08a2278a4f5c433088a27aa314c629074210926d9c5451dc1345e0988099004134562738284896710fc30f8d150daa12cc25c855b1e0a105a68ac7dd0fbe1e143d584170962156a66ec61f1aa61a6c77747d789ce11443eb4c659a2e33743268d1496cb17e42d7861a8c63319462a864d18c512be01d80be85b7046408f840a830f1bcc7f082db1b8238841b7858f098e1bcc3188187095d18c631886f305de0d8a318c2db1b82003c00f801b002a388426386a70de62d9470f863096cb1bcc7ad84ae8fe3150c2a28db285b73fc40fd81fd061607dc00e800d05b6388426686f30d4e154c5b28ff30fe21b327f9c00d0032151405f4ff183f607f40fb82db16ca3fbe0068019016d370637983631b8205f27f6c5ad0b621b225b9cb731916094c5d24b73848e09345b94c838b660b1434c4b9d99062e741238b6c9907094c1268c829b831a9c37985431c3e3702636c5450c321b325b2cb65047e094c5bf4b6598da090c5b24feb9fd631e41298b909fd7090c11f8b729fd3090c11f8b6a970f2e1c1298c709fcf0b4c09982949fc7073c0f34fdd82b20b427e9c009002e05627b7c007002605626c7c1b30a5535f6659823f18f90b6e16d82970de6038c1b14c979afa091c1278c969afb31f412a8cea92fb13846be48078e4a1eba3d6c1d303911b1e2708f6e8ac302a40864187894e3884379836506c6061c36342db8502388426684c70de61a9c37485530ac23f8c25786cd1b1e17cc7e987ad12fa201c16d87f186ca3e340eb8d4503661f4216dce210de61a9c37482db1fc61b347e98fdd0fe1201e37986a70dd21b342f981fb046a006c6e047f185f21fc41238253172d1fc65b4824d18f90b6e7f186a70de61ba471082810ac21b347e988070fe237040fc829f05b53f6622f856c8fe33f8c1408561100e0c943f848079fb2201c6e04fe583c2384a7f1c6f31fc3150c7374fdf96a208fc5a74e6f82fa0d8a6e0ce21098e1bcc35386e9095e1b346c78e6e8ac3388426386f30d4e1ba41858e3903f617fc2578dc10d8e0dbc2538561030e0d8a7eece21099a131c35386f30aa602f42a28e3f095d3f6e04a8e189faf23cc053885c9fa717cc2d787ad04091b1e26386a70a86363c3634fc59a8a3b6a6c7c5430d22363c6ea46c78d8e006c7e24bdd99162dcc1288ca285b7326416d8c688d8f150c3538e290d222f743634fc9802e05727e2c4c70f5a25f471480150c6138fe6a28fb7016d2f7626380411baa16b44bec01d003e38a2405c03902b91eb6006800f1c511cae29d84ed0ae117162e286a08c63055c010836f094d038e17682f31132038c17688e68ba714c42ad45598686033a1f2c5310896156a071c2ed1c7e038c42c40e98a8612b2071c3e51f8a36e43d3872f0f4a1d8471f85330ab213a4318817d05e60bb417081650f5a060409d880d1016249c3958d8d09de174c4bc80a91f920dd41c38bdd1aea0d6c4be8df3079603a407180209f93150c2534fb3960a0c3a7b1c03d1de92f765af803d0172316404880f917b93bd604880b88ab318c41f28fc502fa123c17982ed05c20594493855503ae216477a88e70e5606b42998db90f5a15643d2813b1b1a1d8427785d312f202a47aa84a706ea35241e686ad0a553d562a1817c9deb0bb44b082ed063e239a71fc63105da38fc0eb89269dcf00fc2564e3f8c620bb44938e3f06863b9c26d8e209d5b00fc02184a69c7f18c41f28fc502fa0bb4406880b124e239c4c58db90f46370c25a896106763eca6e4cf550ab9358e67f811d1749351e1938e6692ef3d8c3d2463185da18c44bb86fb131125de31883e51f8a0bb4179889912ee21646b18d4692ef18c41f28fc505da0bcc44c84e902fa25dc1428d638f4636546e18dbb0de6262a4bbc42f087e1144225897d12ee25e41cd84ef010e0dfc1e146318c620bb447383390f6f0c7c4b0463185da0bcc44c87b70c6239fc6ca87a311ce0bb4179889907ca36e47e247cf8bc218ac338463185c20bb40be83e51f8a0bcc44c87b70c6204ec405880d066e3f244c5463189d2202c4068dc91ac225841938337131635ac31886351c7d1ede176819b11cd1cae217844d08ae114c2208979131225dc4be85eb09de1f3a1f2c17d05e60bb4170853b09da3f4c1ac835f03b6) (q (ReplayFast.packedGroup 6 0xdcc1b8846d01be109a23fc36f06e213cc23f8e96949f11d44944a4d9a5633dc3218d2c946f14a436649dd890224a24ebcea51afd27467f48b86938f003c00d80b7017e25de23d815e904f0c0c29548218d5a1b32230c46102bd207e40f8433088a208240fc8270872207a0afc36f06e6057a49bc53108660f3c4bb8f4a8ef71dec3d4492986de0dc404286c789ee0f0a0dec6c70379221e06983d7084d1e4e1cb853909d60ddc09f849d1d061e343c18792903b14ec25347f389ea38523e5c2ed06c11d766dc8dc509690bae3ae82ea872713fc2858dfa832b1f2c0ca8a2506a2205c40a83630d7e0e4c1b7800f06a2289440b8b270a3614740ca8815061e0a1c3e580950a1e130c1698dd502b2370405b4393902e289404a83510f96065440a83611e0a2b0412f820b164e146c28e830f05120a1c2fc81fb07261fca40bc8170472091c5424817951608fc550481586722c9a3e5c2ed032918ae15c830e8727147428d80311ffa09cc04a8021046a0a1c187435186a2091c12a8ad286a32a2c1278a92832b18ac0ca8a2483db00f42d68392832b18ac53088870c561f2c1a881ed204e13542618fb1032907b62a7855503da29823f9c22d0446172410585970042169401c82d28f97154c2aa834d125220721a8c3510c56221c4e38937102e07f414387cb103600823e5c62b13a2020c1a8862b13a202cc40b8281110e13542618223040e065408e87cb0fe60b7c40a49d18a9e40c24e3c54f09aa1554261803900fa064c817493b841a088a49bc8870c5624c60388f3e902f221c3158817149a096c111893102322982498c62b1f622982443c62b2012298240eca8d048e2b1240ac5510a9e155449b893b086624d23f9c5510aa6153c4ee89d10866271a3e5cfff151d18ae2a785550f96401c3f946278c56189c2cb47f38f961fcc8138fe08fe71f2c100820303ee153c2aa8fb1057a0b2440b87f306de205408c8111012a408c6fe81e8902b07dc40a851b0a3a0c3c812836f09a61a0c80d85f90b2e17e41b781f709a2134c12d82610baa087c1cc812307f2369a40bc51d0a360c4c5279003125224c455447f385921fcc40ac815046a17e480d48158aa6155404a834d20551ff68148a368fe708bc15e851b0a3a0c3c3e5826109860b242878dd5040207dc1a885530a9e155481381e920460524010881d102e1ff43f98f4910291f2e5358a210472093c5338a7b012a1f2c5408a6f110e0af44eb488794d6093c53d8a210472299c04a87cb150229bc53a850f0986129c44382bf13af29b4526825b05ae298a443c351098613540c8888714a629ac11c8a671442093c53d8b270aa60b3c53f82fd093229c419b89d6950329d41a8850f09860b0c1628a53094e29fc24c89d4949b147428d830f1499293e28e851b0aa61554189834d149b24a43a3c747158924fe1278a7a927308fc55d4931848628da28cc2bd061d0d465279005149e40845748351069e407c08c811d15c214645738931105b09a411547ff83fa07ec1894519949e40841a785190ffe096c813822a8fff2a0430e842f0a3219b449c83510a3a146c18981fd05121ffc00d809104e208343b547ff9272146c28e8313050e0a040fe8a4f06a21ffc80f8119022208b48118ae28fff15442aa80150ffe044407747ff8c3a15442a98555149a09c42098207105a1ffc16fc69b05bd14662178a81149e2ba449c83510aa2147428d85190a1e198c2f385e10d9e1a3c8198313127e07f42cb801b001e0dbc20480bb02224062819ca4f15d2146c2878a810cc61b3c34785e10bce408449c855103f608c4130859720332934209882a9503293c80c8ae8949f0d3c2a782f10aaa07a449c83510a3a146c2a9850f15021c0452786cf0c2e40cc01d82b7017e025418950338a9e0d3c17890318aaa40be0f48a6194d6091c5304a4f8a9e0d3c178855503d22a0416286bf149d362e0f98d8aa047134426a8f109fff091c5664a4f9ffe293a80acadd048e2a5a7ffc24f048e2a4a575c00d017d24e61a785550aa60d3449c4ae380760082570cacd06aa2b8a527c51b0a1e2b4c3678255202924e649c834f125229c249cc34f0a9e155480390208e8f093c11c893883e31d1c0f8493995d62c9c5544351a04640141a890231ffe0d3c52689391fc22b8428e851b149e0af48174a4f9272099c1114a4d949e0d545264351a0460d420fac70903e940be2a98555069a0984189502d8cee07d2512d02d145e091c512502d84a60934545502b89a2134c26a84c3125228d651a9029849a2b127ffcfff204728841a790089fff3ffc574501f869e3ec2808c1a71cfd3ffe510902101860d3c7ff8fb10a9e155480f8fb10aa6153c8084fe18a9e13542aa84c31fc1404609186670e013ffe1a790231ffe3ec48088669043e048a808cfff1f62154c2a784d50aaa130c80d82bf05920d340f490252021408e1a78fff1f62408c813cfb10a9e155480f50258a3614741318312a047048c334822ca0430d44570cac506aa2b8280fc08303d11d1e3898746a03b161430d501b8a36143c3675019869e3ffa510ca21202f0934535499184da173c31d493f8a3614643138604927304547d849318cbe3ffa108c5890422008202ac05500a209c2443c555119224e4443813f14a524a62a98555126224a44c8893ea02b0b145455013856e) (ReplayFast.packedGroup 6 0x12e476a41bf838206fc25d84bd0a12142c20e8e25083d1c8e1e78437018a14e4054819b03761e1c39e87410ec21c8c79240a586d61d2c3a7876f0bb21c4c1bc80a500d530660789073137211544ec4bfd98320ac45fe50958a66157276ec16109b23b7277dc7831b2a3bea258c7850962106a849c17d05e934ae03c8d2a9a5b021c696449b89c2126a549c1a91525373607d8dcc9c7f123c71f475989ca1d626dac4e51b691e4e21a87928dd73bc437550918972107a847c16721011e1e062878703fd423631c8f20a1133b3c84442e5873a0f020a0c2e50281422e34d8d4b0a0a1e5a790c3471e412e1e1d08b86a1131e8c2af50878e76157a842c5a9210700fc1025061950a3f9436743899f0e0e241024be386e60dbc2074b37966e03fc5f14de58d5a379236dc49509260a4236cc6db09721b627f8c22f0141395672a8ff113753956228906087270bb472a430d89d2058c19b869b1b920e4c280830ca1031a6c186507f9f3e048a78ecf1d0fbd16c62d884089d3b1e0c6ca80c5038206fc25d8e9ca0fb091c650506385e2418a2f2c5e520f93c6e01d8f1a9d4b13dc7528192a0fb177c2cb4f5389223d4a83dc277021141e622b828490bf217c83bc441136941ce839885f08ae26ea83ac4530872218a839c45308a2219a838c61708e61022837c4930d313a0e0fe8e82a0db01dc6c0506b81be118c834c3d10851126e297849aa0cf12542498294a06b0f4481a842ca0cb082c6bf506381123602721c5511c8541661c584a69deb10041fb84248f63039477a45db8bb60de43b787b09df7031477d4f1384f6371277dcefb0976106a22ec3d108ba3c7a373c3470dcd38462cb86b51c213c0e1e780c51e0538ee08e86728283050471d439b87363c4a711c5451c453fc622890589aef14cc6bb8ff0a0c310fc4da4e0f899e05b47074f07898e3c1a768c7071da1127e09f849ea0bf181c38086cca0bb351405f505b9bb212b42778da6a0b310e44e650578266415601f815c84131d2410450518a8a4142829c7990ea13a8e2538ea31bb1414630b8d668f4300a43d04139829204e2370ccef0dc233b2827c4f702a20e1a826c53f0df2120c2b94b178d2a2c5a825c32111c5412647481411225411e0fe81fb0615391e34a8e469d2f150c74b50458f4636546ab4f1381be3c4a821c0d90e0d41061a38d6a9b0f00e40ac47878f0e1d140dd499f9f7a0b1c6eb499988c6361a4c9c99308a210e44cf4993932610fc4cc503f9f3e048203ec07d02411f5604385eb0faa3a4281ec051004104e60d781389e333c642054da38656059c6d1503b88f22c72768ced10041143628681bea07311ec20846978d2e0e261c484aca06f14f423b856e870f0e1c01b8fb71d5a011281ac4cb0a552b8e29e845f15c63a82819c4f50add40c61c4853aa05f0f4c1188604a0570f341f44f01872a3c02813c3cf204d3bfe35983471e423bfc1884be9974a2c840798be8871b16b41c646938d261a3c2cb502986220f6630183d88f1f10dc6ba410b9ade1e3c061810aa04f10dc20c4f2788920f3c7934f4f868e3d3a58bc4ed162d1196279839b08ca0f0a399c3710e654096224810ca0471c7c08447658eca0d5a810c44f0156385630483e88a1b365c08444b78a9a0f3c06284371c2a06ec25b850d0e792be657c8afd0ad62bca80fc5eb0cd917b62d185eca0371a4c3478dcaa033021c0915009810e0f22803c2af192940162e7822a9bf716242c986a11bf5160e2c1858b0bd9400e2c085890bd93ffe7c085ec9ffb05f41b44f0980863c227f6cfed07193fa610082d29fcf021c1154fe5807e3df27f0cfe7059916462c185910c353f66771807904593f5633f86a09f0727d46f74ec38afe3e0a27ec5f904690fae11683991d850f9e1f384fd07d526b6198833713593a5e34a8e9699a70a846694ec3845a088c2e48d5c8ae31bdc19e8ec30ae1169e1dc85a69f6304cc1874fa782fa0d827c4c4c30a553d5e2d585ad09590e7e1cf83c88ba710cc2e94d1981be346278dc0950175034e0698f1a8fb7038c7a6473f8e7e1f6a788ccbf048e31e2782c6a70d993ae6237862f1d713bde04d82749deb03ac0104ee5867a35aa771c22d1dee022a76ec1bb018610b2761c4c71dc93a66214842d0736122a74bcdd909de3a62749c57d1d253a0e0fb82ca894b1b3c27784a49cab080c169478f89e611943c74e15879e03140dd8ee308311dfe3bf87c29c0b321411f8cb89bfb08d42be82049bf70dc424884dc9b8b182432947d58faa08b209cc28702712e8e5d18499168504e60b4813898ff31fc12a8cf29aff05b402e4d2d81ae34ae1cf8f108eef123429a850c87671ddc1d94c6585a60b2c33d8294970f03946b94ae981120bc40c64ae7868a3aa2234c0df08d23b0a571c4c50add2b8606f863908552b4e30f84350ca52b162998dc88d631ac46324ac182ca3d5a55dc6f91db908460fc821093cf278c4f349e5887e27924bec52f12f92a4e0b78ef4951f14f47ec47ad82d61eb2257c095095d29ee0b58a7a903b13b440e4a8d89ea3f92545c1db1f4d2a161648f88950313bc72a4a7f8d5a387a357c2890d5d1b6630f8fd50db129ee0e98e0494eb10e41cb84168ef711341f5877b1e9529c60d685550d5a15142954a6f8682061a536c0df0909298e34d87d68a7713b429d8dd494a7)))) (q (q (ReplayFast.packedGroup 6 0x1fac419815906f220e409f861f1dda2fd420d81e30fc9057e872882b101a069c3f587f9066220e43528eed0e8236543c287a302be20d487f853f1cba28dc71a84b71051057e2748db10ba610bc0af88288663069c3f581b905ee307c5458829220620d20d3ca8d106a27745468835034e163c2c985890b020cc40b381bd1066054c3fc831d1aa1203640190e50ff21bec18e880d220b0cfc7ad4aff818a2bfa39ec0b90e79440e2748e950ba543ee0f1872a93bb110421c87e513ba2092646c55321f52a2e29f854f1516323287dc3431919428e2a1836f001e007c87d84a690471bec85144b7896e21d4793882298e332dc1238c70a1cb439440d50fba1f63752880c4891e3143fe1b7800f003e207429d90fb8d2a055a872c3190ff132363538c8ca12307647cb4f7186ee1e3a23bc36f001e0dcc00d84769e3b076481d4f0f903a2a1429d44778a7a11dc05b840a985b0dbc1b88f70983f1a9c2a9854519191f9e19f836288370314352844308351f8609f8c1e856330b415882ab18591eb678e84b48eef3c3c794473d818a43922a4c33f0f5912de1e781a70a9214d43bb84b70e7a3bb43f344b782c612da20dc7450fc21d043c2861f066a424420d4f538d5a24a251bc47702bd24a62aa81ad1ea5207e2178929103d189628b8a368c471ab487d45798c4615e431250fd818a1c7c72c50fb9c721b3287cc5431ba915b629e856ca1ef047405e50db8a7e15b25acd0db16b12bce07a8af2a1eb15147214c27887e187c61350f383b239fa878c6fd06d11d9637e872b1ff906060b2806509d60b9c3b281809e0b1bc4782473387920f141c187329c171be470550ef8ad62e6a876c16b03a237aa729c32d1d9e0b9c72946d99b861e0c30f84430db109ae1358c54a1d705ac86bc0db038d06fe30f90d7018a06fa315c1ad1aaa0d2426d862b039543a60768ae6a1cf02a45a94de1807237840ac4f5f872e187c0628f5f1e6138262758e089e0714f478150e581522cca756cead1f0d0ece271837708620e5c1d9479b892a1e6a160c67b0581438e0ee8e329ba3374470e505b88ea10326b0c1a71ac13eb62378eb2991b006c00f81b31ea51c3e34a85430e1e12b482d8f2d191a0b422cec1e31f5915d60ef857486f314ac35385fa80d3011c014859d075e0de407d8068a1c313c46ea502d848a40b21bdc02d06f51d263a487c4a1bf1504773502d849e30da096c12d205943761218253184121be43780a70156241a86dc2431881436605e90db21b121be43780af1091436e126823916a1436605e8c3704862d4a0a2c499005a04b433b82a5028917f678a85fca1af1d143f087410f0a031430f81fe9dcf010c77350d583de07ac0b58ecca1a70a0c26e50d18106048276ac397087a106a613cc271e952a6e55f8abd05ae2a6a53aced514e9433e29980a704ee201a866c13f0939432e0eb8e7e9f6f036c0678fb7006e0482864c1ad0a55127e29b849e8e5b1a5429d46eb8e5a1baa7d2c1db1f490e1e2a18386a18f14dc09f81b6a18b1bf42b950c3887a3afa709c1db1c251e3e29c80a90f1d43062a1852aa17f365479450bd82d60d1476650358a8a40d27b4c0350319201e403855e9cff036c57347658e5e1d92731c19b1cfe3da473150bb857a374a85cc1ad0d660d2418850b78a820dfc20450b5869603b437685250a5210b426c81cea1671b6c29550b19e2a09846f94e279b3e17e40608234871f1a542a186fd162e1f0429d86c90d9605542d683f90d560e3c713861aa15f08b4115820104163b42856c0f302f50c560fe81fb062942ae02c826e9c1f2d4c0798b0899d333a4676863f19d501a63b9871500d105a60b48e0ea00f02f42a28d44991b002c14a4bfd97fa0acc80342b185623232151c2a318593dce3098f729d0307447404b2383b62c8a19ec33d030d42a619c8f5a9aff01d41058d7f04ea17346c450a78896157a852d09f0625428e19f8364a143117c8344c27984e1e8a372ce290dc93d1e7a386ec9577133c24a851f039e1024206803d1e2916c623b86170df214fc36686c9157614942d844fb899e130427d4e01839238040e7509f867208d23e4cf57095a376420284ef1dd50f762cf87c886f30f741d783788aeb13d42ba47c989320dec3e4868a991f26e421e89ca982b323c15782b1053e3052647d09f05420acc647509f97f60a8c600509d81ee2d4a7b1c6790cfe0b424f5cf6313d60f0a84dc1df0e8501de27b8733004201dc1e150238352071a77dc0c51df6408a781c1e10e8532463c18d9503363c0a60bc08509ee15041bf8fbd08ea413c1e1814b0e6602cc7604c03982e300c1508c90982f0abc14f8c1685830b046a050998c8e193469f5097826206ca7d0c61f184d3c960cd8eaf0abd3bde0fb81f905e6088a726c1d91b09389622680ab0976201e403810886870d0c0c34367867e0d9a698cd311a0a191467f4d318c92191c6984d8b82d6074c7d04bed82d63e523b7c59b1b161d2e1bc876f0e951e1e5f687869acb3bdc11a462b835a1acc6b245198a3218ac1124d1189e239321c3c4ef070d32563008234985b30b464782a71a2130b614c829f1929309e3c18dc303fd2fb6123825504a62e7a3c3c787049e09645b14787990a09345b744bd985a2fb424c8c26897714c4226855e897304c40ab441d81c60bd20ffc41b03fe) (q (ReplayFast.packedGroup 6 0x2bec800874f0ea21c4c38d87990196031c2bc86210006023c2f8806702c64202124cffb0e9e1c6c06342378cbe198c11e8271042e08da11ec261047708ec11e824f04722e2a11ec24d047708ec12c824516f908ee5cf8243197108de11b824904a208ec63a4237847a2dbc11b8b8a847b08f41258b6089c70ac4212442389c638c2158c5510996108c29542a385460ac2413cbfd05520a9c1558c00860b0c144134a5382660562527cba3173128de0d68f368dd309ec37443dd805a0f72373c6b30dcd15660eb85588edf00a43b749dd8a663c9223fc4e108fd14d619e8c8c828b167c0a243b38a6a0eca4bbc07520c922060ee90d090671394866412d854a04b224fc4e5093d0dee2cf837a9057294c00a43d9813e0f62230c461002912962a184a4904b001c7ec477b8a621dea1c4c5410711207e2278f1290271514838480d810e3f1a3f9c0711c6d1fae112818b044d1dde29987768fd300c479147938a8241623c8cf2f1a1d1e162aa852b099e072214ecb47169a0a745a2474391020c7444e46318c621d0c321864718c11d0e629863f18a11d065cd8b6b04962ef2375cd5509b6377a36fc34b0c7203b437590b50dbe3d1a39ec3391b811cde09f8b43048e2cfa391c53f0ae6436c27a81e48def187c0cb46e9814e0422371c2f306c11b566ea82c9094d162615e82bf095915c619d8fa688ff04fc6f644778a863d4a1dec4db1c010de613290b886630bbc7a641bf888606fa13ed02d18a506ee274813d1cc5069e3d78725020d057e86a8ae681731a6c05c40ef8c3e1a6c36a40b98c3e29d200fc3271e5100560af83730922204c05c801514e2200a00ac7f904fa03bc3f58163017200541b7800f06e6007c0cd81a7106a11e46fc853d20763a1426f840b1066056441280a3027e1e448638bf30e6e0ebc7ac41a782be204c0d3833d037509f607781b9002a057c40987f9066209f419e81e8866300540d3883504fb078c0ddc3231035069e07787eb0a66069c6ca87a30779069e0cd8d4b107103be05c801510563bbc5278835104a139c21c80ef03ba206c3fc8533208a156a077c15f1026005405c8eef106a20ac52788250872139c07787f90a66156c3d18d951aae0cf440d40ef802a02e4527808312ee20e4412882b06de163c2c48837200618ec30f8c5f18c60ec458540b9802a057c4098829017203bc41a881f0a6243b4401855f0f461ebc3a28ecf107243b44018a6f1036355c3fc40ef817220a400a815f102620ac0ef8de91006069c0778838834f077c3f940ef88fe20940ef833719ba413441b40b9905600540af88130fd602e441a80ef105210cc3fc8db10f46365473f88031aae069c40d40ef8fd620ac0af8813002a02e441a87f901de075c40181a7905210cc6d887a31b2a3cac19e883881df20a4415815f1026005405c8835086607a40d6881b0fd620d43fc80db068a073c0b282e7099238ac851883281731fe441480b9106e03bc21881a681df43fc24180ef034f397441240ef8fd60dbc007801f1066056409f8c1c81731fac414847f104a1e4c87f8832802b20ac007801b0fca069c1bc87f90376206c198883704fa11dc00a88290172439a00ac4771056057c40981a706f21f943f5800f003600547428825011601942b8880301de2bfa2b8c373092229c223bc1bb02be204c0d383730922079453881a7037607943f2881b1056057c4098379066220dc13e84430ff2003c00d8829017202a45cd85631ea50cc63f287eb0ff2003c00d801508ee30b441480b9104a022c054843700ca2be20ddc379002a006c0dd80ef02be3e9440941bb9056057c40987e506f21b8c0d387eb0ff215c44018163033606ec3a087850dd220dc1988723107220a437b8d691dca209430e8ed48dd31f9423b8c2d10523c9c41243318da61fe40cd81a70fd6058c3f283791056163c2c488370c76110c391861f1ebe2fac19888288dc7030c06288030ae306b4591437982be204c1bc8803035a15c4061882b0fca0d140e784c915ce20d422081a70fd6003c1b98491003e006c53890a30ff207bc41480b910660564054813f0fd22d2437d84868ae30de440187e5106a20ac0af881306e612445388f530ff220a42a180a91cb620cc127893686f31f940d387eb106a20ac22080c502c61fe40cd8eaf1b61069e41581a706f2200c41a87f90a661f9422080c502ce3c921bcc82b0fca069c40180c5002a006c077815f1026163c2c484f50dd21cf41bc853d206e2f6c3a1863b0dc615c45ea832b10350de627a873d206e0de441b473d8ff21f94007801b0e7a20a2374c1e1096f206c20dc3230ff10de630e861f10721acc1a386f10dd10cc62388824834f057c40981a71bce20d20d3c15f102629ec40d816b035a1f944158441034e20e41a481cf0ff2030c86741a790561f94220815f102605ac2aa837309221b4c6fd84df09ee13c4142882510661e943b08a710ff23dc4414415f905643940af8837034e200c1a18839066220d421f87f90a661eb2198c82b02be20dc87281a710060d0c41c861f0b1e162431d8a8d0dfa384c0ed84f320062094395883306de003c00a8c5f18c60ddc1d8882916163e5c04541a78ff2057c41b882b034e20d4299843f1d2a157a0d3c01b003e06e417b81b321ca057c41b882b001e0dcc24885890a9e2a3487f853f1516) (ReplayFast.packedGroup 6 0x1a0a543c5970c4e09d42e4867092fb1bec6a38e6e8e932dcc16282b70c4338e43654367972e091c5b441bb83f61bec1b3897d0376208436485130c4219bc2ff82650f6a2a1c7a646218d9210bc31083270c460d946d4811d0f0d06ee6cf897d06ce07ec37d86c9154606ec217866f0bfe09943da8263150e0d8a0ddc1b90a6613a42ad86210f461e9c1938d950e5e061c0dd874895471bec364897d06ce3dcc3478a830cde10bc31083271cdd2a861b18c830f0d0d9e1b3897d8df625f254fc009013a095c0018ea292fb150c41086c90d9a1a543488c9500120254102878686cf1bec364853309d21bec342897d0bfe19bc217855b0f4a35ec24f817d129e075c1b3497d92fa1bec3128e21129d25f637d8685027e25f4217866f04ca14cc5454a9984c60d8a545c13f02ca39c46da82e100be0d8c091878d812a427a00fc1631c7a127c170878d06c6365400f4a8794ca1a4c8494a8383f6189a53ac5e10b2d299633785c30ce5295608e8e3b0b8619ba524c5430d521a3436547b38f6a11bc3d984288f6b0dc43da80148083095c00b80090a86010407484ef1e59011608e811f09020112313c62f002a189a08bc671022e09d208ac60d0df6196413a81150222037c06b801500421794022cfed008928de006801d02b23a0a517c19b02c63744863401980322baa515c91514530c7c4d547d388de1f4a50bcf8b049a08e45c74a158bc239f24caca15132a302a50accd3132b0aa414c8c0892c7048c132866e923b090c5d2424999622c646028b7d0566092246fc8df048632c46578b19180a0a8412448df972a2e4c5cd8af716862e6414d8177075e2242460c8ab145e090c55048ab8472093451547d1802e002c05f47b9891e43023dac46f084d0f2e78a83ca8be307dc6c580ed002a17c478a407d81b601f23ccc4f10edd1e2e223837707cd1e2601880be8efb40b462147778dfa3e5a3a4c74906660cdc48e476f8a861d7e7068ead1ba91d4605588de8e9f185c05e4749863e258a3a2c00b026e1f4238ec017001602da38dc0091f911c6601981568e2f094455f47138a8a02f2388c08703cd1c360eb90968e1716cc7a14703851e0a342c6801704691a7e071822c8d17041407c8b368c6b18d434f8f208c43058c27487768c1706b418845f1807e3da203dc1dd00f606322f7c16d20d917663568ed08b830a2434145bd87a239ea066c0cd0bb21c620d3c1a71e9516ee0ad8a53059915e66a28b2e8aef0d2451b454d8af64072272c5450819116e145868288b3151420543dd9efe138427288c0876307e40fd826e84af0024764423d8b5e1c5a104c0830459051635f82d08163178405840cb84b608aa058c1fb0926124405840c783f6124c24885f90b5e165a058c5f91cc901ae0588a8300d6031c15e8aa305862a941048a9f01622a0c03580c705862a941aa82c9156e0af45518677047a00ec14b848f092a2ac42cc86870e1a1d7c59240c7953e095c52a823d00d602c454185230a42123c0f68aab018e0adc162821b043a2a8c1898ab7142a2ac4125814509320ec418f8994818f032c54f8aa506aa08f424781ed1556031c52a84cf09822adc1ee84990b3e22ac2a68192818f29540588a8300d6123c26784c108b2031c15f8ab707ba116c55584990b3e15340c988bc8a9b08f4035829701622a0c0fb808f043e08545248ab115323fcc3a4868a897f148428886ce88b708f454f848f03da095a1eecaa5047a1484247851107ba2aac0f686ce87bb2adc29085110d9e2a7c0588a8303ee08f40bb8a15011e29245328119091e126443a80fd155a05d4035829708023b1c1d383dc818f11640638aa3154a0b545534459891e05f211eca9f049a28a2035c49509261484291823d00d50f862478495099e13040ae819280d701ac1f08a288413085c10440c7818e29921f0ca9f01622a0c7798257849e2aca125c48f099613041e383c907f63c22104c2d7153101ae249849505262a8c0588a8300d6285410a821b15320b5c552406b892612541498aa301622a0c0358a990412084c02f80b11506133c2608aa5048229540c98249836a05dc43f4241891e125482a420981622a0c14c8213154901ae0128a9f01fe124c24a829315460b5c55280b1150609047068ab10b76012455583b100d60824388424181620874541423d85220c4a064c5c3019108de1d8876e81971afc55c40c9892612442d18f38818f0d7455c40b1848e2a7a046c48f092a00cc046408f8062124424a8091207902360c2815880cf123c24a8d868097295c0bb8a18800713047c440018cd2198c32f823d000600045cf8d0719f22f9404680f708261e1c10f8b1f042e011c1248caa8003000c334800104b22e6a000c0030cc608f4000825916690006001865f0c7a000412c8ba08003019c0008b7704b62df4120821716c50006209832704ae0f8404780f7011a0f8420980c701920004023804f0096032c11b87b50f721c0c3c580b108b6092c84a90bf0f4508de1f085ef0c4215e42bb85bd046e092c3c4877d0c15092e22d84e708b108de2a684bf0e161d143ef8ed281972a1c10f8a16811f17bc38c871d0efa1e6431085770c15019e20985ef00cd000e32f86630cd208f431e823704b60934127800280cf17047fd90530c41000e1938bbd178e2de459c80fd082601342e08787043e))) (q (q (ReplayFast.packedGroup 6 0x454364868f0346047419c8aa083473e44002c557008a150c08a83dd0df61b243478f730d0a068c00280ad150619bc21784810a66156c3d28d7b063e227444f84231135045602285430a26144428781a3000a155c05686fb0c26010436281d7022a2c9c27e80110012005c04d817302b206f47ad817d0faa0b3c27c82950f3a13742c38fad074906f63818205182a0c7c4464115808a150c37d80cb82fa3d32022c0cb015a1bec3668115012a2c9c02280be822b032c0de8221008b1bec7a683390d9a010436581fb001e045c007800b0df63d3419c822f0c1a184c05681fb0d1e29fc16382c50c4e0114543867104ba0452110c6fb037a3d3406586cb0d9a08840e0c6fb16e5045e30986fb212629243b586270bc2045a0dec6fb01961b3402081d70d9607ec6cf84fd0022002400b801b013a05cc00181c1090211bc332811f037a0834113822b04430b147be41c19b3e1bec36684fd013a000c02081d70022005c0b9809b0036002436581fb20fe3acc04387cf037b1834309876b0d260e942498205144a19f2065c1fb0d5a1aa464a801b037a1dac2f081bd008207ec3568c950d52184c541801b0ed61aac37d8671023e07041ac80ca838308346b241bd8d5a325404a801b0d561aa437d86c9037a19ac1318a830d222a820dec6210f0d0696110866a8347001444241419f2208d2058c0950f1102b637d8de508f6185c6cf866f1fb6388a027c09504690016058849b0c2e241c058809f03ae126c0a0868514de181c0b284e903f61bec29883a911ae00143fd8913009e156c3d187a50f4e36543b0872f1dfa23d43568def0a2602b4486846f073618a477489050ed6135c75385c1209102b677e88f5079e0f8c24c8fa31e99013e2228433120a0e6c48640058c0e13a419b869b12220014222843312060e6c4854005891a14c42a3855b037a1e8c3d285090a16068c0d28d951b861e5c3b083e90382107c1ca836d07c602b4061804f0c3a16fc20a83770dba1fd400243a98162027c0eb849b02821a1453786130c2e07ec37d8543149237bc6cf84fd01361ecc46b891b09d20cdc479890b20221cec2e94141893629bc30b8607013e02c40eb816509d2151c0a085d708ce235c4818907123614c4222869b0ab61e8c3d28d950ec2352c28285090f2e0ea41f1446794de07ec37d84810ce2099437d84810ce2185c48386130c0e235c48d86270d522924488875911ce1a3c365851308ce1d220a0c49b0c1a184c30b8607013e075c05881fb0df61cdc49189070ff205044a189110bca1aa434786cb0a261f4c32c8f1f0e93242c49b84330e911f4e3388d2f04ca10cc233890a8bcb1fe430385e50fa6242c49b84331241250e0fd8a490bca2a0c338414191ae1fe4306861303f6239c0a0891114921794313867092471cdc24d86170162241c24d809f0162075c0b28923088a240a491c5310c1a184c274855b0f461e946ca8d7b14de07ec37d88d71206246c3fc8efd08460cdc4798911038229240618339150d24861268cf68e93093467e47378936185c058890709d202c404f849b0c2e1204237890b07b2005432e86650c1a29bc30981d702ca151c2e987a31b2a1d24481839712421cdc46b8efd11e524866ca88d12116244a24dc09f016213a437d86c90d0a06ec217847b090211bc08e80150f0e0efc33585d7093e188435586cd0a5a150c2ad87a51af6244424d890706ee23fc3a4c3b31205188637d86c90b6607ec53a449f8b1a2924347817d1f0e0d8c004909e877f1bec36485b3077e127c34785c5a1262a6224fc6fb0d9216cc54143bf8df6292454141bb8df61b24337867314ca09940bc8123043e1e1a0bcc6fb1bee17fc0fd89c7012a165c34982351e9a2924849409f80821bec1b28369013e025484f86ab1eaa1b3204fc6fb06d21e1c10e821b0cd6099409040418df60d941b486170c1a205484f809b013e0494240817d05da150c02086bd153d02c60dd860d0c2607ec37d849f164e13f400d809b016205e40928359150e29240be417981620b8429984e9085e156c3d3872f077e017c0bc813d01c50efe0dd865d090202c424f84fd01362c9c30686130c2e1bec09083591aca0d6427e801b1b3e07ec0be8f5b041a150c73e8a9e816306ec37d836306d2096c0588665076f047c11540b18376127c37d836304c613f400b8011013a38840b9809b003600245938d9f0c1a29bc2ab81231d6619c410f80b10b8a292433c815905a61d22058c21f0c1a07ec1db80b10bc21dac1d28a4909f218821dbc21f0bca0efc1db84930c43289426e449f8376185c309860d0c42120432e866508de00541ec873709d214cc217855b0f4a35ec3d186fb1f1e1d240be8d9506c60c9c84f82fd1f32002400b8159059e1a1424f894e8e93424c1b1909f102a00247be8b728e6f1ab40fd86fb0a86292453f8597153e427c7d48117841a045a310c6210df629fc19c8363064a1072310c6fb1f1e06ec306861712fa2a9439b909f0012005c0ac87491efa0c94491862112411d2684f809b024a0d6404f82fd1f1e14cc16786850d8a250c0578749027e253a4a1ca8b12851d2650e8a1b06091cde35686fb06c61d248494621815e1cda163c6ad058e0ae43104aa58df606ec30686130c2e07ec4e38815012a12bc7d48f4d165e0444543909315471ab4144868f1ec6) (ReplayFast.packedGroup 6 0x1b64387c6fb22091c161f2859f13ee1bd4002834310ea079c05480bd16bd0f9650383dd0b3e27dc382890f07ca15263d18d951b8630941a185488e0b281c1ee859f13ee1c1445d83e50f46370c53784b5117d1c1650387051b721e8c6ca83430e6d17c619f8e448b3f1c3c2cf85f10a7a1ab437e877709361b3443a840116be029c488459f8be2379438781db129e282c488870f03c217c437e8d6903c621d445e80a704f6167c4f6806508aa3b3c38f810c8be317c44d2470f87b61c3c50345f1863e24422a4cefd11a10736177816b0a920cfc0e681a9029e17c46324789867e0d823acce4b129d1c3e18c8910839b37cc78a81cc8ae314cc7ba43198ae20c6453785710e1e1e243ac8bed10ea283c39dc5330e76282a3c4c5710e1e1d640e988228ebb1bec18e8e1b13011d6650787498342253a39dc4570f591c3e2b8870f06330c644ea470f8e1e15c239bcefd129d1c3e53788bd0e0b1d7450746d18da20c744c146d98a6615743d18d951b863bf46db46d18eba0c7444a45718ae22442258c4410d360cb436c86d10c3e1e8c3ee84b120f115c62b889a48e07074c37d8e1b064a2572068c0b307aa06c40688ff08db70bc4100807e8c531ebc39286e88b7f09ec403407f80fe088a2b8c5bf0ae227dc53d86290db60cf44a846db82ce379433088751416283c22b89dd018603144fe868987a218e47788f208cc30ce40be8dc08c5318a4330467d88e6407a330ca7b129d18a66f285330d3637240cb84e71416187430f89ed08ba27f2310c0db1e7a18360598e768c0b08ac80982268bcb03b421685d389b23b322e8c1d70f9515c62b885c5922216fe19189d48ae326942df85c5117a15c44888db90f5e1c940eb887513ee15147a98de51416115c19d86ad035a0c3c144828706220c54118817d014e09ec086805f00ca42bc1cc89ec8b8b167c45e85c1861a253a2dfc55707ba22f44888db90f4e1cbc56089808b3f0cf4507450f917e0cf444f44f9811208b224fd0271e0235d224dc53f218912060f18fd088cf07ec0fe8704884b2074211c3fb0f81107e2aa8291051a1b6c34090c8882b02947ce812687c70d141f143a581b20f441d243e38c5e3efa1efc7d110150ece5fc82b3191104be638823f025d068e00282f321c5007e0ee82f31e19001637d801f000a068c01d83bf05da0da408e811907650efe7be8f870d910ece33986711de60bb44168f5a87530bb477943a5800e004405f439b847e2c621b6c27f1fe50b1e3e88290855f08fc12382af180909265a18af702ee2e520f9c6ad0625001637d8005004902961b987b4804f1aa414a40258736247465f401f8346087437d801f0346087c0028249004e2a1415e803f0d92185c32c85eb042e369c04f836d02b2005c0958b2f142e0b1c012824317262ddc16b8b94804b32dc58c8ca9196a2df465d8049075e00940f9859f014a4002163c239049a2dfc5ba82d71701009e12486fb03460b1c0fb8df7000a009c01d8111138e178410b8e7d1b7e02fc04b83a50d92196413843a583ee39f4349868f0c1a189c302402784921bec00f81a3000a03c410b839b0476185c74b8f090cb2027c306821f03ee009c50b85e10d25009e5d28243196e2c646548cb5180a01241ef802684931bec00f81a3058e078c0eb821f03ee37dc00282051e8638342f085eb000e002c007803f047605cc3b58a4909f20e9450b839b123a09221d2c493024627d433c88df1156137406f83a4873708e41268b9086db07dc6fb8a151c3d0b1e10e8368834700140bcc6fb015904be63882391901045608a8117847e091c61b4115984608e461040ad9e22344c11c8c8a813f0dc41b9842500290106020809f0472093c63a409f990a09146354041848e0954702401f803e1bec08e836902261984002821904e1007e332823b000b1bec02086c9000a027c00f87871b520ce4311409f813e1bec02080ac800b027c02086fb000a02b671d866b077e1e1a002c005003f1bec020809f0d9202b487b8a5502f219ba002c6fb013e175c09780410d921a140eb81e3000a02b43c3821f12c61204237801f117222cc45b83b3116101160228b95049e2eba022c259049a3382020c041022e18340d1800503f61bec0f18363102a427c0048017058e04bc0ac826304b6011463281150cca087c83f42c78df6045c7a6401f940e245400f8952822f0bb408b41a5850e1a2208bc1a303f61bec849812f0672045c7d441a386e20dcc00a846f1dd104be2a186fb03460884097835904c2098c02081a5024104be09781a30df607ec1b282c709fa006c08b42c79492150c0fd86c90d9a1a443558c951506006c6b2866b0b92165a110c095164e06ee64a86cc825f068c17086fb0a8629bc52490fb091e001405681fb1ee61a5470f8a830d92381c28d8529192a01043878e210022006c1ac813b025e39f46b285d109be06ec0dec9ad125a0ccc4aa41bb837622844788f6b125906ee18f88831ac2234a0d1c6fb03f6367c87d800506c60da4130826304b61ed40228f731c3e39f42f08115876e19c2022c04506360c94478404591c60c7c4af40058df601142a181150d9200140dd81a30cd637dc0be8369023a1e1c24f8698834701142a180050df61712002c6fb022a1b24022851303f600143378a650bfe09943da8692800b001437d80450a86)) (q (ReplayFast.packedGroup 6 0x5ac8318149029e3c54450448d9caa3a3434b855a8757123409f85370f2e0eac0bd49e59d5612d24f1cc0f19e6126468448238a2e132441149c783de0f2a34bc4e71149029627780a48ce7150434b438d99be0e3433940ab818a3a7438f80ab20f5215e42b8afc9323019481249118a1e2442499c19b018a3cc46cb86e887bb0f3c30f83dc909b2644139483d909a0c8c41e48cb92660c8c4654335923623cc19a88d6935b2f0459880ff19f926a62be8fb8879737cc1e5499b93363ef44d249a788863e824cec0df08da26724d1c0fd02062bc2080c101166926764ce842a934321a44de84491389267621484c50a2615ba430c44b10c126660b184e91d61260e4ef8323123124764f389ef13f210c44ff43738e3a06ca1b8c9e3123905be0b7902281a30dc41b980d08f2b00443ca4981812a38ba4bfc0911dbd25f67f78d5b017925960038011016d258e2a1882092bb025408c8e2e84ff09fc800495380761c740ab838880af02547b3405380a6015a4a8c52509c90a3e7f0828e80b70f4402d494f893200124a6c55521a5252e14181ce91e305f41768388804f0c24013474b91e208b21dcc03b0086103a024cf0907721f02017c5a1005e01241d7874b1fed250e08d80bc8317062c0f7492d9e12387c706492b8ca20db232ec65d1df1248e2d68eea924317e405648f5810e3a442f58f9a86532484194832d11e92486475833311f924764f289e9088e27ca36eceb901be18bc36e8513098a39ca468c8cd11960ddc4684913967a2d5424c8b5c921f359c3678c95008124360ab84b91f6124161e98d9f213e1b4247bc0311d8a02da478c0311dc5237e179873c917f13c400248bd88c60f448218e428f77111c1e787bb1aa522ee22a896489bb0cdc84744218842137245cc03d081106a60b781a91c0120761e8846301b2207244fd0970a5518d635786350a8a356c6b3901b113e1a4a45bc14f1fd122d605e85411c7d22ce6ed8da688df11ec30b866c87c711bc1f147238df211ac39148b18de21c8a455cd231a3615ac62e48a19a5617f244fc6b7205d0f8e07683e29067044479147e9886e32420cec371033901ee177807a821f043c3f445378a6e20ca44ec00511ed1f5627887d491371cec85748958a222aea1f5c73b07d522368238ed082d313540b4488983f642c2441c551206921d67bb8e0f01f22bca42dc1af0e0e3e7c1058274900f0d14403485781ea2c0a418ce0d1e1d20be14187b4905b019421e810c9047036c0fc8fb68f2705543c9481d8c1a048a405c3d90621201e076862f08d63efa3fdc61708e642dc1ea8fbd06fe11cc0a580768fbb0f3c3ee459382aa37620cec5810b2606723fac43f089625044a48e0312891f762188ebe8fab05443c9469d86161a7418847d38e0a3c822e9c45f07a20d1407685d3084d1ed60d68345062a3c5a3d9c14b02a23c523cec43f19fd18860e890ea870b010c1e240d1884e0052052c385095500de2a080db01a20d140528ecd1abe05c40fc8021006e18820fcc1f903f609b2285c4830ae912ce00a8f9e863b1e74166419f90ae0c7442d419d8c4e0dcc7b08014832f1a6c0cb40cd8a12142c0cf819d0966033237bc69b0ded0e06208840d07023b623cece5f05951dde22f8ea08ebb132c6c1475981da42f23a4cf1521791cee0fc81f704451cde0d683451c011b962a286a718da1b34365861120361b92357c68f0d5d0ffe342847e87e30fc41ff852a8e0b18e400a8dca8e07264c4d48993132e264c21d899c86f30de475446d981ba26620c0c32d030119ae336856b0cd519861a386f11ad6406c6f845f181aa01721a4c34902bd170630480af2055167e5f78c110ad63032287c32303410f7640f877f2041020604080790bb106864ea8005922200140d08a7b129e167c0d0850f13ee0f7443a833d09761e8c6ca8f2b141d0cc637d83308a1f00145468a0687bb06843308004839b0bbc39e41a187ba00140e6870303410f7600281cd0342074c3ae407b829e01ea0d0c1cd0b3e27dc29c8005151a068c43a81a1125626842268a6f134e2a3484489a08343253c0028a8d039a068c43a859f13ee14e4537850f034211341ee450f9c9628220e6c9a5000a143c2e088750be22a3439d882f10620c744bf81d3039917c61a181d3063a260c17787888b83143c5f680048a1f143c0028a8d0b82268c4a681a1140917060028a8d0a1e167c4fb85390b8224ac4d0844b21111706002850f0b822a343a4894a8b83392c287ca6f0b3e00144d38a8d14de282450689f7089614e41eed08707b9001628780050dfa032a287c50f000a1bf40ed8ffc8a1f26943ac8a6f141d0f7677e8950800b244428785f10a1e00147c983dc8a1f0f7417b85c10a1e22e42cf89f70a7222ec22586d9219621d42b887a50f5e1ea43b087250f7e09ec304881f20421ba4569861d079a030c74c88b48db3170445c859f13ee112c1ee82f70a1e14e484488888b83170436c85f182fa17c236cca0707ba17040d6859f1c4202f450589f710ea11346dc87a90f7e1ebc39287a50ec214e413d881f20421ba47dd861d079a030c74c84868b83281c1ee833d0b82283a368c5250a4e0c3a2a4c5130a4a1b2a1eec3dd13490f960578e1487bb281c1ee891114de1b421eec59f13ee281c1f283dd000a21d42a484ba87bb0f9450383dd0e0a) (ReplayFast.packedGroup 6 0xc8c0ff90bd068a030c18a80a7064a0b0422681a700be0eac4b483ed8bd6127a1d5c1ad068a0c5400a86968583005434b896683ff0b8c6a687a3033a03c41a186d300ca001c2ab8323090e1c0485e80bd0186029c73a89bf134e270a0cec343000e1d641ed831905c635343d18dc3068615147a986ad0f5e1c943c18109035a001c0b580650aaa0c8c0ce90bd068a030c0708315014e1ba40d3805f130611cc30b849114e20f4c160832512d207fc30e867c858311cc27b813920a21ccc7c08692833b01941918441139d04261a180070eb20b8c0788343035a019400385550a660c8c00a819d0abe1e8c3d287830ec21ab41d5810909e2054c2a187b9079a42f41a2876f116a030c18a80a70f66129c1ba8d4905820ffc86189b28583185c1f6874082130b8c03280f106460674299855f0f5e1c943d187830686001c85e80c3014e0b04084848d09f611fc3ee89c488ff019423f44fb814e0c8c4da89bf06ee093c3bd448d85c60c8c032834301e20674299855f0f5e1c940538007217a030c08487a30f06039c1a283ab0d5a005430b83ff08fe3b841e68a71049e091c24a8a3f111a00ec548447f864626f21ffc32300ca273a1d5c2e300ca03c4191819d0aae12241d583cb800e13c41a186ad01e21b4c03285550aae22d4053870117850eae171806501e20c8c0ce85330abe1ebc39287a50e6a1e8c3c18343000e42f406180a70dd20b040d389cd1376017c77087dd0a120f344e18325036e29c44b7813b09f50de687687e286df0e8c4bb42e386860b8c032832310d10d0e18f80650646263a171d0ed000d0b0619189c906323a7c4db41a982a6001a0ced07510bd05fe22b886082f711044e6416183fa39aa09ec33f0795019619f800703a61b8a030c63f19f5001e0b08065027a001c03082e302fd05860308323000e25c2030c34300ca13a46dc87a70e5e2b04030406386be08b2030c16100c21bec3ed4061833a01940b0833b035a1ab4188830f006e001c2aa81b900c200143dc83cd0c06018c6dc85330f5e1c94053898902f609ec160810d094a36320bdc7af0e4a1e943b0898904f6408408689791f7a3632031c457131101860b28db90f5e1c943d3872f0f4a35ec274813f0a6e05ec1b5898913162024031806108ae029c37480cd0f3d067601b800710b1058603284e91b721e9c3978ac10a66001c03284e902c2262a0b8c0ad04422dca0b0c9e512c101960038325113100de0b08037000e0b8c3ad806482c3001c01b832312e1019601b8323000e0c94447403783ae001c19f8f95099200dc851836e806f424c1b040078ba206b403280070aae06741a287370ae206a482384c902c205c437586ad0bb20c3c144803707560de428743ab9b721e9c3978323027e387423f8ea705c202044de4037800e155c01b905107fe143a1bcc6950a86164a01bc73709920d14823819d0f2600dc4e340658646001c29985570ba206b41a287370ae206a4823816109b605c41bc8f210d6615dc85c80650dbe097c144822f03de00543e98f9d1dfe080c11e860505c20aec4878e47073218d4289850f091a3db43d288ad0ec20eaa1bcc557000e174419185330e021bac6dc87a50e6a1d84356837914fe1b2c364850f0a8a181c4ef847f0896151a375c007064622ba2e8c323000e0c7c4c74547815e0fa428490c688ff0c8c4e243ab8646229c2258609015e0f9c49b83771152377445243798d0a1a5423f850e800f1c3c003436f83ae0cfc7ca88231c41001e1a1800683f30974111406586f21baa003c1f91b721e5c032800709d20cfc2aa854705da0c7c4d781ad06de1a6c509436f8d5a0c3c14482870ae205943d3872f0f4a35ec3d18837010227c41d58e09141604ec3dc8e4701d20fcc74b4065800e0cfc2e8887a800f1eb422b81f91b721ebc3928065000e0c7c4d840658f5a115c0fc8db90f5e1c941768065000f0cfc0d686ad062208bc1878287208e3d6c07880a704f624a41b7800702e21ed2032c1b908ae03c46dc87af0e4a1e9439a87a31b8614cc25a8811101e3f5c13d86e9021a01940238063019a06dc863813b134a266c74b40cd8a6603323d6c7ad03f102ae21b80aa86e7024c1b947e587aa2412230c4610fc92256191904a90e703447e0437186e22472436c11312fd216e2008942809301246d343a5874a25923ccc1530f3116562028922833b16540ce47fba01a065224fc437093d0ec61d8885a87032f8c1c04745802e1d12248c49111291f963ea87fa8f5b0cfc3d685d110f91eb63d687978d0a1a543cb47ad8f5a36e43d3872f0f4a35ec3f287a28103411c35683990102226a3f2c2ed035a0cfc356830f05120a1c188822f0ae238848238dc30f0613a42a387e502ca1a6c4508005091e150c72384a510da02e443980ed1c86252c2a689e691431f94823813f075605ec436805f0732226a3d6c33f0ba20c7c42e46b781da005478a45718d6e3cca0fcc8c3118a27a42b887af0e4a115c19f88a11abe07e43d68ecd02e224a60d6833f0d5a0c3c1448311046208bc1768f5b01e209ec053810d00be0dbc2ec89e7040224ea1b7c6ad001e0dbc4948477016e2e64360800514a62e8a3d6c9e908ae14cc3d688a293db361c16949e9867e174441d49e784020a5c2cb8693072600cc76d869f0b461e1a450c0c30dd11e5e23f80048d2f))))) (q (q (q (ReplayFast.packedGroup 6 0x150c3fc84b7000e14cc29a8803107242240cb842f0c3a027a00ac00f0ff20c8c41a80651035003e3fc8015001e117c2c78323103620a437e80ba801f106c415809f01a2099440d800f00361bf405b80248b1f005423585cc8b030cec30540bb802a14fc1ed800f0b1e006c2c0859d0c3602ec3668821192a08ea2ecc2551915156e2ad8cbf048a342a2e8c295059d1736317809e812304440488edb1ece0b422dfc4010ad916c600b80110c1a0cc480c45938c6e1dda2bbc15300c91576117882e896712cc25d455b8472093c66745478a8e328c1228c788a8f08fc12a8cce8a6f263c19188f2887b110c21e89ba8a270c9418d832111d513ee05983d509c913c66988d0d1a7a194469b406180c233dc68086411a050186030864b0c8a341a030c06119f112ee52686490c9e34e2259c6470ca234ca24fc78700821c4c110449d83461d3a248c239168212645c2448d849a090c243cc05093232d223fc543091e3e34020881701661afc35d83f7113e1f2213ec27d04721df223bc35f08e711cc123825518a511ce611824f1855118612c8d0a87ff090c65943ed96a6091c5a743cb866209ca1d5c95301790e7e3c38b2d0081032e15f80ca872716a46c84383a1ba3f7a1bcc1e321e10dbe4c58927061a22621b5ca6312310d262a090e08687298c472433181be12ca18ecc13054e0aa414c8bfa862b2124032887685c716c42768e0a833f067c032883e85430e6411688251e8107fe424800710ed073627f84dc833f067c42340ff9096019443c40f997d2215c07c80ff167506de19b88c6835301e41cf419d85a604cc16641638a4239f42e6894c82871bfc395413b936224bc18688a2821b0a8466c4109984e246a066c43f08ae2112065c2bd116612aa062c42d09ae1bb2032c0330df6032c03240b98aba1e8c76789e5125d00ce1928005006629bc05c84e1062902e60198005000e249c05c89570286033205cc0071f56249a019c065067a00142708533017200cc6e48a12806700cc00284e10a66157405c819b0212019419e86ad014e35dc09d84670aba1ebc392845704f6043402f819d018a030c3d487bf0f4a1d843d18d9501e2155c0ff82ef1e16058c05e8b9b0916121c6c081a91d9e27ea0d4c81f204218741e68edc82c715743d487bf0a8a372441c8a0307a210b430e86370c66194c3498e408173001c4ab80b900ca033601980050a6613842ae87a51af612743d787250e6a0cf4003880112b2115c1b58533019902e60038957000e001427080330a661574032833d0f4a02e43d487bf0ec225644a280a9128a03c42ab819d103e40841ee80c30c3a0f3474c8948817301940038957067200cc07880070aae058c17780330aae001c078833902c604ec01980a7000a1384299855d0f5e1c9422b827b021a017c785819d01861ab419c81a50f521efc3d18dc30f060cf4003880312b206a44a080b912920f4444d85d71b9906a640185ef1ae222344a483830c3e1954752406594de06dc4d881a900c906de0328533000a13847a84065800e24bc5378064819b029c13d819d021a06dc02380cc82c7079c3e541098f4e1cbc3d287350f4636540cd813f02c63ad485690c6806700140848033039a0cf427082e28633151476b4033864a00ca0ffcdc9118900ce00281ff00660424270833d062b2b144c541ff800a00cc0ff88df021107fe27080070a6607fc2ae87a70e5e2b0444541ff800e249a066c029019900ce084803303fe0cc42ab80071f250b8e562887c83ff068c019c109006607fc19e887c858305b46958d7e83ff00cc00284e1158a07360038850810303ac1b74033821207341768109010200140ff8d4d0f4636540cd8e8f064e0cf451b80051a9a1e946bd84e10a6620e446286ad0f2e00ca0ffc007067a2562040c08103533d240024081821207341768109000a1ab427080070a6628dc2ae87a51af60ce40408797100600ce01981a68103001c4454033946e1ab47b78033063a0c3c100870680670a241438a53057a361c0198223045a08343c38f8d0bf202042f641a786720b3c1c982d305120a1c100888d1f3e01c4105889b04ea09b42e18f348213069c08481a310b9069e0d38109000e068c428410994de06a4084800509c22b144d841a98212001c4974109800a3d14270800710a204244ac41a79e8a0012084c6a5000e14cc4ab869b06663de43eb87f480cb001c4ac800509c214cc4f24007800e1f6408340078212001c1718065020e155c1a18e810692030c1918533014e0674192896e833b115c2df4109835201944c18065020e155c00383431d020d2406182e308ae143c27085330c52156a083c065064627841a18109020e067400381ad034e155435687b91b5e0d1440541a78d5a1ffc230419d820e0d0c0d686d30aaa067435687b9079a069c2a180650a66155c25d844d01521e943b0905f07d1069e0038109020e150c827834308ee1ab40ce80f102d601942ab83230eb21ed40a58fbd1f86270c0bf83ca833b041c0038109068601941918543209e11dc0ce814b1cae21a20cec3790e91041e00383430eb20b8c003810909ee0d0c0328533064606744e4831908820f3c25d80a9217a1e8c3d287af01861e0c3b087252042041c4e9805f07d906761718d4d0f4a1d843d1878306861ab40ce8007021213dc0d680650a66) (q (ReplayFast.packedGroup 6 0x2eac57e86770f41003e0fb84bb0d5201f42a280db08f21aac356804f09f61b2404181bb00120834294862102de01b44c183f9001e048c10f80db024a0764078803704f2176a01bcd311a1a33fc31b8a2b006e0fd227dc5250a8a1af434a840f20b61ca225dc07d0a8a036c23c85550d9a1b2c30882bf08f6013c71384b3948a093456d447b835a0d143984479877e00240dd86ad035a0d1436586a5061d01b60fb806c81ab1d241b4407d83ee0354036c1d7067e04f4036807c88df0c84470441187ea242421d890087eb114421f88fe81ab05bc2a280d51c9a1c0206ac3f502de1c042a281d908f215bc2648dc701aa1aec20887f30e711046264852721ad03560ec84790a8a15bc26481f70822102428a875b0a4e1c2c54282bf038e2fdc06a860c87eb05bc3948f1d0e01018603084b30c9a12ea1efc58507a60f7a0b7c0db08f6185c0b78123207225447068e470f3d05be0fb816f0b6a0fd435483430bc2189c23743f582de383423d861701b619b41fa81f709f60a0c2a287391c8e34ac394416f88f6185c0b781190a8a102428a83d30d9e07dc38582c50d2617843cd846e82df036c0fb847b024a02cc0b7466d807600d409144158b5219b20b7c16f08291e7e04387288f37178480247979c1a102239cc5550f3616e60fb80210c1a16e22edc24d16762dec5e1892b178916e6021840a819707dc0ee80cb17ed166e2cd83ad0b72176a083c91913060e3c083895713060c944c4838f00ca054c4c1838f14260c344614685866209c21c7c91914220c9454686fd0f2e1e7c4c4838f1f4a37c4287868511861ce44ab479f806621ea3cbc31f135d1e4e5cb8367049e2d945db477d857e0af4146477b8a46147429480931f8a060c0c647578eae0b7619682dc895712ac246476f92ca02dc1bc809506211dae0358239047e2a223afc90f012a01023adc53f0d9d1d6638e84750fa11d3e36a875e8e93038c3a0c31b064a23ca02dc05b0c7642ac426405b80b61cec136469fa02a1f322d8c24d04b2314c66a835d05aa33aa2d0cb53049e2d6a2c0c581172608e45bf4581849a090c657417782ee1604126823915e905de0bb824d048616820bbc24904722e040bb8b40846f2bf45dd8b7b046e2f120ddc4fd0375168665881771809160657b8243163112461228cb2891b00141d7c3af049a093c5dc8bc909322d2a20ec6ad214a1cc2146c28d142d0ebe4f18259149d0a362468491149d07c63568580819f06f42bb833480db02d40674069826e0c1c632828c808f249419b8986804701043c38095003e02c459780bf004600f42398111023a011c036824f18fe2f7c5fc8b0f190201a40bb841d18f501b63c38041012a02fc01e80b1014616c464d8b13193a0ebc0718c9302ee225c449889108961a7c2f58988808f11cc12a824718fe303c5f28cf9163e168402383af00da33841af8d0a80db05dc0f8806c8e7b17fc03d45b196de378c5ff400f801e16c22aec00f0ab90a8600782a08e77003c3d84163801e058a18cc00f063104f6007813c834f003c0d34697801e1a5a39ac00f12f91cce00788bc8e5f003c4a54635801e18d2395c00f10390ec600783b08bfb003c2fe46e5801e1b92330c00f0cc11836007860c8e27003c78b470f801e1daa383c00f1f39034e00780d28dcf003c44d4693801e1a4a141c00f05051ad6007888882d3003c0b446a3801e1b9a2cbc00f11191566007855880ef003c03b4481801e38421f5c00f207d0f8600783ea87bf003c6d94399801e345a1bcc00f0e0d033e00780ce86d7003c1cc4343801e39f2037c00f00dd07760078e488293003c71440bb801e1ad2041c00f1ab501ee00785968043003c0104033890205f41bc401f83460bcc0ee834311be0da4041801f1dee2a3405d86f300f6054c0a480050662049c2178033122a3d2c04fc7a31b86027a019c3430176054c46f8a8d006628a21a1c00f05e6020c00f829706863bdc0ee8a8d03460da41b086f3064e096c106826711020f8402090831c1a1e6454282170afe275c00283df06321a8c375852f0066240c1b5891a8dd70c9448a46298c52095412c8b6a8dd308e458641b7836e23a2371c261024d1b7e26c84c91d110a9e15382ab193d1b4e49a832311991ade72a89b9139610ec4ec46a59abe27d233ed0731832219233ccac71d0e295a32accbf19921924668465398ee094c5c6463397ba0954319464b985e08fc623463384a62f2a314cc9d04a62ef2305cbf70d6d119e233860590320c8c3fb45cd83f607dc7c644678c0a119c0fd81f7008202b40fb81fd06b61732302c1fb03fa0c2c2338605064a1fba302c31b08cd173635f82a288cf119c402831f0fd9163e00785f30b9639f42cb86790d95145628a8f3a8837003c0fd8f64817702ec179841a817702ec1f0c00f03ba0bcc00f80830e7a0da47f28dd31e0e1cec1a186c30d761afc40b8f8d041a1a0c01c83e1063215e205dca6f0b1e068c0ee82f3003e020c39e8dc10686096c13380410476049c3cc83df08ea019447088e90a5e02ea2cec25318e5163e2c788e30b1e0c8c4b6831f11be257a2c7ca8d0a6b25c425bc32311cd106e00f80830686096c6e043438456421411140d1863e1bf44af40bb91b2237435283330685027e47984b51235006e37d8024802b10041c1400f802a003c41a4015802a) (ReplayFast.packedGroup 6 0xa5c15187c7104d152e356876e84533ffc114445190d60194420443f855221fa014c645005103362a580cd088624221d1ca7314a2126453e40eb874603ac213443b887e10ec228897a887f25d421f89728a9703344234525987e08fc6144513992a14aa24fc4cf09961254289405d898a132402e448d988a191461f41e3817a02dc20386bb1a89036606c824303c5105620a80330179105637e8b7283c708fc5b641438dfe078c1b481e3028605f21eccb71048e2e820f1c1e305c602f41ec86ff16e605f4176883087b3078c17180bd0dfe009437f8363091a06340f081e305c614941ec8263082a11f43ca825b0cca08aa20ac09d002e00243e08fd3093e1af401382cf00021054081449f8a7e000c86d448d8dfe0d8c0f182e3017a08ec24682630cd5123617181e3017a08ec3c386ff06c617340f0834f009216a478781a104c619bc2b1848d213e00247e98205075e1784349448d8b9a152a079c4b711b503662ce8b88800314d406c80010dfe1b9a06cc0f300020b8c29a870f01e207841ac80bd01b21e1c7c685f90919036638780f100020b8c29a80bd01e60d640f0883102b603647be8009006a063419c81771f5e21fa0c6c5f9213d03660f0883102b6001470680f105c602f437f846704760ebc2d98f8704c2002401a80d9213e158c2a5417984fa05e41268247047230847798b5082f330dc121823f16a63bcc61140cb819602b2000c18d000205e429a418d80021cfc06540f38a6a038c72240018a6a038c00040a5806200e40c640018e1e03c405280570a6a029470680010df639143cc8f4d077e002401f84fd213e3a4c1d788bf0955029629a870f01e203cc052878681e714d42fc80f30f1a0702079ce450a6900063a2870f01e20004079875a891b096c84f8223044a17ac3ca40f3800214d4071876708e620541b040a58df63d3424f40018e1e03c402b853501c61d1438780f103ce3834078836906c20004130833910ea03cc01a8dfd1f0e081400b879502ae029424647678e8a402c387449f812a13f424f475b83ce0fb2230c46117491d1629a80e30fce1cfe37d85348e7b1ab485987308e7319943c3470f8e1e14d238bc8c71b9223a2387c1a310b11b9e07183688443208411087868a9716142a546d3815a3d0c01246ab865a0d5c3b187671b861eac7c28dbc84ab319c12a8c2e8a9716342a546a586fe375c4098a810d1a0f4c03d468b8a62429a281c1670a050f7e2be83de8abb07ec2ae40d781ae3ed223cc1fb08f119f617888b68c9f00ec436416182c2119a313c1fd0cf601ea285c1a50dcd0e3624a8744837306e41c686f909061f042858323069e0b8c70b8e5d1fda1b4c46588d11a5210c436e88ce871b0c8c42441b9864621240dc8e5d120506e619182e30df2142c24187c1122206e41a7838d0dba242a1c6c323120e0ddc1d384310719152e387850586861b32281c54b0a0a140c26e454b8a961a6c3ba873e871b0e34694439b87362c3a310c06b04720914568438183f616142c685f9070117c611d8f670081058e0b189bc8bb708bc01045bd84763f947c6451380ba008216cc2bd1fc9040e41382a302b604cc7e740fd81fa31bc12a8cc081fb08fc1228c9281ef03dc544824f152103de123825515a103d607a80f71666040c5e940f781fa427206cc0d905b2144c07b8b008a4b11ac31785bd0df21492248c0d9162203dc2488b008203176c67c40d981b204022edc25519010fb62ed824d07d916f606f80ed04c216f22edc3ed04a6308a2dec6f908d61f0473787228b3704dc167458f977a093c5cd4415840a3df420a4525885610a42628f5c805300a42cd451389221a2c16c44fb91f6001c4ed44bb94661c5c57244918d16268a23cc5c30e79037628980dd063e0c5c46d42e986460ba4442446398720b5c61d43f587ea19243278d3e87eb34d43218d36820b082c01040f781fa03dc57b40d981f60362080cb37020a040215acc8b18220ad468741f387fa35e20e3ca6d091505fe6938c99056a306a07acc4f16ae03d45eb417b82fe05ec33e417f82fe21942278a1082ff1134225886682f7071c0bd845d02fe270a0bdc1bb02f6219a0e3ca11138211740dd414982923c820ddc1bb1396110c43241bb88ae10fc431416f8d6e0c8c208414b829600820b1c323120503ce27e825b00123df411240dd91b20c8c4ad40d98d162cdc0798b9a80fb01f46758239198501f6127849080db0a0c2f88020801f01f4848807d00da003c065c3bf00760092036c16f020e01b413c80d90646003c2a2807d01ba156c2d78025016a032c20083170f3a23b206cc06d001e151403e80d901ba356206cc89500db01b406c88f902c60c944b6416381b201b403e8545001e03744c6831f11f1037635681ad03e60afc36540db835a27d40f940d980da001c47d40cb8db213141e88ddd08c603640fb80b301b61834065872881b715140fb846301ba41a41e886d901b216f42c784c502c61ce2007c0db0a8a01f40fb83db08f212ec29486a90d5a1aac310804f0376005c01384fb0d92020c106800f038e3f4c167821b043a08dc12687911221071e25d86ab0d5a013c292800f03ee1aa403e854501b611e427d86c9010606ec1068529002e009c14b83db092e03a43a782c30992071c16d8037806e09346728cd905ae32b201bcbcf1776))) (q (q (ReplayFast.packedGroup 6 0x7bc026811e82ef132c26083c3043e0f020a1c48f20dd050625b888e823f287c1268a68809b013402b806b047229a2026ca5f048e29a2018c23f1445006e2258457108500660a0801b023e013401880191f1a16f42d7828d02ee0a84126824302860aa460242a18ea220fa0bbc01b0282047c05380af064a21520a0c01b023e01340188019003e0a840578f8d0b7a16bc1028141051a00d42c685f501960d740bb88930d3a1d0a150c01b003200c4026811f003e3e342de85af040a0a3401a824d0486050c0bb843f1809048617c858080370064026811f05da0a840188121003617347c685af0a9a0d0c01286bf059e0d74361820110de007c23f8131079501fe03f83fe85433e3415e8e97000a3c24137c77d1f19050e12682431961006e00c804d0035048600c804d1f1a16bc77c865b0049047e00c804d006209bc02680190062048408f828d1c8a050a146c359017e1d2402c800b160a0c2a0a1c04d006200640a1826f86ba00920a1c187020e048477c804d0032050c1378239171a191c5c4426f80320134460811f02423be430d81f7006228b4012835f0d861afc6d680d31efa09bc139820b03860e620e0c07f172d050e0908ef9023e085c026826e824316bc08fc04d00323e32026c11f009a0cfc1b1817d023e013419f83630242150c6f78748824316ac35e811f009a0cfc01881d303ae076c1b18121017e1d240058fcd1f650486090811f803200c41af83bb023e01340e981d703b615542fc81fb14de1bec36186bb1d86186c08385a3173a07fc13d8225145a097c12e8e27051a2a4c11782a10915047e018804d03ae21ba026c04d082a050c5b2404d83820eec018811f03ce1e64737818d00123df414b809b05e605d400c834f04c6096c4378bb316762f345bd804d1fee0bac3a64429952a2a5c29541c1803207042144485945a091c51144298062047c0f385f900322d9430d8a6f0b4612144378428890b097c3f54429973a041c0f38b73051a0d7c27c848a823f17e408f814087b30f64129824d18f50f665ca824716cd05060d1861a823f00c400c85af0b4629bc0d1810702820d7c5ce8225045a097c08f828d049a0df43228253190d0df61298c80851b0f643238645173505062d78120806300c40a08b6500320fb20a0c0310bf2050471980090c2602fc37d812180322dca018c0310346436205fc2ed040901661858fcb056e034c7be4031806200cc86c403180621534761859100323e3401285af0d861aec35f807b1df217dc05f90d908fe034c10282ed00b210a2069cf8d1dce010c01f828d0009016686c8f8d040a0164069813702620b3a069cf8d01a600140ac828c81a7034c3a7405986fa169c090822b00b20e62069c4c509de1214069842c88ff00644608ec30b2215347c685af00f617dc6d687b9092a00147848e69051910a676185910a9a3e342d7807b0bee3be4092812900a200d40438205073212f4271837087330de404c83990b3606ca05fc01f21b100f63298243047e2dc2018c1f10e921e2200cc0bd007a046408d849d0a9a3b0c01880bf012602c400c847f010e10a223fc12f0b5e0ea403d83690d8612f2214c03d006202fc05e801f0b2a046408d849d0936025c08780190fa20dc423f8551085213142658ef90e7e16ac1b490f902f9127601e810f0162127432d857b017a00f408c8019006202c424e813d00b9127601e80bd023202c41b483a9015900f624e80bd0dd200f4019803b017e3aec2d784af1df215e437981070caa049c3a2848504e2085c125873f0eb629ac3238a768eb72ad411c8ad48e8b024c2a88d730e1f132c37346558dd200f42d78ef90af200ec75d84af06ba09ca2bcc03b1d7612bc1b490f714de041c13882170caa34c411c8d0c807b1274374803d0bf2186c2d1822c807b02f400f87d1102e1dac05686c30d761afc02e873f0af21f240eb803d022d1ba624e83a9017a007c176817d1bc6150c7ab87c90c361afc49045b98736091c2dc46c7952a091c56d45b98dd22c3a2bdc21504e112f625e8dad159a08e455744bd80d608e4565445b9efa1e5a1a6c03b03ee10bc08385af1de617cc77c86c30d761afc1fb834d0822154431b8427074a01ec26b84cb08b6078c6a285b8869b0d340328a2888ff10bc47b8707110e02cc1b840a58b0a15ec052835d04fa186c23f8c37189e090c2008b5288ff093411c8b5110b630fa052c36103ce047c08c8ce7049a2ed203fc24d04722e0a02ec0410d7e1dac7c688170082017437d847f097a02940f18f8d017a1004202803100723c2c03186c70bda172403f40a5897a11fc0208f8d00ba1dac40b80a503c512f623f80411f1a1b0c02e876b102e1c3c25e86bb1f891c3e02e86fd03cd1b9e3618dad0c36167635d87cc897b0b4c0bc447f85da167208bcf8d000a361c08b430185a6209c0004117822e12f202ec70f00ba0b4c37380e280bb1c3c02e835b059a3e3401c876b102e010439f847f06020bfc3e6447f803e3e3401c805d06b616ec02088170ed611fa02ec70f0f96007c7c6803906be16ec3b588170082017423fc47f0e7f1b0c35d905c80bb01047c686c3003e00e41af85bb0e1e06741668161022204643b5881705121aec2bc84050c1a0c646ea820f00b91c3e373801f00661bcc1b789848dcf007c7c682970ac616761af81788ac7) (ReplayFast.packedGroup 6 0x101c1fb871d1b0e0b4c20f428f86760a3a153c36105fa0a3a0c7c0230d86008c35d802300320bbc0c78f8d144a01e437e81f30806389c721834905fa29ec1f6835f054e04e41698185029e3cfc2cb42a786be0f6400f800507fe14bc03284e10de61bec38b8849020e115c15343ff90ee1bac1c088e312f609ec05384431735063e01182ef00320fdc1ff8b27012a0c24001840d0f9a13540c7440d899e063e00f81831db6063c1af819287ff006417788170ed61672177c01f0a2e149c09b83fb00ba3e340e9877b05de107a1fdc5290a3a148c28b83071c4d0f2e04a8ec0804711dc0208787012a1bf43af8545165e02f441382d300450dfe674837f0c9a190c690437f86fe347a1e1c0351ef90f062be8f42877713a444243a787aa1ee21bfc6471a49095e12b87990e350b9630b8018839b422428081cc82a313bc352837f0bbe0b920a5c15102950ba617488fa853b18ec2a884210a550a6e14d829c870b007c0ad4381800226221bec24d049e2f2a1bdc1ad068a06942ae83108377033419181ba855b25a4221885285070a0c38942a5803e1d5214dc2a517520a6c5d842a5855a0a945d3400d83fa003400e8fdc86b31d54212435584f609e4434422583ee07ec0204209a05214aa0c5c4db098e060c76d8192809b0d1c823804d0d5e1f4a080c787073e22e405e404d809a0d1c8238660809b080c1a390470c6a3c84316908d0d6606940268b29020242e40f581e905e20822080c25f045e08f41128707031501363c38041017a047412f804d0bd20dc4080824f048e3272189c37d17350be61918da3119e110c46a42f790d2273c2218982858b368c41e42a1887a273422a89b4851b1afc3c34251806a0e12125c31d05960002120c6cd03db1ab464a41b583d60e0a0d4c04f0a8d05de0f5864a828f094c5af411380723f142a08a5281930b3400040c7991e114c83b408f807602fa046cd450be101e6242824d04a62a22026c78700822574113404b8bfe17cc0204043891e12540e9815880570134021802b0226383406482bf011a012c5684043809a05dc26584c10792044c0158043091e3c242da81f70a3e124c24a84cd0a22031c03c82150112023c20d80570702103403d86bf0baa15b41e5814682ef00ac2478f0907f60fe4016414783de047a089c48f0926320a026c04d043a00ac02185b5009a02fc2478f090996130470682f10436031c12583c9023e11c40f740c980560d64047404d8056123c02684931e1207dc29085e30631023e247806b0c4207b4146404d811e0132063c4cb098211d4804408f83ee00ac2478f090086125424982950a42144426086cf03da0fe414681a90bb601aa026c04d011e0236127808c811f00ac70682cf0086123c7848495099613040f683f9051a01ac06385e3079202240ac408d8056010c2478f0903ee12542608ae515be18840468a3f07f6025401081a9042e0b5c54e404d805601347068297074e123c56b8abd15a219dc0f6828d00d6031c2db85e3159e16642ee87530d0d013629085111c81012e01586070086123c78481f7092a1304310808d145a0fec04a80210352085c54d402d811a28fc1278a2c80571334260824100560b0c01684cb07820f1c025828d00d60af40268203042a0a8404682f7018d0236126825915a100b6120804b051a01ac01582c9009a148426585110982087c1e1802d0d9d012e015803f009a07dc26584c10096188478d809502ee044c08d849f042e0f1a025c02b009a132c260804b078e0f04046811b1e364362025c04d03ee132c260821f019217ac10b83c316ca193c138402b8482148c29084cf00560afc16281b5011e3604128814700d60c4c55f8abd00960bec45142518982132c04783c3078e06d40268a2d051a0964035802d15a1023e01582510b6601340fb84cb099a130410f8215078219742ea80c700d60a34047827084a306d4568862104b2051c51641b5836a0944126802b0b66013426584cd0982051c1278a3f018e087c1e0821505ef19742ea4251849a013426584c1078e0f0c0da8147005a093c51f402d8cca2d92015c02d0056051c035823915ad00b6015804d074e094452b8ac706f600b43b98715017a03c40bb8087022628648078a4a84a300ac0a381b5847201aa0a3c04d095d00ae02684cb098200ac1e383c3097e19945b282ea805709041d381b5005604b633c8251049a2902015c48f113a00ac18b88ee8057123c44e802b049a0d5410d8a3280570bdc247889d052e28b456b8a57158e0dec015876d0ee21c24393812d028e2af415b82e7157d06d60da8251091e143a128c679049a286c24c8a388483123c26082f904820ffc01a8f871efa086c12883af0956143c079425189760eec1288a1b055a29020daca5d036a29021ffc4c109960f1c2d4824105f20134249848f051a17ac035869916ca0ebc287846f03410eee25d8a5b055a2bba128c60704a212ec52b82ad15ad0be677984cb09820eec1e385a9091e124c17c43bb809a132c260821f12860f0217cc699097d01360bb847108ea147c24a84cb099a144426082f9081e0eec1e38035051a022403c821b042a01ac20d80c70baa01341e5c523099e098c7f1836087770a3403583598bc6031a17cc177080211d402b862085d70a3403542a1946628c416b8a26851b090c11c8a2c809b)) (q (ReplayFast.packedGroup 6 0x21c1f68099014a17341f68087003205e4100807505da0a5c17588c100b21b0c37986fb0d761afc0698083020e285c09481250cea087c0388b590732166472185fb0d0e0cc424687c50256160417d81f4814b17341f68087003205e410080750f960c9c17682eb1182007c01986f30df6034c0838129024a087c0528b590ca2191413540d380320bb41fc83fd07de01642d786bb0c221afc29582cf02620bb416785cd040201d43e58327085e007c01981590daa131c341807b014a0faa04cc05900321f9436186bb0d7e02641fc80d31fca3df407481c91f4d034e00f82ed0f960b3c0c68fd3013a000c36a4099803211640928e0d013606343e54087810e314c1268b5a810f09642d0405b9c1a0ebc01d8f67017a025c22d405980b604dc0118059007607f404980210a52006435f82d91de60ea44b28075034e06ca03ac559001d016e02c802300321afc16c84070f9210142d7800500ea021c04c86e70dea1bfc02d40998a9e154c02d408780d608e433c405b80b6006402c840107ee008c2d78551010e41a4213865b0e1d021e01d810f1e46044475b405b8046006435f805900ea0b6420387c9000a00ec1d485af00b6043c791811106c2099c115866301a5016e01186bf00b2016c03acef307520b640fe8b270612069c02b405b80b2008c00c86bf05b2101c3e480050802101477981fd00b6003c05986fb0d761844426835d024e08540438707050e0e3404c827104720d34557405b80b6016401180190d7e0b6420387c9000a16bc37d807506ba034e00c840507461b9c533823914d501d637d802300b200ec1d485af03fa0d842a581e720ce1554373406997ce2f8424c8bd080b70164011801f00ae00ec791801905b2101c1fb83a903fa1aec00181690322064c1ae818e80b3008c16c80190d7e1bf436186f30df603d402c83fb020e016c0348e0d1efa03a4005800501a601d422c851f07a20a442c385fb0246094410b82750186001409680650212242a096c6eb1309048e0be80351b1209743368491062901d61f7873c80d3016c37d86f30d86008c16c805907f6041c07a80190c221aec37e86bf0b5e07f415b820105120a1c1b0807b024604cc034800500ea04b40f94075800a11641e583d100420a0c0d381e70bde05b403a819309be06ac13d8a4f014e033467889ad093230320d5c84901fe11440328871109e0e5c281413387e60fe420187b900563c62091c2d90032130c2aa84d509a21fec00280d307f21ca42f190630e220f22069c099049a287452184991475026652c8ad909322b2202dc6c300460b6402c83fb01ea006435d86f30dfa1afc6cf84fd0006005c6ed829520ce19fc713855509aa134451a81bd00ca0cd202cc0f50046006435f805905d6230430886bb0df61bcc36186fd01a63df40e083f9080604cc09b81fd052a161c04c81ab00b6008204cc07f0366026406781e70246063e10a826c82670bac35d88c10032008c35f86c301a63df40e0840307f20fcc16c80f500b20d7c37e81fd03e20de409985ef1a223c6202cc36100b21d2207ac02305b2063c01180190d7e1b0c16c835d03923df41ad83270d761bf41fd833f031a0bf413083d520ce389c00184d50ff6064400280f507f2405c48941c980120634069418f8d86008c00c86bf01a63df40c781c180d209bc002418f8046006435f86c306ba034c7be82eb11820c9c35d86fd07f2100c09b82ff031e0cfc0d9809901e9063e6888ae90e5103d609280f51076212443b8e6710a1045e17e8116827b2d4411c8b528267035c0f3407f80fe070208bc295002e13f2034c5410b11008e011828d00461afc239802306be01a400c80bd0fa2046409980410cf607f411685e10bce045c03d413380d2006402080bd02321f441af80230cf60f8408bc231052901a61af835d004619ec0fe811700820d4407b8069060e0f7c09985a508f2189c2e48275021e088a099c041012a04cc031c18300c504ce08c806280d3045c02080f706a20d7c01181fd009e2c6c03483de822f1afc01140e7964e0c243e640238046006408b848f0a8204f41ae81330aaa075c0738f8d080a1f2401c8fc51baa3c8c2948ebc81cf04f409981d706be0d740118019022e375c2a0818f07f607242568dd50992073c12e80e71d96088a099c1170046017409981c987f600642a0848f080a0fcc51286bb0a5504ce01186bb022e008c00c85411baa130c256813300ba0fec0c786fd027a079c24781fd03e61f3471383cb0392072c3838122839704cc0fe833102aa35020e4c133031e1bf409e81e700ba0d7c144871903f2048a09ec0230032045c2a0848f031e04f402e81cb1baa07242618361054e0bf43408e26839710141f641c98a8212b409982b90eaa0fb209ec0190a8204f41fd833f0396072435a84c90716375209ec0190a8207f47c687c9007204f208bc18f0dfa008c17783ff022e0d842b1881500ba0a3c1ec828b13d9045e011801907fe10141fb840705de00140c7811700ba2c9c18483fb14c20e342958d870745045e1ad802300320ffc20283f7080e0bbc0c78df3022e0fec59383090f090ffe1f682ef831e1bf4011801903fa0d7c17783ff05a63f4c2dd84fd1ca20c24144822d0632172411143ff82b6209c1ecc98500ca239a19dc43b07010bbe1af818f0046006402e8f8d03ae) (ReplayFast.packedGroup 6 0x8340948627024a05fa094c57f058d04960008f4f003202f487b8e7f064a0c8409240c7805e2dcc05680950bf200040f58b2f0f9e031c12f8671043204a418040c78f9e00040f580ad0bf22dcc01781f90c4e2dcc0568b27000207ac0178095165e0c2417e80190c7a0ad46e78549017a02c475c88f5044e196406341f9816208f2017c60f0c2a2dcc05690150d8e0fdc200840703f62c9c07387cf090206bc0fc802f03d600020fcc1fb012a097c10586710042086401c824a805f2dcc0568b2707ee405420382e30d8e0c147ad86150c1e07ec20087cf090206b40fc840507b6088c11382f10cb207a40178247185d07e65b980ad202a2c9c0fd8095080e10041fb86150c1e07e2073c3fb01cd07e63e78481035e1c1c0c1402f99ea2c846458cff195a00bc68640c7848e2c5464c8ca5194231a41a980c704fd07d60fd811f04c2127a0f5cca700de300a0eeca47049a2b720edc1cb039e0eb468282391995073e67a8239198d072e67f8239199104a62d286268097259411285fb0c760dcc1bc812900950726359853f0de2373c78285ab0d450706221893280df2a1403786bf16e5049e1898247049a2daa037ca850b5600e40e486bd0d8a01bc2a6861b038217e440b905c80df1af4542806f00ee3b6a049c8170ed63f1203bc0950126205c3b587cc80df184436286bd0d7e072401c8a850b5602b40fd804f0d4601bc00f878d03960694486406f815a07ec0598401080a01bc24a81310d3d01be08380390146072c0108331213601dc03783a5024e05bc83e8d6283971d5470f8d868393072454286bf0159072601c86171d150706249876b03f617e403d41ab80ba075c01441a98b1600e476d82110d09069e650823f1991064e0f58114832318dc77a418f9946091c68540c9854603220bdc35f00510576570817a82af055c1a4815c82f3172c7ea416982d234f469d86431a0905b61c28eda82d34264685863f0c9a34320a2ca7103c9018e0148019080214f42b9405b8eca016c41886fd16e6016c0f080330e3a0d6405e405b80b61bf403186d300b605f41028009021206341b141098a7e0902080c53f0a09018e37e8b7300c61bf405688151cdd018e37e80330f0e010405e853d0441016e0198063106216bc2d98101005215ac2b281e1000a056c02d410180c616cc2d786c880c704042d580190b4616b40318f031ad214f4019810906c63b8c3a581c88213040400c85ab0b4616b481880631e06424a031c53d006600a42b5802306ba076c02e83cb0212018c205410180660514014856b004615941ae8041021204020a2c6330afa00cc05e853d104206a205dc22b041a08b410180bb0a1504f61928970826f14dc18f831711f504ae1be846082530f4c1dc412591fa0cdc46441239b3e144a08fc3050a25043e346869100f504263688d9e81a719a424440bf81a602fa07ac08f058619ca03ac0050476010401d8225003e01d46f08f0901ea278c05f8245090d03d6069804104763784784824f0472331424c8c06817f02fc68440d3849e08e466640bf848a32f205bc6bb0d7e0b3c1cc83a703b902661688466810f15542038405091e1f246ea8fc5098a1b62038c01903ee00ec1d48075016e3f4c167402b8076078a014c02b0052021c05f8361013201640388c4918460a7c0714099817e0d8404c8029005603d423940bf805200ac04a818d08e6026405f82c9213e18042c6858503f6029618c84ae813300ac0148095013202940c6909f078211ca052c099010e2fbc014802b06c2029423985f9013200ac0438bef06c20294011802908e6013c71c86bf003210146268bef18ae1f244a740a580763e1c62b82b301c50266043802b005202640388c53012a12bc7b386f30df6041c3e5909f0bfe31543188641135211d46274099804605142394087805600a40528059102a01c41b08099005200ac052881500b2006420081fb0072025476d8087024e0cc40988731164d0296043802b005202540fd8473014a00ec2578f67003e01d449f80d301ea0d8484f80bf0c02180c0848d8702620fc437141098a8205341828d8e81eb02547b3801f00760b0c25c8d431bfa1f1c20e40d3805600a423984af007623c449f802b005202542398f67095e00ec052808706c2427c2be858d0c02081406982cf05fa09840938295026e0fc2069c02b08e600a404a8361213e161449f81fb095e00ec7b38075014a021c1ef830304b609840d9822b024e1d643348d5c817f063484f8d4308e502961278a78810f021c23986bf005600a40438473102a0d840118c5b01c502665f880e2810f00a4015821b00e2087c04a834f06c2427c2ff8631042a093c6308c3504c22f641b680f100ad01c640a83a906c100a613e801907b600ac200840500b204541d4836100e208e461f8c3d010e2c1c2318c31042e310401482691889021e10a8463186101c613e802b0752312c0388215186609f402c82d7189101c6015827d0032100462783a9189601642028c4d18920d841ed8071042e0b5c619407196123144115802904d23152015c02b027a09341218c368057047c510808707da00ac00c80590fca16bc36186bf060a3e9c1b08ee7017d00ae043801900b21f94510807107da13f4004809b013a3df43e582630dfa1bec35d88830d860274004852b026600ac24483ca80e3)))) (q (q (ReplayFast.packedGroup 6 0x1a0c06781bd041a079c034805d159a093451e405d80ba264a01bc0190a8a05c401b83bf0196002427e405d863e104201bc0190c3215140b881f70062080406a87490c220b94537820d020e00dc5938405080201742e1883304e101760e5820d06c60cfc2c384f10456076c31b8119019a079c18f85770236265a01bc2e514de041c00c86190a8a05c40fb8031041a1d241b1833f0b0e080406a8611004a13f46cf811704c6004400b8b8700ba007c0b9806900d61a5470f82cf0a3600dc1db84f0806f123c24b80190a8a05c43a4861905ca0f6c10f8fff094200da035c01f004a027400c85450c320b947e982cf0d7a000c1c882db045612cc0ee8ffe80d30dac7f3405d8a8a05c43a48363004a09846cf833f040203540f3815300ba0224880405d81f20c5201ec5450d9e0c6402c8682806315141a1801d0d1e1b2a00ec3430106393a007c35d00510036035800104061d242a2807d06c6061c03f8aa900b21afc35d86e7059e35147e2800f212d00060068001008202b400ac17b00b23fe2006c0410c3201740008015015a1afc35d801d1f1a100420280b5016600c401e8dd7078a0214039800d004100f6000805d0082186405686bf0d763e34018803d002a10042a2806d0a4a181430683a500d100c60ca849500621b9a036c701016602d4200819502221dac09786e7006201b40e890b9038a01dc38183170d6d01de2008087001a21ca036c1b300d21ccc8348da5208d01a60b78982807b00547c680b3016a010420283f7080202b435d86bf0c32017400081950a8a3bbc29d800d007a07643b586e7006206cc0108d8700d100f6006856f000600c43f98020803b010405686bb0d7e005402e8001032a3e343b58077016a1f3400e80310c1a00f42f68707041e170c2e3806d036606a4034c18105a100f635f80b5003a1aec018860d080a01cc36f8d2c80630654098838d05a1007600e8583013205844cf82f102b10056020861900ba000400a803d0d7e1c040348031032a06d485c834b070607bc0b5867d05e2067463281610bfa06140c48697041608a2034c015007a010435f8001032a1dac0f181150cfa07ba01ec03d002a05da01ec0411fd6100400a805d000200f40d380930d5201a2049c5450d961a3c034c4010e6a041c0dd80ed014500f67f580011fde1b9200ac0ad008200547c686f100ba151402086bb007a260c1aa86bf000206541fb84050e3a03ec049876b0f9a35145388183025e0e6c08a81c3018e0c8c287806910d1031e0e283291af9024e7e280c703aa019a01ec0410c32017400081951f1a00f43b586e6807b01047c68093007a1aec35f8001032a15142918fc505a20dcc17f89651fea09ca049cf8d007a1dac000819500820fdc35d840508021bc402e86110c76170c35f85450a5635147e2819905a60b844c1818306aa0f1417881e50a4a037417c82c4807b00f402086bb0d7e1864308805d0002151431b8f8d0e3a03646c180e50ed6024c87a809900f62a8c0d940d9832a1aec38e86f10d7e18442a284c509b2135c265829d1a8a3f1416881b305121cd201ec45f0de2010435d861900ba00040ca85452142117457187770ad2136426583a105623ffc07280db13a200f406c8645020d036e0ca871d1f8a06cc551873481470f447bd4001824a0004083805d8c2e0102000c0ad01b6000402e80a31dde0c9417480f301fa1afc08140f381b63bbc02e82f4814702b431e80a281b7049407981291b7e041c0a080f302521514365800100ba3fac087871d01b605da0a0c0f3025231b42a286cb1c9e000402e854f02863fac20083f70b7e3f142b9871d09ea300c0a28da0825303cc00086ad0d52151c7f586bd194e1c74149410f86420c6c434898d08ae069c2a384011fd503ce000805d024a151402086170d7e1aec079810f06aa041a087c2af076503ee29d870081e7024c7c640dd854221a200ac56b0029028e02e80dc806301ac1218030800301740518001015a037609287008147017407d80f301ba1ab425b8eef0282153c05684671f1a01043b580a307ee101405a86bf0f9a29c429d8379123e25ac51782e1126103ee2a780ad070201742a28f8d00821dac20084050d76351409784b7030621a4156846511750176056810f024a010430b810700b60d3c2a286bf035600a402c805d0d76205c7c680770ed63b6c74d87cd080210140c187c9033e06840e1812f0b7209ec034c0fb00d1043e3a083250a8a1ab4020861703e201747f583f7025210040d38def024a041c30c861100b6119c0a1852b1a8a06bc0ab810f02da0a9476d416d880a3ef42538411098a06420abc69902da19ec60141298a3a24e42144125824a1bcc05641258d4e3e3402080770ed6049409480ad0d7e14d405a84050aa61f34233817f036618340ab8c1503030bfc06b417f871a04c460a4129824a01047c684011162064a092d0b901b9046e27b8089073a0dac1e3409983fa0262070c3231092246c48181811109031e58e90331b0d02c60d6834515ce43a46f580e1099e0822017cb73015a2c9c2fc81fb012a00bc06380b1041a184c03d8b2f154502c659385f903f6046c3e780b1044608f4178807b14fe3784551411b8cca046a063c0ad16e600bc0638665024a046e113811b13010496063802f16e602b404a85f9000207ac5978b2705fa) (q (ReplayFast.packedGroup 6 0x1c19c800100b60804101800f01aa07842ab874906820cfc1b98f231ece259438e80bd012e05cc29e8d6905c623dc1c7801d1b0e0e4401f856d0812000c35e86a90ba100fe05e82e30a7a015c2a785670802117c310803f042e3e040258270807f08ac1348168803b108c7874007803a00fc854805b000e0d8c0be82f30755010610e8362807f00740008f5b00b500de29e8a8f08be0f442768f18803b007437e8000803b007401d81f70a95009e0fb820305121c140a4401d8dfa00260008007067a0bb400e8009001e1bec013830b0da21cc435681a5008200fc10081f706f2041c71c8e9b0462082c1d8827503ce2124028873b02a609ec05d80cd000a175c02186570c0e00dc36780d30bc61a4a021c7bd0f8636546e187ab1a9a234c6dd8916808308040fb8379036217fc020403f800e08040fb8001004e0024007873106f206c435681a50da20c2c37d82ed003a0cf4118803f008309941608fcd0e0e02ec2e1839308d218ea01fc007040207dc00080270012003c398837904160cf437d86ad020e0694176801d1d360ec413a81e70e76054c032803f0086187c020827b10e1010e4aa88791402059c0e040418c3e21c44a380a7066e2e5a01fc03f19ae338c16a8cec807f019413d884f032e03fa013c0070002080410182bd0d5a0afc01f8059004d00260048006804f0adc7a6400b86720002004d0a90001001e706800700320f0c7f28f7d07b6002400580e90d7e36a4020821d01c6084c11b824d021a3042005c0071efa002c00480190a8a18440008027083a01647c1402782fa001c7be8009004e01061b1818d0195009e00081ad02fa001c7f2833d001e016435f8027008200d466d824d1759010614d824d1329009e0be804107b1001e000833d0d5a08ec027801d008a010c28b8307060618940d690610df6009c02085b1000e00d60db8065008d009e6ff8f87006a16cc28b8e0d0a4e103c356906104760c0c0fb87990d1a0e1c7e6823b046201ec106822b1b2609d406f81c706e2009a027c17b12c605f2021c0010d5a3834021830f1b52359c2a1800520ae0eba021c00f025501061548299132a09345a24027804e00de12c858e804f33e41268bbc803b00a41b4401b800e09641268cea800f2e5c1278bb6800300dc00e800f0052000437986fb020e001c6ce8d9b2176080c100801b009e00fc013801703d900fe72386cf000a1fc41d7401b803600740148037000e366c1008001047620cc007807d04063674379822504da09cc1068179068600f472380bd00ca01d419a401b803a00a401b80071b360804000823b1066003c03e820320ce36746ff86f3044a06f4136855503ae1cbc1068343200d001e00d8037003a1bcc01f800700ca1e6418f813a807f28a400dc041122a00dc01f801d001e000402e807d0036095c6fe401b803a0004007805d00fa23cc01b8a85007e1bcc37d810700520894101891b00ce075c0e980570776010c25a89e50fbe14b43d586cf00c20a141a1809b085e006c05180cc80cf392c46b405d91e60074379806880830074379817b0e820174033806d11e601040358005013e3532033c05d003a00dc0bd87410002019c036c0650f6e01ae34a82ce80cf1bcc48d800f00fa1bcc37d8107005205ec033806d00d6013e419804e80db080447340678d82019a035c00f0ffa01f46cf86f30df6041c014817b00ce1ae4016852b013a0182033c2cf11cd01863fe807d1c3232540918dfd00c2391c0e180050a5e138405c405d922a00dc00e86f3001e05ec3a0800101a20b3c10086c10d72017411d802d1b3e019c11a809d0a5615540de87fc80cf0074000817b0e821bcc06882cf006e080402e823b1b3e00b402286b90d821a3c37d8107044a003c2c285ff00ce026c350860b037a0dfc3fe89a90a5606cc09a83b509ca16c43c94067847617fc1128061037a2fdc119810504e901861bf821704e9017600e86f30df6041c01b800f005200044198061009f01740274061803a1ae436086f3001e00a4000862100fa06f40eb85550119017602b85ff023a09d410b806080830ccc4744037803a00040078c97006e23cc5378068806f007400080410f0e013c30080951b3e008c1a880f7005205ec3a087b7059a0b2c3608edb0e1a14aa00ec001044a04ac2ad804f0afa16142c6801d095e00ae0c7824f0bb100063a08000801b0c7403782a2800300642a280370d7600340008b2709fa367c03c8a250181003635f86f300b2003c00c861900ba0034015806700fd00ae01481d303ae155402c8f4300e2123c015406780ce001c47980698666246a033c1211355003602e86bb0d7e0164007817b00d200642a2861905ca01fc7a1800d059e01ac3a380671f8901ae11c8ac280cf006400f806680d31afc3798019037a0cd4032806921be3df2034c6f3037a0cd4032805d02f61afc01482e500b2003c00c861100d201ac35f82cf029a08040b0861101ae02dc136884d042a1caa033c3f700ce02cc44f406b8aa22304048884c80d3033c0f3405d80b21afc0bd84fd00123df41678d9f0032151435d809d0006003c593802905ca1bcc083805d07f21d3c7e9801f03a6033c18a87fd04f62b0c0f9405d89fa00247be809d001e01640bd8b270d7e058417286f3020e1aec01480190a8a18441e581330aaa134c2a887fd007a) (ReplayFast.packedGroup 6 0x22bc31d85c30b9e0d140d686ad001a143c09f85190b3d006600080070646006200ac0010026005c1718007064618744f0801d05ee003c00a401d8002187419185d30029006e49e80198c3a006200bc001000e0c8c00984fb127a187400b40198026005e0cb89e0802b065c49e4013800218140e48e610002001c19186b3068e276c27d893d1306059c00a80131389005600085330646112c34589dd0f4a1ea406187610f7e0f946e283cd079e187406289ce8027000400383230023181431a813c800f000447d800711ae0054008891b0026260c00b800111f60cbc72988850a7e3bbc48381df09ea39b42b7800b08da33744854017800223ec00388d7002a0044009898312360cbc2a78605109206fc4858ecf1ca61d8c44286ad0a7e0d5c190808105c212dc09c801706f2008439d822f07ae0284295875d0179005e100814f05960a0416f82070db5004600088fb11ae0054004c605039100160008323000a235c00a827704f206e44c14007800206b400483230022246c48a8345000e057c06180ed121607fc71289070aaa1ab40008441065a12c46738ac319de260c33383f10035001e0048323122a43b400340118002002431580171d02004200bc0010646002448a83450fee07fc0af80c30642389425b8635120d002619187f70012072448d40098646379c4428009050211ea002c323000a43cc13b8848800b00041918915000a246c13b82791092260c87683e3110a1cdc48582e702ca132426c880d08f6002c14084391a2a38b416e4005800206b419186b30c5609dc13c8849130607448798004802b0004191801512360d1c00b8f4f208236ac4c1861d065609e43704017864212dc191801512362454000832b068e1acc0d283230fee1bbc31a8983120e112c298868b0f461e943d787a91b2a1d843b487bf1a9e0664284857106221cc481082790c1208bc013884906ae195c38382e11be900561918915002a0c34442401580020c8c48a8ecf0f4635342e2832102a612da009c323123606e41718e5d0df2241c005844919fe11ac4858013110a379c46b832f0155004e0dc8e5d01e205d407040118e6e136c0268321096d003e879800109f500163168004801b2c5c356815506f5002e000816280130cb417381650ead001e19183bb110a0b9c355400580020d2c1de86ec80070e842c940018002002c00480068003001c0058001067200547a1857f000612bc3e882910615000e00380151c1a0044002800d0026000c00580010672003c08e803b003e14544868388802b001c00680030016000419c800f023207dc05d8011000a002c0008339000e03d415b84af06150046003800d0026000c00580010672003c08e8011002a023c15b85b51c720c2c3688409095d00560088007001a000c00580010672003c08c81f70175004624b80030022068c0058a1100ca2462008c00d0006001c00580010672003c24b817d0022004c08e86b105560f62009c0030016000419c800f023207dc1d480bb1de5004624b800d0006002c0008339001e046400381f70d5a05f4285822b1e861c2c779820d0afe029405f400d8006002c0008339001e04440038217008209b413a85ff095e197c1c985c31ae229bc31d4007800e002e0198002800f002c000800d000e004400a8f5a8023000400680070d5a0694001801f0f0e391c6c3801106c6188c15d86c8802305ec01182ca801b432c001400780020ce40c38001000e00440078003003e05ec0118e390da20034151831d0f0e056c2518e791bc50046056802b0d8e40545b981eb01ce0062007c02906c9001e0968003003e0dba001c003002205ec014800f0046001c37e86f30002411c18586d10d5a1cc474d809d1f9a004c00c85f9001a1afc00a8017003a00d42548349094a052c1fc80eb0676049a00ec0170022003c0018367049a0044007801700060d9c1298c7c802f004400986bf001e000c01186fd00020c2c398809d003200a47e686ad208e05ec0c1818b127600f2009c01100521bf400080030046003c3988fcd061602743568e9b0de605ec3c38c97073e02f476d87d505960c7401a401180062dcc001802b00320fdc20380130bf2025400e80010022005c0d6861914e237bc20e82bb0285005e00e8011002e0bcc0f3401d80220bb402d40178006005c12a8c2f00c6051a00bcfa900010046008800300550046008800316e500460088013800602b2008c81506c5001e12580c900de1e1c01c839e8007001c0078339000203542ab80030026006411d8263002219ac0b4838e8023001c0018013003208ec19c800100b60804101800f01aa1d2400880170211004619c8001003208ec130821f001e0124787826303c2155c19f81590022159c3378491071e20ec43783f504910046016854f03ee007400881731f02040200ec1090475004e00180070672000402d82010406003c06a81e10a9e1d241a0833f0a7a35a41718037003a159c01f8043004a096c11580310022004c0d981f480630ce400082e3001e35a42a7833f006200b40228017135208d2022c1731ffd00c602d854f001e07dc0c68017006205cc2598f80804b001c00780030049010e3ca808b002606cc02182eb047601540298dad0b9618ea021c4fd005a047a01fc3ef1b3e08ea00ec0011ad214f402d82010f823c646cf80248007))) (q (q (ReplayFast.packedGroup 5 0x24b478789d506ee073c2578bba800f000400383230032007c006801310d2120c37c8cfe802700040038323003e003417189c5015203c429c8019002a004c4e783cf003624f41a28d99115e00843c180170e421d841f486070046030c861841900160e54279847d13d62e6a011c34505c63aa413a866b042e02f439c8628802f00040038323003e003417189c5003624f41a28d99115e02a44168016804302a438f8779105a39642b0878f0016030c02f837509e611f45958ecc80371fa487e40138002003400f88070e450036000801f003200540038323002627844c1801b10d200344e2853901520c944b883dd139e008c6ca80211e56408449e8781068a36640768725115e35bc4c8800a80470004191853907ba273c30480a90e3e1de43de83e70cae0dd42eb810b00161e2c39685c48043000434d83cd0a0e0c8c6ca8dc31e561b5c49e83270bc90036000801f000e0c8c00d88690026260c00c801513c2029c01089cf0c3e003477d8471127a002c1a28d99072e22bc416871f0f06370c20b850701dd0086000832313c2174c850893d0186066c19b850c801b00040038323003e004c1928971003621a405389830a9e006400a89e10c3e3bec5768bbf127a0d146cc847b001a1ab445781130fc2275200dc0010026260c00a800706462784007893d0042006c4e240218002001c29c8323001e24f40098983003e006400a89e1015e1824010853f0046077c2b588af004a273c1e78ad30efe0f92012c0df1ade10ac005839509d6140a011c0011b0a002c3dd899d139d00866b18c58803f0004003832309f624f44ed8019002607344f04019800200540038323085e00644ed801d138a0084434844108a6007c4e740218002001c19180150032276c00e89c509f624f483589cf004222bc0f4899908263152010c001002600640038323002a276c00e89c520d6273c21c800b09f624f44f08605182e3d244ea401d800210bc219844d088a008200cc001085e00540038323003a271400c80231306397437c800b134210c42ba86dd139d008e000842f086a113c2238021939e21a468c800a803b000400a8013000e0c8c17189830042003c00e893c804300044c1842f10d20bdc22a801f87a23c7c005401d80020c8c4f0801ba0d61bdc4e7401980020f6c2178015000e0c8c8798869134210dc6b689ce802b00040038323002a006a00bce5d001500560008007064600544e2801721e621a400c844f086e260c31789ce8033000400a801721e602f40038323138a02bc2a786ad0a7e02c48778ba4802b000400b80070646004c171832512e2005400c893d035a0d146cc85d30ae2) (ReplayFast.packedGroup 3 0x732007c001000e001447d8345127a0d1c4f0800d0016260c00789c5032e18748358354801f0004003800511f60d1449e819b068e278400589830a723b3c0cb84dd0ef2192428383e4801b0004003800511f6273c00589830c0a00344f0800f138a14e421a83cf07ca1d843d2868b0392276a007c001000e001447d800d00222782006c001000e00140068869001e24f44e7800b13061bdc47d400d8002002c4c1827b000d002e0008007000a003427d893d13b6398400089e111f618140e68ac5032e10bc27084e70c3a1714005801d02a22712006c001000e001417189c511f61be4356853f1cba1b34057802f0016)) (q (ReplayFast.packedGroup 2 0x244f083371d9e065c26e87790c3a192432386431156004c4e2800308be11742f68d1c8027141c27f83e48013000400480118002003400380050016260c47d84fb13b624f40b3801113c218e484684d7002610bc0ae40138002423426b86390a66157c4ee87a501861d84344842d0b822712008c1970c92) (ReplayFast.packedGroup 1 0x81370002001c0028009000624f2004c0010022001c005898321e60d52001c0010022003c0068007000a002c4c188fb0336))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24623 : (runProg 6 (evenMask 217) (s24623,get4 s24623 0) p24623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s24623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4241 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z923 84),Z5846,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1985,Z7200,Z1985,Z1985⟩,(R u113 Z2725 113)⟩,⟨⟨(R u84 Z183 84),(R Z4913 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,(R (R Z6292 u16 16) u64 64),Z1254,Z1254⟩,⟨Z2094,(R Z7428 u88 88),Z2094,Z2094⟩,(R u113 Z2937 113)⟩,⟨⟨Z366,(R Z5160 u78 78),Z366,Z366⟩,⟨Z1505,(R Z6736 u88 88),Z1505,Z1505⟩,⟨(R u45 Z2301 45),(R Z7678 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z5640 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1769,Z6961,Z1769,Z1769⟩,(R u113 Z2509 113),Z3679⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1035 84),(R Z6040 u16 16),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2034,(R Z7294 u16 16),Z2034,Z2034⟩,(R Z2810 u23 23)⟩,⟨⟨Z244,Z5007,Z244,Z244⟩,⟨(R u30 Z1313 30),(R Z6404 u88 88),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2196,(R Z7478 u64 64),Z2196,Z2196⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R Z400 u88 88),Z5239,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R (R Z6828 u64 64) u88 88),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u109 Z2323 109),Z7809,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3393⟩,⟨⟨(R u45 Z628 45),Z5738,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1827 107),(R Z6979 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2532 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4759 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1102 22),Z6094,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2058,(R Z7327 u16 16),Z2058,Z2058⟩,Z2843⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z5048 u60 60) u124 124),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1343,(R Z6456 u88 88),Z1343,Z1343⟩,⟨(R u107 Z2226 107),Z7593,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3196 126)⟩,⟨⟨Z475,(R (R Z5282 u60 60) u124 124),Z475,Z475⟩,⟨(R u87 Z1607 87),Z6904,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u109 Z2360 109),Z3464⟩,⟨⟨(R Z749 u16 16),Z5763,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1884,Z7025,Z1884,Z1884⟩,(R u49 Z2588 49),Z3830⟩⟩,⟨⟨⟨Z146,Z4860,Z146,Z146⟩,⟨(R u87 Z1188 87),(R Z6236 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,(R Z7388 u16 16),Z2078,Z2078⟩,Z2872⟩,⟨⟨(R u87 Z340 87),(R Z5121 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1413,Z6540,Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R Z7648 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3242⟩,⟨⟨Z512,(R (R Z5605 u60 60) u124 124),Z512,Z512⟩,⟨(R (R Z1672 u88 88) u94 94),Z6933,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R (R Z2460 u16 16) u64 64),Z3613⟩,⟨⟨Z822,(R (R Z5787 u60 60) u124 124),Z822,Z822⟩,⟨Z1959,(R Z7111 u88 88),Z1959,Z1959⟩,(R u84 Z2661 84),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4457 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z5856,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1990,(R Z7227 u88 88),Z1990,Z1990⟩,(R u22 Z2750 22)⟩,⟨⟨(R u84 Z187 84),Z4931,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1287,(R Z6302 u88 88),Z1287,Z1287⟩,⟨Z2100,(R Z7432 u88 88),Z2100,Z2100⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z377 u16 16),(R Z5173 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1510,(R (R Z6767 u16 16) u88 88),Z1510,Z1510⟩,⟨(R u45 Z2310 45),(R Z7683 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3326⟩,⟨⟨Z604,(R (R Z5647 u60 60) u124 124),Z604,Z604⟩,⟨Z1774,Z6966,Z1774,Z1774⟩,(R u113 Z2513 113),Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4640 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),Z6050,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2046,(R Z7301 u16 16),Z2046,Z2046⟩,Z2819⟩,⟨⟨Z262,Z5014,Z262,Z262⟩,⟨(R u30 Z1319 30),Z6420,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2204,(R Z7489 u88 88),Z2204,Z2204⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z405 u88 88),Z5258,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1573 27),Z6863,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2327 109),(R Z7822 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3418⟩,⟨⟨(R u109 Z657 109),Z5743,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1840,Z6990,Z1840,Z1840⟩,(R u113 Z2552 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1107 22),Z6118,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2062,(R (R Z7332 u16 16) u88 88),Z2062,Z2062⟩,Z2850⟩,⟨⟨(R Z324 u23 23),(R Z5063 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1353,(R Z6468 u88 88),Z1353,Z1353⟩,⟨(R u107 Z2230 107),(R Z7622 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z488,(R (R Z5295 u60 60) u124 124),Z488,Z488⟩,⟨Z1614,Z6911,Z1614,Z1614⟩,(R u45 (R u43 Z2393 43) 45),Z3498⟩,⟨⟨Z773,Z5768,Z773,Z773⟩,⟨Z1888,Z7032,Z1888,Z1888⟩,(R u113 Z2605 113),Z3847⟩⟩,⟨⟨⟨Z163,(R (R Z4865 u60 60) u124 124),Z163,Z163⟩,⟨(R u87 Z1192 87),(R (R Z6246 u16 16) u88 88),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2082,(R Z7410 u64 64),Z2082,Z2082⟩,Z2883⟩,⟨⟨Z344,(R Z5126 u78 78),Z344,Z344⟩,⟨Z1425,(R Z6568 u64 64),Z1425,Z1425⟩,⟨(R u43 Z2249 43),(R Z7662 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3261⟩,⟨⟨(R u107 Z542 107),Z5610,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1677 u88 88) u94 94),Z6938,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,Z2480,Z3619⟩,⟨⟨(R Z826 u78 78),Z5797,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1967,(R (R Z7117 u64 64) u88 88),Z1967,Z1967⟩,(R u84 Z2670 84),(R (R Z4110 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4543 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z981 87),(R (R Z5863 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1995,(R (R Z7237 u64 64) u88 88),Z1995,Z1995⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z221 65),Z4982,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1304 u91 91),Z6334,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z2989 126)⟩,⟨⟨Z381,(R (R (R Z5180 u60 60) u78 78) u124 124),Z381,Z381⟩,⟨(R Z1516 u94 94),Z6787,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2314 109),Z7695,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨Z614,Z5716,Z614,Z614⟩,⟨Z1781,(R Z6970 u64 64),Z1781,Z1781⟩,(R u113 Z2517 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4676,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1083 87),Z6058,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2050,(R Z7307 u16 16),Z2050,Z2050⟩,(R u87 Z2828 87)⟩,⟨⟨Z269,Z5024,Z269,Z269⟩,⟨(R u30 Z1325 30),Z6430,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2212 43),(R Z7568 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z437 65),Z5267,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1584 27),Z6872,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2331 45),(R Z7836 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3437⟩,⟨⟨(R u109 Z664 109),(R (R Z5751 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1853,Z6999,Z1853,Z1853⟩,(R u113 Z2556 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4781 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1111 22),(R Z6170 u16 16),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2066,(R (R Z7338 u16 16) u88 88),Z2066,Z2066⟩,Z2859⟩,⟨⟨(R u87 Z329 87),(R Z5067 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1358 u94 94),(R Z6478 u88 88),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2235 107),(R Z7631 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z500,Z5302,Z500,Z500⟩,⟨(R u30 Z1626 30),(R Z6919 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3506⟩,⟨⟨Z808,Z5773,Z808,Z808⟩,⟨(R u109 Z1918 109),(R Z7041 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2616 113),Z3866⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4884,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6264 u16 16),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2086,Z7417,Z2086,Z2086⟩,(R Z2891 u88 88)⟩,⟨⟨Z353,(R Z5143 u78 78),Z353,Z353⟩,⟨(R u84 Z1453 84),Z6713,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2272 107),(R Z7667 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z5614 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6943,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2484,Z3637⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5811 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1973,(R Z7177 u16 16),Z1973,Z1973⟩,(R u49 Z2692 49),(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4578 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),(R Z5982 u88 88),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2018,Z7255,Z2018,Z2018⟩,(R u126 Z2777 126)⟩,⟨⟨(R u65 Z231 65),(R (R Z4988 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1308 30),Z6350,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2175,(R Z7467 u64 64),Z2175,Z2175⟩,(R Z2996 u124 124)⟩,⟨⟨Z390,(R (R (R Z5187 u60 60) u78 78) u124 124),Z390,Z390⟩,⟨(R u30 Z1522 30),(R Z6806 u88 88),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2319 109),Z7759,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3384⟩,⟨⟨Z618,Z5721,Z618,Z618⟩,⟨Z1807,(R Z6975 u88 88),Z1807,Z1807⟩,(R u49 Z2524 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4728 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 (R u22 Z1097 22) 30),Z6074,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z2054,(R Z7321 u16 16),Z2054,Z2054⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z295 u78 78),Z5042,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1336,(R Z6446 u64 64),Z1336,Z1336⟩,⟨(R u43 Z2222 43),(R Z7574 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3185 126)⟩,⟨⟨Z455,Z5271,Z455,Z455⟩,⟨(R u87 Z1600 87),Z6897,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2338 45),Z7843,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3458⟩,⟨⟨Z724,Z5756,Z724,Z724⟩,⟨Z1875,Z7018,Z1875,Z1875⟩,(R u49 Z2576 49),Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4835 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z6188 u88 88),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2072,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2072,Z2072⟩,Z2867⟩,⟨⟨Z333,(R Z5116 u78 78),Z333,Z333⟩,⟨(R u27 Z1365 27),(R Z6488 u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2239 107),(R (R Z7642 u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z5311 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1657,(R Z6927 u16 16),Z1657,Z1657⟩,(R Z2456 u64 64),Z3575⟩,⟨⟨Z812,Z5779,Z812,Z812⟩,⟨Z1939,(R Z7064 u16 16),Z1939,Z1939⟩,(R (R Z2650 u20 20) u60 60),Z3881⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4897,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1216 22),(R Z6278 u16 16),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2090,(R Z7422 u64 64),Z2090,Z2090⟩,(R u113 Z2921 113)⟩,⟨⟨Z359,(R Z5152 u78 78),Z359,Z359⟩,⟨(R u30 Z1467 30),Z6725,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R Z2294 u124 124),(R Z7674 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z586 u16 16),(R (R Z5629 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1754,Z6955,Z1754,Z1754⟩,(R u49 Z2495 49),Z3671⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1981,(R Z7190 u88 88),Z1981,Z1981⟩,(R u113 Z2714 113),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4244 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z924 84),(R (R Z5851 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1986,(R Z7201 u64 64),Z1986,Z1986⟩,(R u113 Z2726 113)⟩,⟨⟨(R u84 Z184 84),(R Z4916 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u27 Z1255 27),Z6298,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2095,(R Z7429 u88 88),Z2095,Z2095⟩,Z2942⟩,⟨⟨Z369,(R (R (R Z5162 u60 60) u78 78) u124 124),Z369,Z369⟩,⟨Z1506,(R Z6747 u64 64),Z1506,Z1506⟩,⟨(R u45 Z2307 45),(R Z7679 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3318⟩,⟨⟨(R Z591 u16 16),Z5642,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1770,Z6963,Z1770,Z1770⟩,(R u113 Z2510 113),Z3680⟩⟩,⟨⟨⟨Z35,Z4600,Z35,Z35⟩,⟨(R (R u84 Z1036 84) u88 88),Z6042,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2035,(R (R Z7295 u16 16) u88 88),Z2035,Z2035⟩,(R Z2811 u23 23)⟩,⟨⟨Z247,(R (R Z5009 u60 60) u124 124),Z247,Z247⟩,⟨(R u30 Z1314 30),Z6406,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2201,(R Z7485 u64 64),Z2201,Z2201⟩,Z3105⟩,⟨⟨(R Z402 u88 88),Z5241,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u30 (R u22 Z1533 22) 30),Z6833,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u109 Z2324 109),(R Z7811 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3395⟩,⟨⟨(R u45 Z631 45),Z5739,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1828 107),(R Z6980 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2549 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4760 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z6096,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2059,(R Z7328 u16 16),Z2059,Z2059⟩,Z2844⟩,⟨⟨Z300,(R (R Z5051 u60 60) u124 124),Z300,Z300⟩,⟨Z1347,(R Z6462 u88 88),Z1347,Z1347⟩,⟨(R u107 Z2227 107),Z7608,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3198 126)⟩,⟨⟨Z478,Z5286,Z478,Z478⟩,⟨Z1608,(R Z6905 u88 88),Z1608,Z1608⟩,(R u126 (R u109 Z2361 109) 126),Z3465⟩,⟨⟨Z752,Z5764,Z752,Z752⟩,⟨Z1885,(R Z7026 u64 64),Z1885,Z1885⟩,(R u113 Z2602 113),Z3831⟩⟩,⟨⟨⟨Z152,Z4861,Z152,Z152⟩,⟨(R u87 Z1189 87),(R Z6240 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,(R Z7389 u16 16),Z2079,Z2079⟩,Z2877⟩,⟨⟨Z341,(R Z5122 u78 78),Z341,Z341⟩,⟨(R u27 Z1414 27),Z6548,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2244 43),(R Z7649 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3246⟩,⟨⟨(R u43 Z519 43),Z5607,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z6934 u88 88),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,Z2476,Z3614⟩,⟨⟨Z823,Z5789,Z823,Z823⟩,⟨Z1964,(R Z7112 u88 88),Z1964,Z1964⟩,(R u84 Z2664 84),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4458 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z5857 u60 60) u124 124),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1991,(R Z7228 u88 88),Z1991,Z1991⟩,(R Z2755 u62 62)⟩,⟨⟨Z189,(R (R Z4934 u60 60) u124 124),Z189,Z189⟩,⟨Z1290,(R Z6304 u88 88),Z1290,Z1290⟩,⟨Z2101,(R (R Z7433 u64 64) u88 88),Z2101,Z2101⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1513 u94 94),(R Z6776 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z7684 u64 64) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3327⟩,⟨⟨Z608,(R (R Z5651 u60 60) u124 124),Z608,Z608⟩,⟨Z1775,Z6967,Z1775,Z1775⟩,(R u113 Z2514 113),Z3694⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4664 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6052,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2047,(R Z7303 u16 16),Z2047,Z2047⟩,(R u87 Z2820 87)⟩,⟨⟨(R u22 Z263 22),Z5015,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u30 Z1320 30),Z6422,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2205,(R Z7508 u88 88),Z2205,Z2205⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z406,Z5262,Z406,Z406⟩,⟨(R u27 Z1578 27),Z6869,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2328 109),Z7833,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3432⟩,⟨⟨(R u109 Z659 109),(R (R Z5744 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1841,(R Z6991 u64 64),Z1841,Z1841⟩,(R u113 Z2553 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4767 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1108 22),(R Z6122 u88 88),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2063,(R (R Z7333 u16 16) u88 88),Z2063,Z2063⟩,Z2852⟩,⟨⟨(R Z325 u23 23),(R Z5064 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1354 u94 94),(R Z6470 u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2232 107),(R Z7626 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z489,Z5298,Z489,Z489⟩,⟨(R u87 Z1618 87),Z6913,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3500⟩,⟨⟨Z774,Z5769,Z774,Z774⟩,⟨Z1889,(R Z7033 u64 64),Z1889,Z1889⟩,(R u113 Z2612 113),Z3848⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4871,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1194 87),(R (R Z6248 u16 16) u88 88),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2083,(R Z7411 u88 88),Z2083,Z2083⟩,(R Z2888 u88 88)⟩,⟨⟨(R u87 Z345 87),(R Z5138 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6616,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u43 Z2251 43),(R Z7663 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3262⟩,⟨⟨(R u107 Z545 107),Z5611,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6940,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2481,Z3620⟩,⟨⟨(R Z827 u78 78),Z5798,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1969,Z7160,Z1969,Z1969⟩,(R u84 Z2673 84),(R (R Z4112 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4544 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R (R Z5870 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2006,Z7238,Z2006,Z2006⟩,(R u126 Z2771 126)⟩,⟨⟨(R u65 Z225 65),Z4983,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1305,Z6336,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7449,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 Z2990 126)⟩,⟨⟨Z383,(R Z5182 u78 78),Z383,Z383⟩,⟨(R Z1517 u94 94),Z6789,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),(R Z7732 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨Z615,Z5718,Z615,Z615⟩,⟨Z1782,(R Z6971 u88 88),Z1782,Z1782⟩,(R u113 Z2518 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4684 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1084 87),Z6062,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2051,(R (R Z7308 u16 16) u88 88),Z2051,Z2051⟩,(R u87 Z2829 87)⟩,⟨⟨Z277,Z5031,Z277,Z277⟩,⟨(R u30 Z1326 30),Z6434,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2213 43),(R Z7570 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z440 65),Z5268,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1585 27),(R Z6885 u16 16),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2333 45),Z7837,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3439⟩,⟨⟨(R Z665 u78 78),Z5753,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1858,(R Z7000 u64 64),Z1858,Z1858⟩,(R u113 Z2557 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z6172 u16 16),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z2067,(R (R Z7339 u16 16) u88 88),Z2067,Z2067⟩,(R Z2864 u64 64)⟩,⟨⟨Z330,(R Z5068 u78 78),Z330,Z330⟩,⟨(R Z1359 u94 94),(R Z6480 u88 88),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2236 107),(R Z7633 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3211⟩,⟨⟨Z501,(R (R Z5304 u60 60) u124 124),Z501,Z501⟩,⟨(R u30 Z1627 30),(R (R Z6920 u16 16) u88 88),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3545⟩,⟨⟨Z809,Z5775,Z809,Z809⟩,⟨(R u109 Z1924 109),(R (R Z7056 u16 16) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2617 113),Z3868⟩⟩,⟨⟨⟨Z174,(R (R Z4886 u60 60) u124 124),Z174,Z174⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6266 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2087,Z7418,Z2087,Z2087⟩,(R Z2892 u88 88)⟩,⟨⟨Z354,(R (R (R Z5145 u60 60) u78 78) u124 124),Z354,Z354⟩,⟨(R u84 Z1456 84),(R Z6715 u16 16),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2273 107),(R Z7669 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z559 u91 91),Z5618,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6945 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2485,Z3641⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5818,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,(R Z7182 u16 16),Z1975,Z1975⟩,(R u113 Z2708 113),(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4580 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),Z6034,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2020,(R Z7271 u64 64),Z2020,Z2020⟩,(R Z2783 u86 86)⟩,⟨⟨(R u65 Z232 65),Z5003,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,(R Z6354 u88 88),Z1310,Z1310⟩,⟨Z2176,Z7470,Z2176,Z2176⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z392,(R (R (R Z5191 u60 60) u78 78) u124 124),Z392,Z392⟩,⟨(R u30 (R u22 Z1524 22) 30),Z6812,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u109 Z2320 109),Z7803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3388⟩,⟨⟨(R u45 Z622 45),(R (R Z5722 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1815 107),(R Z6976 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2525 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4748 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1098 22),Z6076,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2055,(R Z7322 u16 16),Z2055,Z2055⟩,Z2834⟩,⟨⟨(R Z296 u86 86),Z5043,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1337,(R Z6448 u64 64),Z1337,Z1337⟩,⟨(R u43 Z2223 43),(R Z7575 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3186 126)⟩,⟨⟨Z459,Z5272,Z459,Z459⟩,⟨Z1601,(R Z6900 u64 64),Z1601,Z1601⟩,⟨(R u109 Z2356 109),(R Z7845 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R Z746 u16 16),Z5757,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1876,(R Z7021 u64 64),Z1876,Z1876⟩,(R u49 Z2579 49),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1185 87),Z6218,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2073,(R Z7351 u16 16),Z2073,Z2073⟩,Z2868⟩,⟨⟨(R u87 Z334 87),(R Z5117 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u27 Z1371 27),(R (R Z6490 u64 64) u88 88),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2240 107),(R Z7644 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z508 u78 78),Z5598,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1658,(R Z6928 u16 16),Z1658,Z1658⟩,(R Z2457 u16 16),Z3578⟩,⟨⟨Z813,(R (R Z5780 u60 60) u124 124),Z813,Z813⟩,⟨Z1943,(R Z7065 u16 16),Z1943,Z1943⟩,(R Z2651 u20 20),Z3883⟩⟩,⟨⟨⟨Z178,(R (R Z4898 u60 60) u124 124),Z178,Z178⟩,⟨(R u22 Z1217 22),(R Z6280 u16 16),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2091,(R Z7424 u88 88),Z2091,Z2091⟩,(R u113 Z2928 113)⟩,⟨⟨Z360,(R (R (R Z5154 u60 60) u78 78) u124 124),Z360,Z360⟩,⟨(R u30 Z1471 30),Z6727,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2297 45),(R Z7675 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z587 u16 16),Z5633,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1755,(R Z6958 u64 64),Z1755,Z1755⟩,(R u113 Z2506 113),Z3672⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5836 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1982,Z7191,Z1982,Z1982⟩,(R u113 Z2718 113),(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4426,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z934 u86 86),Z5853,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1988,(R Z7215 u88 88),Z1988,Z1988⟩,Z2731⟩,⟨⟨Z185,(R (R (R Z4918 u60 60) u78 78) u124 124),Z185,Z185⟩,⟨Z1279,Z6300,Z1279,Z1279⟩,⟨Z2096,(R Z7430 u88 88),Z2096,Z2096⟩,Z2946⟩,⟨⟨Z372,(R Z5164 u78 78),Z372,Z372⟩,⟨Z1507,Z6758,Z1507,Z1507⟩,⟨(R u45 Z2308 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3319⟩,⟨⟨Z602,(R (R Z5644 u60 60) u124 124),Z602,Z602⟩,⟨Z1771,Z6964,Z1771,Z1771⟩,(R u113 Z2511 113),Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4612 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6044,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2043,(R Z7296 u16 16),Z2043,Z2043⟩,(R Z2812 u23 23)⟩,⟨⟨Z251,Z5012,Z251,Z251⟩,⟨Z1317,Z6410,Z1317,Z1317⟩,⟨Z2202,(R Z7487 u64 64),Z2202,Z2202⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z403 u88 88),Z5242,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u30 (R u22 Z1536 22) 30),Z6842,(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u109 Z2325 109),Z7812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3399⟩,⟨⟨(R u45 Z633 45),(R (R Z5740 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1833,(R (R Z6981 u64 64) u88 88),Z1833,Z1833⟩,(R u113 Z2550 113),Z3759⟩⟩,⟨⟨⟨Z87,(R Z4761 u78 78),Z87,Z87⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z6098 u64 64),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z2060,(R Z7329 u16 16),Z2060,Z2060⟩,Z2846⟩,⟨⟨Z309,(R (R Z5055 u60 60) u124 124),Z309,Z309⟩,⟨Z1348,(R Z6464 u88 88),Z1348,Z1348⟩,⟨(R u107 Z2228 107),Z7614,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z484,(R (R Z5289 u60 60) u124 124),Z484,Z484⟩,⟨(R u87 Z1612 87),Z6906,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u126 (R u109 Z2363 109) 126),Z3467⟩,⟨⟨Z753,(R (R Z5765 u60 60) u124 124),Z753,Z753⟩,⟨Z1886,(R Z7030 u64 64),Z1886,Z1886⟩,(R u113 Z2603 113),Z3842⟩⟩,⟨⟨⟨Z159,Z4863,Z159,Z159⟩,⟨(R u87 Z1190 87),(R Z6242 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,(R Z7392 u16 16),Z2080,Z2080⟩,Z2878⟩,⟨⟨(R u87 Z342 87),(R Z5123 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1416 27),Z6554,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2246 43),(R (R Z7651 u64 64) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3258⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5608,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6935,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,Z2477,Z3616⟩,⟨⟨(R Z824 u78 78),Z5791,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1965,(R Z7114 u88 88),Z1965,Z1965⟩,Z2666,(R (R Z4040 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4460 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u84 Z969 84) 87),Z5859,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1993,(R Z7232 u88 88),Z1993,Z1993⟩,(R u126 Z2762 126)⟩,⟨⟨(R u1 Z195 1),Z4980,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1301 u91 91),Z6320,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7434,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z379 u16 16),(R Z5177 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1514 u94 94),Z6780,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328⟩,⟨⟨Z612,Z5712,Z612,Z612⟩,⟨Z1778,Z6968,Z1778,Z1778⟩,(R u113 Z2515 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z6054 u88 88),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2048,(R Z7305 u16 16),Z2048,Z2048⟩,(R u87 Z2822 87)⟩,⟨⟨(R u22 Z266 22),Z5017,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1323,Z6426,Z1323,Z1323⟩,⟨Z2206,(R (R Z7511 u64 64) u88 88),Z2206,Z2206⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u1 Z414 1),Z5263,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1579 27),Z6870,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2329,Z7834,Z2329,Z2329⟩,Z3433⟩,⟨⟨(R u109 Z660 109),Z5746,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1849,Z6993,Z1849,Z1849⟩,(R u113 Z2554 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z6124 u88 88),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z2064,(R (R Z7336 u16 16) u88 88),Z2064,Z2064⟩,Z2853⟩,⟨⟨(R Z326 u23 23),(R Z5065 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1355 u94 94),(R Z6472 u88 88),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2233 107),Z7628,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z495,Z5299,Z495,Z495⟩,⟨(R Z1621 u91 91),Z6915,(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u45 (R u43 Z2395 43) 45),Z3503⟩,⟨⟨Z775,Z5770,Z775,Z775⟩,⟨Z1890,(R Z7035 u64 64),Z1890,Z1890⟩,(R u113 Z2613 113),Z3849⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4873 u60 60) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z6252 u16 16),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2084,Z7412,Z2084,Z2084⟩,(R Z2889 u88 88)⟩,⟨⟨(R u87 Z346 87),(R Z5141 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u84 Z1450 84),Z6662,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2269 107),(R Z7664 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3263⟩,⟨⟨(R u107 Z547 107),Z5612,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6941,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2482,Z3632⟩,⟨⟨Z828,(R (R Z5804 u60 60) u124 124),Z828,Z828⟩,⟨Z1970,(R Z7173 u16 16),Z1970,Z1970⟩,(R Z2675 u124 124),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z5978,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2015,Z7246,Z2015,Z2015⟩,Z2772⟩,⟨⟨(R u65 Z226 65),Z4985,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1306 u91 91),(R Z6346 u64 64),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7451,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 Z2991 126)⟩,⟨⟨Z384,(R (R (R Z5184 u60 60) u78 78) u124 124),Z384,Z384⟩,⟨Z1518,(R Z6792 u64 64),Z1518,Z1518⟩,⟨(R u109 Z2316 109),Z7754,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨Z616,Z5719,Z616,Z616⟩,⟨Z1784,(R Z6972 u88 88),Z1784,Z1784⟩,(R u113 Z2520 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4700 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1093 u86 86),Z6070,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2052,(R Z7316 u16 16),Z2052,Z2052⟩,(R u87 Z2831 87)⟩,⟨⟨Z286,Z5036,Z286,Z286⟩,⟨Z1327,Z6440,Z1327,Z1327⟩,⟨(R u43 Z2214 43),(R Z7571 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z443 65),Z5269,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1588,(R Z6889 u88 88),Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R Z7839 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3452⟩,⟨⟨(R u30 Z688 30),Z5754,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1869,Z7010,Z1869,Z1869⟩,(R u113 Z2558 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z6182,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2068,(R (R Z7340 u16 16) u88 88),Z2068,Z2068⟩,(R Z2865 u64 64)⟩,⟨⟨Z331,(R Z5069 u78 78),Z331,Z331⟩,⟨(R u27 Z1361 27),(R Z6484 u88 88),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2237 107),(R Z7639 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z505,Z5306,Z505,Z505⟩,⟨(R u30 Z1636 30),(R Z6925 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3553⟩,⟨⟨Z810,(R (R Z5776 u60 60) u124 124),Z810,Z810⟩,⟨(R u109 Z1925 109),(R Z7060 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2626,Z3875⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4891 u60 60) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6268 u16 16),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2088,Z7419,Z2088,Z2088⟩,Z2893⟩,⟨⟨Z356,(R Z5147 u78 78),Z356,Z356⟩,⟨(R (R Z1462 u91 91) u124 124),Z6718,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2275 107),(R (R Z7672 u64 64) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3299⟩,⟨⟨Z565,Z5620,Z565,Z565⟩,⟨Z1731,Z6946,Z1731,Z1731⟩,Z2486,Z3651⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5819,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1976,(R Z7185 u16 16),Z1976,Z1976⟩,(R u113 Z2712 113),(R Z4161 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4588,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),Z6036,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2021,Z7272,Z2021,Z2021⟩,Z2787⟩,⟨⟨(R u65 Z237 65),Z5004,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z6386,Z1311,Z1311⟩,⟨Z2177,Z7475,Z2177,Z2177⟩,(R u107 Z3037 107)⟩,⟨⟨Z394,Z5236,Z394,Z394⟩,⟨(R u30 Z1525 30),(R Z6823 u88 88),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2321 109),Z7804,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3390⟩,⟨⟨(R u45 Z625 45),Z5733,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1818 107),(R Z6977 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2528 49),Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4751 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1099 22),Z6080,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2056,(R Z7325 u16 16),Z2056,Z2056⟩,Z2840⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5044 u60 60) u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1341,(R Z6450 u88 88),Z1341,Z1341⟩,⟨(R u43 Z2224 43),(R Z7576 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z3189 126)⟩,⟨⟨Z471,(R (R Z5274 u60 60) u124 124),Z471,Z471⟩,⟨Z1602,(R Z6901 u16 16),Z1602,Z1602⟩,⟨(R u109 Z2357 109),(R Z7847 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R Z747 u16 16),(R (R Z5758 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1880,Z7023,Z1880,Z1880⟩,(R u49 Z2586 49),Z3826⟩⟩,⟨⟨⟨Z139,(R (R Z4856 u60 60) u124 124),Z139,Z139⟩,⟨(R u87 Z1186 87),Z6226,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,(R Z7372 u16 16),Z2076,Z2076⟩,Z2869⟩,⟨⟨Z335,(R Z5118 u78 78),Z335,Z335⟩,⟨(R u27 Z1383 27),(R (R Z6492 u64 64) u88 88),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2241 107),(R Z7646 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3237⟩,⟨⟨(R Z510 u78 78),Z5602,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1661,(R Z6930 u16 16),Z1661,Z1661⟩,(R (R Z2458 u16 16) u64 64),Z3585⟩,⟨⟨Z820,Z5782,Z820,Z820⟩,⟨Z1955,(R (R Z7067 u16 16) u64 64),Z1955,Z1955⟩,(R (R Z2652 u20 20) u60 60),Z3884⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4902 u60 60) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1221,(R Z6286 u16 16),Z1221,Z1221⟩,⟨Z2092,(R Z7426 u88 88),Z2092,Z2092⟩,(R u113 Z2930 113)⟩,⟨⟨Z363,(R Z5156 u78 78),Z363,Z363⟩,⟨Z1503,(R Z6730 u64 64),Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R Z7676 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z588 u16 16),(R (R Z5635 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1756,(R Z6959 u88 88),Z1756,Z1756⟩,(R u113 Z2507 113),Z3675⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5840 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1983,Z7192,Z1983,Z1983⟩,(R u113 Z2719 113),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R (R Z5854 u60 60) u124 124),Z936,Z936⟩,⟨Z1989,Z7223,Z1989,Z1989⟩,Z2734⟩,⟨⟨(R u84 Z186 84),Z4927,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1286,(R Z6301 u88 88),Z1286,Z1286⟩,⟨Z2099,(R Z7431 u88 88),Z2099,Z2099⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1509,(R Z6766 u16 16),Z1509,Z1509⟩,⟨(R u45 Z2309 45),(R Z7682 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3320⟩,⟨⟨Z603,Z5646,Z603,Z603⟩,⟨Z1772,Z6965,Z1772,Z1772⟩,(R u113 Z2512 113),Z3688⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4624,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6046,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2044,(R Z7300 u16 16),Z2044,Z2044⟩,(R u87 Z2817 87)⟩,⟨⟨(R u22 Z261 22),Z5013,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u30 Z1318 30),Z6418,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2203,(R Z7488 u64 64),Z2203,Z2203⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z404 u88 88),(R (R Z5244 u60 60) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1572,Z6857,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z7817 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩,⟨⟨(R u45 Z634 45),Z5742,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1837,Z6982,Z1837,Z1837⟩,(R u113 Z2551 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4763 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z6100 u64 64),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z2061,(R (R Z7331 u16 16) u64 64),Z2061,Z2061⟩,Z2847⟩,⟨⟨(R Z323 u23 23),(R Z5060 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1349,(R Z6466 u88 88),Z1349,Z1349⟩,⟨(R u107 Z2229 107),(R Z7617 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z485,Z5293,Z485,Z485⟩,⟨(R u87 Z1613 87),Z6907,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3495⟩,⟨⟨Z772,Z5767,Z772,Z772⟩,⟨Z1887,Z7031,Z1887,Z1887⟩,(R u113 Z2604 113),Z3843⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1191 87),(R Z6244 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2081,(R (R Z7394 u16 16) u64 64),Z2081,Z2081⟩,Z2880⟩,⟨⟨(R u87 Z343 87),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1419 27),Z6560,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2247 43),(R Z7661 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3260⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5609,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1676 u88 88),Z6936,(R Z1676 u88 88),(R Z1676 u88 88)⟩,Z2479,Z3618⟩,⟨⟨(R Z825 u78 78),Z5792,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1966,(R Z7116 u88 88),Z1966,Z1966⟩,(R u84 Z2667 84),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4541 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z972 84),(R (R Z5861 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1994,(R Z7234 u88 88),Z1994,Z1994⟩,Z2763⟩,⟨⟨(R u1 Z205 1),Z4981,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1302 u91 91),Z6328,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7442,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z2979 126)⟩,⟨⟨Z380,(R Z5179 u78 78),Z380,Z380⟩,⟨(R Z1515 u94 94),(R Z6781 u88 88),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3339⟩,⟨⟨Z613,(R (R Z5714 u60 60) u124 124),Z613,Z613⟩,⟨Z1780,Z6969,Z1780,Z1780⟩,(R u113 Z2516 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1082 87),(R Z6056 u88 88),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2049,(R (R Z7306 u16 16) u64 64),Z2049,Z2049⟩,(R u87 Z2823 87)⟩,⟨⟨(R u22 Z267 22),(R (R Z5018 u60 60) u124 124),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u30 Z1324 30),Z6428,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2211 43),(R Z7567 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5265 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,Z6871,Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z7835,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩,⟨⟨(R u109 Z663 109),(R (R Z5747 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1850,Z6997,Z1850,Z1850⟩,(R u113 Z2555 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4779,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 (R u22 Z1110 22) 30),Z6132,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z2065,(R (R Z7337 u16 16) u88 88),Z2065,Z2065⟩,Z2856⟩,⟨⟨Z328,(R Z5066 u78 78),Z328,Z328⟩,⟨(R Z1356 u94 94),(R Z6474 u88 88),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2234 107),(R Z7629 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z499,(R (R Z5300 u60 60) u124 124),Z499,Z499⟩,⟨Z1625,(R Z6917 u16 16),Z1625,Z1625⟩,(R u109 (R u107 Z2409 107) 109),Z3505⟩,⟨⟨Z776,(R (R Z5771 u60 60) u124 124),Z776,Z776⟩,⟨(R u45 Z1892 45),(R Z7036 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2614 113),Z3861⟩⟩,⟨⟨⟨Z172,(R (R Z4880 u60 60) u124 124),Z172,Z172⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6256 u16 16),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2085,Z7413,Z2085,Z2085⟩,(R Z2890 u88 88)⟩,⟨⟨Z348,(R Z5142 u78 78),Z348,Z348⟩,⟨Z1451,Z6694,Z1451,Z1451⟩,⟨(R u107 Z2270 107),(R (R Z7666 u64 64) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u107 Z551 107),Z5613,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6942,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2483,Z3633⟩,⟨⟨(R Z829 u78 78),Z5807,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1972,(R (R Z7176 u16 16) u88 88),Z1972,Z1972⟩,(R u49 Z2682 49),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R Z5981 u88 88),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2017,(R Z7247 u64 64),Z2017,Z2017⟩,(R u126 Z2774 126)⟩,⟨⟨(R u65 Z227 65),Z4986,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R Z6348 u64 64),Z1307,Z1307⟩,⟨Z2155,Z7464,Z2155,Z2155⟩,Z2992⟩,⟨⟨Z388,(R Z5186 u78 78),Z388,Z388⟩,⟨(R u30 (R u22 Z1521 22) 30),Z6800,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u109 Z2317 109),Z7755,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373⟩,⟨⟨Z617,Z5720,Z617,Z617⟩,⟨(R u43 Z1789 43),(R Z6974 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2521 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4712 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1096 22),Z6072,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2053,(R (R Z7320 u16 16) u88 88),Z2053,Z2053⟩,(R u87 Z2832 87)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5037,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1335,Z6442,Z1335,Z1335⟩,⟨(R u43 Z2216 43),(R Z7572 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z449 65),Z5270,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1591 27),Z6895,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2336 45),(R Z7841 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨(R Z693 u16 16),Z5755,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1873,Z7012,Z1873,Z1873⟩,Z2575,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1114 22),(R Z6186 u88 88),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2069,(R (R Z7341 u16 16) u88 88),Z2069,Z2069⟩,(R Z2866 u64 64)⟩,⟨⟨(R u87 Z332 87),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u27 Z1362 27),(R Z6486 u88 88),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2238 107),(R Z7640 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z5307 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6926 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2435,Z3572⟩,⟨⟨Z811,Z5778,Z811,Z811⟩,⟨(R u109 Z1931 109),(R Z7062 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2628,Z3880⟩⟩,⟨⟨⟨Z176,(R (R Z4895 u60 60) u124 124),Z176,Z176⟩,⟨(R u22 Z1215 22),(R Z6276 u16 16),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2089,Z7420,Z2089,Z2089⟩,(R u49 Z2902 49)⟩,⟨⟨Z357,(R Z5151 u78 78),Z357,Z357⟩,⟨Z1466,(R Z6719 u88 88),Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R Z7673 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3300⟩,⟨⟨Z579,(R (R Z5622 u60 60) u124 124),Z579,Z579⟩,⟨Z1742,(R Z6947 u88 88),Z1742,Z1742⟩,(R u49 Z2490 49),Z3653⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5825 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1979,(R (R Z7187 u16 16) u64 64),Z1979,Z1979⟩,(R u113 Z2713 113),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4592,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),(R Z6038 u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2022,Z7280,Z2022,Z2022⟩,Z2795⟩,⟨⟨(R u65 Z239 65),Z5006,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1312 30),(R Z6402 u88 88),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2178,Z7477,Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨Z397,Z5237,Z397,Z397⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z6825 u88 88),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u109 Z2322 109),Z7808,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3392⟩,⟨⟨(R u45 Z627 45),Z5734,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1819 107),(R Z6978 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2530 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4755 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z6086,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2057,(R Z7326 u16 16),Z2057,Z2057⟩,Z2841⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5046,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1342,(R Z6454 u88 88),Z1342,Z1342⟩,⟨(R u43 Z2225 43),(R (R Z7577 u64 64) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3195 126)⟩,⟨⟨Z472,Z5276,Z472,Z472⟩,⟨(R u87 Z1606 87),Z6902,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7850 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3463⟩,⟨⟨(R Z748 u16 16),Z5761,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1883,Z7024,Z1883,Z1883⟩,(R u49 Z2587 49),Z3829⟩⟩,⟨⟨⟨Z141,Z4859,Z141,Z141⟩,⟨(R u87 Z1187 87),(R Z6234 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,(R Z7380 u16 16),Z2077,Z2077⟩,Z2871⟩,⟨⟨(R u87 Z336 87),(R Z5119 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u27 Z1386 27),Z6518,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨Z2242,(R Z7647 u88 88),Z2242,Z2242⟩,Z3238⟩,⟨⟨(R Z511 u78 78),Z5603,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1670,(R (R Z6931 u16 16) u64 64),Z1670,Z1670⟩,(R (R Z2459 u16 16) u64 64),Z3587⟩,⟨⟨Z821,(R (R Z5783 u60 60) u124 124),Z821,Z821⟩,⟨Z1956,(R Z7070 u88 88),Z1956,Z1956⟩,Z2660,Z3885⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4908 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z6288 u16 16),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2093,(R Z7427 u88 88),Z2093,Z2093⟩,(R u113 Z2934 113)⟩,⟨⟨Z365,(R Z5158 u78 78),Z365,Z365⟩,⟨Z1504,(R Z6732 u16 16),Z1504,Z1504⟩,⟨(R u45 Z2300 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3310⟩,⟨⟨Z589,Z5638,Z589,Z589⟩,⟨Z1768,Z6960,Z1768,Z1768⟩,(R u113 Z2508 113),Z3677⟩,⟨⟨(R Z907 u20 20),Z5843,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1984,Z7198,Z1984,Z1984⟩,(R u113 Z2720 113),Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24623 ok24623)
