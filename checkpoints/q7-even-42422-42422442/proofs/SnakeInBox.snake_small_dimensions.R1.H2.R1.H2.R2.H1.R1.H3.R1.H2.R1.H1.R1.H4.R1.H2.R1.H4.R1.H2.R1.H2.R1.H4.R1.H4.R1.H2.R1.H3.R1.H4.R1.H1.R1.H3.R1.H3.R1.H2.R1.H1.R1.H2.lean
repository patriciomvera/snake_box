import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s22892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212987383838) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 7822194193255813709854) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465169) (lf 666607512983797768) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014928) (lf 8781451913285289263146) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 110510650499205) (lf 1080971125838446656) (lf 110510650499205) (lf 110510650499205)) (node (lf 93696104730989123407757334) (lf 927836086473179180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 1153055654153191432) (lf 2023575) (lf 2023575)) (node (lf 141304358985967) (lf 1153049060707205182) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12013756563) (lf 79168729939984) (lf 12013756563) (lf 12013756563)) (node (lf 69823216607263) (lf 112158508154932) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 9002812826777043746830) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 88255274414894044227608610) (lf 3490037784) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595131529) (lf 950352989795991572) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9002776810074652622884) (lf 16040943787) (lf 16040943787)) (lf 3195253))) (node (node (node (lf 1335435) (lf 94568939208748) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 819741997492781086) (lf 61027123585039) (lf 61027123585039)) (node (lf 132505178595529) (lf 6789068426640514777096) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 1153049059365027882) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 711647907975200784) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 900814488306401324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388744587329562) (lf 828755793682972684) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3252619) (lf 1153055660595642472) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 7379562399781945344016) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 1080963974449463350) (lf 1581241) (lf 1581241)) (node (lf 15906676933) (lf 1153052356020912142) (lf 15906676933) (lf 15906676933)) (lf 3506497)) (node (node (lf 127005875298439) (lf 139646432870424) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772246155) (lf 950352991003951142) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 8781478931584518651940) (lf 132507057823949) (lf 132507057823949)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 100066497314868) (lf 10000343173) (lf 10000343173)) (node (lf 1080969475229286544) (lf 8855364983772758523934) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1728659) (lf 7674593206973476683784) (lf 1728659) (lf 1728659)) (node (lf 17248985273) (lf 1153035865762168882) (lf 17248985273) (lf 17248985273))) (node (node (lf 113809185431691) (lf 6346391609265000529936) (lf 113809185431691) (lf 113809185431691)) (node (lf 11511056563710483300376) (lf 105557411659822) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761941) (lf 140749836845068) (lf 761941) (lf 761941)) (lf 3326221)) (node (node (lf 10671579275) (lf 9371900831738748370960) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 8855365002464456196160) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015)) (lf 3539285)) (node (node (lf 57728185999369) (lf 1080969471201902616) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298815684) (lf 1004407182454145074) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110620845065368920025317422) (lf 1153051257985663012) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 107212987154456))) (node (node (node (lf 13355835527) (lf 107215269134394) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 864783491727261736) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 9002839845076273135624) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 9002893914660080746552) (lf 8523833403) (lf 8523833403))) (node (node (lf 44531361898505) (lf 7600815242275805528080) (lf 44531361898505) (lf 44531361898505)) (node (lf 69823350956091) (lf 918834384642424884) (lf 69823350956091) (lf 69823350956091)) (node (lf 942183) (lf 6125057700878335901710) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 532511) (lf 819747494782369816) (lf 532511) (lf 532511)) (node (lf 57729796874309) (lf 1004417075240370184) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 9003074038853966594068) (lf 132506789388489) (lf 132506789388489)) (lf 3228009)) (node (node (lf 15637749897) (lf 131949717749784) (lf 15637749897) (lf 15637749897)) (node (lf 131405532717199) (lf 950373883738456132) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 9002839861568947552294) (lf 62129856946257) (lf 62129856946257)) (lf 109964249595928)))) (node (node (node (node (lf 155655) (lf 89620801880094) (lf 155655) (lf 155655)) (node (lf 15906218149) (lf 86864908632094) (lf 15906218149) (lf 15906218149)) (node (lf 44535388905489) (lf 936823494652559368) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 7231952432688632627242) (lf 16577880243) (lf 16577880243))) (node (node (lf 900799099506311300) (lf 1144021520621748288) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091751) (lf 819749693805723692) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385241) (lf 882786895388639244) (lf 5973385241) (lf 5973385241)) (node (lf 140204578824383) (lf 8707800059272789360708) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10182836929063844724740) (lf 79173159125008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200551833759) (lf 864791188308705334) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 8707691943194918322190) (lf 7047258149) (lf 7047258149)) (lf 3522871)) (node (node (lf 95119098552453) (lf 112155286683672) (lf 95119098552453) (lf 95119098552453)) (node (lf 7969930299079227113608) (lf 1004400584444756004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 7231925407792333471780) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 927848737165393964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174653609) (lf 864777994169171998) (lf 16174653609) (lf 16174653609)) (node (lf 114912724066449) (lf 1153002877594271752) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089207) (lf 7010591508201761865778) (lf 2089207) (lf 2089207))) (node (node (lf 9887797105876965343236) (lf 79168327057424) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 1080958476085575724) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 828760191729549324) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 3825410069) (lf 8855301925681393827856) (lf 3825410069) (lf 3825410069)) (node (lf 565315) (lf 105561438289978) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 7231862348601457147924) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 8486322021408760414342) (lf 954863182198259736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 950360687853895722) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 8707718976887310499876) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107212047581200))) (node (node (node (lf 13221666949) (lf 113262784528436) (lf 13221666949) (lf 13221666949)) (node (lf 92484965266054652776169490) (lf 774711498777133096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762089264516544363790356) (lf 7231889363602151653384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248887001) (lf 9003083062545895768114) (lf 17248887001) (lf 17248887001))) (node (node (lf 113810124955787) (lf 7084261372214724771856) (lf 113810124955787) (lf 113810124955787)) (node (lf 105565532897448) (lf 100059450884142) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369933) (lf 140750642249740) (lf 8389369933) (lf 8389369933)) (lf 3195157)) (node (node (lf 1302559) (lf 86864505847832) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1080969472007602240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 9002812830075578630164) (lf 62129453998121) (lf 62129453998121)) (lf 3318163)) (node (node (lf 15637749927) (lf 927851479636181016) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551622) (lf 140752455090226) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192090831) (lf 1153014974235623462) (lf 132507192090831) (lf 132507192090831)) (lf 107213926793240))) (node (node (node (lf 1122313) (lf 13087244346) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 9371765736944066543656) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 7674728314962298044424) (lf 1827033) (lf 1827033)) (node (lf 14020088513050675347548) (lf 8781587028970692018232) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5435957261) (lf 6715389541134645952528) (lf 5435957261) (lf 5435957261)) (node (lf 35738356146207) (lf 105557411708980) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990885) (lf 7674584203072756809742) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 1335331) (lf 954855485616750616) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 116009482878988) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145129) (lf 6272640672762163413028) (lf 16175145129) (lf 16175145129)) (lf 3178861)) (node (node (lf 32438747488267) (lf 756691602709479454) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 1044951125986181200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657386792662138960) (lf 1153025969352065062) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 113262784528408)))) (node (node (node (node (lf 1204357) (lf 878296496611885096) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 1144001175226794014) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965257) (lf 6272532570977943535624) (lf 7583965257) (lf 7583965257)) (node (lf 68727329415221) (lf 8781478934883053535274) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 900812294115631236) (lf 927853686511222860) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 105015642841255) (lf 954857684640104492) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 855774093314916364) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 1153052359644790852) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14295408773) (lf 7822239221555506102288) (lf 14295408773) (lf 14295408773)) (node (lf 139650796011678) (lf 8855301946572114755638) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852564549) (lf 8781532962685419290638) (lf 7852564549) (lf 7852564549)) (lf 3309881)) (node (node (lf 1026913085091496068) (lf 3892740120) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443753096) (lf 950373881590972452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 8781451909986754379812) (lf 62129722466349) (lf 62129722466349)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 1144021519279570988) (lf 2483101701) (lf 2483101701)) (node (lf 16174817449) (lf 7822284265248361283614) (lf 16174817449) (lf 16174817449)) (node (lf 1080978823360118928) (lf 7010501413119470108680) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577880247) (lf 8781478939281100046386) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797121270329483268) (lf 900799095143333904) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737953558569) (lf 8855337969871575646252) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 1098976173398310924) (lf 1826971) (lf 1826971)) (lf 3227913)) (node (node (lf 84628054252196339615170568) (lf 7600959357463881646096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535)) (lf 3424585)) (node (node (lf 22542605918217) (lf 109955995090968) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 1044951123436044330) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994217999302828) (lf 1153029267752779812) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 107212047810576))) (node (node (node (lf 1006706695) (lf 878307492667850806) (lf 1006706695) (lf 1006706695)) (node (lf 133053122240674) (lf 7600833269868454576168) (lf 133053122240674) (lf 133053122240674)) (node (lf 9003002018649834406084) (lf 8560090965708674318344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153056760913527000) (lf 7674701319752812838968) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 927828394321764490) (lf 8855148803294062952464) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11585104751532957909018) (lf 105557411708974) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827023) (lf 140751447654412) (lf 1827023) (lf 1827023)) (lf 3522841)) (node (node (lf 105014031999119) (lf 900806791724777496) (lf 105014031999119) (lf 105014031999119)) (node (lf 5302198343) (lf 918844283468480584) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 8707691946493453205524) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473761)) (node (node (lf 12416524453) (lf 954875276826345496) (lf 12416524453) (lf 12416524453)) (node (lf 12322920480632667160590) (lf 1062965522885083192) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9372026984762366017742) (lf 9002812839971183280166) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 13086654488))) (node (node (node (lf 40134926082057) (lf 918839888039215168) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 7379562412976084877352) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 8707800026287440527368) (lf 1728711) (lf 1728711)) (node (lf 14020088513050675347548) (lf 1153049060304551992) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14026940553) (lf 79168327237648) (lf 14026940553) (lf 14026940553)) (node (lf 34638576148511) (lf 918839882200645684) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 6789149494732342476814) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 417827) (lf 94561892663320) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 116011630624780) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 7674593222366639472676) (lf 7315742763) (lf 7315742763)) (lf 3342701)) (node (node (lf 128654404575394) (lf 9371702681051725103134) (lf 128654404575394) (lf 128654404575394)) (node (lf 44535523156041) (lf 140752455336016) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248952559) (lf 8781695105466144456742) (lf 17248952559) (lf 17248952559)) (lf 131954482479128)))) (node (node (node (node (lf 1204359) (lf 107213926809644) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 927828389891833886) (lf 61026049810447) (lf 61026049810447)) (node (lf 101553901283135817486237712) (lf 6051198663690790535176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13724936101521842143284) (lf 8781505956480817807402) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 2885804043) (lf 954876383787122766) (lf 2885804043) (lf 2885804043)) (node (lf 105015642742935) (lf 7822239236948668891180) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 828753594659684364) (lf 761883) (lf 761883)) (node (lf 17248952513) (lf 1153052360450097232) (lf 17248952513) (lf 17248952513))) (node (node (lf 3691241495) (lf 864770297587777552) (lf 3691241495) (lf 3691241495)) (node (lf 1581247) (lf 7822338321638029361206) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1153035863346249742) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 88858040197222780681601030) (lf 113254932578328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 1098994318561935396) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 7231952429390097743908) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 13086703662) (lf 4630618117) (lf 4630618117)) (node (lf 131954281644200) (lf 7600959365160463040542) (lf 131954281644200) (lf 131954281644200)) (node (lf 679955) (lf 1153011673687425032) (lf 679955) (lf 679955)) (node (lf 16577896681) (lf 1153025970157371442) (lf 16577896681) (lf 16577896681))) (node (node (lf 81604190059559036492267526) (lf 1080943082922508304) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737953542169) (lf 9371900847131911159852) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 1044936275599491084) (lf 2056395) (lf 2056395)) (lf 3178765)) (node (node (lf 1302683) (lf 8855355968876922372112) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 7822338327135587500096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 9002758786880050085908) (lf 15638257863) (lf 15638257863)) (lf 3375445)) (node (node (lf 57727112241161) (lf 900825483422728216) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989769924) (lf 140751649718314) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856700463) (lf 1153035864822644772) (lf 62129856700463) (lf 62129856700463)) (lf 864780748316999696))) (node (node (node (lf 10134560903) (lf 1080971125167358006) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 9371720700947792756776) (lf 31339638579237) (lf 31339638579237)) (node (lf 729159) (lf 7674674271766769500168) (lf 729159) (lf 729159)) (node (lf 1153056760108089528) (lf 9002866893062316474424) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 9346855575561) (lf 756683905725431824) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564735) (lf 1144019866924613678) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 140753461166092) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 999903581552427150) (lf 86869740339224) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15503843527) (lf 116007603634184) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404873) (lf 1153025968144105492) (lf 132506789404873) (lf 132506789404873)) (lf 3195235)) (node (node (lf 128105521160357) (lf 1080977167783411736) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858267791) (lf 140752455139384) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788341966) (lf 7674674288259443916838) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 13086703640))) (node (node (node (lf 79791760605869319544422404) (lf 954868685058244672) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638307680295) (lf 864783495753891880) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 8781695088973470040072) (lf 2023647) (lf 2023647)) (node (lf 1720444884832141374) (lf 9003083065844430651448) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 82814444134824463330082835) (lf 900799095143514128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 69823216705567) (lf 105561438289972) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 8781415869095107444750) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 1466531) (lf 954857684640038936) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 17181597708) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1153012775078117412) (lf 15906726091) (lf 15906726091)) (lf 3375473)) (node (node (lf 1417261) (lf 774706001218994206) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 140753461993582) (lf 5436465225) (lf 5436465225)) (node (lf 16175177937) (lf 1153055656166457382) (lf 16175177937) (lf 16175177937)) (lf 139651063988248))))) (node (node (node (node (node (lf 90117) (lf 864780749256523806) (lf 90117) (lf 90117)) (node (lf 1417387) (lf 8855211861385427648542) (lf 1417387) (lf 1417387)) (node (lf 62127843434513) (lf 738665108095467528) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 9002812842170206535722) (lf 7852679219) (lf 7852679219))) (node (node (lf 110512261111941) (lf 105564056027200) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015777091763) (lf 954857684640055340) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002143725928598) (lf 140747017928716) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304358985919) (lf 1153051259730493502) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 7748434236364146507923) (lf 864770297587728400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 131949717749812) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315726437) (lf 7010591488410552565774) (lf 7315726437) (lf 7315726437)) (lf 3522869)) (node (node (lf 88255274378863047984037892) (lf 3892690968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668971721) (lf 140751649538068) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 1153014974101405732) (lf 16846250155) (lf 16846250155)) (lf 3252619))) (node (node (node (lf 1597579) (lf 918828892922937388) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 7084369466302363254814) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858284177) (lf 7674512142180183867400) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523800631) (lf 1153051258388316202) (lf 8523800631) (lf 8523800631))) (node (node (lf 909820593553129611) (lf 756683904919994384) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076626847213796245654) (lf 918828887084318764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 855777391849848844) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 1153052362329145452) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 7527136352371890192400) (lf 12282159239) (lf 12282159239)) (node (lf 17248559289) (lf 9372026953419035902006) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 6567779561946705330196) (lf 15906676901) (lf 15906676901)) (lf 3522881)) (node (node (lf 819747502366670982) (lf 100059450884120) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8634004080183119200394) (lf 950373881725190182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057627309) (lf 9002839860469435924516) (lf 132507057627309) (lf 132507057627309)) (lf 3539327))) (node (node (node (lf 11074084997) (lf 10939220020) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 774711497971826728) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 16443580633) (lf 9003056040948131495986) (lf 16443580633) (lf 16443580633))) (node (node (lf 87420906365063) (lf 711647909451644944) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526455) (lf 109955995041838) (lf 12953526455) (lf 12953526455)) (node (lf 761933) (lf 936853181466918924) (lf 761933) (lf 761933)) (lf 3293455)) (node (node (lf 1269909) (lf 1143993478646038544) (lf 1269909) (lf 1269909)) (node (lf 117111747289221) (lf 927847084676726848) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 7010564470111323176980) (lf 15503777959) (lf 15503777959)) (lf 3490135)) (node (node (lf 11342766245) (lf 105561438289944) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1098994319501459506) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 9003083054849314373668) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 92369915805720))) (node (node (node (lf 11208417415) (lf 112163272884282) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 1080956277062271016) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 1153022668803866632) (lf 974871) (lf 974871)) (node (lf 17114816755) (lf 1153029269094957112) (lf 17114816755) (lf 17114816755))) (node (node (lf 5435957263) (lf 9371702673355143708688) (lf 5435957263) (lf 5435957263)) (node (lf 35738356211759) (lf 927841584031383604) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 6272631653468280750094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 204817) (lf 92362869375000) (lf 204817) (lf 204817)) (node (lf 44535120437257) (lf 1044951121154342920) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 1153051256911921172) (lf 15638241481) (lf 15638241481)) (lf 3260777)) (node (node (lf 128105521160329) (lf 1144046255204073496) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405532684431) (lf 1044951125180874820) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 1153022670817132582) (lf 62129856913489) (lf 62129856913489)) (lf 112161125400600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212987924510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1941677) (lf 819741997224280094) (lf 1941677) (lf 1941677)) (node (lf 7583965261) (lf 1098953083653816328) (lf 7583965261) (lf 7583965261)) (node (lf 16846315699) (lf 7674674290458467172394) (lf 16846315699) (lf 16846315699))) (node (node (lf 7379454313395251101828) (lf 918844288233209928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015777091735) (lf 900814488306352172) (lf 105015777091735) (lf 105015777091735)) (node (lf 729161) (lf 140747420631052) (lf 729161) (lf 729161)) (node (lf 9445881521099734106334) (lf 1153035866970128452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 83418980840614172431630340) (lf 1143993478645448720) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565935550622) (lf 1080963973643714614) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852630117) (lf 8781478919489890746382) (lf 7852630117) (lf 7852630117)) (lf 3178809)) (node (node (lf 774711505958748292) (lf 116553870065688) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560226109437932765320) (lf 950360687451242532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930667) (lf 7674647265562168016932) (lf 68727060930667) (lf 68727060930667)) (lf 3375485))) (node (node (node (lf 1089541) (lf 1080971124496269356) (lf 1089541) (lf 1089541)) (node (lf 12953428113) (lf 1144001175226892318) (lf 12953428113) (lf 12953428113)) (node (lf 132505178579089) (lf 6125057697579801018376) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023655) (lf 7231952437086679138354) (lf 2023655) (lf 2023655))) (node (node (lf 81000834017446539126980612) (lf 819734300642705424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953558581) (lf 94566321963052) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 855781789896425484) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 31337759285257) (lf 864770301614358544) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1144019866924613690) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 7674584206371291693076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227973)) (node (node (lf 1035927981061849222) (lf 1080963973643681816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 950363986388828202) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 1153025969217847332) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878288798419763216))) (node (node (node (lf 13221798021) (lf 13087244340) (lf 13221798021) (lf 13221798021)) (node (lf 92487031319406406334308386) (lf 7084324435803647606824) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726248130400632852) (lf 7674611221371986198536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248886969) (lf 1153052358436831282) (lf 17248886969) (lf 17248886969))) (node (node (lf 113810124955783) (lf 7379409277394614468624) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638576115755) (lf 864791188308672558) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 1044949469739221004) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 4228112399) (lf 86864908501016) (lf 4228112399) (lf 4228112399)) (node (lf 8412670170696942895236) (lf 9372026958916594040896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 1153019371074240532) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457)) (node (node (lf 101716168335497) (lf 954873077803057176) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322785372643846045710) (lf 1004407182856798264) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203907735783) (lf 6789203551122010554406) (lf 140203907735783) (lf 140203907735783)) (lf 10939121688))) (node (node (node (lf 22541666230281) (lf 139651063988282) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987297813) (lf 864783491727310888) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 8781532959386884407304) (lf 1777863) (lf 1777863)) (node (lf 1711436586065756268) (lf 9002947957855609290808) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957257) (lf 774698304637599760) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956079) (lf 109955995090996) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 303139) (lf 94561087356952) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 116009885581324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638012073) (lf 6567788577942053109796) (lf 15638012073) (lf 15638012073)) (lf 3195245)) (node (node (lf 90068884478223274941366282) (lf 7084306415907579953182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 1062965524495695952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194349) (lf 1153029267886997542) (lf 16175194349) (lf 16175194349)) (lf 116559171977240)))) (node (node (node (node (lf 1335429) (lf 918841537642201128) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 819741997224329246) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 6789041405042750504968) (lf 5436416017) (lf 5436416017)) (node (lf 68727329300533) (lf 9002839863767970807850) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1138699) (lf 1080976073842098252) (lf 1138699) (lf 1138699)) (node (lf 105015642841239) (lf 1080958476085526572) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777877) (lf 882795691481792524) (lf 1777877) (lf 1777877)) (node (lf 9408965512754617893054) (lf 1153055658179723332) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 116558232961156) (lf 8855256889685120040976) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 864791192335286326) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1153029266276384782) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 1026915284114751620) (lf 105557411659800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1062939679261351972) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 9002812838871671652388) (lf 68726792233005) (lf 68726792233005)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 10939170862) (lf 4630585349) (lf 4630585349)) (node (lf 16174620817) (lf 8855301933377975222302) (lf 16174620817) (lf 16174620817)) (node (lf 1080978823360086160) (lf 7674584199774221926408) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114783975) (lf 9002839868166017318962) (lf 17114783975) (lf 17114783975))) (node (node (lf 1171471) (lf 918813493921251344) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 9371864818334892130348) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 140749434142732) (lf 1728715) (lf 1728715)) (lf 3260681)) (node (node (lf 1269787) (lf 8855337954478412857360) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7600959383852160712768) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1153011674492731412) (lf 7449927719) (lf 7449927719)) (lf 3359055)) (node (node (lf 57727112241189) (lf 113254932627480) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 1062965521945559082) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999)) (lf 819744752043212816))) (node (node (node (lf 2617319431) (lf 918841538581725238) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 7822194198753371848744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117540287063797563540) (lf 9002812823478508863496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153056760913526968) (lf 8560145035292481929272) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 927828394321764486) (lf 711647914283483152) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11585104751532957843482) (lf 139646432919598) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2089183) (lf 1071984262045827084) (lf 2089183) (lf 2089183)) (lf 3408159)) (node (node (lf 999886538786652302) (lf 918821190502694936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13893181639) (lf 8855365006862502707272) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960348811304) (lf 8781478922788425629716) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490145)) (node (node (lf 11342749833) (lf 1080976068271767576) (lf 11342749833) (lf 11342749833)) (node (lf 114912858300615) (lf 1098994319904112696) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788374758) (lf 1153019372282200102) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 100066497314840))) (node (node (node (lf 79790579942186610048679940) (lf 918841539252813888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34638441930803) (lf 7527136365566029725736) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 8781587002582412951560) (lf 2023635) (lf 2023635)) (node (lf 1711436585663037532) (lf 8781713129760258621496) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 114358941237384) (lf 819734300642885648) (lf 114358941237384) (lf 114358941237384)) (node (lf 69823216705591) (lf 927847081589604404) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892547) (lf 7674593210272011567118) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 1351843) (lf 900814488306286616) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 116012436029452) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 8560036937906308562980) (lf 7449960491) (lf 7449960491)) (lf 3162479)) (node (node (lf 1053936882281627786) (lf 774706000413687838) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465229) (lf 140753059340392) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 1153049059096592422) (lf 16175194321) (lf 16175194321)) (lf 10939760664)))) (node (node (node (node (lf 1335431) (lf 94568939159596) (lf 1335431) (lf 1335431)) (node (lf 34637770711055) (lf 1080950779504132126) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858317001) (lf 6124985639985762959368) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662549) (lf 1153025969620500522) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476787339) (lf 113262784905294) (lf 11476787339) (lf 11476787339)) (node (lf 135802505322663) (lf 8855256905078282829868) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007691) (lf 936839987327189004) (lf 1007691) (lf 1007691)) (node (lf 141304291786944) (lf 1153055658985029712) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 10671546515) (lf 900799095143612432) (lf 10671546515) (lf 10671546515)) (node (lf 17248559295) (lf 8855355989767643299894) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 8781695092272004923406) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 88859811120685952419553314) (lf 116553870114840) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758980235) (lf 1099000915631702052) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 7674674287159932289060) (lf 132507057873101) (lf 132507057873101)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 105564055535662) (lf 2483200005) (lf 2483200005)) (node (lf 131952939434128) (lf 8855337962174994251806) (lf 131952939434128) (lf 131952939434128)) (node (lf 1745107) (lf 6567788562548890320904) (lf 1745107) (lf 1745107)) (node (lf 17249001705) (lf 1153029268692303922) (lf 17249001705) (lf 17249001705))) (node (node (lf 81605370651179753903570950) (lf 79173158895632) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339638497305) (lf 9372026947921477763116) (lf 31339638497305) (lf 31339638497305)) (node (lf 1663131) (lf 1062950674377408524) (lf 1663131) (lf 1663131)) (lf 3195149)) (node (node (lf 1269907) (lf 9371864802941729341456) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 8855355995265201438784) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 6789167512429386874900) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 31338833158153) (lf 918839882200645656) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062963875027697860) (lf 140752455024682) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438094895) (lf 8781695104366632828964) (lf 69826438094895) (lf 69826438094895)) (lf 878307490117713936))) (node (node (node (lf 11208302727) (lf 100066497888310) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 92362869424168) (lf 31339638579221) (lf 31339638579221)) (node (lf 974937) (lf 8560117987306438590472) (lf 974937) (lf 974937)) (node (lf 1153055660596461752) (lf 1153025970560024632) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1140973581) (lf 6715371526736136437776) (lf 1140973581) (lf 1140973581)) (node (lf 35738356244535) (lf 918844280247222318) (lf 35738356244535) (lf 35738356244535)) (node (lf 876645) (lf 140753863868428) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 8191210140077751713934) (lf 774711497837576216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 950352988990685192) (lf 13893165191) (lf 13893165191)) (node (lf 15638257865) (lf 9002947938064399990804) (lf 15638257865) (lf 15638257865)) (lf 3309923)) (node (node (lf 128104447385737) (lf 113258019799064) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967695) (lf 1062972120357503038) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 8560118003799113007142) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 105564055535640))) (node (node (node (lf 79791760605869320014209030) (lf 954870336271843392) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 93694038668630720082395158) (lf 94561490026540) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826967) (lf 1153049057083326472) (lf 1826967) (lf 1826967)) (node (lf 1720444884832075838) (lf 1153055657374416952) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10134659219) (lf 918813493921431568) (lf 10134659219) (lf 10134659219)) (node (lf 34638307647519) (lf 1144019866924613684) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 1153014972625010702) (lf 1990851) (lf 1990851)) (lf 3195187)) (node (node (lf 1351717) (lf 1080958476085461016) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 17181696012) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 6567806592340562624548) (lf 15906726059) (lf 15906726059)) (lf 3457393)) (node (node (lf 24741897609229) (lf 7379472335485979164702) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 140753462091886) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248952553) (lf 6789203553321033809962) (lf 17248952553) (lf 17248952553)) (lf 774708756708950046))))) (node (node (node (node (node (lf 155653) (lf 878307491057238046) (lf 155653) (lf 155653)) (node (lf 15906218155) (lf 774706005648179230) (lf 15906218155) (lf 15906218155)) (node (lf 5436448841) (lf 801715503818178568) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 1153019372550635562) (lf 16846332147) (lf 16846332147))) (node (node (lf 110512261177481) (lf 107215269625920) (lf 110512261177481) (lf 110512261177481)) (node (lf 101717107957927) (lf 94566321864748) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 738671705165299724) (lf 1777753) (lf 1777753)) (node (lf 141304358953199) (lf 1153052359242137662) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1220629) (lf 954842291477315600) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 1144046255204073524) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852597349) (lf 7674674275065304383502) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 88255274414891845003001860) (lf 105557411610648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 950352990869733412) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 6789203550022498926628) (lf 15772246187) (lf 15772246187)) (lf 3449251))) (node (node (node (lf 1335443) (lf 918841537910636588) (lf 1335443) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 8855256897381701435422) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595473) (lf 8707529810309797806088) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986798647) (lf 1153052357899960362) (lf 7986798647) (lf 7986798647))) (node (node (lf 42334217707533) (lf 774698303697911824) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651826838) (lf 927836086473277484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 936842186350477324) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 1153055660864077932) (lf 3293443) (lf 3293443))) (node (node (lf 819742003734659206) (lf 7600923328666862616592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2105537) (lf 954868679756480570) (lf 2105537) (lf 2105537)) (node (lf 16443547845) (lf 6789140490831622602772) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 1035927981128999074) (lf 864791188308672536) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1679437) (lf 140751649685542) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1153022670682914852) (lf 130307497500845) (lf 130307497500845)) (lf 105564055560256))) (node (node (node (lf 13221568645) (lf 105564055535668) (lf 13221568645) (lf 13221568645)) (node (lf 32439284441139) (lf 774711498374479912) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1153012773199069192) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443580601) (lf 9003074055346641010738) (lf 16443580601) (lf 16443580601))) (node (node (lf 113809185431687) (lf 6715326490739862650896) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 131948911951918) (lf 12416639145) (lf 12416639145)) (node (lf 1024093) (lf 1062953972912341004) (lf 1024093) (lf 1024093)) (lf 3326223)) (node (node (lf 1810581) (lf 756691601501437976) (lf 1810581) (lf 1810581)) (node (lf 8412670172896167502018) (lf 8855392024062220468288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 7674647256766074994708) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067)) (node (node (lf 12416524455) (lf 1144019866924613656) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 1099000916571226162) (lf 44535523106831) (lf 44535523106831)) (node (lf 110621361578709332299202606) (lf 1153052357497307172) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 107213658325016))) (node (node (node (lf 13356032135) (lf 113262784528442) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 819747495050919976) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557378146326) (lf 7674701293364533772296) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 17114816747) (lf 8560226100085774745656) (lf 17114816747) (lf 17114816747))) (node (node (lf 1140957193) (lf 774698303832293392) (lf 1140957193) (lf 1140957193)) (node (lf 35738356211743) (lf 1080963973643681844) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 6567779558648170446862) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 532505) (lf 864783491727163416) (lf 532505) (lf 532505)) (node (lf 48933166948361) (lf 140751649439752) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241449) (lf 9003083046053221351444) (lf 15638241449) (lf 15638241449)) (lf 3309929)) (node (node (lf 8560118005452542083208) (lf 6346436652957855711262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125297862) (lf 1062965523690389572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 8560145025396877279270) (lf 62129722695761) (lf 62129722695761)) (lf 112163272884248)))) (node (node (node (node (lf 1106053) (lf 1144021518340046878) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 86865311285278) (lf 15906218149) (lf 15906218149)) (node (lf 5436448785) (lf 140746615259144) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 8560118005998136262698) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 900812293645844612) (lf 927851487487967304) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107859607) (lf 918828887084269612) (lf 101717107859607) (lf 101717107859607)) (node (lf 729113) (lf 801730896981164044) (lf 729113) (lf 729113)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10182981059645083369476) (lf 819734300911386640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139650863194294) (lf 1144014369366425654) (lf 139650863194294) (lf 139650863194294)) (node (lf 7315693637) (lf 8781505941087655018510) (lf 7315693637) (lf 7315693637)) (lf 3211577)) (node (node (lf 1026915284316102818) (lf 131948911902744) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560262138234951729288) (lf 1004403882979688484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 8560090981101837107236) (lf 68727060930637) (lf 68727060930637)) (lf 3391869))) (node (node (node (lf 872488965) (lf 107213927448620) (lf 872488965) (lf 872488965)) (node (lf 16174653585) (lf 7527136360068471586846) (lf 16174653585) (lf 16174653585)) (node (lf 132505178546321) (lf 6567779555349635563528) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023607) (lf 7674674294856513683506) (lf 2023607) (lf 2023607))) (node (node (lf 9887797121270329483274) (lf 79168729710608) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339772813353) (lf 1144008871808286764) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 936846584397053964) (lf 1827019) (lf 1827019)) (lf 3178761)) (node (node (lf 3825410057) (lf 9371810759746200797200) (lf 3825410057) (lf 3825410057)) (node (lf 1630403) (lf 918844280247222330) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8707601874500905631764) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 1384489) (lf 100063880069144) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 950367284923760682) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 7674728330355460833316) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 756694357259911184))) (node (node (node (lf 882795696851320965) (lf 139651063988276) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 92487031301390908245950482) (lf 7379472340983537303592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307415701) (lf 1153014972222357512) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248755897) (lf 1153055656971763762) (lf 17248755897) (lf 17248755897))) (node (node (lf 711647915559436422) (lf 7600770206279531741200) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11584834533905444192282) (lf 1080963973643681838) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810645) (lf 1062963868517138444) (lf 1810645) (lf 1810645)) (lf 3293461)) (node (node (lf 10551816850382935736334) (lf 86865311154200) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172895966150788) (lf 7600977402648716738632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040680) (lf 7010591491709087449108) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408225)) (node (node (lf 128105521160359) (lf 1080973869248479256) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920481182758551566) (lf 950373882933149752) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203907735759) (lf 7010564480006927826982) (lf 140203907735759) (lf 140203907735759)) (lf 13086605336))) (node (node (node (lf 40133852274697) (lf 900825489529700416) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363446580124630417428) (lf 900812289283145768) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023641) (lf 1153029265873731592) (lf 2023641) (lf 2023641)) (node (lf 1711436586065756252) (lf 8707908139066776682552) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 9731956873) (lf 7822194185559232315408) (lf 9731956873) (lf 9731956873)) (node (lf 69823350956063) (lf 131948912001076) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 8781388847497343172622) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 319523) (lf 94561490010136) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 116011227922444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 6789149506826970382372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244397)) (node (node (lf 90068884532266470469812234) (lf 7822176178857304195102) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1071972723750453328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363561) (lf 8560226090190170095654) (lf 141303419363561) (lf 141303419363561)) (lf 116561319460888)))) (node (node (node (node (lf 1597573) (lf 927848736896958504) (lf 1597573) (lf 1597573)) (node (lf 34637770743823) (lf 86865311334430) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843385361) (lf 7674485120582419595272) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329169461) (lf 1153022671085568042) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 112163273277516) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322675) (lf 94566321913900) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777865) (lf 1098968476816801804) (lf 1777865) (lf 1777865)) (node (lf 17249067249) (lf 1153049061915164752) (lf 17249067249) (lf 17249067249))) (node (node (lf 1237015) (lf 819734305340571664) (lf 1237015) (lf 1237015)) (node (lf 175926223028280) (lf 9371810780636921724982) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 8560226076996030562318) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 1368103) (lf 109955995041816) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1062965521542905892) (lf 5302231115) (lf 5302231115)) (node (lf 110016824881924623630630956) (lf 1153019372147982372) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 100066497314862) (lf 1409392645) (lf 1409392645)) (node (lf 16174817425) (lf 864777998195752990) (lf 16174817425) (lf 16174817425)) (node (lf 1080978823225868432) (lf 8560027915313891016712) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783927) (lf 1153022671622438962) (lf 17114783927) (lf 17114783927))) (node (node (lf 43433863553039) (lf 927820693310210064) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772715033) (lf 8855364991469339918380) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056403) (lf 855785088431357964) (lf 2056403) (lf 2056403)) (lf 3293449)) (node (node (lf 3959676955) (lf 9371846788543219826704) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 8855337980866691924032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 6789149498030877360148) (lf 16040927463) (lf 16040927463)) (lf 3457359)) (node (node (lf 31338833174537) (lf 116553870163992) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 1071972721200316458) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 8707800041680603316260) (lf 69826572574799) (lf 69826572574799)) (lf 878301992559493136))) (node (node (node (lf 2617368583) (lf 927848737836482614) (lf 2617368583) (lf 2617368583)) (node (lf 133052920774802) (lf 8855211866882985787432) (lf 133052920774802) (lf 133052920774802)) (node (lf 9003002018649834406036) (lf 1153019370268934152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153056760913395896) (lf 8707718987882426777656) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 927828394254614662) (lf 6346436645261274316816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1581229) (lf 954868679756480558) (lf 1581229) (lf 1581229)) (node (lf 1826975) (lf 140753058463756) (lf 1826975) (lf 1826975)) (lf 3490079)) (node (node (lf 999903581552459926) (lf 954849988058529816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503794375) (lf 8855365009061525962828) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960214593576) (lf 9002839851673342902292) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3514795)) (node (node (lf 15637749925) (lf 112158508154904) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967755) (lf 1099000916973879352) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080995317913796814) (lf 7010591501604692099110) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107214597963800))) (node (node (node (lf 79791760533807327459983364) (lf 927847087293972544) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339772796967) (lf 7822284270745919422504) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 9002947931467330224136) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 9003074058645175894072) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 79168729890832) (lf 1204243) (lf 1204243)) (node (lf 34638576082975) (lf 954868679756480564) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990891) (lf 1153012773601722382) (lf 1990891) (lf 1990891)) (lf 3326251)) (node (node (lf 1368227) (lf 918828887084204056) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 127557509644300) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 8707610890496253411364) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 1053936882281627786) (lf 774706000816341022) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434573) (lf 140753327775852) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177961) (lf 1153051258119880742) (lf 16175177961) (lf 16175177961)) (lf 13087244312)))) (node (node (node (node (lf 1597575) (lf 107213926858796) (lf 1597575) (lf 1597575)) (node (lf 61027123585063) (lf 86869740519454) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595533) (lf 6272559592575707807752) (lf 132505178595533) (lf 132505178595533)) (node (lf 16443547861) (lf 1153029268155433002) (lf 16443547861) (lf 16443547861))) (node (node (lf 13624270987) (lf 131954482577520) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 819749698503360556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 140748628738060) (lf 614427) (lf 614427)) (node (lf 3187075) (lf 1153051262549065832) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 954842291477364752) (lf 12282159251) (lf 12282159251)) (node (lf 12953575609) (lf 8855364996966898057270) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 1153049057485979662) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 88859811084653856798556166) (lf 131948911951896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 140751649669156) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 8560118002699601379364) (lf 132507057873069) (lf 132507057873069)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 107215269134382) (lf 4630683653) (lf 4630683653)) (node (lf 131954281644176) (lf 7822338308443889827870) (lf 131954281644176) (lf 131954281644176)) (node (lf 1728707) (lf 6789149491433807593480) (lf 1728707) (lf 1728707)) (node (lf 17249001657) (lf 8707800049377184710706) (lf 17249001657) (lf 17249001657))) (node (node (lf 81605370723237347941498886) (lf 1143993478645219344) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11511056563710617616424) (lf 1144008871808827436) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056347) (lf 1071957873766367244) (lf 2056347) (lf 2056347)) (lf 3244301)) (node (node (lf 1269899) (lf 8855364976076177129488) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 918839885421969472) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 8781415872393642328084) (lf 16577847527) (lf 16577847527)) (lf 3424597)) (node (node (lf 57728185999397) (lf 927847081589604376) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472298815690) (lf 950360688390766642) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110621361578709332567834702) (lf 1153049058962374692) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 1144021517400522768))) (node (node (node (lf 13355786375) (lf 1144021519950659638) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 900812289283047464) (lf 64325255864371) (lf 64325255864371)) (node (lf 729111) (lf 8707691939896383438856) (lf 729111) (lf 729111)) (node (lf 8523849851) (lf 8707746009480191049784) (lf 8523849851) (lf 8523849851))) (node (node (lf 44531361898509) (lf 756683906128085008) (lf 44531361898509) (lf 44531361898509)) (node (lf 35738356244527) (lf 954875276826345518) (lf 35738356244527) (lf 35738356244527)) (node (lf 942181) (lf 6789068429939049660430) (lf 942181) (lf 942181)) (lf 3260709)) (node (node (lf 253977) (lf 92362064068632) (lf 253977) (lf 253977)) (node (lf 8486430125394151096454) (lf 950367282642059272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 1153035863748902932) (lf 15638257833) (lf 15638257833)) (lf 3178857)) (node (node (lf 12416524425) (lf 1080980466318344216) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717255) (lf 140751649882174) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 8707691956389057855526) (lf 1974385) (lf 1974385)) (lf 107215269134360))) (node (node (node (lf 79791760605869320014209028) (lf 1080969474624847936) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 93696104730989123407855654) (lf 819749693805674540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023623) (lf 1153051256106614792) (lf 2023623) (lf 2023623)) (node (lf 1720444884563640382) (lf 8707800055974254477374) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 954842291477266448) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672815) (lf 1144024264971190324) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 6789203537927871021070) (lf 1990819) (lf 1990819)) (lf 3227955)) (node (node (lf 29140078370853) (lf 94566321848344) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906181) (lf 950352989393338382) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 6789167521225479897124) (lf 16846282987) (lf 16846282987)) (lf 3482023)) (node (node (lf 59926403964965) (lf 7527046288075924013086) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 140753864646772) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175145169) (lf 7010564482205951082538) (lf 16175145169) (lf 16175145169)) (lf 878296495940796446))))) (node (node (node (node (node (lf 90119) (lf 927848736225869854) (lf 90119) (lf 90119)) (node (lf 1417381) (lf 9371720695450234617886) (lf 1417381) (lf 1417381)) (node (lf 62127843418185) (lf 828737101985054728) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 7010591503803715354666) (lf 16443662515) (lf 16443662515))) (node (node (lf 756683911430455428) (lf 1144019869408149568) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101717107957911) (lf 1144008871808188460) (lf 101717107957911) (lf 101717107957911)) (node (lf 729173) (lf 828743699054886924) (lf 729173) (lf 729173)) (node (lf 141304358887615) (lf 1153055657777070142) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801155093) (lf 1080943082922737680) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117023) (lf 139646433460276) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 8560117990604973473806) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 88255274414894044026257412) (lf 109955994992664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262142083443769540) (lf 950357388916310052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 7010564478907416199204) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075))) (node (node (node (lf 1597587) (lf 927836092177694764) (lf 1597587) (lf 1597587)) (node (lf 11611218065) (lf 9371765731446508404766) (lf 11611218065) (lf 11611218065)) (node (lf 132505178579145) (lf 9002677715489687502856) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023667) (lf 1153055656434892842) (lf 2023667) (lf 2023667))) (node (node (lf 9887652990688889487364) (lf 79167924404240) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653868811560468630) (lf 954857684640153644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 140748897206284) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 1153055660998295662) (lf 3318163) (lf 3318163))) (node (node (lf 1677893641) (lf 7822284257551779889168) (lf 1677893641) (lf 1677893641)) (node (lf 17248559289) (lf 1080969471201902650) (lf 17248559289) (lf 17248559289)) (node (lf 16443547813) (lf 7010501419716539875348) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 1035920284480454790) (lf 927841584031383576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 950357389318963242) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 8560145024297365651492) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 89619861536784))) (node (node (node (lf 11074183301) (lf 107215269134388) (lf 11074183301) (lf 11074183301)) (node (lf 32439284424723) (lf 6715389554328785485864) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632900) (lf 6789167505832317108232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443449529) (lf 1153051258925187122) (lf 16443449529) (lf 16443449529))) (node (node (lf 113810124972175) (lf 711647909854298128) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953526441) (lf 8321925166) (lf 12953526441) (lf 12953526441)) (node (lf 8389369941) (lf 140750239547404) (lf 8389369941) (lf 8389369941)) (lf 3424531)) (node (node (lf 14765211796) (lf 774706000279355416) (lf 14765211796) (lf 14765211796)) (node (lf 7822338331541218279556) (lf 954868682440998976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 8707664924895688933396) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 11342766217) (lf 918844280247222296) (lf 11342766217) (lf 11342766217)) (node (lf 61028331806735) (lf 140751649783858) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 1153055656032239652) (lf 140203907735787) (lf 140203907735787)) (lf 94568939094040))) (node (node (node (lf 7305658333200028598407) (lf 131954482479162) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864357) (lf 7084369471799921393704) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 8560145008904202862600) (lf 1777875) (lf 1777875)) (node (lf 139654823035114) (lf 8707800052675719594040) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 44531361882121) (lf 774698304234946576) (lf 44531361882121) (lf 44531361882121)) (node (lf 69823350956087) (lf 100063880069172) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 6789140487533087719438) (lf 1925349) (lf 1925349)) (lf 3227943)) (node (node (lf 532497) (lf 918826688060915736) (lf 532497) (lf 532497)) (node (lf 57729259970569) (lf 140752454746120) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 1153055654958497812) (lf 16175145161) (lf 16175145161)) (lf 3342697)) (node (node (lf 32438747504683) (lf 756691601904173086) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 140751649931332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662171728) (lf 8781505954281794551846) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 113260637044760)))) (node (node (node (node (lf 1138821) (lf 774711505823563816) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 864777994169073694) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843418129) (lf 6124958618387998687240) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 8707691958588081111082) (lf 2007157) (lf 2007157))) (node (node (lf 900812294115631238) (lf 1080973874818842696) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 135802102669479) (lf 927836086473228332) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 828752495148040204) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 1153051260133146692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14295408787) (lf 7084369458605781860368) (lf 14295408787) (lf 14295408787)) (node (lf 139650863194270) (lf 7822284278442500816950) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693605) (lf 7674728318260832927758) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 8412490009117514285188) (lf 100059182432280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769480) (lf 1004407181514620964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 8707664933691781955620) (lf 68727060930605) (lf 68727060930605)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 1144008874291871788) (lf 1409359877) (lf 1409359877)) (node (lf 12953395345) (lf 7600923336363444011038) (lf 12953395345) (lf 12953395345)) (node (lf 1080978823360118984) (lf 6789140484234552836104) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114783987) (lf 8707691962986127622194) (lf 17114783987) (lf 17114783987))) (node (node (lf 9887797121270128132100) (lf 864770297587499024) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772813337) (lf 7527172396562072010796) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1062947375842476044) (lf 2056415) (lf 2056415)) (lf 3211529)) (node (node (lf 5973155865) (lf 7527172381168909221904) (lf 5973155865) (lf 5973155865)) (node (lf 1663171) (lf 954875276826345530) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 8781388850795878055956) (lf 7449944167) (lf 7449944167)) (lf 3342661)) (node (node (lf 31338833174565) (lf 105557411708952) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082885) (lf 950373881993625642) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 9002893903664964468772) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107212047761424))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 100067571941522) (lf 7527046293573482151976) (lf 100067571941522) (lf 100067571941522)) (node (lf 134704470204565) (lf 7674647250169005228040) (lf 134704470204565) (lf 134704470204565)) (node (lf 15638143161) (lf 7231979461982978293816) (lf 15638143161) (lf 15638143161))) (node (node (lf 927820697673220230) (lf 7822131135164449013776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11585104751532957909034) (lf 1144014369366392878) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810637) (lf 1071971067906097164) (lf 1810637) (lf 1810637)) (lf 3424537)) (node (node (lf 87421577519247) (lf 864777994168942616) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 7674674278363839266836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440993)) (node (node (lf 128104447402121) (lf 927853678659469336) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920481182758518798) (lf 1044951124375568440) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140203773452495) (lf 8560090982201348735014) (lf 140203773452495) (lf 140203773452495)) (lf 10939170840))) (node (node (node (lf 40134926016521) (lf 900827140743299136) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716797751741530132) (lf 1144006672785031208) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777815) (lf 8560226073697495678984) (lf 1777815) (lf 1777815)) (node (lf 1711436586065690716) (lf 8781695115361749106744) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14026940559) (lf 9371720687753653223440) (lf 14026940559) (lf 14026940559)) (node (lf 34638576148527) (lf 900825483422728244) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 1153011674090078222) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 352291) (lf 819749693805658136) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 122608297689100) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 7010510435711887654948) (lf 7449976939) (lf 7449976939)) (lf 3309933)) (node (node (lf 94569476931722) (lf 756691607138664478) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 140751650029648) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 1153035864956862502) (lf 16175194345) (lf 16175194345)) (lf 131952334995480)))) (node (node (node (node (lf 1138823) (lf 94568939110444) (lf 1138823) (lf 1138823)) (node (lf 61027123585067) (lf 864777994169122846) (lf 61027123585067) (lf 61027123585067)) (node (lf 7583965201) (lf 8781289765007005958152) (lf 7583965201) (lf 7583965201)) (node (lf 13724904574675183108148) (lf 8707718980185845383210) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2885787659) (lf 1144026468625399884) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 819749694074175532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 140748494503948) (lf 1007709) (lf 1007709)) (node (lf 17249067201) (lf 1153051260938453072) (lf 17249067201) (lf 17249067201))) (node (node (lf 3691192343) (lf 9371765723749927010320) (lf 3691192343) (lf 3691192343)) (node (lf 12953575609) (lf 8855337975369133785142) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 8781587005880947834894) (lf 15906709733) (lf 15906709733)) (lf 3506491)) (node (node (lf 30239724216359) (lf 112155286732824) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893214411) (lf 1062972118612672548) (lf 13893214411) (lf 13893214411)) (node (lf 110016382146554406048989228) (lf 7010591500505180471332) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 107214597963822) (lf 2483134469) (lf 2483134469)) (node (lf 105564660367504) (lf 9371810767442782191646) (lf 105564660367504) (lf 105564660367504)) (node (lf 696403) (lf 9002749773083725561864) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 9002866889763781591090) (lf 16577781943) (lf 16577781943))) (node (node (lf 43433863667727) (lf 954842291477086224) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953542185) (lf 9371873825534146887724) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 936849882931986444) (lf 1728667) (lf 1728667)) (lf 3326217)) (node (node (lf 3959644179) (lf 7600977371862391160848) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 7600977398250670227520) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 8560036929110215540756) (lf 16577798375) (lf 16577798375)) (lf 3244369)) (node (node (lf 57728185999399) (lf 131948912001048) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 1098994318964588586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 9002947946860493013028) (lf 69826572574767) (lf 69826572574767)) (lf 107212047859728))) (node (node (node (lf 9597689991) (lf 1080963977066709046) (lf 9597689991) (lf 9597689991)) (node (lf 1089971177395601554) (lf 774711503206318120) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 7010591485112017682440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1108019664322756792) (lf 8781505964177399201848) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1187857) (lf 756683905322778640) (lf 1187857) (lf 1187857)) (node (lf 1573036) (lf 105561438289966) (lf 1573036) (lf 1573036)) (node (lf 193520221225040) (lf 140753326931980) (lf 193520221225040) (lf 193520221225040)) (lf 3178789)) (node (node (lf 999903581552459918) (lf 1080950779503951896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490512007) (lf 9371900864724097204300) (lf 13490512007) (lf 13490512007)) (node (lf 16175145191) (lf 1153022669609173012) (lf 16175145191) (lf 16175145191)) (lf 3539297)) (node (node (lf 101716168319113) (lf 954876376337989656) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 140751649833016) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788374734) (lf 7231952430489609371686) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 10939219992))) (node (node (node (lf 79791760605864921497911300) (lf 927848738507571264) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638441930791) (lf 8855301938875533361192) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 1153035862943596552) (lf 1827015) (lf 1827015)) (node (lf 1720444884832141422) (lf 1153051259327840312) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3422724115) (lf 864770297587679248) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705583) (lf 1080969471201902644) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925315) (lf 7674611224670521081870) (lf 1925315) (lf 1925315)) (lf 3457327)) (node (node (lf 1400995) (lf 927836086473162776) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 129756532932620) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 8781397866791225835556) (lf 16846266603) (lf 16846266603)) (lf 3342703)) (node (node (lf 128654337392778) (lf 6715389548831227346974) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523155985) (lf 140753327874156) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248952557) (lf 1153052357631524902) (lf 17248952557) (lf 17248952557)) (lf 139648916504600)))) (node (node (node (node (lf 1204363) (lf 819749701120606252) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 1144001175226843166) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858316945) (lf 6567707497755597504520) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706416615636) (lf 1153035865225297962) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11476885643) (lf 139651063988348) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 9371765739143089799212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 801734195516096524) (lf 1007643) (lf 1007643)) (node (lf 3219847) (lf 1153052362060709992) (lf 3219847) (lf 3219847))) (node (node (lf 10671546503) (lf 1143993478645497872) (lf 10671546503) (lf 10671546503)) (node (lf 17248559295) (lf 8855392018564662329398) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 1153051256509267982) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 88859811120682653817520134) (lf 8321925144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 140752454975524) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 8707691955289546227748) (lf 130307900154029) (lf 130307900154029)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 131954482479150) (lf 4630814725) (lf 4630814725)) (node (lf 131954281611408) (lf 8855355976573503766558) (lf 131954281611408) (lf 131954281611408)) (node (lf 1990867) (lf 7010510420318724866056) (lf 1990867) (lf 1990867)) (node (lf 17248985321) (lf 9002947954557074407474) (lf 17248985321) (lf 17248985321))) (node (node (lf 87420906365067) (lf 6198817656675055681552) (lf 87420906365067) (lf 87420906365067)) (node (lf 11511025036863824265240) (lf 100059182432302) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956932425629850) (lf 1098979471933243404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293453)) (node (node (lf 10671579283) (lf 9371873810140984098832) (lf 10671579283) (lf 10671579283)) (node (lf 125908377215173) (lf 7822347334334842257472) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 1153014973027663892) (lf 16040911047) (lf 16040911047)) (lf 3490133)) (node (node (lf 57727112224777) (lf 954868679756480536) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 1004403883919212594) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361578709332567834670) (lf 9003074047650059616292) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 89620801110040))) (node (node (node (lf 11208351879) (lf 105564055535674) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 1144006672784932904) (lf 29140480991253) (lf 29140480991253)) (node (lf 974931) (lf 8781478916191355863048) (lf 974931) (lf 974931)) (node (lf 8389615675) (lf 8781532985775163473976) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973577) (lf 7084306408210998558736) (lf 1140973577) (lf 1140973577)) (node (lf 35738356244511) (lf 864791188308672564) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 8781316789903305113614) (lf 876647) (lf 876647)) (lf 3309861)) (node (node (lf 253969) (lf 92362466721816) (lf 253969) (lf 253969)) (node (lf 1646665) (lf 950373879711924232) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 1153049057888632852) (lf 16175145189) (lf 16175145189)) (lf 3211625)) (node (node (lf 15637881001) (lf 116556554731544) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 140752455188542) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 8781478932684030279718) (lf 62129856946281) (lf 62129856946281)) (lf 109962102112280))) (node (node (node (lf 110510650499207) (lf 1080969471201927232) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123407855638) (lf 94561892679724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 1153052355618258952) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902529086) (lf 1153035866567475262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 819734300642934800) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672799) (lf 954875276826345524) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 7674647253467540111374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565)) (node (node (lf 88253503491431971867082756) (lf 1144008871808172056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502109321) (lf 140751649488910) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 7010528450110397169700) (lf 16040943819) (lf 16040943819)) (lf 3178869)) (node (node (lf 59926403964941) (lf 7600833264370896437278) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 140753864745076) (lf 7583965263) (lf 7583965263)) (node (lf 17248952529) (lf 8707664936990316838954) (lf 17248952529) (lf 17248952529)) (lf 107212987285534))))))
set_option maxRecDepth 524288 in
private def p22892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c463a8c690c0e0cac27f859d0ada18e41be829700c606a2125cecd18de1b5c0858c33006e05ac1658f01030e1374289824b18ea09cc3228c589e033b34637810b186609641308c590c8a31d2766c1750ed21b5c35c8097021630cc01b816b0a123aa40c381ad037a3164105832118e23c042ef85dd18e6150411f81a501ae0a140558c4f074a0eb47668c689e0315c42cb85ad074a31a47668c4f1dff0a141644eef80ca06a2775c54309053b360858c3304be09846118c750cb7012476646538ca611b432d47618f061d8276fc16f0dc61bb40ce800703d51a7e372869f0dde3b7a35dc7890d753b7e0f58edd812e302276dc6f10d4e034a2f6c5350bda30da755c16d04ea092a37cc61f18e90ed60b98eaa87630ed41d884be8da31e1c37c46ab8d561b4276bc4b9077906460b9851d03213b260b98190869b0d346344ead86560d3261bc6870ba52b8629a856c8b5b15c40b78097075a16b23c0c05f034d1dfe04d85d88ee314ec63747638a4e06360b9818c8b5b16b40f5475d9dee165a393c1731db91c4607e8ee08d531aa43b846fb8f0e1b8a294c173009614a40c846e78a160ca401c83ad067218542cc424984921b8a353c6a10dcd1a8e196806107c614fc1ae469d8aee15e425f45b1828a12fa0d0c4ff0052068427f80290c6e048c152419382e6149c30381930022094a124c69d0eba1532085c173040e3bac62c8ae118463b7c085418b8dca1e24377410b8216070c1038ee718d205cc0c68eef0315042e5708c23040e3bac62c8173188205b40858c750a4e1a8c6328277031a064c0d681d5001e004463785310d4e16c40cd86e50d3e1bec1248ee1189d092607b82488b63083c2d88c4a8d4f3b8462782cb0d4d1c2e0b9800f032516c610e821b0b611b260b981928d4f07bc62546a3840e0c6416b46198af607c2203c6f90f0e1c2a085cc41080e042a30bced90d71101e1038617189e09c40b9840687970e541e543918656012c294834a821731045708c23040e3bac08581ad03aa31bc28285310722110c2228c690656012c294834b06be15443b186a30e1e1c9a1c8cc41040e05cc1c88c6900963b221c8c10b03aa31bc2988505035a05b45708c23007a18642ee854d0eba1d7c34e869f0dc61b241c88009021918665708c23007a0cc4194810b03aa31bc29882071dd614140d6816d0d4e1a74371819b0e4e1c34387869f0d461ca43c08763066e1864388854c8e4f3b5c62c4711840e183c5708b5f0e2231c42c78edb15211c4629185a90aea15ec61b46a786521414393875d0efe0ce42a68619074a1a9a085cae11846081c7758c591dce31a41948511007a111477f8c6f0a6206dc780861902161b8c34e87270eba0ce42a683a50bba1a9e2c6840318e1042e62c81b70a6205b4611839100121a9c2ee854d0ebe1a7c3648ead02151a9e6118c5904720c4c15e8ead0e22042c35386cc9e0306dc29887810d3e1c343af82bd0a9a0c4c2ee82389dff081c77ec1730a3a063276dc4cd08ad3b663c386ec8c2f05b45708c23040e3bac62c80f70c0609d412686f90d3a1dfc76c8ee718d2144422286169db3081c7758c5904ea05b43018ae1184603dc12686f90d3a1c2c0d68ed79d5a0afa570c20702e6011c5708c710a46064a570cc090b12011c1038eeb02e63b64625819303163b6c274851d0a52149c0e18c6907760eb476b8c591882313c13a8ae10c5a0a8c23786569db307fc2c48047040e3bac62c8173032613a4294852718d231d41d683bb1db22a321e0c46f05490eee1e084a707753bee00c81129df3166477bc0af1deb1dbc35fc7490d7d3bce26684549de31af4395c7830e553bae0e881731dce31a4775818d1ddf011c6118c090056003c194817309ce1404291852718e231d41d6844506721cac35086bd03e6312c776c09703fe02ba775c1d11dd305cc0c54ee782e6012c294818e9dcb1db4771c7830db507d62c280a103e93b8630382549db73b6c6118edf18b207440c6818b09ce003c0fa4edf84b609a46278c751dbb149c30382550022064a76dc0470316064c0e884e90a4e316463a8ed984ba313c76bc0fd04a924c619082d68b633054639809b0b0207ca2d6c59708131bb43c38768880f093c128801109d2064a201c5ad09ce16c21fbc20b0b51034e0b7805504220672068c0d1002e034a1f8c3f708123b5c20383f112790fde1fb8ed712660fd449843f788062d3c1fb8b528807103c2018b4c882b05e409d82548813105420483fd16a93b5e49b893907f624ba76ac0530a620672769c09b0af607da635c96b14f6041c5414c4981863aea61bcc37042631cc1b08c6a986f312c1b08c48984f17fc11f4c199832309c12f8c369833098c1308c189d7704e40a94b6f89a23aea1bec37d06e2120a5b6cb6d16de120a768c58303e5174676385d09d9f050401443918a62067a1c5c39108d60e2a766c32b089e14941a64ecb82e63b2629481929d8f15fc2be84be9d8b04ec09e80288e771d342aac78f0e75154e2aa84d90aa53b0e0a080a29d831e3c3a64ebf873e0fb275ec4d106a60e5c20d83e69d770d4c1f54eb98c1609522ecc58103ed175e2ec84ef0bad3ade36a87550f4116562b885949d6b14bc2b985c09d670aac16d824504fd3ac6122826e9d5f04e40aa4ead984604a462c4eab808e064a754c16b0305) (ReplayFast.packedGroup 6 0x159c5264f3d82ba279279dc6650cc613fa306c43f0cc6183279cc0c707cd115621d84cb08a93cde21d845488a30cec2284f35899e107c1cb83b89e67145c2d44f31887611423a9c7550ea5024621d84d30d1a1a4425486650cc614d4228851b09fd023e047800d012130262af8c089e5f197c3364f2d8b8e172c27f4f2b8b6e19ea794c2af04fd3c9e26a830302420552624c11f18913c960a080bf02a51c2639287089e431d4c3aa87209e3b12542b386589e231d2c3c6c7990f2d1b4e31182ff0cf1117e164865884a7295c307825309aa134c26889e514b22944262865d0cda1e343c7879b14920be433d85bb1485094e22f8a4b04a605844f2445f84a627947888a53099a295c522860f101e2044524865f026a131478e8a471e42296417c866d0f1a1e2c3c787990da61d343cd87450cf619e42d9846308b6117c0a684d7094202cc1e383ef07260fa45284f21858618b430d84930d2e0c1432c868d0d2214d425e8b609e3b131478dc1350cbe09141788edd85a21c4c3cc878b0cd9094e7888a53148a186c307880f1e3a046c090895b04a6291c1578f1b149629241228edd1e4229641798f239c720c8c7144f21948a091434b8a431e3f0bbc71c4f1d8c1e3abc76ec2d914ae131478d8a4b06060c1c5248a4714b2197c3118edc9e370c4c16b4f1994963c5e0b2895a9e2b1e3c3c64f1194ae2924522860f1dd53c3e4f28eef82ba256a775c95b090e197c2638437020e112c76fc73f0eaa1e4c336473d8f0a1cf276ec7870cf23b063c68c758f1e1e6a634cec10f19302631484d30aae13fc33285c70d152d8621d861d1d8e13fa36ac7550da91e1e32e866c8ee70e8425f4771892619520c1c03f03051bbe24884cd08a51bb6265833b08a51b8e03b86e30f0e1ab236dc6350d191a860ba85431ddd0a3e0ba86a1051e120c2a18f108d4305d40d2869f8c563baa2f6c5170b5516f613b85331e1d137628f85ae857b027c25f4255892a120a086cc77021a06020f2c4f50b51060619282d682ff15cc10c809903d50436086820318963b740bf410d83023104086805f04aa079212bc17904ad0ace29d81c90f01095626e8c5902f2042c61981ad037a1dc40d341e58406312c6048097021630cc01b820b18e215c428781811882043402f81f909ba31640bc816b03061b5c36c87870f121bb438681ed03ca3194177821705ba31cc2a081ab0f020a5c11382551dc231d413382bc84ab2d8400f810102aa03320f2c2031896082c63885710ee60604620810d00be05e41488319034606ac1868227039213c429685410cea31bc12b8c730bbe007c2de83c3019d04360c08c41021a080c6258c1503ca085410c8c6518e6150412a822918d107961018c4b013205fe0c08c410406312c0fc84dd18b2042c619816b041605fc6388c0905220c642878571006e07ac37887830db6061c0c182b7055a2b2a0c0c203189607e426e8c59021630cc0d782b303ca30540c0826504ce308c63a84db8c0e3b320c0c055042205ac26d819d09b2137c0c08f090d99136e0b586e30dca1e1c3c486d70dde060426d86cc85673194107817f83f2042c619816b041631c40bf8c0883cb080c625831903ca0acc6398c77069b17c4343869a8567137462c810b186606bc0fc816b0ae6084c299869f0335079618c8195021a1374085827118ee3b7c1598c730bda17c434381e50bae031c1a642b389ba31640858c33035e080c62581f902d615cc10986a10f0e1b5c159898505560604105850f18e10ace26e8c59055e0acc5604edf86320c2a37cc0fd049f05e4127410d821a3022366c099042207aa350c2130a663b7a1a6c5f1063e08fa12ac17905220692086c6a1021630cc287803709ea07e426e8c5902f205ac1a6844304aa03d407e8c2304ca1b34086434d8406312c04b84f709ea139c0fc84dd18b205e437c834d00220952789c4950ad6195a37cc10b1866143c01b84f509ce05ac05786bd0f061b6c0c382670df10d361d283ad06993c4603281a69e1f05ac0d7821d03353c3604d81f29e17077c11f433986520eb419c4f099db21b5a396c7490e5931a62e9868718ed24c637d86d68eff13a427a85ae8d9b1b340c387490dbd1bf60d98c4082ff15c404b817f1db207aa26ec321126205e40858c3302d631a41388283050a319462086fd09ba31bc28485310366060c36b87870dc6067c0cd8055041e087460a8c4b0efe31ca634c93102f2042c619816b04a2093c27484fb0c0e004407a80fd18ea308c289803b04d6061c36c86dd0f121dd43af86cb021a110c2228c6905920d2c0d681df038a0d7c6378c410a621542498c1f9126116662b88598863b0c7411f4f0786ae00a2782c097015d3c0e0bc801904ad3b3607e871182f2095237ec10b186600dc604417f812e042c619816b02fe07ac2b886a1841631c20bfc6f10d421bf40bf8c410dae042c6198037041631c42878ea9035e06cc62c8c6f09bb192c63b424b8922120a0bfc6d7021630cc01b8c651d9a31bc1258c4f02fe137475481ad0e213c0628c856c8e2305d40858c331e0231d43228c5904ca1c446114f018a7605d40858c3304ce316414281a48b3b0df42b644dd821630cc28085130a2a31d463486070c3e19142278c5904ca308a0bfc53b02ea042c619816b16be2d840c3817f0a02143c2898515035a)) (q (ReplayFast.packedGroup 6 0x3ebe29a8f3a9f5b0b0c34686911f5a196433286630a6a146427f4f2b85ee3caa7d6c6970d493eae2b586589f53050406481529f4f1e2c33444a18cbe12827d2c267192d1c6638c87949f470e6c1df4fa186a60f927cfc4bb07793e76292834a9ec7130424384051ec53e6e1a5852107793e66314868a9f2f188c7ae4f958aca13fa7c9c7350ea13e462b3838e9f1f0d4c2184f8d86120552098c117055e04c27c5c48102a93e260908eba9f0f01240a34f85898e041c30a844a9f07048431a830905413e0625c83be9eff18b432c4f7d8922187419f8f309ef7015c0444f79808a0eea7bbc39909fd3dd624d86769ee713fc1ce85c907c93dc602080889edf3b1c1f083a29edb0d4c1f34f6b892a11fc24083870cae14947564f6987360ee23a1c54d0e861d7a7b3c045068d3d9628f85a88eb7048c3ad473b8e76111a523c4cf148d256e1e7895b0cf53d8e19984490aaa1d3426b4f618272051a7afc11b00513d7632e86788bcf16342f34f5b8a4a0d227acc10d04b2042a7abc39707c93d562848ea89ea704e47a8c4cd028d040e08d810289c73b1c2ea400b8016138a7a7c6350d193d3628d83489d97012c7654f45872a0f2276ac4930ca63cc479b856516c10dae32b83310a8e0daa604cf3116c301241a448d5872e0f9a3ccc5b705fa19f23c7c65d11a91e2628d83448f0b1b7c35f80b08f0718b432b477786a60e1a3bac041008a114a3b5c1230ecf0174241475b823a00a23acc4930c7e0e0479847558c362d82140c62305011d2634a8c088b5b07fc2d6472585563ac2366c4d11e89060e28a81828c3305dc30c43f782da1b3219cc50d067106061058180866b15dc1fb424d83723b520ccc16d033105c60b8824c833b05b40ce419b82da066a0f5c16f03d507b60b781ec86530ca419a433786520cda0c3c16b030d112e21b844a888f10dc223418582d6061238cc7250e311c0e392870288cb1d5423246b18f061ac23a1c7890e851ca63c487288db31e2436c47478f121daa07cc78501f11bfe3c286fe8d8f1e3c36344a18f321282389c7990e251c6e38d87768e8b1c6c3b3472f8e361cba361c7490d851ad63a486b48e1f1dd438746cb8eea1b2a271c75b09c51d0e3ac84e289431d1425046c78e8e1282232c74308c903e636380f89e9714c40cfc16d033d3c360f884f503de007c3884ee18c0e03fc143825688a3124426584508ddf10ec377417f82de05fa769c1771e191e060ba8780989313546244ebb89aa3aea768c1771da53afe0bc8ee09d7305dc7684c4f89a23afa619c1791d7117660bb85d8868b0cac1a2434b86560d2a081c4410205063e0b9818e835305d40d441ab82ea06aa0f7c17703dd069e0ba81a6834b05d40d241a382ea068a22bc43b08ad114e21d845287470cbc1d1434786560d1a1a4c32b06910f9e26883e686bb0cb41ae41f782ee07da0f8c17703e107ce0bb81f287d313441f443e589a20f921f5c4d107d50fb626883ec8d27134c349468b89a61a2a347c4d30d1d042e0858c32821b0434627425182f209420acc4d502b1054e26a815282ab13540aa468d89a61a32348c4d30d211836317860c856705d415941f582ee07d20adc4d502b53abe26a8eae9e930d542414f47899e051a79fc40b0b1a3a5a79ec3970779055e26a81569e4b134c7924f3988520e22792c12106123aba78cc4cd0222051a787c4d106a6120a779c4d51e493bbe1bb84829d7b183c3294c75817e030c01447318f0a1cc252cc6270ca1295e33082f30c4619e238acc750e29295626a835308463ce236dc4d506121b6a224c43708910db61a8836c8d4b18a432a400b80161d243524a53838230e239fc7550e7d1cce3cc873285030bf414047798f1a1de2228c43b08a11bb621d86ec8efb0cf41dd477b8efa1dea528c46f09021952527c62b0aae1942526c4830ca2159c1ae4281832e0a0237bc77d0ded29261cb84be853f0e4c25f429d853a120414f40d187b60342523cec5028d29163c787148da7197436947058f321c12521c62f0c6613fa4f2c43b1de51c8e392872292b71e7c39ac77d0e6923561808f2a81233c640488a471e1e1e5e09c8f2681233bbc04889e484a7122c20884d68123094c78c8a57098a024452c865d0d32295452187970f321d2c4ad848d02c6135c46a83ff0822102c5288a4d149e031c75e47078a7615b2129cf0f12b6094c0b188d484a73c644ad848d0122296409c8f27148e188c26a870704a63cf432a846f0926125475d8eaf14a6293452480c705b213043308a510cf20fe45224f3d92b6123426a82530e0e194c2408f3d1d761e5c063879914a21d2c52b84c509ae0ffc1fc8f3e9e8b10941f54f438c5a1952521c623148619e279ec09114b218843168a471492198417986789e2f0ffc788c679148b3c4426b47079e320b0c523809114b21c1c521c2fd14851c1e0488a591e320b0c4ad8a570cba291c08b8623148a0aa433c879d0f0a1c1c13f824514913bae3c287068d9f1e143674a4b8c56189c27f48118f2e1e6438e83148123094c3148f1714961a5c048865508de256c79e880f89a6203a048cf1714961a5c31484d304a6256c048865108de05744f2880f860e1a3425e8154812329144ad864f1e7a3c5c5258a490d2e18a4129880f10220c1c0488a5314ae18547754f4189a60c1c7574f3f94aa) (q (ReplayFast.packedGroup 6 0xb3e29282ce9f1b0e7c8204caf808632ba7b4c4cf1ed13e160908f8c830712247c2416b82d6060a19cc03906713dbe30484f509e217543058692913b16d480a867a8c6718cc3178f3b1e5a1a3a125c43b04950f261fc83510791225625f882d813a3dba412c825105a22542c8889ca18b13dc27590bf0b523b7e195832f099e10ac1dc444b8c2a112a3d1c7a30f25112e76f844aa187130424388938c2a112c39e87911e5d20ae249901a904b20942c6859310552096449858f104942fe26790bea183199c25f48698cc2197443450bf86560cbc1df50bd88520ee285dcd231aaa096469850b98ba60fb20e9c1d3031d22460ae815f0f51223644883f3080a2232448c89107f2222a85bc4251f670cbc1968fb29f870cac1968fc2a16b124c2294f9582ba20123bbc121054919ce060839f07cd179e24384d6881f103c2f3449f88421dda167c44f06950b36167849f059919ae2ae8f94892f19ac24b8672a16705740af88a4a15f058c4604fdf82ba25f27ecc15f115d296e26984d51fbe296c8578fd905ea2c32858c53b038614740c7800d034d42be26984d514b63f647ef8a26a15b28d40ae89c2a15727ac854c15d12c909362c384fe82db05b412650a7a0161532852c16512892f6e5c78b6d88ee11e423d846917b62db25ddcbbb03f62dea851c289214314ec0d2509f8ad21a6a84ec6df0d6a01ca84dc07721331ad436f509789de16aa5edc20117b5425623c84d308d21a6c2fd8656a127134c2ff869a848317d412050918c2e05fa847d077030d41b68368a36a11b0be458445ad8a1a16b2845c57103d5422626a8acf21120c0417b8a28a113134c26a8a3705ea2caa834c05f03452b3e8348acea10f0c0459550858ade165a567c4d309aa2b3c56982ed14192b3e26984d505be0b845084a5b89a613547ef8a1114b62b3a75ac3c71d69420e020808aa0eb14ec83a508180b6069a83fc05b034541f629d81a6a0f703640288072a0c324c4830507985da0b9c1708a20a0ef3f9c0535075834e007427f50738d7e029a838c2ff05e628a2837c4d309aa2b4450782f915b14176029905ca0db0bc4595506b8a82069a10ac215013207aa834c4d309aa0bac17482dd1455419e029819ea0cb1b5c37d819aa0c714bc2a7506180aa087c82e4a5b85e22b4a4f3ca5b14be0be44f3505f825a01ca82ec53303393f7e26984d51fbd416e2cf84fea0b3026c2ec50578a821e0213ec27d037a06ec633427d9b4e0704618427b84fa118c13d5055892a0232829c03906523bc4054505180623aa2772c50f209e3b942cb500d8a5e1424806904f806e3aa2826c5bb0cf5412e2dc83ff079941260ae8161137d411e8238d4f1b36097c7164b5396a62d3c1fc8b54a08f411c6a282651b15411e12c825b1a554116822826504b6363a822cd9f04be38ba5a6c40b07fe10445a64b5387e610145a9504380b240d2820c0c91d8540fe1c0851b008a0d2a81ec48b07f2135a81dc48b2073131426b5037937211444dd4f2b8cc23caa6b9c1210606056222cc79f0f421cd43a983c908b2135a621c0450a360e041a44c35988636746b981b51869310e81b81af0376310a81bcc5b0362376a6e7c77b0ea131466c3814b19c930ee62881bf036630ea628cdcf0362314281ac041011940ce23e846d08460e1a644c03b007e00dc644488fa066223c205888aa06710442028892a007206c40f82451041231e801816302ba231a818c2f105de2822719c2611acd37fe72d82591b5535062c081f0995f074c7744c9f993e35040fe81fb195d35066c781ff1919327e6ff8d7b0402327a691cd411a92364c1348d229a93099c1328d489a8338cc6a0826b1b0940be291818ca05b40b4206841713a540b645c840b116540ae09c8f19062e31d2814c4c309ad409e1838c74a04b130c20584d68197032c0648028a047183c2285021808e012c229501f89e613dc2ea501d89ce175280dc4cd1e61406626284c31601405e80b858f0b1a2a3280bcb010b222a5280ac49b0791404e128860b0c121a32808c35307b60e3a376c4910dd931d609f8c751d9f04fc0ac8157023e3b3a521ca430d21403e0b188fea01b153c805c7450dc140263308f10a00f12e41db500588de11fc1c640c586b603141f35003929a057c456413f827e046c0aa4103827e040a800c6b50ec93ffe1ed84309ebf047c7af480f88da11bc4074f8b895612a41838f8b1ffb0c1c3464ffb8cbe16343374ff982763fde1d184be9feb04ec1274ff392b2234e0b188d29fe30bbc7f7c1e71c353fb60b189089fd709146fe4fe99d3639041308db89fcf3b8c35e4fe58b2619ba380c7011d6137f617781e71bf93bee0068efa9fc7011c7f0c5270d913f7e7ed8fdd9fba0c0417b8a209fbb282c17c8ac89fb73f6417982ff14193f6617d82ef05fa28aa7ebc00f003e044a7eac0491d590e0e775879d14ad0dd61c1837509053f4e29c853709053f46260844a9f9f057c0ae88a89f9b102c7884fcb8c463c427e4c15d13393f1e07e81128f471d4c26b46718f2219c2384c7090f451c0639f870086830d0408886ee9f8b0b0c3168f1c9f8712542b383869f83003c0444f4385863d0a7dfc5b70cf93ef61ed84329f7716040f946798cc20bdc33c4fb984b60b427dbc32f097d3ed619883b89e3b1a6478e4fb38b9a0f927d8c6151e5d) (ReplayFast.packedGroup 6 0xabc48e824511da25041798623070609fa476c91d120a24448cb8927048a3d04183811b22c6093c16a88ed202a37f447e407d848a01f452b4bdd97ba43dc6f450798cbe41e28cfc319064a0c8472d519d8b760e5422c904ca3371b6c25e8f84a33301940d3519782ca22da76ec65f1db946560cb871d0e0a09ea1e6c3cd0e95464e1558314a32304847574edb9db60fda8c7c6290d21093621e843f096612d4126518d8a360d2a8c5c571042946261d38363065110662f083c70831461e237828d0d4146163688602a307081c0c641ed812e15c40f651818a761a82830c5a307751a8635081a900c6120a0c2d061030909061058240a2ff178484246038c0605c20b5c03302d601da8bec09902fe02f436186f2a2f714240c25179835e06127b4c121079e0d0625e815a80ff10a41a086ed06763da4087807f21a1224e26388928cfb1e3439985b5079a052c33e51778506093a084c10904ca097c71a41099aae09646a540f781ee04228bac8a902ce264a837cf8f08693f668378fd9129d45ce1aa838ca133006400f80ce9dcb0eb4772416ba13205aa8b8c09b03ed45be78a8ffaa2db1e4c3a985e6a2d7010c0c8510b8c0e094220ec4cf072e10748854ec3899a10ec26a813918923d1c86882d5017e0e6c7619161097d45a6028802d01b201da7dbc4d502723eda8b3c89d178d0f36399878d07993eb618286350d2e124c7d64223832e088a2b0c78d0e6616ec2b08676992742d430f4c89812a02aa01ecc8922ce321401e8c92a2cf00d401c8d28a2cb34941318da2a2c704e40ab51618b0607c28afc60521f2187a6b3cd671cf609946e3515d887610fc30f4fbf85d63efa1e7c6350d250f361e783cd08c23dd28adc47f02a545660168503075a455e1b38328a2ab093c128801909e206aa838c15f11c92a060638a809fb7048c1504fd18ac6156c79d4b0d898a44ca567cb0d20e120b625d882c949f121c7e84585959e3f6a050c585014129365278a4ca23344641dc43998732161a8a9c6070c3d29b60358a6ca2a3157c32b4f599eb231628a7c4410225453626284870895452e01380150225452628e83b4a25f147c30f51058cba19ba44ec441087e095a3bec4290ef919f633e846111391a9634a86290d4a19442b482c885030ad41404db3a20a36cc59a5105882244ba2b0c3f3220915662b08558a28f0bd458445598ab213fa8a2c39b01453ede21e8fb6a2871314337513da27a248420b8b34a2830efc1dd8397086544fe6c18dc103fe325a89ec413082224a289dc4c50f0d44e629283bea26f0e5c1f4513598d219ba899c65f0b1e19ba524c4d114910d0e1a18452a2631ca43af5127872e106c7d04ded8c6a0c143484db38822449a637cc6f1b6606c46f65129a2521e6a897c3ff166544b625d814686b30d642414eb79d6e0532895c049071143b626190eca1b7102c86d46338c661a32894ca4505a5449e1fc8b40a24b14847565111802213a438842cf80920b3a172c2e522211bae38d86ea9eb7114c7ad8f36a247011c77451218db2061288fc17902ea0a9a586c2ed1619373e6e785e8a23b011c873511b8a42147c79851198a4216a246ac41f11a92b6617a8ad89f6b05744dd473f89de16a2223c7530e7e135c22383ef1f69445e214833b077144562fb84029f373e6c1dc51139dea165a888c2e915910e4e1c983c8a21f0e5c20f83bca21b164c2c68a9a9e0f3bec7b8407f86761244783807f071143fe19d86ed1ed20d0487f90d0a217168c1de43cb87e60f2a846c2ff21193d2631b8f48a21314841a2480b86a6108c40551079e0e0e326acce391ab2097c6d546c787261b1a882c4611e893c1e1968f06a207162424b4b2b8cba197c5954fe589923f920b6c16d00a61b8a880c6b500ed1c6632f84c90e3117662ec80a1027a12fa87fc75b06ad43f634f81a8a18313ec27b832f218142e6279832d09ee0cbc85c50fb808e3b2287cc4e709d2199a87bc1a3034a018c34f40a1814207da1abc357049543be16a8402984b30948774f4d86f23d3287ac46d08de0a82879c057010d41167368d9f037e3172612c129025a309208ec29d054a04743884fa7a08a354469682591a8d128632f84a11f4d43c623484be88af147c2908456a1df35440938c5ca1db0e541f985bb08b219f2875c75321d30fcc81450e78a4e3b22872d0131c71438e26684bea1c313441a9824aa1bf058c46146738c6213f433947199fca079c38c4fe58cbe3f921e0c46d07811c6638c82d2a1bb057445550db87e62d0286cc0c71d75435e18380c702ad43560b189129f1f0e347c7838a8e7719747884333880a0ccc39d84d68ce70d4c78786730eb5434e1f483ed06a610d2499c405126541e60f382d2961b0b9416f8b0ca0e341e48388a2aa1a3043c0888028a19f0cb421e84829ff3007c2208ff8a19b336c1308cb2a197398c73b83ad1981432625484bd028d0e7e09e839f0145431e239843f21131c44151507185be41c2405c38f0712146c756407d8f362914168407b80f6000403e44a1826a1282404c809101600a283ac4231ed941c616d82e1144d41be0b08167114141060ba90749dcb08047724ffb89923fea80ac09b03dd20b6253882c9fbb0b9c8384fdba11241ba5a9cb4d16a51e6631187989a9309646a444399fba19d47ed40f9887203e22f3c4c10bcd)))) (q (q (ReplayFast.packedGroup 6 0x6a6137914b03521fa20edc1db22d506a627584fb04de187c44c88491136185400a8107035234c416a86c8835306a442a82c304de2264424889b0c2a13ac27d861f020e355401387111a9106a6424826f1132005427d802709e613ac00e82710fd2044c0838489055e226c30f8615030635543a082c70d5620540d48ec9026234e40d88d30900f033c75d430389e60074316812106060a94338c22f034d17163168fa084df124c13788550c5a3e842e2880684df219442482450656226c32f802709f609c412b84c5002a13dc01184eb05aa1334415882903e61b243f490b50c1e0abc082826f193e1bfc2c486709f43135409090ce8b8b05743f444af896a12bc24145c3991e32840fe8cba89bf170c26f85c498d7081c3b14abd9c1e0b2c7174a878e361bd205ec56f01792a0e34e8f3294bb075c8734987880615d42d484e50a423cd42ea495d898a45b47d84819a1ce1942374d069028d112e225895d00da2972225c06b00de261a18fcf151e5d0ad615a844b05b20c1c18f444b856a2af440c8c750dd229fc32f84c512d6123409c8f19150629ec635844a863f25ac5438a7f152a29ea15acabd012209c418f8fa11fbe400c0cb82b5064e3752801cfdf05de0bf434b8aac9fbf024418f8271157a3e8415a81970642378a18fc091063e0ad615a82ad12d90c7e048819704e23f7c18b831f1bc53f7e62481a2957b02441388fdf102e065c55e4fdf8d2e20bc3e381171042295c3ce8eeb0502205a55ec17502f2400c6e94aab8b6a24721e6c3ff0b6a0f3254ec2f3152b188c54a8a568eeb0bf4876476b8ed61dd40434a858c5a15a4162865887af0f5c2eb4a05860a18d41618697235a1a324bec6e9153a3f7c502879705ad1ba64be8a850dd12a563848f28950b0b5c54291c3157a0c1c09f8a95155609c4177824f048a1a5c71c51c3950a25f431182fd1556295c3ce8eeb152a3ca608b82451e513d360248f4ca383124c4f25021a0423f826e5cde11ada09846e551bf9ada097c6e545578c56155c32c51bd89a2120a8ddc117050146e611882d6a36f0bf41798a7e9a37025468d51b58e220a82859c15d12f142be85990af128d46ce0ae897a8c5f18bc128505f8066417a8d8c01d004e049486747018c2a041c0c182af0e0146be2498658a35b18a424a8fd10cb13ebe314918f1f5e1a328d5c4bd02a946a68d4896c9b9b065c6e647fb8f8e05743fd51a982ba27d28d3c041022541a602483469ffb05640ab8481097a3ff27d0c1a520d2068c279800d1d9d37361778dcc940f10847d046e982ba2812069c97f02ba281a05cc21100aa034c05c86c30dd13d962ba85eb1ec946962ba85eb0b551b161bc8d0e8b8317941b481c10aa5092629881b700aa084412440bd8bc214cc1e380bd0b821c6c362519d80321c42886c0530a6206e40cf50d580b2021a383c1e10702023a0e4c1c90e0d17b62fa85ec83a7010c0e950019d9a10540a342418642077c1204fe58aa2400403c4f7583a2194a7b8c7610de13c4e24a862d058a3eaa75ecf71028d2c8e7af848292b716ec4ad43cd879a179a590c5671d792c7e09c8f46963b3afc32b4b1b8c5a0a8a58bcf7507912c4632886550cd60b22585c6291e2526ae4d5871c95cb3f4c2b64a2585d643b24d5c78d2099244e4898b1102ca26aa489c9ab0ac205745124859892a196242bc4e50a6a187c32845618ac204e44d5885710b22c2c5908ae50cbe058c4898c751e322c7c566c107229915864d5856121a92a6e24a8f0e8ac30c1c59191a50ac1233e26183f32339158658d8b0b0cc22b3416a90ef06362c8454d910d1fca233c0f38e230f162c5c80a81f50ac241d458e51a5860e2c8c58586610272215c42c91a512263b0c7a38b1f020a2c848a68ae4a34b058c4d551a385ee16ec330867e94df12541c74a6987b6175a4f8ca6905ea0bdc4f84a6993d20c045374a6591ae058c4ae4a5f94be0bdc18082fd13d21e5c5324a5f94be238c537815f05de27c43cb8a68a2af05e40ba829ca0bf141c8ab4d7181ca417a68dc0e5014d345637d8ed901a6137c1fb4d1188ee11ac23f84711fa607841bb856c9a1f077c2b64c17982e35c40dc8c6e982f05ec0df8c6e849309240ce43fd87fa305c2f98d0f1a29305e68d8d1106ce305a687cc1506ce343a8d0c4cb06760eda203c25d080d427e3b8909f0cad465e21884510865460e12c8e44a263006c01080cea10715c404b80af0c2e07aa510c05b2105282e86486928f0b027406742e584021e144a042e385ca0b8c51082dd14150b8e16d82e3141943de1b39052a11f04e440288031d890b9616f82e49dfb025406d8efca0530eb48294efd8402143c847473f89ca1cfa565cad1141e0bc45654ac98596083c13c8ac88a6f14dc7e9837d09260d2a12ac56d0c5a0952301c1d51df917262e48fa0880f0afc2038602866f00bc2828367088a0cdc8988550926300c483389311d513a260e891829b6b081c6574dad8082077407690f2851f43dc146828e9283143c100904e924f249c6da850d1b59249e28a850f1d112476399878d1e8a118433b4911858618b4150490589ca14ec30f865691fb072483e471585ee41e438a867891db1e6c5229078919f122c2028fe5116f31a481443838706465c49388b70f2e233a1c1c383119e22de0ae88b68707244445b8117120a) (q (ReplayFast.packedGroup 6 0x1ebe1489154844b089441e81650f99089611287ff02ba1f32112c7af004e031c11247af8f5e058c3e648298be63ffa40ac21922f9204e1718aca901b00dc77e4809805a41ea402c3071ff9065e286918880ff065c03f433389860cca3e2c4410f89200610591148ff30a0c12845c9873a17220e6c1cd21451fc685c80268fdb12cc41647e9808629723f2cfb3004d1f6685b80268bb3009c5264447890e111a0d0d157034116062c085d88ce710fc33947c588ea431a386c4c71f61101e2659116857f0bb484640058a0a101c15f800522421c323dec90702c626720e7c53b039e42023dbc4e509e218ac2ae87b5a35e187a03cc12b00f11ec626784cd1d591d0602d906a889b03f4226804902251c962878ea88d931aac7f389408d5700dc1d580dd01551a463438a688203040475f467784be098c6e3434389960d0a13cc2791b0916ee26a84bf08ea05522dac3f3127915a627a84e70c3d026e0bb800f0046026c7674561a02a07bc0a0815688b30b5480a8224872b143c82842258632458a0d4c43d2181009e2b484590352009c435839510c20c1c34b8225231d0e560b287d8835306a42b085690cee009c1ca85b50b7620e22dac691144a20e21cac1a9004e0fcc43085b510d20e522dac5b5046a219a348c3f30986116c23084d71f263d1233bc02710c51166013880102ba1f621cac4c3072a116448e86770e96116c26b45a7892a0e32229c62308a515862b08569804e1edc0b187d88ac31d0401387d902ca2182229c5b5162d0db62a4836c87fb132c85a434182ca1f92181c1670f51095e0b287f083ef370466b81fb1c45056676f87e4824b10ac83040b786123da205ac12102b1022618486db02420d02013c453016e15840d480b70802035c195801509ee008c279801d0b4e02242b487e1004e1f1403781f7019e069c3e680b5182a30446078433042617f41fe40278ad2049405b80d7003a169c0d48401060613dc01184f303ee1f3401380b50356095a2b4c163016d009e163862909f6009c18291b484af008c00e80cf09ee13cc11884330baa33dc67982131a2d049618185a70c521a5c348812508de196427b84f304ae15a42ea425789e613ac2f7856c824b02dc00e83030c52134c27d843d004e13cc16182c7230e095c092830702c61f143ea87d1048a37343e645a786061a5c31484d3092a433c2d38691804e00746f68691060e04922d3c3030c52134c24a90cf016e035c2d3901e8b8b12541638faa8b4f12541958015065a3c742b382c721aa0e322b0c1630fb912263cb85608667121c1994303835202dc27b84fb0606199c06b84011122058c3e887c112ba3edc26687ec860702dc0b187f4844b13dc27982350ba902de11280b706061ef43d48023003a05743d58307019e458a181c225016e0c0c3fc83210456227c27b84eb106243142d788970b2613ec0138711109a122442e879702ba2032244c2af048a38ba181c22b0e8208d4181431f8912348c12e826122c90c0e27b84eb0b5e18a434b84d309e617544128ded0d220c1c8d88495111e10bc74b4225816e114c0d487bb1112089443783f9060642fc2c488850cbe131489a903a8607114c3ee8f95044a3c941818311845a0b5a181c45310a2009c27d8257110a21cc0d4886f07f213dc27588810b4e10bc2c68e3d048a211a112c4530fba12340d4842d11020ffc44284c509ae1d3478a81971ff621ca0cbc32b065e133c85e40b788a606a433080b70fba1eec2468197100a0894428862305e6201433a81a9002a0074847830310e6130c78b8881085a22342618f108607135421e86aa85030c3475742258cc204842e2849510de0d441fc8eaf1d760b64059895b1079065e22980b702ba1f7205bc0b7044a065c3ff8797106d065e05b81970f5e0bcc311848d0cc206a411a883f1e2e2a54262884a844b05740cbc7cd016f19d40d484f709e616ec2ed8725050202dc18f80b3032e0b0c18141978b760bdc27d802704ae1f5431191a30f3e1bdc18884f7004607dc1128e01032e09d43e282c71c210c7e27b802303ee13ec0138d7304ae1f541888e01048a1f4205bc4f309ee176c01181f7035200743e080d5016e33e4188c1e704561f22140c67509e613dc2ed8023035216ec17b801d0502035418f84f7004607dc279801d03560c446868de70422386218fc5bb09ee008c0fb82c3063e04a46858e11042209bc6ef431f8b760a0427b802303ee0c7c69e8cdf03ce02dc11587fc863f0a048a582f70cc20cac0ae86c9098a20ac826860f063e1e6a140c7970502045c3d8428185ee19843d8862323461e743d08eeb0ea63ca4140848d09aa19d421e81391096430426284cf06560cb4467903d1e22222c40983ef092a15ac1c347b185ee198446788530e830b54862472591221eac3cb87a905ee06a43da862323461e747758f290f6116c60a185b08e071a5c8c746c9802a009c011801d10111aae26790c085630ac418a445388a60594338c1610f81114e0b281a90fea135422987d50242171433884950fda1f841fc895d0fa1114e26284530fda1aac3a68f151f621f42355d03d0bce1f841f783ff1f861fc2229c32b092620ac266860f08a61f440828f2f0e4a1c0c3ca442d885a3f0a0d4c7e90352059443b4671892618b486744899a4642ec12d825f1b4509be279801d0ce1) (ReplayFast.packedGroup 6 0x2ec4029853103022eb41b380790d5a1bec0cf827104ea064c5d3418180023b2c5c2412b80022e142398467176e04ac0c081d103aa195a0c0c00122462e12095c001170a04ac5d48181176214747444181970200045c2812b175207447738bad088a11c423381710a8e0e345ad8bad06ce10ec09389ca825705c45ad8b81005e00045c2843b025606040d681c303aa2e845d880530a62141419b8bad07220d7c7f2418182e22d6c0958001170a10ec7738bad088a25a40da81c1174242c45d8417180022e146578001040e2e1207bc43b229d038628481b30a62153a000c00104ee00fa000c4b308e212942338b5b058203dc5d7817116fa03840c080010a2e146c5d983b7175a0e241d38363125d00061608b5b030a06c45d0853b02ea06040008ba903be119c0c384e1033619147a190a0830f17d42f7824c830b060407b8baf16b605c45be80e100a211c425983e700022ea416081df00620d1c47086df07f244020c0c0f7175e2d6c0b88b7d01c20144018818506be060484d834683030b04233847101ee06141c4851b030208b4259817107ce00045d481df16b612d421f843b08e606c40cd8ba10a76073482081a70d1a00342eb8ead0b3e161a0c2c181045a03dc5d78b5b02e22df4070805108e212cc1f3800117520b0401881f9096a11cc3258185175a0d8c0b581b1174207340e4868d0a2e175c5d98419176906160008ba9058219145db851302e22df45ad80310876146c8c681c91a1e01245d08535170206c45da826b030905c607b8baf05822d6c01882b3174206c402983470dbe1ad40b880d700e601dc093835f06c62e045d68049033105c65ad82c105662e840d8817100620d1c37086a90dbe1cb407b8baf00022ea40ef818103f212d4259843f087a10ec238823f0bea17bc5d98bb507ca161c287819722fe44c42ac8bad074a1e2207bc00117520b040ef8b5b096a11cc2fe80f701de0acc18e8ba1175606c411f83270d1a297c53240f780022ea407b82c10bfa00045d481df047e2d6c5be82c10bfa00045d481df006206040fc80d716d602542de81b1174214ec8508285174e1b4436e81870a0214543628bac8dbb00045d482610c8a2eda368c09520ed16f65ad8031030207e483b834689c300045d48f0b05832ec427082c116b513865ad8031037e0d1c37087450dbe1ad435f8509030207e40008ba90b7a2ebc2708bb50da201dc028805316fa2e840e290568da317cc1af8b6b0da20e94055809516fa1b660778fbc8da32d6c1b38bad06be1b2e21d9069007d13860008ba916b600c428481bf068e1b7c35a86e10e8a16f45d7852f0d9613845d985df0a991b2e2de8baf00ee01440298b7d17422ee407781c5064e309a2dec36900ee01440298b7d174207143c090570a5a2ed42f1854e89c310ec1af8367175a0ecc8844347830207e40008ba91d52144c2848bb70c8a2ec2160c0e516d5066e5ad8001175206fc3258bb083030b5c0b8c001175203de1938bb8807f12dc252814680131c3c1604001807e00045d98181055211cc2338654800300245b5880d16fa00fc0008ba1055211cc23382b30cad00fe5b58037001200045d0851f1766143c406820116fa061c36f872d056645745d884e50a4a1e045d681c722b22d6a004c43f04ca09645c08ecd174d0006154819500021f140b84001835e10ec00486df0d6a000428a85130a122eb45db8bb1207e2dac5ad803700a6039403b807306be04ac1678b8080032dac0048001175a00fc0cd86dd0d96086c5d38277170204a407b4277887611048d3421b887e1104388419b801200045d6803f0dbe1ad40d7827716b50666259843b094a066a000c6df0d6a2dac10d86e10e8a00040d7843b03320d1c5ad903f06f63d9c5d8834b076614c427284e7176615345dc85dd0bbe30dc5da4347806e06bc13bc0531ae1086e022804916b62e0402980e510a106665b58037035e2ebc0cc804500922d6c5c0805301ce21420cccbaf16d61b843a286df0d6a12cc21d84a503322ec4298855106be066e7cd8346833310ec81f918d16b60d7c0298740801306640044001800206662898509176e2ec431f8bb88003000437286d908e60aa423a8195054a05c4004d179006e2daa000c473055211d40ca82a502e22eac13b81af0876002436886d700023d2c0cf8bb109b245e401f8031175a40fc5ad4001835e10ec000805322f245ec5ad8515176240fc5d6417184b222745d34009975616f45da827708e60aa423a8195054a06bc25b84b509661294004819b20ce086c5ad8b7d01da16ec0688b6b175e03a447f4009975609dc23982a908ea065415281af096e12d425984a509c221545d381711d5600240cc82f705ba0bd442e83250d1a16ec513485d896e11d40aa8a2290ab11cc1548475032a0a9444e485388ce43c2428c1b100620994095909d22f110660708418817b037405e4419874e1062426c2672305212e2ff843490930eb45f0451f8a3e457241fc4e509ce174a41ec3ab17c920e62098417169d20de21d90e2905b37e475081b91901033600e802301991ffe3ff8cc91d160eac74743df89a211c41ef84be8fff1ffc74b83a919ad1ffe1d383ad19a11f368a08434831715cc109905d031607aa3a0c0e700ed02f602a80bc8e6f071c3a04419832e0d8c3958737083102f610f80950179))) (q (ReplayFast.packedGroup 6 0x175627885d490bb3cec7cc485981e20eea0cdc2ab0335215628d837d15c921461fc89cc9093125432845d589ea17521fdc0c711a90db61fd836c879316e41e445e9881617a241ecec11e551dd631187749027434c218480d8ca6189c30f43a7826a198417c83a68c6714d432c44e189c218ca400d1611f310e46262865f072114161618697060a08bc282419b85b6091418a819b05a11b6e18484e10db5123e399904a868f123c4e8834716ae2cbc4068a3d0f2e200458c448f891e2ce2406c15d13a10d1e4e8834702ba28f21a3c48f16721e5c58c848f16720c1c34b89d1165e2bfc80982af048a0d1c56e4801953a2bfa247c16513a10db6247807106d91e160308471097e0f7c3c247c583fe31723c4c78905720aac4b0478994ce0abc4b246cda37e34d22e1cd4d1b2e097c714445f846a031c36682330bde17c475d846f0902048422f4197832e383c2e181fb1b3d1b36063842507d21b3425d915a85f70bec71a8d9504ce393217dc2fb1b4a098473d43e7865e0f9a3bcc4a70956028a3a0c32d065e0f9401343e7865a009c21283e6853b07bc0f88017003e13bc27a81a70e220a72387c70f024e04a4623470f983a04b469d46798cc2079c17b91290cf10ed61da84e91d991c2e0f881ef09ce1c2a372d0211e6110f63168a510549061604b818512810426084843d1a651b7623582548da309745c346cb9ace1b26364826704d234ca364cd5704d63692362ce591a9a09ac6cb41d98d8a07646a146c584b2096c69346ad94a2244233fce2f04c239d22f6c62910b1167e14e85410b3d17ae0648c4e8b3f06940d386351fb5145e20b87a28a0b14147a744a58c521a3221fc9f113cd103e3bc840e87db12e434483ec8807132c2498f308773132c7d143a787ca0f9c2d980b31d6e19fa1c7cc75071304e478c436385ce3f2a1a5c60f22750ca66598d9503f6381217dc25904ba371a172cfd902c60602171c2010d9107ae171881303d60bbc17d8a2883d7451c51141d583aa07ac6bf81ff192107ae10081fd194507566628da903f6385a0cbc5c303fe08046be4193856e0c520c0cfd902ca057446441718bbe421207bc50d00720ca203ac075090600fc02480f6818314240df8ea8815315cc10981ea80eb060407680ef01ae120c25984a507120ee41a580c117c22d7c03a822f045602a45f48367032605c40cb8bea83273b4400081d50f022e8c0dc819301222fb40fd91a50a462e420eac4e5212d064e0dc821302d902a611580ef01da2d7c25984a507720e2405481710a2e0e3c8d28bec815303bc1598ba3045e03b41d38bee80eb03b4077848301822d7c5f08181069612cc25283b90712064c054836717d203b40778b5f05662e8c5f08039096612941dc838901ae0d8c5f6838f17d601d41d381ad03aa0b945c843a796be192c5e6812d036a259a1c7c2b317463b44000818b172208242cf84ef0bd9062e04b81b103f6062a1b1c0d70a6a167c5c881b105ca2fac28b91a5044e15b20c9c0ef090603040c0834b096612941dc817101de20045f740c18906060407784b3094a0ee407683890182064c20280ef096612941dc8411167605845a980c7147d03062418181069603bc25984a5077203b41c480c1064a2f9a060c0ed075203041928b64818308ac07784b306c62d3c56d8aaf169a03041f28fbb0002079c596434b81de12cc25283b901da0e245b98b5916e20d8c0c9822b08062ddc1d38197969e2abc2c78b50832702a45a9840b018e2cd40b08a3a8303120c25280ef01da12cc11a818107120ee40c9834b16e62d645bb8b71074e065a1a5c483030203b40778389032612cc25283b902e208d406b80750bf60d2c5f08b5f17d20d9c054434b846a0d2c5ae8be306d202a21a5c23506962d8c1b080a8869708d40cbc36301532cc40b289c680eb05c45f38b6517de2fd401c819706c61cbc59886c10d6e059403a80070151064e07784a5046608b42ee80ed096e17dc2f58ed10bea00040c98523031e011c0a3419396f22f9c5ce8b6517de2fe45f981fb06c606fc80641818906129407780ed096e12cc21d90cf095e06041de85f50a420e3c7c3834a830308b41198ee701da03bc0c9843f03021b1400086ad03fe07ec5ca443f896610fc21d85ef0bea146c36283451d5a161c0098558832708b41198ee701de03b404886cb071e0acc2fd81928d8b10ec07784b3094a0ef411680ed1da6139c7c883448d5b2d645bb8b6903fa02445bc81bf0bf62dd2334c4d309a2175a0b6c02d02d9185e8ae86508b7b124c241459f8a3a07542b6454f99a2039463b4527892a0e22106c523041a0ed2222d031088a284a282c6630c6a04746f68541034e006409191b489c3198c3328f2d1485111617882f5157d10f66d2825b1b29106620588b71ff5073688e81cc84eb124c13a861d0ca10e4689a84d6868f0bbc7914337855e3ac2193c2451e3d0c7672a85df1cad0b06634866884eb146c28c8f3083b309946c341cd8a52149c6494191808e06420cfd1190805066e389871c82e305c44248bea83272e945ce81b116c9061e8c286d6830b3c248454181887611c42339125221201141c74171875220f2095c617015501e683986f2805f07640c8400180022e141038001170a04ac3b1817116b600045c2812b1fc62e0401781ad038607440ea8ba11752) (q (ReplayFast.packedGroup 6 0x2772319c02708461d022dfc32b1e6a009a2dbc62b0c650ede195802707b60eda20dc41b0b7d103e79585b7081d14ce584853308312dde6f18c45037635e2160c58d0582409244bc2512216182432a480d901a1962196c32d06560e1a213c427112d2dd6209895c96e706bc61c4b719b7a39c40dd8c7a95cb2dc45724acd898613041a348d38d2e3e2a45bc65f15991fc67f9815f0fe222ea19bc105066d06960d281a309e23c0a3f8c15d11a51c268dd82fd0e123e5a066c0cd0fe10a963168b5d0549174e2058952834f22dc0d344f389e613dc2e9874095bb105c56e4b4188022d025b8c63b1ddd2da612984110a92373a555c0a1097d2a8624a81c890a32a841ff88509543276420889c894cf299c2058b6894cf274c1ff89ce916311444584a25954a2a8c8938aa087eb0fd455547b78366289230bc55d0f6d04de2398616800b06f400240f9826e03e248ec02d1a35140e281891c8c4f189c53348578c4e215a5b5d1b901210e6627383988c2f119c30b400584b2001245bc62b116d1e1623b878482db06e40b646ad85861ab25b4c3f313b108ae115822f05692d7e2d980b3226d0dae0b08b5e86a30d441b546eb85fa1baa5b1ce5b0d5606bc6d54a0f85c2283a123cca70402360a07cc24701f12d5e75d8b1722c52d3e5a7816516ad2d3e5a789c296bf05944a64b5d8876124c43048018d2a35044004b5b8926194259cc13516712d662678a4909c5100e86c847f07f50dae249836b08052d5e0b1892a96a305944ac4b4f82ce22ea5a6d0eb0f252cc6209840d16611e8e2628b0d07fe1e8a05ac3090169145e262851716192ce617a9078966b077432c4b339a8227c2567cc6d181a0eb463e42bf959e0afa00ec139003a3aea597c20b05ad00760a3811b234d003609c800d003a3af2006c1391d7a14dc006801b00ae02c2596c0411f8d2c8e62d8e6f197238346ce818b1bb52c567af8eae941f0be45074a23935e0bcc4d242bf857e41b458a4a0f85ee283a34ec43b0d390afe15f8a22957b2af472a4a239fba288a58cd16f0e3d2c5e090830c821b042c611825f02192c262c684c8884311c47ab433f867e10823e2c7c5180d05c604b81708f8b1f1462349118756244257fc097125d24ce1d5893295bb102c4914adb880a0fcc5994acb8a620262424c62910912afe22b85a8955f05dc1868ece952b03fc1274a85811e43cc24a8045070d29c60218ec894cf124c30d86508a6f005c7e04199870201142b68199208614da40cc043103125260098025022524f649e85448a7701044a44063a14214ec83e806500c5206682a88188b972a1c2e54a5f872a014c84d4a5d80b21d9a03bc05300ed29362548ed6948712a47c044ab89563e7a12ac27305962c22031c06304a928fe267910e947b12540474a2782be255a2bfc5350bae174c41f857f1eda2b821f1c3e302a5235e26a82e482e33bdc0b8444b8896235c4534a258a6214242a6900b209d284e41b861e93e3458434749e78a1206fc85380c08b7b10ec2de4095812a036448249d58a62153242bc61b0ee114f6278853d10ad27462788856939707e40f849b982720b923dbc7b70ca525a626a8b2281633d7c75d40ad858a3dfa001c0ad000602c24b0c62d0591252677d808680ef00b403b47b58ca63e6431486630f6924f62358650927315c40ff8eda926b24d47f3904e926b00dc7824409881245fa499c50302e224443b780030d7e02b2498c1f91dd124be0189077018123e62869028907323e420688388b6b16d449c491d8bbe418a070c1b301c2402c4a0420983f23b2a0e9c5230412074a48dc07902fd23e647c840b12650ea61b083a8922302c477a917e920f03c421a43a98752141c82949058a060eb487b48f99272104449748e188c2256a2c1c58322e120464088a5691bb246c03888dc91bf22bc4dc806f12c9235e47c807111ad1326264910483cb13a40f2489b8b06199a34ed11b0d3921ae32e8acc8dd73b047cb459185fa3e5a036c06d13c2164c4e9406d8b1e16444ea406b80d6237c038892080d701b40358a708b7f0e5c8d045738d322a12210c42111364382299c45b10d61e2a1f3c027018e0f9c3f8419d8ae6014c2998213033a1bac2df48d59f7e0bac408489d99fa38c410c8dfa905301b403789628fdb06c4498407d8cc201f2339c4fb0ce505c62818170830b07f40c242e3812a0b8a05cc2010171173607788288b97178c44e40c18062030207bc3ad01ed172621085c8895b12b43f645c78b96171c2e6802709fd034607780d0916f13c4482489f85de204229bc4e50a6d1aae5ef8bdc888f1304223407d85e601f2339c4230ce502e604a86aa8133026405c489d84323ad2034c069182d226e23e86311ee50d66268863706b122661ec8482912f0cec1dd488f9cb2365c1308e288c3b253416e89488b0f124c30e855f0ca10e662c38399094e302479b488d892618748a8476b88761daa444c62d092610ec44482a0911718b424982c5213d222615382c5051d21de025838a8d3b1a742d4486b8f1a3d72434c8610549219e202893490cb11bc240865090c7218415145d18a7e17422d2c2e705c2243219ec5a507760ef419e8f7690c3120c34f91988eef195478086588d1b126c16845a58b4a416a30cc63506121dda102c2050c3111b6236846f23561a323d4c1650f51) (ReplayFast.packedGroup 6 0x6a601384d1027206a4402830707b61c0a111c223141a2b4c1768ad08447088c1749086844728ac1758a2882330b7c16e8a1081a70b5c048c0910232034c477816312fd046608c879704463d04183811b049e08ac0b1896f12e21a5c193896a8457046411187971e82046c127830701a623a44758697064e239208cd0af01a70b5c11580d30c5208ac13f80d3056a251c4b8897d098a088c16081190d2e124c4b786f91e360914178860f1c720c5c32a42c1898a088c08c849312de27943078f1a856b08ac0ae87fd01a61fec13f8fad01a605744fc82b5044627dc34b9013064e27ca15ac22302ba0b6418289f7055e467a069c09101a508ae13f84cd01220e2416b8797058208ac4178a9f05fe0e3c761902b056a183c18d86530ad63b52115c2c10f2e409c115881e85ff25f416b827f05fe0b042628091105e25fc5568ab71d8612347978b4d15650bfe09c809108be436486b8abb08fe25fc55683fb091a106455942c18272024401390d7106109fe16b897d044625e430a84c504fe1414160896f12e23c6c1158946858325e4111815d116e11841158a9684ff088c048897f116e2ab2111c2d7235225b43cb8163151208ac47341198f8e1f24048897f0a0a3eb450288a512f22dd44b940e3906e3f5a048c09101c6058c0ae82d71182239c09c8f270d1a23a2048c97d012225e4071815d05ae133433a83510446135409c8f27071206a418c82c11d5e0bfc63a8a9504fe0464193881684470b5c262809112f2124c071815d13f227d454e89f71e86183c79787930ea62e0418c82d701c605744fa89f9153a27dc16182350446280c20589fc86a30b5c4be80e302ba123434c83230636088c17f89f9140610644fe42ff85ae02444bc84cd0cea135409c8f270712458c0d480c718ea209c40f88230eea205a160c9f5103a206c1c74223812225e4071815d05ae16fc13f822313ea206c761427f8b7e27e44108ec284471314071815d091a0b5c0488979153a04643cb862d22ae280c03f89fb04a610443a6874f07223c5439885891e5e28fc307835113fd04662df89f7103e3b0a071c2d7012225e426687c7023205240af88a501c625d403f897312e2122c09a82f92352124c372807d12fa25bc26282230d3225ec12984110e960e4433e8589147e25da111c2c3098a124c4b887c700fe25cc7a1860f1e5e3b743c982430ea6042481e844f1525038e4be811912e20be40af88a505ae14cc07141198f8e1f2416b809112f2251c09c8f2712de25c452b879b1e2a0464452897d1d8625d458480e282330b5c09c8f2712de25c452b87a10ea61e74775896d048a25ac17e8623023225d4261840d09ae117413f82ad16d625ec207897c82330b5c09c8f2712de02444bc897114ae1e6c78a811912e61144307913b12f9046616b81391e4e25bc4b88a570f421d4c5d1409185ae0244229811912e50246048862d05863c7408c896d12f6088c082897d0cba18541608975099e25c438687931e8e12ec22342c1890e1304160422392fa19748a6411982ba02443cb894702321e6c2aa897d030627d208cc0910f2e114c4fd811904463f1450142238f2e29ea08cc0910f2e27ca071c23512f5024617f80910da6121c26084370c46038c11a8aa914ae0bcc3d0900902322802071c4870982038c26b874b0f1a295c11a8aa881c7114c260843707de08d45588aa9156a295c1a9879b01c608ac50140e38cc2188c0714091812223ac0b1897081231cec31182ff090e13041799009012210043c741198daa046409a814d078a1192048c0910f1d038e08c81350d8e0e9a048c16312ee1304243862305e64024206816308a625d44b9897b0982121c31182f32012038c0b18a570f3e1bdc89385b312d6088c11880908e7723a40b1896e85ff0bfc369ca9712fa25bc45b8a8885ff177422984870982188c369897d0cba1cec475822b13f20bfc788840b07fe2a8c5128ba115491cee3118487082e46dc39d46d38c46177422984870982295c179879b20123c5420b840b07fe1b4c4be478f914a2a7447346d38e1a239c5468a8f15162e84893445388a6130454882530e961e34369879914ae29fa369ca971e5629f2229c6d309822a4412984530e9641c43c6878f12f91b4e2608a9104a61d342aa879713ea25f40c1894688a7130454882530e961e34208897d08a61e5c369878f14f73cac4fc46d394fe257453d445392fa130454882530e961e34399845315022a6436989f295331304129874b0f1a29f4540c78f0f3227da229c4531e561e6454b445394fa0c642298a8122c52a4e79a897695232a4485781391e4e2a4c0b188e90d1a239a549ca91215e04e47938487098222944b7841309ae1d2c3c68a5712e12a4611a91b31403280c4bd848912fa2aa43808a928d1b2a74475446193f222dc4fa43d1848a0abc38287130e663ca413d82cd08c2084c1e8849d0d191cee262873a92f342cc5008aa7174e0e0c4bc8f25153208ac16b497985ae2ae44bc90b314021e5c54c8a9d15212e9e0b189789747104c81d897c9743261c51f437f86e60dfc24149d5836e275210fc21f1ad20864670421f843e084c67146fd8c6e13c476682a280d301a463786fd02152e466068c97037e33525c3cbbb173d2afe2ba8abe8dcb3b2c3724b8594ce1bb44284b81891a40e25bec99d229a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9403d83211ced01ee03d8ea51fc61c9c6b1825b1c8d01ee134825d1ac60ed4723400985aa056480b814b21de0b54765831306420c946da86031cee3a3c74e8cd718fa03940e0812d06ce01ec00486b2832f24040b189908297065c16a809121de056480b832503ee065c16a8159202e43bc19283191d060b5480a8d4122c6347c751814b044228220f4c3730b79065e0f482d51e1a065a0f9c26704d635420f8c4a30962051a0cbd0ef05aa0244190819706320c940f481f104ca08ac26d81f284570c9487782d50122322c69f81ff1ac507ce32986f91d9a10f47a184e9154107c616a8091064a44fa0f4d0ef05aa02440f48c9f06420c940cb8259227d07a6190831903d207cc16a81f5063208ac11d81e903de07c404f84e709ea284a11dc47b08f20a8487782d50122296c5b6422b85aa0c9418c81e903ea07cc5cf8109173a16c20f9c2d51a820c94302918f113507a61908177864a0bea0bacd8b1b6e09746cd4169995632d412c8c90826305a409884010b6a05a61ff840b082e24da098c5b5081a2d5208bc041225503e67c383ba804300540058b10803718a4316830c802700546248ef321a1002e01081750fb608ac0108175108a1f6c11d88030036004c847800b022e12344418f4710e2217c20c887d08be03e443a411791061ce40c18f5110f1002e0ba80210476200c3ed848d1106131442281051292058c3dc800b08be21d407c874b0f1640f4874886d10e21144213860f220503e638287130f1a045c42782af01f2217c122883b07a209ec10882cc822f18b40bb8121110e447c41d8b2b03e5002e44181630f7221f408b874b0e9e1e34005884f0c5a05dc0908887223e436441d8b2b05b2413443a400b8d9e12340058130822f21f42468883098a2e04129902507fe21b44388875072e101a005c6ff01f20abc24684c500161e4c3a9885f04a64094758886d204621c207cc83b05de217a005c7131dd61bfc08b82af0f4a05a442f865f1e5e091407c8f29107619bc308861304f60b3413686250b16014c0f48031001508ee0ba802102ba1f6a115c1630f7105d601082d702ea05940b3822d0f4d07ce16c904c82eb05d411541d59bea084c751417582ea07ca0bcc12121b105d60bc81d502ca05d40bb87d3098a08ec32f82ab0fde0c5438f87211e2a1d4c386866d1ff6094c3f5860f0fc611443ef417582f207540b2823b02ea0aac408825682eb05e40b2823b0cbe1fbc3fb87d302ce04843d381751d76436415487cb01661f9c46a83ff11c108ee16d82dd05c21fdc0bb883482f3058411d417582ea05e43e981211635095e0b287f6847705943df422b82ca1f5a0f9c1650fe507560b287ce8343391c1308dc082ef18d40ba81790612048415340258cee38cc6994021864a00540ea84f9004a0c84009802109da13f418c81a110820b54048817710863fc441941d5802a0b5404884fd09f205cc0128013004213b40bc8319064206840ea885b03e616a4489858f1c8e089673b82591b8107ce00a84f9004a0c64009802109da13f419081a1046a1ecc0b187d283ab0c8418c82d5012207cc0ea823504621eb40b187c283ab0c6416a832109da13e42d482d5012205dc0b9819705aa02440bb817302f2327c13981d483e705cc0ba817902fa0ab46cb82791ad904be097879703e62b1c57382ef091a089400a90271fd9089609c8159160e3d1c3308623160240647e6405f802a06ac00b805f016107ce0ac82d50122163c18c8015025e04e463a8eaf09023d7c0a384cf21de0b541928321047630942e28536825f00543cb813909aa0b5404881590df2038c18c9163027e3abc08980cb08de1334372869d03aa327c1908197025e09cc57387a315c5038e0fa916101c607ba0d4c4e5203905660d4815915ed06a67e48a1b158a122416a809115da06a42b083251fe106a67e48a1b0f7a2b142448b03133a0c1c5828709045e298a0acc165133903360b2894a804f00540618c7500520a0c08140238952401a00ac015019a16fc1a0801503e606a200ac023004e21ec00a8846804f05640118881019a16fc43987dd091a40943a68f15110a1634115401580461f7406685bf10e6009c00a832f0886041c7b1886f092a41d4076880a83e7059426181f304a61d5c39187d1019a009c0b087c121b2031c8b1812105b2464c3ea41f3819a009c1978225204a12340b081f30fc108963a8877b044a05943f04225819a009c24a84230c660cb42d985470bd107ce52a87c08353008c0ac82571101008e0ac80cd0b7e13dc27582d50b56024400a802304de08bc11281f3031e0c6419281d5104a388c1078df482b305640d480cd0fb20f9c7ca82350199056606685bf056a06a4013842509ee13ac0ac87dd080a0b5404886990b5e1fd42c98e96856b06a4066842d046a21ba0d4c165019a1f641f38670819b06a406683030fb908ae195882b0c1e125a0d4c0cd02c61ea43dd40cd85aa13dc27d82b50352199c11585fd047603342b58fb7099e10d2115c7410bde13ca0d4c2b505aa0cbc27b84eb0c521a5c16085a9047617141158805060e234c38181a9076e209441c8e96858317f43f242b585aa08ac15a86290d2e234c40781a90cb21f94163823a856b08ac09c84eb004e134419784f709f6199c41b861f04ff0c941908652845722443d581630f81) (ReplayFast.packedGroup 6 0x255c03689e302b2057c4e083070f2e12247a08459152a26dc1228dfd1319057e18982d6822b04540b089c0822b27842628159136e057c08a891313c201b44f18f1b0c1e185434b86290ee227720afc11512260bc403689e30d2e0564122831721c904560af88b900da14144f1406d80da270408a816112ad04564db807f80da270409c807f02a6045409089130c46295c3ce8eeb1d66056203fc07f13a601b44e082e10cc20c044ec88cf13190c0603689c1018e0a020a6d02d018e299a03fc159027201fc489814d0cc23d1c082914d13c101fe03689c10cea09c43118a570f3a3bac03f81588503059c45c407f9d660454140406d93c2056416a89b700da244c52b879b148a0bcc12282cd03ce2632036c9b700da133c32e814d00fe0b0c002815916fa257408283ef0956051a036c2d513a601b42448957131a0c044db81350e3101b616a806d13a610b44c6414d93ba01fe4f087ef0cba132445c807f138218b40b0895709aa048486c8eaf1d7616f44ec898d00260b64059834f170a256a03fc9e1099222e43cb895705aa19743f7898d060226dc09a8b390e2a1c6438b8a4508c6116c4e987530daa1e6c03f9039029a19ec1f78b5f10a113262618797144d130e0b389c0884f0aec53b442183ea16c2069c42701a507e621080d2833f07e40cf40e383f2038a258c1f90efd08ae0fc822a867b0cf406944a383f21b9216ac2d501a512660fc8800892f07e4599448b83f21a7223dc1f913e10a760fc829c88d707e48a443b583f20ed2234c1f92245049609280d288cb07e426e446183f23d9222ec1f90c05115e0fc876288ab07e48b0441d883a034a229c1f91a8111460fc902e888f07e47f1444583f23c32221c1f91dcd07d60fc81f4887f07e4393443d83f23ae20c4c18901a5082e10580d2840f081c06942038406034a0c6c1f90319063e0fc818e846f07e411b423983f208e2116c22d01a508a611480d28873168c06941ef83f207ba16bc1f905ad089e11380d2886f04847a4442d8dd61322213c139152a134c00a86870d06054441b80a1113a108611382c8883f09448858a58833f133c51f841f072e10842bb819e8843133c51f841f1492261c210423d83f208f2212d15d0a3e44e2207c2ff076d101e0e3823e880346540c943fd8762195a037c8ad12c601bc4d8438f88d611fc23e886284df09bc6bd8d8104ba35f20dac1b520b90bde1c782f71e561264476438f907a44ca197c00b065d005600a838e867b005419e40cb802a032a19fc015067d0f9e00a8aae878b00544b440b1802a02c21dbc01510b90ece00a86da8763005452543a7802a13821a8c0151f5d0d0600a8f5e866b00542ac432f802a3b0a196c0151fa10cae00a90fe865300548684327802a1d6a191c0150cd50c1600a8c748607005476742ff802a1d52176c0150e91091e00a8f3a83fb005476241f7802a13fa014c0150051024616a8091064a04f60fb913f03fa091a00fc01505aa07d40058091045e0c6419081ef040a458414e8017001e007c09e8439148e044c5ed883685d72dc417581bd037e318a175ca531b490ba611a82df86420012163c687107d0b0623f846f1e710ad634983d51edd0ab63c482ad056e0aec4d242a3941e2b6451b42a18d3e0a8a139c69b05f507960c38b8b17a609845de4187830e1b445cc418784b2099c5e1413397b22e7c12c8bc8825305744c8407b80f632fc1308ca880f709641338cb0800b0b540f28325026644bc03d82d503ca04cc8978325000a0bec76686ca81eb005458a400582660b540f2912f000a15ec79983250ca5001616a8091064a0794099912f000a03d45c38319025209cc0c38daa84e704a416a8091064a0794099912f000a03d45c3831903f6331c0c3c6530012133c16a81e5026644bc5418143056904a600484cf05aa024419281e5026644bc00280f5170e04a43298143150504a60c381fb1b4a04a46994187998204a464540f596f207ec5ce400585aa02441928b8703ca04cc89783190012000470a8ca71b06386c71380370582050c002812d189a133c0208a831d9a044c150832901ea06f48bd8273030d001616a8091064a2e1c6c182c103ca04cc8978e270632386c70a80010012050c2678a831d9a0a84194827300090b0616a81e5026644bc19283191c3638540048d3f02520ad618c8325099e051c09c841513221ab4222413386320c9416a873f0012024421d84cb056a115c55f83fd0b520cd434783b31d9615ec5c383b109260c940048455020204243768133058215b2099c00908aa0404192810905aa024432c82a10c42056409980090dda0b0418c832505aa02447a982c715862bf433c8aea858f1524208843f1cfd0b061178f5304750ad600484cb064a0b54048820d0286124c88d869d0b5215ec5c342a199aa36f40fd8e2084f737ec6be825f1a7509e623484790ca909be1378e1304b2380a137c26704c237ea018c0310362297a136c3230591095e5bb8257036a2dca12bcc630362369211dcfcf21be252a115c0150e7e16a427c857510b9052e16a870a80130b540048321064a01ec0a5400980120b54048806d02960b547f080431fc6002487782d501220c84385870f03fe08ac3e28127190d08ae094812d1801088645388ab1fd622b20b6c36702d901ee30186528013002416a814b21de)) (q (ReplayFast.packedGroup 6 0x25344aa83f592ba25621f6c3c902ca25344aa90c312b10f2651a83c9129d0f9e14482c8879b007c0b28a35079328a445b8a30876705840ae801f135e270c86189be8727007c1c983a182c242a21c9c9ef13da27a445b8944867b18d41534025804a365419e8e4c871b12542174333866636dc6c582631a550cce1998e3f04be356a1c4ce2d1b360984735436d9b72357412f8e40868736e474d826b1ab90cf61358d4a866709841358d4486370ccc18d913c86671034205892886370c6c8938add16750c6e18d8b4112510cc61988417082628ea198c8cb0822234218dc41707fe2492178d0db07fe2cda176ca2f07fe28ca169cdb302c20b4c51d83f914810b4e20883ff14710ac64ab841112a108ee00f816502c60e0c435892c846b3064616422f82ba034a115c16512a907e648681e711e5074e70282611c4d067e66e8ce704be33f20cbc3291eb505662558f46825f224c00f4129888e04f2066c01f05561002061cdf91af209846e9404b898e1e1a00fc01f0186012c0e9401f803e030c11a8fce803f007c7e780c2803f0c9417482d5019a00240618149045e0c84071813d02ba007c4d040e398d6117432940cd80120b5409480c30d2e141418c84d3099e056425284bd033e05744cf898f1332163c17887a31d061214245823a818704bc16b8197045a012c16a80cd1326123457c8197189204e4094800b02b210640718af107123d4419480c302e608aa0cbc04b025e065a094c04b15d204a4097c0cd025e038a025c2b100960b4c189800b0c52124c0fc86950b0e0b5c1d986a50c360bb42e387b505df08a416441f985a60c4c0b981f88467044421d8329016201841e241f982ce08ca0b9cf5302223c942498629099a10ec09c84d50016312400a8013065211fc0a882d705de0c440b980a309720e840fc822706361a2c2db84e286370444266800b063603cc217832f0c7e0de4415432f8926195c227838c8637124c078808d1efa1d641c3865b07f90c4616b820285df133421d84d50bd60e7c1f6858085a7052407184cd062604e4005816522ea00540a38b1700250ac60b080cc832f065c4c9422b8272135405088370b06054c09083e6832f059418841798902006c757412f89260b5426684a302f204bc11a81971fda08d43cb816311e223fc199870904622362097c00b00120cbc115812f032d08ae088834282f31e5c16a8991133e26044c782ef02f2056417b89a1060e1a5c24b8ff082f31e5c34c919f055208c44af831916c5038e066804b847608ac02589931336264416a87970982267c4c780e31152145c0ac869902f2268452b862305e61e6c804919f1e2a104c1548787164226520bcc69905aa0c1c4c084991fe1038e16a899f046a056400487a30661012e09c84d5056205e416a82350012133c7a3840301c60b4c02582e901210b4e09c84d5060e1a5c31487031e8211b44e8847509c505e6158822b04762bd408a8ae902b20b4c57d817915e2100c57983cd01662d5a0bcc661204a1d2c3c683f514ae2bcc0bc8ade85a7056457482d315de0cf4307831b098204e47a38105149e1cf43c88f2f15f10cf67928ae902720cf418d8158867b133c2148f470df2183419e836385920b5c113433d892a18a4005865705ae156c19e42d39e4a2b7c56082ef0982094c3a5874f0e261ccc398836315e60f2424e849b05a6079c113836d14c10d8e86c847f07f60c6e578841915f10ac6115831b04560c4480782b1032e0cce16a816312160c1c34b84591fe223c2158c22b0562403c18dc7970623058c48142b1832e08ac52b81630f36240c78a82d512122c340ac823111b21c24478422b82ca08ac11d899b066613044c8898f06260ac44d08b570cc2031c1b1899907fe0c6a158c981131e0c440ac899105b604e44cf865f0832265c2678f47020a0ac4198c40313310ac626085b907fe179c3a5874d0eae1ccc2aa8f150e46293c224866f05620c5430783310b12257c1548b0b077e0e4c4ca431186260c42199c31322e908ae189822b02ca45d211dc487091a266a115c22b02423aec05990d91e4a08ec0b28999079a0c6e08a8158847705944d0423382ca22a2115c165133503360668a1d05aa28541158a1f0476282417b823502b108ae1198333143a252c2468697142a0c6c0ac85170f46230c50c8a3f1e6a1484115423384660cce16a80cd819a285a119c23305ad0c6e11a823a846700244a58163046a230a0e9c15d1325063e3418aaa818702fc061404b8096081a0b9c0c30161012e2678139028e012c223846908d63dd20a0c50d0b31012e0258173099e04e40a3804706360c12025c04b0d35049689683be809708b41198443009610ac1dd81d301e5030e0a09144809708cc02585290249012e119804b0022030c21584430775030e291818f0871012e11980bf018610ac0b980290096049422883ba862f17d42fb8652860332cc645826319b50b8605f8778850307ec6264115822a08b20afc15f02ba05844e1415f92b2059451a4115846a0b5a069c15f05aa2704140806d936e01b426789d3099a277425389e1022a255c0ac861512ba0ccc0a68a6720ea2732036c15f05aa27044f0811512ae04e403689e30fde0b8445c8f25131a244c0a389b7020a197c0ac86f916fa0aac122801301a607e471a42e182be0b54261415f822a) (q (ReplayFast.packedGroup 6 0x11c4239824c84ff0824103424d8a8a09320e4c2d5064a007c0048321046217d4258845104fe072428f912f0af215dc26684932002196423c85b1021109fe00485f504fd0e566528cc319362b24656407b89e601ec647438f9b0a2e24028438d855a1b1219fc64f09060a1c54a43359d5e11fc09c84cf072e3d5c34085ba860733b467585e319d104fe09f80cb06050cbe65c85df19790c5e1f7813116de20e2163c2c71b3e06cc6ee406788ea11c42208066858f06dc0de8d750bbe35da15ec1f508aa0af40f742738b9210ec24890e106b218c419f8335093d096e33284fc849307ec49a421d8c5624f2100c477071d03e626780f88393119410541c78cd22d620dac77303ed06660058fd70161061e0d98c3e82ef3194620821d18e505be68281dd1829019e033802880d701ac46f40d99966096c64540af828604840a980a10b0616c2036c89b10ae3f5a028c06d05ae0142036c2a902ed014615484f301c2364c1058d8f0a160aa4101826f012e02bc6c680511b22177c29780d9030e35ac036820b1b1e15c40b7850b05aa15343af87470b2a18443a181c710fd01b616a806d0382101c616418781523dc44ea40d98416363c6c982a9063e08b411480d902ea17fc17d40d98a5e177c04b850b075645fc3b4876d1db21d8405485c10a9635ac616835f1441014615480510be20bea028c0e11b2602bc6c6820b1b1e0aa4101826f0ae2142c02880d919ca061c0ba83ab0b2e1db43b085c113aa30b439b8d6a830f0b5453480ef0db22c2c11f40d9849235ac39b8c2d0382036405d88090d5e1aec48e40bb85aa0ae421382271251014607080af1b1a0aa4101826f012e082c6c7831f0bca05d46ca8187074a0eb42e68d8919ca066437886f30d621b0c0da8435120e10bc5b080d7185a0f0c163805118a202ea0dac35f06f630b40e09168833301242e68ce50ae20b541fb82151ad6361c39b8687058e0f5c1a48ead00360cba0c3c0e10416080c154826f015e36346c785e502ea06646ca85711b260b5418f81871dda1af4360872b0d521b9c6c482730d021a142d8865707aa0ebc1c641999b1e00b401c8c2d1b1203c439b837b1ad610cc0db853107b624e467240af8416080c154826f01c2363c6c9831f030e080405785dd033206d46c8831709b906d62ee80970ae20e546ca86f10dea1a9c39586a90dce362428d83790c9207246b58213036a30b40f0904315c9137604b84dd1b1200e477644dd8a360de4570822703c210cc61683db005a339406c80aa833302bc2ee82a901c2082c6c78201040609bc04b831f02ea17846c880e9062e02ac0168039185a36240f0851b03310c5e29a80af0bba0aa4070820b1b1e080c13785711b260b5418f818700161af4360872b0d521b9c6c4851b04e6050c0a2860d1d8e07da057c2a901c2082c6c78201040609bc04b85711b26142c18f8187062e0e546c885ef0b2e1dbc35f81c70bde0b5459d85350bde082c00180af02862d6406b802d14861c1c6164201863e0e941d68200862f364c285831f0de21bd439586a90b2e1b9c18b439582fe02a467282b31ad50c5e1d28201875636247a68174838f0ae406940e184ce096410080e1038e080c70141c7855213cc105884d05aa0964133831718a60e5426e80ed038d13762ee850f1a0213740788e3f05c617840d78e490e6e374226ec097006e0b5405386bd1dc60a8c754439584b2099c06b81c701b634020e3c5dd038e0614151c1ad047d071e2ee825904ce08fc0f081c70a420a8c6e88e490bca083c71f8e4d0d2238da18bc0e5012e082c42681bb072a1b7c35f84dc81c30aa427980370402082c426825904ce0c7c101826f012e0c5c68080e10a46314c0dd90770729148e12c82670a4607840e382a30f6e3742291c0ed008243ca070c25904ce035c0a1814501ca314c020805701c114860d681c7030a084c6e840e184b2099c0438ebd03c2071c1af82a301c2374218bc20b109a036c04b80370a1e0c5c116849b00db0aec036431785aa0c5c15d82b7115d0c5e04b80370a1e126a100c25904ce0aa42798201062e391228bc51704ce09645e24517973609745c444f380f613ca18bc20b05ae0c5c002450597aa09845c644ff971e2f0412c8bca83b307642e144fd89a63b1c7cc44fb9d5e13e60908a9487f336ac1fc8e80834b0a440d244f794d629e48618a7489e7323412e8c9489db41543c144eb95a205944c144e18dae413a26ec037014d10de26a84368997098460244c983960a3a261d03520861d9a1fccde90f6e331a151c25904ce390a111c1650446271c1fc89ce844710141f989c88233088c1518a0f023100fe01f828e897b16145ef449ba0ee3aa224ccd831a7e09ac713448b9dc2181c08087f902a9121614281a488c7007c23191668903120424282611c0a32cc62a818b1ba512167138cdb1bf2062c64044819c960984753446b803e086c5e38463973a09845fe405d9d7a017402c85bc88b70034172445985aa0b92213c42701a511266178c2104d631821fec3fd088705840ae8439803e10b64df89c312ba26ba215c9af05ea2612214c21b03c90ac61d983fb079a0ac220bc6091d99104e5e48b9f04c22ffa201c4b7028d10062008d2b1b6e09a46cd44018802356c1338d4e880309941358e6a87f7007c1d983fa87fb007c1fdc3c902ca) (ReplayFast.packedGroup 6 0xc9421384d30c7e192431d869505ae082c10d803d0a6a1a1c34084fb016e1be47668143028a16c427484f507ae15b4232837508fe0b942ea82b5022e19ca05bc42709a6192431d82d7007a1a1c27d86950c9618fc8e080b70a6a080c103821b0416007c17280d7044e21a407f82970e2213a42ea856d147e0d7c21186730802020408380bb01a6102c4b382b7137502ee00f80bb05760ae42058a72820f1b142248405049e367c64781f30756041c1a3424f84d639d40188de083e735b46be8d9f191e083c1d58988816f081c00f82e5044e07ac1c6403d8c96109c19b80b70df200f205bc619056602da01ec3370c9618fc8e0842705ae0a4c103820b0d2a007c128824f09d2004401e823f0ad646340f9884b099e1f320f9c01f08020eec41c403d81ae3aec7b0822701de1ec41568401007a07cc2144337884e0cdc128860b06160f2a19bc27105ae086c324863b084e134c14984831fa6082c34a863f066e03f47668143028a30cc27484f51a220dd41ebc22705c90dd623c856d10560dd47eb83d6866f19242698fd30d2a192c31d82e5044e218423c820705ca035c8e0820b003e08bc23b8443079a0cda23cc51b0b3911de01e842903e6099c1328d610bc23592239c06106ea0f641ae43f580fe059417b429381fe2a541498c33079d04962678124866f007c21c8161129a0fd419b442d803e0aec15b842c88cb1d64596444182ce13da0f9c1f31cea32fc73c850f122107ce289826b03e6354c4888c86885300f42208429191e36846cf850b1221110664a8dc31b7e36bc2868910885300f41348c851a5234b469785111221109e2fd869a859b01ac49d8867059908d611a8c1918a609ac60f43bf86120efa212c78502a5106e214801e880f007c2788fd31d9a0792202c4491a6a34940188d5087af0eec293847706a63fda149c29315290f2e34983cf0c5d01ce0168072878700e428683ad1df10e4628b8390877f048419e43918a0a2efa1c4c01f086a20e41c4434f9cc20984715434b899e0efa19bc9a90c322552198c047005e2d6c08941fb803e1a6c01241f983f607e2052c36701490c4e00f81e705ee3c94464422f81a608bc0b28a328317388463d8e9f1be6062c6de4307864e0cf217cc4b3084903ee00c844101f643f2163d06f077e45041cd9106854f0c9c153422384462b6c0b5cfb51459001e6508e091afa311c1b3892f037e001c0b541b98bbe0b1a0c3c18703710bde1728919121e01fc49584c50e020e0c17b890f125601fc38083830926079c24686a51252106416e892285ef183c79787911ea61bfc19b42f38aae07da16ec7b905ca0b7426781e70272051c48c807d121e007c26a807f125618a416b870104160e0c21d849300e20e6c1dc85b1077a113c33286630d4a00848cb8683027d0b7603f82e503ce01f4487892b02720bcc00f8f5105b90bce088890305bb0e0c3808918859b007c03589430706257448f42c3808621da15eccd5192e06cc64e4187830e37940d88c66830f06fc0c341b99b4e35bc0dc8c30855f36f46bc81b91871091624982218ca2258432941fb860207fc7528e4704c6358a0fcce051a7e098c71341e780d624b20e0c16500fd06de03588e2833b371471281fb19b1064e4968163138906060db81c118550296298855106ce1d7c3b287290d6a417c0528076821b177c0ce40cd83c22cd2037c06f11ba20a4536404b8c2a012a03fc07f00d622f203fc07f1e4a229c08688af115a0b7445488bb1156091416b84c5019a228c11480d323261c7c3908f150ea63cbc3868ffb04a6183c1c188b111650436454807f05aa0c1c34b84970f2e404c110407f88b201fc45783251142229c18c88ad092e0bd47f7407f86260b9203ecf2505c901c62498179046501ae00f806b00e201fc09a807d21b901fe035807f1156231426a8071003e245443581650706243c21d84cd05aa07e447982bd05ee124c24484a30d3208c46c1817d11b501fe038801f048a0bcc52b879b148a0b3403f81e7153a229a03fc2d500e2295c00f8a9d115e0aac44f88a680e322b4035890d003e0594157891911ea0bf48cf406b80e201ac48c8165115901ae03f848d030201c416181211d7602cc09c84d50c5a0b5c105800b0cea059411d88f7092613342de834f0f0a12e40c9876b00d61e6c3cf87a11e2a1cd43a9913b2072183c1f7882b238201240878a4d0196248c1e5892480d73abc16c8ebb0cc2002c00f867b1e5641342d98929124a281c20e8fa907b22484035892304661014086419380e20b0c16b84c50cc219d4445860f0cda1e2c3c68f2b045224a203fc18100e20b0c0908eaf05b2007c16b88af114e064c1c1807f0e19064e00f8661058601c40c088a7115e048475782d905ae131417c860f1e5e01fe3c587950f1a1c8c795819300fe08a445142f9914e22bc0908eaf05b23aec005801f0cea20ac8e0888b0092043c45180cb032626ac45a418180e20602161cb4f00e301c43cb87f080e31e5c1e18383118e124c1618797003e0be4246815d06621a647e285731196023c45f80710576318a198c2d500122344002858f0f460e44466841b06610be63cb82d511420be409a88a705ee41e406987130d321e2c1a58f428787007c30a804b0f161c4c32e914d10d61e5c45688a105f204d47dc919e872f2fd41d68be6849b)))) (q (q (ReplayFast.packedGroup 6 0xf401480b51d760b5c23f817322c6089c34380f304da0fac5a980811ed500a61f784cf02e6007407940238bca17846698dbb18f237c40738030801f1a6c00682d70046003c11f4023a2c61a1c75d8475041604e426a800b07de0c5c26780f9031e45141a0400f8d3604e47c2801f001e034c0b2816305ed003e34d800d22c61a1c75d84f908fe04e47c282d70416002c01e801f0406081c01480b10046003c0a380490082169c3e64029873e4514218802380460fd407280db060605bc12c8cfe8047333466585df199d003e25384cf10250036011802902a2047c090846f0d36002c01e800d018e0c140598675007a007c34082d70b06432410580470082089c07782ad034609b47348e651cce382c0348dd9021a3d62006c02902a2002c01e806f09720b5c105800d001e10cc21a813f163e01241a5400f82a2046c005800f200a017c09f843121920cec089405f80924322007c20b0972002c1bd834b086204fc02090c8801b1a6c03782d704161a042548029023611fc2378629001600f4007800d150a0e1c04190c9149a044c32d8f7d0cae091c0e58544801f00a4090811b023e0544011806f0d361a0416b8c33097211fc1f2803d14de003c0b381c0801f007c17b80cf0416007c007809b21922934089805f1eb2081c0728169196e32b412a8ca480bf002c32082c9105606b45b084e500be0e540ab80e502ee31c40c28c4a80df00a40a8814f08fe11d434d8629001600f4349806f09aa0f6c2198fff099e2c7c25f809d075e03d402085a680df1a6c314802902a21a4c090814f004608f427c847509aa002c00f806f068204fc04e81a90baa20dc2d8861f040e0cca037c69b0c521a4c82c820b003e03e425685b100de0ccc320904680df00f400f817b05860624021810b055a09b40378e2d1ca20b2c705402380520544090847f08de1a6c314803d004603ec34980a105ae045a050c3ef001600f419a813f10720284808411784160fbc0a7800b0262133c07c83bd013a0d0207dc3ef0d3612e434082d707ca082c526813080470fbc00580c7060a02cc86482d7022e0124105802316a502ce00580150c521a4c2ea81a90c3e0d8c32b40a181062a12014c0b30d3618a426a800b007a007c09c82d7041608440cd824f020a051477d8fd71d5e3e1416c868703060fbc18d814d1e7a03e41de83bb1b6600a425980a106fe125411380fb040e13dc156826d164641142f2822b01a5060e00f8439091a08ac0c18b47164a2b545878b8108321d2c1a383d1167e43640b182dc8307179c3a5874d0aaa060c137424f8422066c34d80b3003e3abc16c83090d0e2c7c566814d0872123411584d70e961d342aa8f15049e0a4c137c26f21b22d3a149c01f03063fec592426f96522d0c56b83d11625093e1a381831679053618d814d21b20bc4115cb27169222dc5a242118d3604e431484d5001613342de80131d5e1a0c3c241f3863a394a009c4cd00263d820cdc69b027202cc00f816502ce3abc7c280d300fe0b6486c81f30336084415589a713460ffc4ae419b93ae26d44c589a90cbe066c8c9849d091e1c72108c0d3003e079453383ff163e26cc08290c283cb121c26281e483e7277c4d689db090e130415583ff03cb0c5479084d6836b2c9c54e8b4a81ab03541ef91bc82db08440b6417582ea06d4722825f1ac106d613582611a8d05d66df8d2d04c6363a0abc0e501d2042a070c0530dc6443205dc22b146102de1d090a513d501ee6ff8e3880a308b4172403d816e082c192803d0016007c2fd8207040618fc32590950d3609bc0f2831f0c9218340a1814501760b9403e8157001a01ec02882ad00920c8c8c68ec70cca0e6203dc01f05ca052403d80e1185e039403f81650625055e19280bb0bf615ac11f40e1803e19fc287807b07120e941518248817718fc00f80b7040e00f4325807b040609bc04b83250c76192418f81e5212a17ec05d820b01ae089c0318175006e029c35e86b91dc63b640708dcb0cfe02a40ab872509862b840d88c5e82af007c05b820b0c7e05d401e864b040e038433f80d700f6080c137809706be055c47c834e82eb035c31f801f016e081c01e864b00f6080c137809704160e3c0da835f02ae05d412e8dbf11f236ba0bacd9f11f236620abc00b017602dc192864b0c7e42542fd869b007a007c10381e50c1a0c7c0a1814502ae089c31d864900920df41b88174836b02dc113864b064a18fc84a803d003e081c0f285fb0176018c06b831f028a050c082807b040609bc04b863b0c921a6c105856d15c214e4203810702ea00ac08880a705621ae47c18ed9055a372c0548da082eb007c0f2800b078a0c9c156830b03d6223a083cfd710562d841cd80a301de0ef2028c01f0f9a4504028810682af156c19681b4817702dc192803d09ca139c28e85190a3602ec2fd864b0c9218ec41585650ac6055a028c83900a209640ba4157803e01ec101826f012e079434d9095028a050c082820b1fae0ac47c186a1055a372c08380d702ae0e9452181c703e6000a0abcf83003e0794101826f049e055c44780ef018e2b245a98e2c849f035c04b820b0016007c3438683097e0e8c86c83410056029c0f9c6bd0d721b043958ed90d5202a47398e791cbe15c43734107a2820e2205dc5190a3a00f400f864b063d02de19282d6807b) (q (ReplayFast.packedGroup 6 0xc1a034c22f030e019c077806908160ffc03a816102ba3ed451f89bc80eb08bc205802302ca0bb451f816a80cf019c0b0815d0855019e117800b004605941e6848d215a28a48e08419028604440b58051228a0c1a011c61d129d003616b8007011a08b4117869b09a60074326863d044e09b432082a9040e080c105803d003e0b641a6868307ce0a0c145800d1e6e01d40a3806701de03b419984110045019e00f806701e608d41f783fb0886049c4a780bb03ca2562033c4bb096e002c00f80f114ba0fa419981fd01020b4a006c1050286003403384b30906028c07984c306a60dcc80d885907f60ecc1e68a6681470fbc1e983fb1e620ebc1b7842e80cf050c00585b1014609dc1268067009214aa059c4d3067a22241478efb096a41ac1e7405189a60a1c07e8ecd043630cc7b78483097e0f741e5401d85ae001c1eb82d7040e082c003801f00a2007405a80b3056e0aec4c289af1386253c32f84c5228604d417a878b0e260b44121825d04b23e9c6d48b9517262e5c0a1830f0d060a7c250401d85ae081c003803d07de424c61380f1003e0ab431680b3056e0aec216801d130a26bc4a78b5d05ea0a6413e40b580a20b5c1058007003e0234116822f01660adc15d898513861634262816b147e0eec2558f47137a04141ff85b907f62da422790368167007c855816105722512046c00705c9014616b800700a202341a682d7040e080c1058007007a08fc06b80b301de03c405a8d9f1c1e39b465d8aff18b902d6117832f016a177c6d08c5f15fe384205ace6f1c1a341c62d9091123902ce046834d05ae082c003803d016608bc05a8e6f0bc2399205ac5e50bbe39a2059ce731cda399c2f1822e811b02cc34d8629011a282c01e800705ae02cc34d808d016a08fc103801f028e03140ec859f03d5031609d84bb0c523fd48008ebf1ede195c062906b078102d6314823f040e007c1f780f1028e432409d8693016a076475f86c4816b007c0f5859f1d7e470422483fb024e110c30e8438811b02cc11f80d70d3618a426982d7040e080c1058007001600f4082808d07de03bc078822f016a050c0f9869307f607ac25c8111054a028c19340b5820a18a4269800b003e050c1fd8493021e195c75f844f05fe167c2a081eb1baa05a47278e0718ae394c0b68d02811b02cc11f80d70d360b5c1038203000e00f40468681016a08bc06a85e51972032470640d5820a18a472883fb03d6124c0878b1d0b3d03262b884d30bca0eac5e78e53000616c40f586b90b3e3b6480082151ede0f8468340b58416367c7078e671976025c1058bd11caa39b431484d3075224bc0f58e5d18ba167c024844d14ba136c276408d8c52134c1058693096a12e43318a4d1d9a023455e8e0f1ce6395410b84ea811b0234197822e811b3b34105800b045e07cc0f590f510d2047410086570246069c1f2865b02220ca41c3808d0126088c6cd8c59125e3992059c2d7000e0142058c615209202ea052c145165a40d40f48f30813b141c052409982c2102c0b54075803e3e9c3208174801f05ac0b0816512a5003603a847100c212fc04e80d4800f0b5c006800f05de001a041c3f5003d003e006800702421a5431e800f010602c408a809881630b5c11680648107003c003800d0d2a18f409080d701060264025c0a1163e012a050cefb1fae201a04cc13909aa133421285bc8107001c00686410c7a193418882d7010600a609084d50016470408880290b79020e00382d7083a1a54025c167009610e420689ba8097035c041400f8096001c34a8139095243e400790fb028d003e006804b0c7a193409084af09aa12d443080070d2a43e401e864106220b5c105800b003e3e2404a8eaf050608b42ff8dad149a026408880290142003c035893f07e624ea007c00f01d203ac2658c02814301a404dc1b702c6059c4b24099820a007c0328fd50716026403484408133059c598409589523d82032c06b1286007c03f838300d622dc48f404b858a003600382d7045a00f4003800d0096019404a807f169e02640b389be8133007c0b389af0872430c2068105163e26ea04ac2d7092604543c1861b012a186c31684d50242124c04d8eba812b18b444684d5024216f42668493087604e4005835903ee0e7425f889b0052004404c40658096048431684d5012a16f401e84930f06186c032800705ae04540058ebb013603241948f52813710ec84c80998e2208a44314065803201948444095800e0454006808384762d3a025c03d000e003404c8083003e26944e189c5009627144e189a5092602547cb879b1e2a44ec30781790cad0266003816502ce045403f404b937e012c3c5878d0b22261204ac2fd1309020e08a806f82c6079a014c4cd024210741398f8d06b6065a00ecc35037a0602007c0e901d6302a006c695000f00f400f869b0cea00340078029016a312475d82d708de05cc8b1868700be089c13681a705ae082c75d84f901ae052400f8083040e007411382ad040601bc0038b22803b007c00e814501e2411a041c2d7085a081c10580831cca03c461a40838372377c0d98da080bf017c06940078106012400380991932375c6ee8cf1012a30f204cc5310132342c684810d1825020e13d819f15961b32037cebb00160d040cc82e11ec1017e0b2822a80530fbc007800d0d36) (ReplayFast.packedGroup 6 0x187c010402f85aa081c1138629137208a410181ad0416001c280827500fa011c233846305f214947c7802e808f18a400382750a02139416a88d70416011c252918f05ca00848b1846d09c614948088a43005d011e314800704ea051c77d84e92002140427282d511ae082c18581ab0096011c02684951092017c29290050141017e78791270cb64012026c14704160b54003801f005e4504167848100be37042ef8dc4805f001c3748435005d012e0a38629000e09d428084e50d12071c27184bf112a0f741ea819914de0124017c8390ffe387c6dc824919a1006e16a8207044e26e40a3800711ae006c1148203035a082c09b801709e2185c0e282c5061600a430f8651043a11bc2e780a0802f002c1238007076e051c12d81c709c612fc0fb83dd07aa189c5378fd510721ffc70f80171b7100a609c82270452080c10381ad0016001c21d84cd092609d47a9825b019a08cc7c680290aba103c08b40298126044408784cd000e09d4249820b00161944313844f03ee45cc1dc82c701f60fc43ff8e1f002f33444938248802b005418680150926001c31680ad0cb200041874015899a124c00386270876005431680ad0cb219440e68001097a046414783f90bba001c24980150c5a194432c80ad0002080c2668627039a082c005801f1d063a045ef85e50bbe39fc74280d1002e3564080828700e1005e00584db022222242eb839f064d00562668493000e189c105800b003e094400a8e831d0238e400b85dd0bca39fc1038dab00f6356413082c9021e044474381dd044e113c1634017803e005c069891302ca06d200bc0150926001c114820701e5005600582bf002a005c014802f02ce245a017c1670b4900a600b800b057e005403789a4802f002c15f8015002e079c0c981631445005e17382db02ce247a009c3c505c9000600980170c8a048431684d5000e0b5c1168207040600a42b48065000217cc29e802f09062de40748bee805f176c09c83e28003019416b820b0242135400386010002120c7c483d900950006105800722ba2fd45f98b9d16f200045fc8525006e0e5c0b8402985ae005c0098203040e08b410585dd0c8a04843168271027213540058007087613342de861b0ed62d7402686010052011c0578f8900d21e1403080cf012a0d74049844f06be00bc07d40af89de14b421b866713ce112c3c2821f1b8901c62de804d8a7e0bfa009c0170c8a18b424582d718d6004a015c12109aa0a2434f878102b5009e003801f178e2e7412f8b828027048413884d5000e007c7578289004e004c241915d17e62e945e38b9d0a0214c412f87ed170609dc5b2401388e2004a013c1211d5e0a2475d820b04e2002c003801f028a13342b49171047e03b406b80c7017e03bc01380e70bae0db40158029008e0da401780e11af1004e0908ebb041609c409c84d50016001c11f80ed0406035c06380bf002603bc2e8856922be00a425f83a301f20eec7ce835f008e00bc64b8dc51b8224cc6dc404783163352017c1bf01821b5c37086fb0e8a44342a98df50bbe37da014cc0d18fe311461c8c7b18fa177c3db4017824204e401482d7002e0554141820703f5005e16b8029000e007c8c88283002e2e0c5fe8263178d005e08181210272054c31684d50242120c00386510ace157c00b800b00c22c7c2ec8345045a081c065808f009900a60908eaf05120a0c75d80070c5a194401784d5005211ac2418fd308e602ec11f4029800e11ac00b8efb000e18b43288567206a048475d84d5003e02bc24185d90d46117c240810d00c9005e003862d0ca2048426a800b087620ac8e0811b0b7a02bc7e9837d05ae00a41ae801700e100be023802e822f15940ef83b10ca9038e0618117044d030e05d800701c6001c528865304f2007c36582fb0436069437c84171d9a1bf432a84e90db902ee18c8007003e0b241f3862d05060a2c08b820b0406081c05d81050826030c7f4811b007e3c9486c8ebb0bae03b42408c391b82325c6c18dc5075600b410990828237001c21d8493048a2154415411786320b5a08ac5311271038e0718206821b325c0728c3882173114072892e81f7325c61c8dc11b7a36c4072890481e70fe40ca86aa81cf001c00f82af1876039c12f81b31abd039e61d825f1a6e06fc60d407b800e01ec00f40d5800e007c5ce8bc704b22f5a064c039012e07b41d6812a818b001c0d0801e8177007c0038024816b0b5c10340b3800e007c228846903f102c6003801f055e20b41308c3a814b001c40640a3894a12a4314827506a22d6a010c4a50cc6463c2be862908da466c01040998b420e9a046c42105a9001e19280068103186c8e04075803e01d40b080bb0c2a2d4203ac0b12159019e033915280d3134444c406782023d4200ec2d7041608bc1fe83ef02b20072028c82b007f007c1d983ec807b07c401f400d94ba0292003c00705ae0034011c2e5045a089c00f822f099e13341c9801d085a110c1e483cd0176256401181e4803b02641e685d2801b0b5c046822d0d36134c00e864d0c7a089c1368641000e00f40068051090a0a3414780b30805014611380b7045a08bc15482070406082c03480f101da019c0288081014601d451640a386d6059418a89591632254a040c16102d601d6856840b0b1a39f2028c00b095645147bc814700a2))) (q (ReplayFast.packedGroup 6 0x360c7128dc91c3a15bc77281af1c2a36b432284988073001c10587ff0776015401c80e911f500e6105800700b6075404b85710071016e74882131bd500e628680390eb9015674b8e991d1637bc10985ac809f078416a800f047d00de01f8db503c20b540078007047e17742fe804f039e015401b8e251c3e02f46e44055807e001c67d8cef1a32348467a80970a1e0eac20480a8806f36d416a81e1001e08fc2fe85dd01b6025c003806b00aa36e474c8037123501562b883ab00aa371428791130171015610c817f078e2a1c26f404f841600fc0038e231d46347c74b821902fe0f1c06e86f500d61c6c26f400f800e035c007806f00c2016c10580f1044e03b474b8d1f00be3a8c1e38815009e015483e8df480bf016c1058007001e36d411680ed044e2fd45fb80f105aa018400f85350afe01c432186450c721ddc73b805f055901c60038dc10016007c75280c3018a09ac6b1804101463f1a02dc0611b6a00fc003805b027901866da803f000e01c4030813c80e301bc0078db5000e082c0788dc11d3a03b474b85091a3e01c475187371bea06cc68a84e080e3172c0bf406f801e00fc0038e2300c30ba4597405b85d217d40f08238801f36d401f80070b1204f407680f1045a003c02d8d8319f6387c28782e3075602e436086a922fe389439b8dc9036606bc7108e150a360e0429a8d0e80b7003c0228db5007e1624003813d01e203b4113805b074a0eac6218db91d2a2fc468c80611bde41fc84084e50c6e150c1a48ead04961244146865880c306cc08a405b8ae2003c6da803f0b12001c09e822d01e203b406b806f0d721b0476c86a900e200dc287859700b634645bf89110bca348468e8c430a6a293425581c680b715c4022822d044e001c0bf918b07ee01847428df717f22fec83f87af2102016c144829b05324154150406181e2001c39b8de91bde030c2f2852500c237ca038ccef02fe0fdc6e287371af101be6da803f0b12001c09e80d70005003e6da803f0b1203c40768007027a035c42c87ff00de00e40078c890156025c67d400f8a1a00fc2c48007027a08b4113809101ae007c35e86c10e561aa407b835f00e2360c70f836122fe38847128ae10afe146400780e303a6022480940718d7a1cac07b83390d821aa4286801f0ae203240a08597098e1c343c9875304a501be0038db5007e162409e8e1d1b62344c2b8803719121ae476c817f07ee3a4439b8dea80db28f402c4069800e007c6458269198101960eb8a7080c30e04570405d800e007c36582830049014626a84d3061d013601b849a807f080c102801f03ea0b5c19083190296013401f89cb03de115422284e709ea027c0288231053a284c52d84fe80a30c8400484cf1f460ef44298051059e051a028c4e706760de4052404d85ae0c64229800708f500fe22283210296106c003801f063e0e44046806d087900ae005800710ae124c17940278052001c00f8109004a191c01382d5027200ac164822703ba00fc025402b858a0b5401583bf000100a6003801f1966013464b401585aa1254009801505920774003801f0026125416a8015059215ac01482270096043401f8cb3009b097c645404b85aa020a01fc007003e04340728c5504be30a2014c007083d0056003801f112e0422009c2d5000e007c025801500260b24156804d1982035c072802918c5004e16a8495009600fc01780150c8a04140098050807f18b402580150ace125416a80070caa017411f40138c5a012c00a8563092a0b54005800700920dc401f865522ba01742278fd7002500fe025801506e218b40c882d5000e1914235803f067e03f48bb84bc807f001c02580150322191416a8495005e0de43168567020a082c005801f082600fc0af822f06563cfc007405d81ae0134316804b002a06442b18567020a125416a8007003e136c322915d0266017c4318121007e057c05b822f089e082c16a800700ba432c567858d0376370202ec2c100b9017e10582d5000e0e041c2837707761ffc241805d8242003a026c04b002a064424a835f04160b54003801f0df20b2415682fb01aa04cc73b8da5198218e48c08de30062318c1c08e63219603dc7788002809715ac00a81450286012c0428020809700540a281430452089c00b4015802a041424a82d50016001c02c8569223a013402e804b0cb1017623e83b10a4a169a02cc007044101361058007002a14ec0208113165a051424a801f0ad201342f6880d0cb204cc8af877d1ff21494819404d820a0b54025c02f007d00560a28143092a0b540058007087600543138f7d04b621240fb844f06aa169c1c380f1004100a616a88d703b600a42b583810096010429d80871056016431c83568097158c2b584950dde011c01782e4808f001c00f810922a61b2a017c2c91e4a0002014c1db000e007c047856503c600a408480670d9500a616a814508b500860a382d511ae008478380150c520172010c2d5000e235c0a3801b092a033416a817905c9006e02082d5010e023c29d805906ae18a400a401785aa08fc0a3820b000e005c00a8021058a3c4c32982cf003500860a382d5002a3f5c105800b000e0c3417280f502aa012423f85a700371f348a088390a9e0b3200bc2d5044e001c46b82290406081c0d6820b0c5226e401781370036005c27882e50052) (q (ReplayFast.packedGroup 6 0xb540078450801b000c190800d000e336c008800305aa007c660806904ba0052008c00d0006001c00f8cdb192e0c841338cc0801b003400182d5007e001c00f8091194e325c230832106320ba40be819d000a331c118821714c9003600182d5000e007c2238457087e074406c8cc0800700fc003800d002e2cbc0018cdb0252004c0008017000e000c606800d19b60084664803309b632cc5978cd7003e037c075854f1906081c64b82590022330439286450dbe1b8466a872d0e8a0d9c82f8503074a173466c4013840e000c00b8007001a336c0108cc909b632cc5978cd716f22dec0008c0d003e325c12c8cc10c8e191466a8367006232740e2828e80072cbc00b800d007e001c00c801d027a008c00180211c4e371c04b850f01ca00dc02681ad037606c473d8df90592004c1448e4d05963a1a001c023005a001c00b803f165e007409e8019020a00340018e271d26025c01280e506ca23e2001c023002e0074003803f165e04f400f84db000638746d88e3b012e09640728e63125e191474640038046001c01f8b2f003a04f400c83ad004e03dc39786c101ca000a013c007002e00fc597801d027a136c011802d0032041400f836706ca00946c18e051c4209643228e14804b0eb404b85711dda0f0c35e86b90e563b6419c812f03d9008e0038017007e2cbc00e813d00320034000801f189a2d9c5b28c811872025c26d80210a1e315456782590492318c0d686450c8e31ec14781b302150076597801d0052081a00ec2070032005c01d846880332cbc00b800d000e3a9400c8447040d00660008007165e31f401f8e23012e006400b80e5001a3a9409e8dc1004206c474785150099006600b800d007e001c00f8ea51bea136c0728e47003231ac09e8dc104b224bc73b86451d390066003801f038a070c112401785ae081c16b820b002e0034000803f000e007c00c801d1c4e320466d80251d4a025c072850f009a06b40d882c9050a37e200ec2d7002e007401382e4803b0b5c00b82270c8a08b40008647005e00f401180b7003a051c07380810829006616b8017001a000401f80071b8e360c64b8c391a66043404b8035024e029c35e86a70c8a01fc6de8227059209c4323910d007a35e200bc2d70416000401f8007003e081c36581091d7e006400b8d3f185234cc6b18c8b01ca010a00bc041040e0004003801f04ca30e464b803f1b060424365804505d6005c003801f040e04243658ebf01fe04040a381550045005e003801f02121b2c885827104161ebc00b40458a32019a020c00d000e39ec16b82070081010e2878097009a095c47e82ea8083001c1058e771b4a143c00f8109007e385466080970002318c03380e50a320bac026400d85ae003200ac001000e083423483b518aa391c01d8cb2801b003401f8007003e005470a8267040e360a00ac00d0002001c00f801518c6099c1038c38802b082c006860f0002001c00f8015040e1b2417d82570df209c400b8fa51981005e04b802d01ca029c35e8ee3002e37d44a08d78802f039401680a70d7a1ac4353805320ce01cc26c812d009a369200ac207001a183c003801f0d920bec37c8ecd0522464442b80748027071477f400d816a183c000801305ca010400682c9005e0f9c03e82830c9e02c404d400d85ca04e416b8007003e0b1400b800d163e012c00a80eb068608a421a40178002051411481df002d010600391911d5e0b240ef886480270b5c10580070c1e11ac01f800b045a089c164862d008212f48c88075004620ac12282752382046c02480630286004c1438107054d010616b8227059218b4116805100ba038c145811b02860fbc077815307f900ee072802a807331f47478e9d19ae02746fa4037812e00b403c81ec805709fc01f8007040e07fc70e845d1c42456439786b706ce06b40e180771b9100a6000803f000e31340ff8c7c8037000401f800701ca0a02008cc0d172206c41598c9c801f08c4002400d8002001c00f8c39185209ac64040019b6a003c00080071982007c64b826704ca096466d8c8b09b632ca000c001001e001c00f81dd0642003402181db00ca1fa4274830100b2467482a400d86420b5c00780010052001c645801f192e09ac66d803b0642077400386070ff2331c64b803f194e0b243228271050a335464e82bd0a623d54107906480030c8400780110002001c00f81dd059218b400690cd192e076c40c801906610036316827700820a1c7e38493001900060ee832104ee191c007801109920b2432287e9000e0af405b919b000100460038b7a801f004401582d5001e0b92008c02b1b6a004401c8037001e135400d80278916009a00dc1dd0035008600982ce802336d400f8007002200ac0078109006e050c0a28020802300ac00784590072442c01c8101001e04840aa815304363afc14a801121322a6c7bd403980560b5401b800f007207740364039806e001c329402b800e36d401f813d00720b5c0e4859b0b4208c4190800f008a00ac29d40458056011a01cc0071b6a00fc09e8b2f000e36d401f800f027a00e40ee800480730b7c11b4037801e36d401f8007006e04f40f085f50482001411b4037801e0b540f080370bde08fa01bc1e1001e00dc02b8039008a0e040454039807e082c6da804f0bfa177401b82b3001e001c00f80391c46) (ReplayFast.packedGroup 2 0x7e002c003800100060b5400680090122072417483210632001411885f50bf2026417581b70036055a004c0030642000c16a82090022111c22b8231001e0494004401180060b5401f800f002224c40c6911101650046006800305aa00a400380e508ba082400081ad038600ac01c400f8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22892 : (runProg 6 (evenMask 217) (s22892,get4 s22892 0) p22892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h64 h70 h76 h78 h87 h88 h90 h93 h94 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4212 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨(R u48 Z2058 48),(R Z6714 u70 70),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2887,Z7585,Z2887,Z2887⟩⟩,⟨⟨Z180,Z4576,Z180,Z180⟩,⟨Z1385,(R Z5424 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2240 107),(R Z6883 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3239,(R Z7811 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4827 u90 90) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1592,(R (R Z5630 u90 90) u126 126),Z1592,Z1592⟩,⟨Z2522,Z7126,Z2522,Z2522⟩,Z3569⟩,⟨⟨Z905,(R (R (R Z4966 u76 76) u87 87) u90 90),Z905,Z905⟩,⟨Z1879,Z6182,Z1879,Z1879⟩,⟨(R u113 Z2720 113),Z7421,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4326 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,(R Z5247 u93 93),Z1168,Z1168⟩,⟨Z2081,Z6754,Z2081,Z2081⟩,⟨Z2999,(R Z7626 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z239 65),(R Z4734 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,(R Z5455 u93 93),Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6961 u70 70),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3322,(R Z7848 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z557 107),Z4859,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u94 (R u88 Z1662 88) 94),(R Z5703 u126 126),(R u94 (R u88 Z1662 88) 94),(R u94 (R u88 Z1662 88) 94)⟩,⟨(R u113 Z2554 113),(R Z7171 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3618⟩,⟨⟨Z982,(R (R Z4990 u76 76) u90 90),Z982,Z982⟩,⟨(R u109 Z1936 109),Z6350,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2772,Z7450,Z2772,Z2772⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4422 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1253 88),Z5294,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6800,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3091 124),(R Z7722 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z330,Z4769,Z330,Z330⟩,⟨(R Z1439 u60 60),(R (R Z5511 u87 87) u90 90),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u48 (R u45 Z2330 45) 48),(R (R Z7000 u64 64) u70 70),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,Z3380⟩,⟨⟨(R u109 Z659 109),Z4893,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,Z5770,Z1772,Z1772⟩,⟨(R u113 Z2614 113),Z7238,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3715⟩,⟨⟨Z1009,(R Z5017 u76 76),Z1009,Z1009⟩,⟨(R Z1995 u70 70),Z6504,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2810,(R Z7485 u64 64),Z2810,Z2810⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4516 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,(R Z5342 u90 90),Z1316,Z1316⟩,⟨(R u43 Z2222 43),Z6846,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),Z7752,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z360,Z4792,Z360,Z360⟩,⟨Z1576,(R Z5590 u90 90),Z1576,Z1576⟩,⟨(R u49 Z2496 49),Z7068,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3496⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4940 u76 76),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1849,Z6008,Z1849,Z1849⟩,⟨Z2666,Z7288,Z2666,Z2666⟩,Z3795⟩,⟨⟨(R u88 Z1034 88),(R (R Z5052 u76 76) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2038,Z6630,Z2038,Z2038⟩,⟨Z2843,Z7529,Z2843,Z2843⟩,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4246 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1134 88),(R (R Z5222 u87 87) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2062,(R Z6725 u70 70),Z2062,Z2062⟩,⟨(R u113 Z2934 113),Z7590,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4588,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1391,(R Z5431 u90 90),Z1391,Z1391⟩,⟨(R u43 Z2246 43),(R Z6910 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3252,Z7819,Z3252,Z3252⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4836 u90 90) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1617,(R Z5653 u93 93),Z1617,Z1617⟩,⟨(R u49 Z2526 49),Z7133,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3579⟩,⟨⟨Z921,(R (R Z4971 u76 76) u87 87),Z921,Z921⟩,⟨Z1885,Z6308,Z1885,Z1885⟩,⟨Z2734,Z7437,Z2734,Z2734⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4344,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1240 88),(R Z5258 u93 93),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2088,(R Z6763 u64 64),Z2088,Z2088⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7689,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4738 u76 76) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1413,(R Z5460 u93 93),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6982 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328⟩,⟨⟨(R u16 Z577 16),Z4864,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5715 u93 93) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z7195,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩,⟨⟨Z986,(R Z4996 u76 76),Z986,Z986⟩,⟨Z1956,Z6410,Z1956,Z1956⟩,⟨(R Z2782 u126 126),Z7464,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4444 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1275,(R Z5316 u93 93),Z1275,Z1275⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,⟨(R u124 Z3095 124),Z7730,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z341,Z4774,Z341,Z341⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5521 u87 87) u93 93),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2337 45),(R (R Z7021 u64 64) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3413⟩,⟨⟨Z724,(R (R Z4923 u76 76) u87 87),Z724,Z724⟩,⟨Z1780,(R Z5784 u126 126),Z1780,Z1780⟩,⟨Z2647,Z7246,Z2647,Z2647⟩,Z3756⟩,⟨⟨(R u88 Z1022 88),(R Z5022 u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2017 u47 47),(R Z6532 u64 64),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2816,(R Z7500 u64 64),Z2816,Z2816⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4548 u93 93) u126 126),Z141,Z141⟩,⟨Z1323,Z5362,Z1323,Z1323⟩,⟨(R u107 Z2227 107),Z6863,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3179 u64 64),Z7756,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4801,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1580,(R (R Z5598 u90 90) u93 93),Z1580,Z1580⟩,⟨(R u113 Z2508 113),Z7076,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨Z830,(R Z4946 u76 76),Z830,Z830⟩,⟨Z1856,(R Z6042 u70 70),Z1856,Z1856⟩,⟨(R u124 Z2672 124),Z7398,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3810⟩,⟨⟨Z1056,(R Z5197 u93 93),Z1056,Z1056⟩,⟨Z2046,Z6654,Z2046,Z2046⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7545 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z5234 u87 87),Z1160,Z1160⟩,⟨(R u48 Z2066 48),Z6735,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2953,Z7594,Z2953,Z2953⟩⟩,⟨⟨(R Z193 u76 76),Z4624,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1397,(R Z5437 u90 90),Z1397,Z1397⟩,⟨(R u107 Z2270 107),(R Z6938 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3262,(R Z7831 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R u78 Z503 78),Z4843,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5668,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),Z7155,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3586⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4980 u76 76) u90 90) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1889,Z6326,Z1889,Z1889⟩,⟨Z2750,Z7441,Z2750,Z2750⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4368,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1245 88),Z5271,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R Z2099 u112 112),Z6785,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u107 Z3041 107),Z7694,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4742 u76 76),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1418,Z5477,Z1418,Z1418⟩,⟨(R u109 Z2321 109),(R Z6990 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3353⟩,⟨⟨Z589,Z4869,Z589,Z589⟩,⟨Z1731,Z5753,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z7200,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3654⟩,⟨⟨Z992,(R (R Z5003 u76 76) u93 93),Z992,Z992⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨(R Z2786 u126 126),(R Z7473 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R Z4000 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4476,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5320,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2202,Z6834,Z2202,Z2202⟩,⟨(R u124 Z3099 124),Z7742,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z350 u87 87),Z4780,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1489 u30 30),(R (R Z5532 u87 87) u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7026 u64 64) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3439⟩,⟨⟨Z767,(R Z4928 u76 76),Z767,Z767⟩,⟨(R u43 Z1789 43),(R Z5794 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2652 u60 60),Z7253,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3761⟩,⟨⟨(R u88 Z1026 88),(R Z5030 u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z2022 u47 47),Z6554,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2834,Z7520,Z2834,Z2834⟩,(R (R Z4072 u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,Z4558,Z161,Z161⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z6870,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3183 u30 30),(R Z7762 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4813 u87 87) u90 90),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1584,(R Z5609 u90 90),Z1584,Z1584⟩,⟨(R u113 Z2512 113),Z7085,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4955 u76 76) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R Z6074 u70 70),Z1866,Z1866⟩,⟨(R u49 Z2688 49),Z7405,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5207,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2050,(R Z6672 u64 64),Z2050,Z2050⟩,⟨(R u88 Z2875 88),Z7558,(R u88 Z2875 88),(R u88 Z2875 88)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4316 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R Z5240 u90 90),Z1164,Z1164⟩,⟨Z2072,Z6749,Z2072,Z2072⟩,⟨(R Z2972 u60 60),Z7609,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4652,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1403,Z5448,Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R Z6949 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3308 124),(R Z7841 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4849 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 (R u88 Z1653 88) 94),Z5681,(R u94 (R u88 Z1653 88) 94),(R u94 (R u88 Z1653 88) 94)⟩,⟨(R u113 Z2550 113),(R Z7162 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3596⟩,⟨⟨Z957,(R (R Z4984 u76 76) u90 90),Z957,Z957⟩,⟨(R u109 Z1924 109),Z6342,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2759,Z7446,Z2759,Z2759⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4380 u87 87) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5278,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6792 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z3080 124),(R Z7711 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z321,(R Z4747 u76 76),Z321,Z321⟩,⟨Z1425,Z5498,Z1425,Z1425⟩,⟨(R u109 Z2325 109),(R Z6996 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3372⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4879,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1756,Z5762,Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z7213,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3707⟩,⟨⟨Z999,(R Z5012 u76 76),Z999,Z999⟩,⟨(R Z1991 u70 70),(R Z6446 u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2797,(R Z7478 u64 64),Z2797,Z2797⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,Z5326,Z1309,Z1309⟩,⟨(R u43 Z2212 43),Z6842,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3103 124),Z7746,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z354,(R Z4786 u90 90),Z354,Z354⟩,⟨Z1572,(R Z5550 u87 87),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R Z775 u80 80),(R (R Z4935 u76 76) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1827 107),(R Z5954 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2660,(R Z7271 u64 64),Z2660,Z2660⟩,Z3767⟩,⟨⟨Z1030,(R Z5038 u76 76),Z1030,Z1030⟩,⟨Z2029,(R Z6568 u64 64),Z2029,Z2029⟩,⟨(R Z2838 u87 87),Z7525,(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R (R Z4080 u76 76) u93 93)⟩⟩,⟨⟨⟨Z165,Z4566,Z165,Z165⟩,⟨Z1371,(R Z5380 u126 126),Z1371,Z1371⟩,⟨(R u107 Z2236 107),Z6875,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7766,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z429,(R Z4817 u87 87),Z429,Z429⟩,⟨Z1588,(R (R Z5615 u90 90) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2517 113),Z7104,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4960 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R (R Z6098 u64 64) u70 70),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z7410 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩,⟨⟨Z1095,(R Z5211 u93 93),Z1095,Z1095⟩,⟨(R u48 Z2054 48),(R Z6706 u64 64),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u88 Z2882 88),(R Z7566 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩,(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4214,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 (R u88 Z1123 88) 94),Z5218,(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2059,(R Z6716 u70 70),Z2059,Z2059⟩,⟨(R u49 Z2902 49),Z7586,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z183,(R Z4582 u126 126),Z183,Z183⟩,⟨Z1387,(R Z5425 u87 87),Z1387,Z1387⟩,⟨(R u107 Z2241 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3241,(R Z7814 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z455,(R Z4828 u90 90),Z455,Z455⟩,⟨Z1604,(R (R Z5648 u90 90) u126 126),Z1604,Z1604⟩,⟨(R u49 Z2523 49),Z7129,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3570⟩,⟨⟨Z906,(R (R (R Z4968 u76 76) u87 87) u93 93),Z906,Z906⟩,⟨Z1880,(R Z6230 u64 64),Z1880,Z1880⟩,⟨(R u113 Z2725 113),(R Z7422 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4338,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),Z5248,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2082,Z6758,Z2082,Z2082⟩,⟨(R u43 Z3018 43),(R Z7629 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4735 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1410,(R Z5456 u93 93),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R Z6963 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,(R Z7850 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u107 Z558 107),Z4860,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u94 Z1664 94),Z5704,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u113 Z2555 113),Z7191,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩,⟨⟨(R Z983 u87 87),(R (R Z4991 u76 76) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1939,Z6378,Z1939,Z1939⟩,⟨Z2776,Z7451,Z2776,Z2776⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4426 u90 90) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R Z5313 u87 87),Z1254,Z1254⟩,⟨Z2155,Z6801,Z2155,Z2155⟩,⟨(R u124 Z3092 124),Z7725,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z331,(R Z4771 u90 90),Z331,Z331⟩,⟨(R u124 Z1446 124),(R (R Z5512 u87 87) u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z7010 u70 70),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,Z3388⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z4903 u126 126),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1775,(R Z5772 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2617 113),Z7240,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3722⟩,⟨⟨(R u88 Z1016 88),(R (R Z5019 u76 76) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1996,Z6526,Z1996,Z1996⟩,⟨Z2811,Z7486,Z2811,Z2811⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4524 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1317,(R Z5348 u90 90),Z1317,Z1317⟩,⟨(R u43 Z2224 43),(R Z6847 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3143 109),(R Z7753 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z362 16),Z4798,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1577,(R Z5591 u90 90),Z1577,Z1577⟩,⟨(R u49 Z2505 49),Z7069,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (R Z4941 u76 76) u93 93),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1850,Z6010,Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R Z7289 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3797⟩,⟨⟨Z1035,(R Z5053 u76 76),Z1035,Z1035⟩,⟨Z2041,Z6634,Z2041,Z2041⟩,⟨Z2846,(R Z7530 u64 64),Z2846,Z2846⟩,(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4248 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u88 Z1136 88) 94),(R Z5223 u87 87),(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨(R u48 Z2063 48),(R Z6729 u70 70),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R u113 Z2937 113),Z7591,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z190,Z4592,Z190,Z190⟩,⟨Z1392,(R Z5434 u90 90),Z1392,Z1392⟩,⟨(R u48 (R u43 Z2247 43) 48),(R (R Z6916 u64 64) u70 70),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3258,(R Z7822 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z483,(R Z4837 u90 90),Z483,Z483⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5659 u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),Z7134,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3581⟩,⟨⟨(R Z930 u90 90),(R (R Z4973 u76 76) u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1886,Z6310,Z1886,Z1886⟩,⟨Z2736,Z7438,Z2736,Z2736⟩,Z3873⟩⟩,⟨⟨⟨Z35,Z4356,Z35,Z35⟩,⟨(R u88 Z1241 88),(R Z5267 u93 93),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2091,Z6779,Z2091,Z2091⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7690,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z270,(R Z4739 u76 76),Z270,Z270⟩,⟨Z1414,(R (R Z5462 u93 93) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z6984 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3339⟩,⟨⟨Z579,(R Z4866 u126 126),Z579,Z579⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5716 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,Z7196,Z2574,Z2574⟩,Z3635⟩,⟨⟨(R Z988 u87 87),(R Z4998 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨Z2783,(R Z7467 u64 64),Z2783,Z2783⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4464 u90 90) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1276,Z5317,Z1276,Z1276⟩,⟨Z2178,Z6812,Z2178,Z2178⟩,⟨(R u124 Z3096 124),(R Z7731 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z344,Z4775,Z344,Z344⟩,⟨Z1477,(R Z5522 u87 87),Z1477,Z1477⟩,⟨(R u109 Z2360 109),(R Z7022 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨(R u16 Z732 16),(R (R Z4924 u76 76) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1781,Z5785,Z1781,Z1781⟩,⟨(R Z2649 u60 60),(R Z7247 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3758⟩,⟨⟨Z1023,(R Z5023 u76 76),Z1023,Z1023⟩,⟨(R Z2018 u47 47),Z6540,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2818,Z7512,Z2818,Z2818⟩,(R (R Z4066 u76 76) u87 87)⟩⟩,⟨⟨⟨Z158,(R Z4552 u93 93),Z158,Z158⟩,⟨Z1327,(R Z5363 u93 93),Z1327,Z1327⟩,⟨(R u107 Z2228 107),Z6866,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7757,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4802 u93 93),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1581,(R (R Z5599 u90 90) u93 93),Z1581,Z1581⟩,⟨(R u113 Z2509 113),Z7077,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4952 u76 76) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z6050 u70 70),Z1858,Z1858⟩,⟨(R u124 Z2674 124),Z7400,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3811⟩,⟨⟨Z1065,Z5198,Z1065,Z1065⟩,⟨Z2047,Z6658,Z2047,Z2047⟩,⟨(R u88 Z2870 88),(R Z7551 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4284,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R Z5235 u90 90),Z1161,Z1161⟩,⟨(R u48 Z2067 48),Z6738,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2964,Z7595,Z2964,Z2964⟩⟩,⟨⟨Z194,Z4636,Z194,Z194⟩,⟨Z1398,(R Z5439 u90 90),Z1398,Z1398⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6939 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3263,(R Z7832 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4845,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1625,(R Z5670 u126 126),Z1625,Z1625⟩,⟨(R u49 Z2531 49),(R Z7157 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨(R Z934 u90 90),(R (R Z4981 u76 76) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1890,Z6333,Z1890,Z1890⟩,⟨Z2754,Z7442,Z2754,Z2754⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4370 u87 87) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1246 88),Z5273,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z2100 u112 112),Z6787,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u107 Z3042 107),Z7695,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z300,(R Z4743 u76 76),Z300,Z300⟩,⟨Z1419,Z5487,Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R (R Z6991 u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3355⟩,⟨⟨Z618,Z4872,Z618,Z618⟩,⟨Z1742,Z5754,Z1742,Z1742⟩,⟨(R u49 Z2588 49),(R Z7201 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3680⟩,⟨⟨Z993,(R (R Z5005 u76 76) u93 93),Z993,Z993⟩,⟨Z1981,Z6434,Z1981,Z1981⟩,⟨Z2787,Z7474,Z2787,Z2787⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4484,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u90 90),Z5321,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2203,Z6837,Z2203,Z2203⟩,⟨(R u124 Z3100 124),Z7743,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4782 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1490 u30 30),(R (R Z5541 u87 87) u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7028 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3462⟩,⟨⟨(R Z772 u80 80),(R Z4929 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u107 Z1815 107),Z5798,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u60 60),Z7254,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3762⟩,⟨⟨(R u88 Z1027 88),(R Z5032 u76 76),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2023,Z6562,Z2023,Z2023⟩,⟨(R Z2835 u87 87),(R Z7521 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z162,Z4560,Z162,Z162⟩,⟨Z1361,Z5374,Z1361,Z1361⟩,⟨(R u107 Z2233 107),Z6871,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7763,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4814 u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1585,(R Z5610 u90 90),Z1585,Z1585⟩,⟨(R u113 Z2513 113),Z7089,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4957 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,(R Z6078 u70 70),Z1867,Z1867⟩,⟨(R u49 Z2694 49),Z7406,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3818⟩,⟨⟨(R Z1091 u87 87),(R Z5208 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u48 Z2051 48),(R Z6686 u64 64),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u88 Z2876 88),(R Z7560 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R (R Z4114 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4318 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,(R Z5243 u90 90),Z1165,Z1165⟩,⟨Z2076,Z6750,Z2076,Z2076⟩,⟨(R u124 Z2975 124),(R Z7611 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4668 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,Z5450,Z1404,Z1404⟩,⟨(R u45 Z2309 45),(R Z6953 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7842 u64 64),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4850 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 Z1655 94),Z5683,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2551 113),Z7164,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z958,(R (R Z4985 u76 76) u90 90),Z958,Z958⟩,⟨(R u109 Z1925 109),Z6344,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2763,Z7447,Z2763,Z2763⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4382 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1250 u87 87) 88),Z5281,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6795,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3083 124),(R Z7717 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z322,(R (R Z4749 u76 76) u126 126),Z322,Z322⟩,⟨Z1427,Z5505,Z1427,Z1427⟩,⟨(R u109 Z2326 109),(R Z6997 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3373⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4882,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1768,Z5764,Z1768,Z1768⟩,⟨(R u113 Z2605 113),Z7217,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨Z1003,(R Z5013 u76 76),Z1003,Z1003⟩,⟨(R Z1992 u70 70),(R Z6448 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2807,Z7480,Z2807,Z2807⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4506 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1310,(R (R Z5329 u87 87) u93 93),Z1310,Z1310⟩,⟨(R u43 Z2213 43),Z6843,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3104 124),(R Z7747 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u16 Z355 16),Z4787,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1573,(R Z5551 u87 87),Z1573,Z1573⟩,⟨(R u49 Z2491 49),(R (R Z7036 u64 64) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3491⟩,⟨⟨Z776,(R Z4937 u76 76),Z776,Z776⟩,⟨(R u107 Z1828 107),Z5978,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2662 124),Z7281,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3773⟩,⟨⟨Z1031,(R (R Z5040 u76 76) u126 126),Z1031,Z1031⟩,⟨Z2032,Z6616,Z2032,Z2032⟩,⟨(R Z2839 u87 87),Z7526,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4082 u76 76)⟩⟩,⟨⟨⟨Z166,Z4568,Z166,Z166⟩,⟨Z1381,(R (R Z5418 u87 87) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2237 107),(R Z6877 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7768 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4818 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1589,(R Z5616 u90 90),Z1589,Z1589⟩,⟨(R u113 Z2518 113),(R Z7106 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3555⟩,⟨⟨Z883,(R Z4962 u76 76),Z883,Z883⟩,⟨Z1876,(R (R Z6100 u64 64) u70 70),Z1876,Z1876⟩,⟨(R u113 Z2714 113),Z7412,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩,⟨⟨Z1101,Z5213,Z1101,Z1101⟩,⟨Z2055,(R Z6708 u64 64),Z2055,Z2055⟩,⟨(R u88 Z2884 88),Z7578,(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4216,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1130 94),(R Z5220 u126 126),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u48 Z2060 48),(R Z6720 u70 70),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u113 Z2924 113),(R Z7587 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z186,(R Z4584 u126 126),Z186,Z186⟩,⟨Z1388,(R (R Z5429 u87 87) u126 126),Z1388,Z1388⟩,⟨Z2242,(R Z6902 u70 70),Z2242,Z2242⟩,⟨Z3242,(R Z7816 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z459,(R Z4832 u90 90),Z459,Z459⟩,⟨Z1605,(R Z5649 u90 90),Z1605,Z1605⟩,⟨(R u49 Z2524 49),Z7131,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩,⟨⟨Z907,(R (R Z4969 u76 76) u87 87),Z907,Z907⟩,⟨Z1882,Z6298,Z1882,Z1882⟩,⟨(R u113 Z2726 113),Z7434,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1174,Z5254,Z1174,Z1174⟩,⟨Z2085,Z6760,Z2085,Z2085⟩,⟨(R u43 Z3019 43),(R Z7631 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z263,(R Z4736 u76 76),Z263,Z263⟩,⟨Z1411,(R Z5457 u93 93),Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z6965 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,(R Z7851 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z559 u76 76),Z4861,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u94 (R u88 Z1666 88) 94),(R Z5711 u93 93),(R u94 (R u88 Z1666 88) 94),(R u94 (R u88 Z1666 88) 94)⟩,⟨(R u113 Z2556 113),Z7192,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩,⟨⟨(R Z984 u87 87),(R Z4992 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1943,(R Z6398 u64 64),Z1943,Z1943⟩,⟨Z2779,(R Z7452 u64 64),Z2779,Z2779⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4430 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1255,(R Z5314 u90 90),Z1255,Z1255⟩,⟨Z2175,(R Z6805 u64 64),Z2175,Z2175⟩,⟨(R u124 Z3093 124),Z7728,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z333,Z4772,Z333,Z333⟩,⟨(R u124 Z1448 124),(R (R Z5517 u87 87) u90 90),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z7012 u70 70),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,Z3390⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z4921 u76 76),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1778,Z5775,Z1778,Z1778⟩,⟨Z2626,Z7242,Z2626,Z2626⟩,Z3733⟩,⟨⟨(R u88 Z1020 88),(R Z5020 u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2003,Z6528,Z2003,Z2003⟩,⟨Z2812,(R Z7487 u64 64),Z2812,Z2812⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4528 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R Z5352 u93 93),Z1321,Z1321⟩,⟨(R (R u43 Z2225 43) u47 47),Z6857,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u109 Z3145 109),Z7754,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4799 u87 87),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1578,(R Z5594 u90 90),Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z7071,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4942 u76 76),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1852,(R Z6026 u64 64),Z1852,Z1852⟩,⟨(R u124 Z2669 124),Z7290,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3799⟩,⟨⟨Z1039,Z5193,Z1039,Z1039⟩,⟨Z2043,Z6638,Z2043,Z2043⟩,⟨Z2852,Z7541,Z2852,Z2852⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4252,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1139 94),(R (R Z5224 u87 87) u93 93),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u48 Z2064 48),(R (R Z6730 u64 64) u70 70),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2942,Z7592,Z2942,Z2942⟩⟩,⟨⟨(R Z191 u76 76),Z4596,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1394,(R Z5435 u90 90),Z1394,Z1394⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6935 u70 70),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3260,(R Z7826 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z484 u14 14),(R Z4838 u93 93),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5662 u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2528 49),Z7149,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3582⟩,⟨⟨(R Z931 u90 90),(R (R Z4975 u76 76) u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1887,Z6312,Z1887,Z1887⟩,⟨Z2748,Z7439,Z2748,Z2748⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4364 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1243 88),Z5269,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2094,Z6782,Z2094,Z2094⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7691,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4740 u76 76) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1415,(R Z5463 u93 93),Z1415,Z1415⟩,⟨(R u109 Z2319 109),(R Z6986 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3351⟩,⟨⟨(R u16 Z582 16),Z4867,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5717 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z7198,Z2575,Z2575⟩,Z3639⟩,⟨⟨Z989,(R (R Z5000 u76 76) u126 126),Z989,Z989⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,⟨(R Z2784 u126 126),Z7468,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3986⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4468 u90 90),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1278,Z5318,Z1278,Z1278⟩,⟨Z2196,(R Z6817 u64 64),Z2196,Z2196⟩,⟨(R u124 Z3097 124),(R Z7732 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z347 u87 87),Z4777,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1487 u30 30),(R Z5528 u87 87),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7023 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3418⟩,⟨⟨(R Z750 u47 47),(R (R Z4926 u76 76) u93 93),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1782,Z5789,Z1782,Z1782⟩,⟨(R Z2650 u60 60),Z7249,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3759⟩,⟨⟨Z1024,(R Z5025 u76 76),Z1024,Z1024⟩,⟨(R Z2020 u47 47),Z6546,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2821,Z7514,Z2821,Z2821⟩,(R (R Z4068 u76 76) u87 87)⟩⟩,⟨⟨⟨Z159,Z4554,Z159,Z159⟩,⟨(R Z1328 u30 30),(R Z5364 u93 93),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2229 107),(R Z6868 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7759,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),Z4807,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1582,(R (R Z5604 u90 90) u93 93),Z1582,Z1582⟩,⟨(R u113 Z2510 113),Z7079,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4953 u76 76) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R Z6070 u70 70),Z1862,Z1862⟩,⟨Z2677,Z7401,Z2677,Z2677⟩,Z3813⟩,⟨⟨Z1067,Z5202,Z1067,Z1067⟩,⟨Z2048,Z6662,Z2048,Z2048⟩,⟨Z2871,Z7552,Z2871,Z2871⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4288,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1162,(R (R Z5236 u90 90) u93 93),Z1162,Z1162⟩,⟨Z2068,Z6742,Z2068,Z2068⟩,⟨Z2965,(R Z7596 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),(R Z4644 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1399,(R (R Z5441 u90 90) u126 126),Z1399,Z1399⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6944 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3295 124),(R Z7836 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z512,(R Z4847 u126 126),Z512,Z512⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5671,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),Z7158,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨Z936,(R (R Z4982 u76 76) u90 90),Z936,Z936⟩,⟨(R u45 Z1892 45),Z6334,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2756,(R Z7443 u64 64),Z2756,Z2756⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4374 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1247 88),(R Z5275 u126 126),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R Z2101 u112 112),Z6788,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u107 Z3044 107),(R Z7696 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z310,(R Z4744 u76 76),Z310,Z310⟩,⟨Z1421,Z5490,Z1421,Z1421⟩,⟨(R u109 Z2323 109),(R Z6993 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩,⟨⟨(R u45 Z634 45),Z4875,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1754,Z5757,Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z7205,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3684⟩,⟨⟨Z997,(R (R Z5006 u76 76) u93 93),Z997,Z997⟩,⟨Z1986,Z6438,Z1986,Z1986⟩,⟨Z2795,Z7475,Z2795,Z2795⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5323,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2204,(R Z6838 u64 64),Z2204,Z2204⟩,⟨(R u124 Z3101 124),Z7744,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z352 u87 87),Z4784,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 (R u78 Z1559 78) 94),(R Z5545 u87 87),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7030 u64 64) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3465⟩,⟨⟨(R Z773 u80 80),(R Z4931 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u107 Z1818 107),Z5819,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u60 60),Z7255,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3763⟩,⟨⟨(R u88 Z1028 88),(R (R Z5034 u76 76) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2025,Z6564,Z2025,Z2025⟩,⟨(R Z2836 u87 87),Z7523,(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z163,Z4562,Z163,Z163⟩,⟨Z1362,Z5376,Z1362,Z1362⟩,⟨(R u107 Z2234 107),Z6872,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3211,Z7764,Z3211,Z3211⟩⟩,⟨⟨Z406,(R (R Z4815 u87 87) u93 93),Z406,Z406⟩,⟨Z1586,(R Z5611 u90 90),Z1586,Z1586⟩,⟨(R u113 Z2515 113),(R Z7094 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4958 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R Z6082 u70 70),Z1869,Z1869⟩,⟨(R u113 Z2708 113),Z7407,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨(R Z1093 u93 93),(R Z5209 u90 90),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2052,(R Z6698 u64 64),Z2052,Z2052⟩,⟨(R u88 Z2879 88),(R Z7563 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩,(R (R Z4116 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4320 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1166,(R (R Z5245 u90 90) u126 126),Z1166,Z1166⟩,⟨Z2078,Z6751,Z2078,Z2078⟩,⟨(R u124 Z2986 124),(R Z7617 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4716 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1407,(R Z5452 u126 126),Z1407,Z1407⟩,⟨(R u45 Z2310 45),(R (R Z6958 u64 64) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3318,(R Z7845 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z554 107),(R Z4853 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u88 Z1656 88),Z5689,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2552 113),(R Z7166 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z959,(R (R Z4987 u76 76) u90 90),Z959,Z959⟩,⟨(R u109 Z1930 109),(R Z6346 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,Z7448,Z2764,Z2764⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4384 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z5286,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6796,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3085 124),Z7719,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z323,(R Z4750 u76 76),Z323,Z323⟩,⟨(R Z1435 u60 60),(R Z5508 u126 126),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2327 109),(R Z6998 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3375⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4885,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1769,(R Z5766 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2612 113),Z7224,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3710⟩,⟨⟨Z1004,(R Z5014 u76 76),Z1004,Z1004⟩,⟨(R Z1993 u70 70),Z6494,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2808,(R Z7482 u64 64),Z2808,Z2808⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1311,(R Z5331 u87 87),Z1311,Z1311⟩,⟨(R u43 Z2214 43),Z6844,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3108 45),Z7750,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z357,(R Z4788 u93 93),Z357,Z357⟩,⟨Z1574,(R Z5560 u87 87),Z1574,Z1574⟩,⟨(R u49 Z2492 49),Z7043,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3493⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (R Z4938 u76 76) u87 87),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1833,Z6002,Z1833,Z1833⟩,⟨(R u124 Z2663 124),(R Z7282 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3793⟩,⟨⟨(R u88 Z1032 88),(R Z5043 u76 76),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2034,(R Z6626 u64 64),Z2034,Z2034⟩,⟨Z2840,Z7527,Z2840,Z2840⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨Z167,Z4574,Z167,Z167⟩,⟨Z1382,(R Z5419 u87 87),Z1382,Z1382⟩,⟨(R u107 Z2238 107),(R Z6880 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3236 u47 47) u64 64),Z7804,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4820 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1590,(R Z5624 u90 90),Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z7118,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3557⟩,⟨⟨Z894,(R (R Z4964 u76 76) u126 126),Z894,Z894⟩,⟨Z1877,Z6118,Z1877,Z1877⟩,⟨(R u113 Z2718 113),Z7413,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩,⟨⟨Z1102,Z5214,Z1102,Z1102⟩,⟨Z2056,(R Z6710 u64 64),Z2056,Z2056⟩,⟨(R u88 Z2885 88),Z7580,(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4228,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 (R u88 Z1132 88) 94),Z5221,(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨Z2061,(R Z6721 u70 70),Z2061,Z2061⟩,⟨(R u113 Z2928 113),Z7589,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4586,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1389,(R Z5430 u87 87),Z1389,Z1389⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6907 u70 70),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3246,(R Z7817 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z475,(R Z4834 u90 90),Z475,Z475⟩,⟨Z1608,(R (R Z5652 u90 90) u126 126),Z1608,Z1608⟩,⟨(R u49 Z2525 49),Z7132,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩,⟨⟨Z908,(R (R Z4970 u76 76) u87 87),Z908,Z908⟩,⟨Z1884,Z6306,Z1884,Z1884⟩,⟨Z2731,Z7436,Z2731,Z2731⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4342,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1239 88),Z5257,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2087,Z6762,Z2087,Z2087⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7632 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4737 u76 76) u87 87),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1412,(R Z5458 u93 93),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R (R Z6970 u64 64) u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3326,(R Z7852 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z576 16),Z4862,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u88 Z1669 88),(R Z5713 u93 93),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2557 113),Z7194,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩,⟨⟨(R Z985 u87 87),(R Z4995 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1955,Z6406,Z1955,Z1955⟩,⟨(R Z2781 u126 126),Z7463,(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4432 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1266,Z5315,Z1266,Z1266⟩,⟨Z2176,Z6808,Z2176,Z2176⟩,⟨(R u124 Z3094 124),(R Z7729 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z335,(R Z4773 u93 93),Z335,Z335⟩,⟨(R u124 Z1457 124),(R (R (R Z5519 u87 87) u90 90) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2335 45),(R (R Z7015 u64 64) u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3405⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4922 u76 76),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1779,(R Z5777 u126 126),Z1779,Z1779⟩,⟨Z2628,Z7244,Z2628,Z2628⟩,Z3735⟩,⟨⟨(R u88 Z1021 88),(R Z5021 u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2006,(R Z6530 u64 64),Z2006,Z2006⟩,⟨Z2815,(R Z7488 u64 64),Z2815,Z2815⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4540 u93 93),Z139,Z139⟩,⟨Z1322,Z5353,Z1322,Z1322⟩,⟨(R u107 Z2226 107),Z6858,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7755,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z366,(R Z4800 u90 90),Z366,Z366⟩,⟨Z1579,(R (R Z5596 u90 90) u126 126),Z1579,Z1579⟩,⟨(R u113 Z2507 113),Z7072,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3501⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4944 u76 76),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1853,(R Z6028 u64 64),Z1853,Z1853⟩,⟨(R u124 Z2671 124),(R Z7292 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3800⟩,⟨⟨Z1044,(R Z5194 u87 87),Z1044,Z1044⟩,⟨Z2044,(R Z6650 u64 64),Z2044,Z2044⟩,⟨(R (R Z2864 u24 24) u64 64),Z7543,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4094 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,(R Z5225 u87 87),Z1159,Z1159⟩,⟨Z2065,Z6734,Z2065,Z2065⟩,⟨Z2946,Z7593,Z2946,Z2946⟩⟩,⟨⟨(R Z192 u76 76),Z4608,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1395,(R Z5436 u90 90),Z1395,Z1395⟩,⟨(R u43 Z2251 43),(R Z6936 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3261,(R Z7829 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z492 78),Z4839,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5666,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z7152,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3585⟩,⟨⟨Z932,(R (R Z4979 u76 76) u90 90),Z932,Z932⟩,⟨Z1888,Z6320,Z1888,Z1888⟩,⟨Z2749,Z7440,Z2749,Z2749⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4366,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1244 88),Z5270,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z2096 u112 112),Z6783,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u107 Z3037 107),Z7693,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4741 u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1416,Z5473,Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R Z6988 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3352⟩,⟨⟨(R u16 Z584 16),Z4868,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5726 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z7199,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3641⟩,⟨⟨Z991,(R (R Z5002 u76 76) u93 93),Z991,Z991⟩,⟨Z1970,Z6426,Z1970,Z1970⟩,⟨(R Z2785 u126 126),Z7472,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z3996 u87 87)⟩⟩,⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨(R (R Z1301 u90 90) u93 93),Z5319,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2201,Z6833,Z2201,Z2201⟩,⟨(R u124 Z3098 124),Z7741,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z349 u87 87),Z4778,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1488 u30 30),(R Z5531 u87 87),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7024 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3434⟩,⟨⟨Z761,(R Z4927 u76 76),Z761,Z761⟩,⟨Z1784,Z5792,Z1784,Z1784⟩,⟨Z2651,Z7251,Z2651,Z2651⟩,Z3760⟩,⟨⟨Z1025,(R Z5029 u76 76),Z1025,Z1025⟩,⟨(R Z2021 u47 47),Z6550,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2830,Z7517,Z2830,Z2830⟩,(R (R Z4070 u76 76) u90 90)⟩⟩,⟨⟨⟨Z160,Z4556,Z160,Z160⟩,⟨(R Z1330 u30 30),(R Z5372 u93 93),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2230 107),Z6869,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7760,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u88 Z389 88),Z4812,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1583,(R Z5608 u90 90),Z1583,Z1583⟩,⟨(R u113 Z2511 113),(R Z7081 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4954 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1864,(R Z6072 u70 70),Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z7403,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5206 u126 126),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2049,(R Z6670 u64 64),Z2049,Z2049⟩,⟨(R u88 Z2873 88),(R Z7556 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4314 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,(R Z5237 u90 90),Z1163,Z1163⟩,⟨(R u48 Z2069 48),Z6745,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R Z2970 u60 60),Z7608,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4648,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1400,(R Z5443 u93 93),Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R (R Z6945 u64 64) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3297 124),(R Z7839 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4848,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 Z1652 94),Z5676,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2549 113),Z7160,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩,⟨⟨Z941,(R (R Z4983 u76 76) u90 90),Z941,Z941⟩,⟨(R u109 Z1918 109),Z6336,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2757,Z7445,Z2757,Z2757⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4376 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5276,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6791,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3045 107),Z7710,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z320,(R Z4745 u76 76),Z320,Z320⟩,⟨Z1424,Z5493,Z1424,Z1424⟩,⟨(R u109 Z2324 109),(R Z6995 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3359⟩,⟨⟨(R u45 Z637 45),Z4876,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1755,Z5761,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z7210,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3691⟩,⟨⟨Z998,(R (R Z5008 u76 76) u93 93),Z998,Z998⟩,⟨Z1990,Z6442,Z1990,Z1990⟩,⟨Z2796,Z7477,Z2796,Z2796⟩,(R Z4008 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1306 u93 93),(R Z5325 u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2206,Z6840,Z2206,Z2206⟩,⟨(R u124 Z3102 124),Z7745,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z353,(R Z4785 u87 87),Z353,Z353⟩,⟨(R (R u94 (R (R Z1567 u90 90) u93 93) 94) u126 126),(R (R Z5549 u87 87) u126 126),(R (R u94 (R (R Z1567 u90 90) u93 93) 94) u126 126),(R (R u94 (R (R Z1567 u90 90) u93 93) 94) u126 126)⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R Z7033 u64 64) u70 70),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,Z3488⟩,⟨⟨(R Z774 u80 80),(R Z4933 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u107 Z1819 107),Z5827,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2659 124),(R Z7256 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3764⟩,⟨⟨Z1029,(R Z5036 u76 76),Z1029,Z1029⟩,⟨Z2028,(R Z6566 u64 64),Z2028,Z2028⟩,⟨(R Z2837 u87 87),Z7524,(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R (R Z4078 u76 76) u93 93)⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨Z1365,Z5378,Z1365,Z1365⟩,⟨(R u107 Z2235 107),(R Z6873 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7765 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4816 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1587,(R Z5613 u90 90),Z1587,Z1587⟩,⟨(R u113 Z2516 113),Z7101,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4959 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R Z6086 u70 70),Z1873,Z1873⟩,⟨(R u113 Z2712 113),Z7408,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3825⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5210,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2053,(R Z6700 u64 64),Z2053,Z2053⟩,⟨(R u88 Z2881 88),(R Z7565 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z5246 u90 90),Z1167,Z1167⟩,⟨Z2079,Z6753,Z2079,Z2079⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7622 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4732 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1408,Z5453,Z1408,Z1408⟩,⟨(R u45 Z2311 45),(R Z6960 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3320,(R Z7847 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u107 Z556 107),(R Z4858 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u88 Z1660 88),Z5694,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2553 113),(R Z7169 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z960,(R (R (R Z4989 u76 76) u90 90) u126 126),Z960,Z960⟩,⟨(R u109 Z1931 109),(R Z6348 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,Z7449,Z2770,Z2770⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4408 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R Z1252 u87 87) 88),Z5288,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6798,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3089 124),Z7721,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z328,Z4768,Z328,Z328⟩,⟨(R Z1437 u60 60),(R (R Z5509 u87 87) u90 90),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2328 109),(R Z6999 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3378⟩,⟨⟨(R u109 Z657 109),Z4888,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1771,Z5768,Z1771,Z1771⟩,⟨(R u113 Z2613 113),(R Z7226 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3713⟩,⟨⟨Z1005,(R Z5015 u76 76),Z1005,Z1005⟩,⟨(R Z1994 u70 70),Z6496,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2809,Z7484,Z2809,Z2809⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4514 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,(R Z5339 u87 87),Z1315,Z1315⟩,⟨(R u43 Z2217 43),Z6845,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3115 45),Z7751,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z358 16),Z4789,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1575,(R Z5588 u90 90),Z1575,Z1575⟩,⟨(R u49 Z2495 49),Z7050,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3495⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (R Z4939 u76 76) u90 90),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨(R u124 Z2665 124),(R Z7286 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3794⟩,⟨⟨(R u88 Z1033 88),(R (R Z5045 u76 76) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2035,(R Z6628 u64 64),Z2035,Z2035⟩,⟨Z2841,Z7528,Z2841,Z2841⟩,(R Z4086 u76 76)⟩⟩,⟨⟨⟨Z174,Z4575,Z174,Z174⟩,⟨Z1383,(R (R Z5420 u87 87) u93 93),Z1383,Z1383⟩,⟨(R u107 Z2239 107),(R Z6882 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3237 u47 47),(R Z7807 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4826 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1591,(R Z5626 u90 90),Z1591,Z1591⟩,⟨(R u113 Z2521 113),Z7122,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3566⟩,⟨⟨Z904,(R Z4965 u76 76),Z904,Z904⟩,⟨Z1878,(R Z6166 u64 64),Z1878,Z1878⟩,⟨(R u113 Z2719 113),Z7415,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3842⟩,⟨⟨Z1105,Z5215,Z1105,Z1105⟩,⟨(R u48 Z2057 48),(R Z6712 u64 64),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u88 Z2886 88),Z7584,(R u88 Z2886 88),(R u88 Z2886 88)⟩,(R Z4200 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22892 ok22892)
