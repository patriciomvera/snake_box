import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s38133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 936830094138802196) (lf 57349)) (node (lf 101715631349911) (lf 1008913531800387648) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288703129) (lf 6862999530218191224862) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777875) (lf 950367282910494732) (lf 1777875) (lf 1777875))) (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 7674611236765148987428) (lf 79791760605869319544422404)) (node (lf 319523) (lf 139647641436176) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 7600959370658021179432) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 950367285326413872) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 801737498480230448) (lf 7527046280383705464964)) (node (lf 8560118009301034123428) (lf 123155503644696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 113262583201856) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 1044936277747367944) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 1144021518340046878) (lf 1204243) (lf 1204243)) (node (lf 133602945179827) (lf 819754091852234780) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 7600923351756606799930) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783927) (lf 1071957875780075532) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3260709) (lf 101166211137574) (lf 1335443)) (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 12819325107) (lf 9371783745845017919518) (lf 12819325107) (lf 12819325107)) (node (lf 5973385289) (lf 122606553661476) (lf 5973385289) (lf 5973385289))) (node (node (lf 110512261177481) (lf 3539285) (lf 101166076493860) (lf 110512261177481)) (node (lf 8412526040113757855906) (lf 7379562399781945344016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 116559775957036) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 14966784116) (lf 1925351) (lf 1925351))) (node (node (lf 711647915559436422) (lf 1144021517400522768) (lf 8781695110963702595632) (lf 711647915559436422)) (node (lf 1417261) (lf 7527136356769936703512) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 139652204838996) (lf 5167996939) (lf 5167996939)) (node (lf 7315693613) (lf 720657313635139596) (lf 7315693613) (lf 7315693613))) (node (node (lf 46731190509573) (lf 12214362166) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987297813) (lf 1144014369366392860) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 8265042170506912530496) (lf 6510223433) (lf 6510223433)) (node (lf 14093884494345342271550) (lf 7674593210272011567118) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 1044931881311469616) (lf 11074084997)) (node (lf 10478164980977407000588) (lf 864770297587531792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 94569274638376) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 14161281140) (lf 761939) (lf 761939))) (node (node (lf 13624254603) (lf 3539297) (lf 101166210711590) (lf 13624254603)) (node (lf 1035927981061849222) (lf 837753097467166744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 7822320301741961707564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 630578721870413832) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398537) (lf 548892) (lf 1044939579503476798) (lf 44533509398537)) (node (lf 11879686309) (lf 864777994168942620) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114947084) (lf 8265006135112823734324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976881) (lf 87970326413324) (lf 7449976881) (lf 7449976881))) (node (node (lf 954862087049461892) (lf 17046986878) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 954873077803057180) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 7822347338732888768584) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293443) (lf 882793497827508244) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 936856485370658884) (lf 10134610055)) (node (lf 8191210140627843072142) (lf 7822176171160722800656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866551) (lf 7527091329569755938856) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 1044951123167608870) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3178869) (lf 936849888971980842) (lf 42334217805837)) (node (lf 97318121824393) (lf 7822176175558769311768) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 102266795671606) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520417976457) (lf 139646432731164) (lf 936853183882985534) (lf 88520417976457)) (node (lf 97318390276241) (lf 1144006672784883740) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644899552838074382) (lf 7527136373262611120182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135256239390898) (lf 765688910251900940) (lf 135256239390898) (lf 135256239390898))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 7600815249972386922526) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1004399483054063624) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 828759098391920660) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 765702107344224292) (lf 77978150488493595035746308)) (node (lf 101715094446217) (lf 954873085252239432) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992488) (lf 8264952079822667284510) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777815) (lf 116007872921612) (lf 1777815) (lf 1777815))) (node (node (lf 92918464454791) (lf 3359055) (lf 828759099465662500) (lf 92918464454791)) (node (lf 1368227) (lf 7600869285471334072336) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 7822338313941447966760) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 116010826219570) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3539327) (lf 1044936280431722544) (lf 1171471)) (node (lf 8560118009301034107016) (lf 9371756720948718764056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 112163608428616) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 8781505937789120135176) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 900812289282998307) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 918833285130780700) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 7527172404258653405242) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716105818216) (lf 8560226075896518934540) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 872488965) (lf 3211559) (lf 801734202898137130) (lf 872488965)) (node (lf 3959676955) (lf 7084234350616960499728) (lf 3959676955) (lf 3959676955)) (node (lf 12550824091) (lf 7822284265248361283614) (lf 12550824091) (lf 12550824091)) (node (lf 794713) (lf 122607358967856) (lf 794713) (lf 794713))) (node (node (lf 7379454313395251101828) (lf 3490135) (lf 8560226089090658467876) (lf 7379454313395251101828)) (node (lf 1368103) (lf 9371810759746200797200) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7822230229749414133804) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 116012436258896) (lf 1990891) (lf 1990891))) (node (node (lf 927828394321764486) (lf 810731500307120152) (lf 855785096216035378) (lf 927828394321764486)) (node (lf 24741897609229) (lf 9371810764144247308312) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 7379517383576880857140) (lf 15772278987) (lf 15772278987)) (node (lf 8523735147) (lf 7231790286609372577804) (lf 8523735147) (lf 8523735147))) (node (node (lf 83418980840616371656237060) (lf 13087752250) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1387172460461588500) (lf 927843783054671900) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 101553310987325458780586000) (lf 8265060184905422045248) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718399) (lf 8560081961807954444302) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 101167016443954) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 1143993478645252112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 105564391079976) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 950356289404665892) (lf 680011) (lf 680011))) (node (node (lf 11476885643) (lf 3309923) (lf 936839989206581286) (lf 11476885643)) (node (lf 57727112241189) (lf 927825091356753944) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 828743704423596040) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750792) (lf 107214597963804) (lf 107764488437828) (lf 10035389090457605750792)) (node (lf 792728653582860428) (lf 954849988058529820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 9371846808334429126708) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 738667311950757900) (lf 7315726417) (lf 7315726417))) (node (node (lf 2080579607) (lf 900827139937992756) (lf 2080579607) (lf 2080579607)) (node (lf 65424633258023) (lf 954875276826345500) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 9371900862525073948744) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 1071944682177413140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 1071971071261786192) (lf 13356032135)) (node (lf 123705863954585) (lf 6641602564839673528336) (lf 123705863954585) (lf 123705863954585)) (node (lf 1144019871287689398) (lf 7084387486198430908456) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510321693) (lf 116010826154026) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000834017453136398098442) (lf 3375481) (lf 101166479212586) (lf 81000834017453136398098442)) (node (lf 128104447402121) (lf 6715389545532692463640) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 116560447045686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 828755799051681800) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817677) (lf 13087522846) (lf 107759925035076) (lf 114909770817677)) (node (lf 97318323159184) (lf 1008900880973791260) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858267791) (lf 9371810780636921724982) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564533) (lf 7674638245168773726220) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 1144016570873266234) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 6862963501421172195358) (lf 135802505322663) (lf 135802505322663)) (node (lf 972894631594852500) (lf 1004417075240370184) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3408145) (lf 828760197903564820) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 855774099891798052) (lf 1335429)) (node (lf 119307817394313) (lf 1008918473160097827) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 7379517371482252951582) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 950349691261059092) (lf 2023647) (lf 2023647))) (node (node (lf 110512261111943) (lf 3490127) (lf 792723702155706404) (lf 110512261111943)) (node (lf 88253503491431971867082756) (lf 7527091316375616405520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953460897) (lf 9371900844932887904296) (lf 12953460897) (lf 12953460897)) (node (lf 1013431976446263456) (lf 116010422992946) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9961593089371192508422) (lf 13087408144) (lf 855780693471903792) (lf 9961593089371192508422)) (node (lf 10994736873683535806474) (lf 9371765728147973521432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769540) (lf 113263388508236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 8781587002582412951560) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 8929061901273753084066) (lf 1144013269854748700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412305) (lf 8265060181606887161914) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523833459) (lf 76973599457292) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1044928582776586282) (lf 1409392645)) (node (lf 12550627475) (lf 9371630615761105649680) (lf 12550627475) (lf 12550627475)) (node (lf 12550840493) (lf 7600959365160463040542) (lf 12550840493) (lf 12550840493)) (node (lf 729113) (lf 14966784160) (lf 729113) (lf 729113))) (node (node (lf 1006739467) (lf 3539291) (lf 6494019617145101828134) (lf 1006739467)) (node (lf 88859811120682653817520134) (lf 9371846788543219826704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 7822239236948668891180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1071984268823871592) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854093) (lf 918841536568459288) (lf 1071957878330212402) (lf 26939175854093)) (node (lf 59926672416805) (lf 8265060162915189489688) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 7379535397975390371892) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 765699906978791436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516071190661) (lf 13691805772) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170917) (lf 900825483422728220) (lf 12148170917) (lf 12148170917)) (node (lf 123709085573321) (lf 9371873836529263165504) (lf 123709085573321) (lf 123709085573321)) (node (lf 1843393) (lf 101164600164366) (lf 1843393) (lf 1843393)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 104465953980478) (lf 7231862348606289805445)) (node (lf 88521357615247) (lf 6862900443329807499280) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 123156577386536) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 116010826104868) (lf 614427) (lf 614427))) (node (node (lf 15944059559947) (lf 3309933) (lf 7231916403891613597738) (lf 15944059559947)) (node (lf 26940786647049) (lf 86871619387416) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528711) (lf 102266661453876) (lf 4899528711) (lf 4899528711)) (node (lf 1892455) (lf 747685508200841224) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 109962102112284) (lf 114361558270032) (lf 97316511015053)) (node (lf 35737416605713) (lf 810740295393411100) (lf 35737416605713) (lf 35737416605713)) (node (lf 114362968260748) (lf 8265096207105371308084) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657385143260479568) (lf 747674511205515276) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3691175955) (lf 878307492667850806) (lf 3691175955) (lf 3691175955)) (node (lf 11437512780695877238806) (lf 1008919572671741980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990867) (lf 9371954912317672259668) (lf 1990867) (lf 1990867)) (node (lf 3227913) (lf 828752501322055700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 130852622024812) (lf 13745036271621)) (node (lf 106113677861009) (lf 98965710602256) (lf 106113677861009) (lf 106113677861009)) (node (lf 1144019321196298398) (lf 9371783751342576058408) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 794719) (lf 1044951123436044330) (lf 794719) (lf 794719))) (node (node (lf 112709673787531) (lf 3473785) (lf 936842188229836842) (lf 112709673787531)) (node (lf 101716168319113) (lf 98966247473176) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 109963645616186) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 860233) (lf 7674638242969750470664) (lf 860233) (lf 860233))) (node (node (lf 114910844559497) (lf 864777994168983582) (lf 1071984262045859944) (lf 114910844559497)) (node (lf 1466419) (lf 12482723868) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 9371864823832450269238) (lf 131405532717199) (lf 131405532717199)) (node (lf 974963) (lf 792710508016173068) (lf 974963) (lf 974963))) (node (node (lf 1261056275853262868) (lf 900827140743299136) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 950340894631034892) (lf 729111) (lf 729111)) (node (lf 3522833) (lf 882806691967041556) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 90170691780644) (lf 1335431)) (node (lf 7969822190145161576596) (lf 1008919579315667022) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751532957909034) (lf 7084387480700872769566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023575) (lf 116010825973780) (lf 2023575) (lf 2023575))) (node (node (lf 110511187370117) (lf 3391829) (lf 855785095276511268) (lf 110511187370117)) (node (lf 88255274414894044026257412) (lf 7379535378184181071888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953526449) (lf 105564659515436) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 127558315606120) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431687) (lf 900827137522073616) (lf 936845486764720176) (lf 113809185431687)) (node (lf 1053944578930204834) (lf 7600896311467144855576) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769480) (lf 116562057658446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130857655943338) (lf 720654015100207116) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004497941) (lf 12080021539) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 918834384642424860) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 9371954898024021098554) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089087) (lf 936836692953399310) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 101166882226224) (lf 4630683653)) (node (lf 1279038238836817932) (lf 9663905808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581237) (lf 8265069173412979130398) (lf 1581237) (lf 1581237)) (node (lf 15101272265) (lf 127558315409512) (lf 15101272265) (lf 15101272265))) (node (node (lf 5033517067) (lf 3440993) (lf 792724801130463270) (lf 5033517067)) (node (lf 819747502366670982) (lf 756688302966538264) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377215173) (lf 7527109346167288709164) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 6272523563778688778248) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398543) (lf 107212987154460) (lf 882803390747803698) (lf 44533509398543)) (node (lf 97318390292621) (lf 10603446300) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663182) (lf 882793497290637324) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 810731505810817156) (lf 14228676692) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622741) (lf 1008911876090232860) (lf 12416622741) (lf 12416622741)) (node (lf 114912724066449) (lf 7600977402648716738632) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 765699907515662356) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 12349341804) (lf 2617368583)) (node (lf 105014032031887) (lf 7600770206279531741200) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691405495) (lf 7527082322370501181480) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827019) (lf 122606553235492) (lf 1827019) (lf 1827019))) (node (node (lf 24740957921293) (lf 3441009) (lf 828760199379959850) (lf 24740957921293)) (node (lf 97318121824421) (lf 9371657641756916432920) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 113261777895476) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 855771899257929736) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059465) (lf 116559171977244) (lf 130854232637548) (lf 114908697059465)) (node (lf 4362477609) (lf 900812289282998300) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465414) (lf 7527109351664846848054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657384043480219696) (lf 7231889365801174908940) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671562903) (lf 918841538581725238) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957911) (lf 1144037459110920220) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 116009215262728) (lf 64327135043605) (lf 64327135043605)) (node (lf 3195149) (lf 6494019607249497178132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 6494019616045590200356) (lf 40134926082057)) (node (lf 1008911880453079192) (lf 109960827043856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926223028272) (lf 7822284270745919422504) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 116009886187562) (lf 1843423) (lf 1843423))) (node (node (lf 112711552868493) (lf 3219847) (lf 7010564485504485965872) (lf 112711552868493)) (node (lf 128105521225897) (lf 109961363914776) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485861384) (lf 123157785346106) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 7674647250169005228040) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674638247921714299016) (lf 954870333990141982) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031301390908245950482) (lf 13825064988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297806) (lf 9371900852629469298742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800631) (lf 882806691430170636) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929301) (lf 927847081589628992) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107974313) (lf 112160789856286) (lf 101717107974313) (lf 101717107974313)) (node (lf 974919) (lf 950352989259120652) (lf 974919) (lf 974919)) (node (lf 3408153) (lf 8560145015501272629268) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 1044916485195890708) (lf 90117)) (node (lf 88520954912905) (lf 1144019869408149568) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973658265) (lf 7084360459103108497438) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827033) (lf 950373879980359692) (lf 1827033) (lf 1827033))) (node (node (lf 79791760605869320014209030) (lf 3440973) (lf 765702103854563364) (lf 79791760605869320014209030)) (node (lf 352291) (lf 6862999522521609830416) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 7822320299542938452008) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 1044957720908464176) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401546) (lf 3441023) (lf 855785096081817648) (lf 918828891648401546)) (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 116561118134336) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 101164197445640) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422724115) (lf 13087604776) (lf 3422724115) (lf 3422724115)) (node (lf 102816485367955) (lf 837768490630152220) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 7822284280641524072506) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 101164465946636) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1044926383753330726) (lf 1597587)) (node (lf 2080612379) (lf 684626310076760080) (lf 2080612379) (lf 2080612379)) (node (lf 12819325099) (lf 7379562407478526738462) (lf 12819325099) (lf 12819325099)) (node (lf 729173) (lf 122606687879206) (lf 729173) (lf 729173))) (node (node (lf 110512261243017) (lf 3359063) (lf 101166076559396) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 7527136352371890192400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 123156845821996) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 950373883738456132) (lf 1990887) (lf 1990887))) (node (node (lf 7600770206283894702214) (lf 107212584484888) (lf 1044931878358679600) (lf 7600770206283894702214)) (node (lf 26941055131685) (lf 7600923333064909127704) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 139653010145376) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 6272559594774731063308) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 864793387331960860) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53331750363153) (lf 9371846814931498893376) (lf 53331750363153) (lf 53331750363153)) (node (lf 115457101795695841518534718) (lf 828755799454334990) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 96767761547312) (lf 13221568645)) (node (lf 1279072873654419468) (lf 900799095143366672) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356244535) (lf 98967321215016) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 14966587508) (lf 761931) (lf 761931))) (node (node (lf 10403045515) (lf 3162467) (lf 1071957877524906022) (lf 10403045515)) (node (lf 1384489) (lf 864774695634042904) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 8265042159511796252716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 720654014831771656) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035244958226898321416) (lf 1597468) (lf 104465953554494) (lf 10035244958226898321416)) (node (lf 97318390243469) (lf 900806791724777500) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 9371810779537410097204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944145) (lf 6272631652368769122316) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087250813060) (lf 17047249022) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307680295) (lf 1008916274136809500) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322190992) (lf 8265069196502723313736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 936836693356052500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 1044942876427747396) (lf 11208351879)) (node (lf 8191210140077751713934) (lf 8264898028930557345808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 7600878305864728363048) (lf 140200551866527) (lf 140200551866527)) (node (lf 122059885199514) (lf 116009617686566) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 1044936280029069354) (lf 80999653353768227677749252)) (node (lf 128104984289447) (lf 8264898033328603856920) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453701) (lf 105565330604086) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 828753600028393480) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316510998665) (lf 139648916504604) (lf 1044939574940074046) (lf 97316510998665)) (node (lf 106114751733905) (lf 11543085084) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405666967755) (lf 7600923349557583544374) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679253) (lf 6567833600744187363340) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546503) (lf 878307492936286266) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 8264898036627138740254) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761551708356) (lf 116010825875464) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293455) (lf 7674638249566820237332) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 792723705108496420) (lf 1106053)) (node (lf 119307280490633) (lf 1008916280780783688) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 9371756724247253647390) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728711) (lf 950352989393338382) (lf 1728711) (lf 1728711))) (node (node (lf 110510650499207) (lf 3408207) (lf 7231916400593078714404) (lf 110510650499207)) (node (lf 1400995) (lf 9371756716550672252944) (lf 1400995) (lf 1400995)) (node (lf 12953526449) (lf 8265060171711282511912) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 122607895986226) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 43431850270731) (lf 878285499884830736) (lf 101166881800240) (lf 43431850270731)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 116561655005256) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 7674728314962298044424) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 900812289283219496) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 927840484519739420) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465225) (lf 7600959380553625829434) (lf 5436465225) (lf 5436465225)) (node (lf 206716105818200) (lf 936825695555420172) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 101166479573034) (lf 1409359877)) (node (lf 10671579283) (lf 7526956208386795044880) (lf 10671579283) (lf 10671579283)) (node (lf 12550758555) (lf 8265006123018195828766) (lf 12550758555) (lf 12550758555)) (node (lf 6510288921) (lf 122607493185586) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 936838889694953508) (lf 7379454317793767399558)) (node (lf 10846928731713944436742) (lf 7527172381168909221904) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 55530505183301) (lf 8264952087519248678956) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925315) (lf 1071972723750453328) (lf 1925315) (lf 1925315))) (node (node (lf 927828394254614662) (lf 878301993096364056) (lf 882806693980307506) (lf 927828394254614662)) (node (lf 59926403964965) (lf 7527172385566955733016) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 8264961099116549947444) (lf 13893197963) (lf 13893197963)) (node (lf 7449960527) (lf 666609717912698892) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622771) (lf 954865381221548060) (lf 12416622771) (lf 12416622771)) (node (lf 114912858317001) (lf 9371864829330008408128) (lf 114912858317001) (lf 114912858317001)) (node (lf 1148553160883421374) (lf 792711606990929934) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 855781796473192498) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 86871082516496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 109962437656616) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 1004399484933111844) (lf 1007699) (lf 1007699))) (node (node (lf 13624500363) (lf 3342691) (lf 8781587019075087368230) (lf 13624500363)) (node (lf 26940786663433) (lf 954846689523630104) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 9371900847131911159852) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605734408) (lf 102265520603164) (lf 107764488503364) (lf 10035389090457605734408)) (node (lf 1450033) (lf 1008893184392282140) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 7822338320538517733428) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726385) (lf 6272640659568023879692) (lf 7315726385) (lf 7315726385))) (node (node (lf 1677910023) (lf 1144013269854748707) (lf 1677910023) (lf 1677910023)) (node (lf 11437260579116744491030) (lf 1008918473160097820) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 696403) (lf 8265069198701746569292) (lf 696403) (lf 696403)) (node (lf 3547567) (lf 87970863284244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 127554087125096) (lf 7305658333200028598407)) (node (lf 106113677910161) (lf 6715389541134645952528) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371810785588751548574) (lf 7379535391378320605224) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6241820749) (lf 950363986388828202) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017453136196747268) (lf 3408249) (lf 7674728333653995716650) (lf 81000834017453136196747268)) (node (lf 101716705222821) (lf 6862963498122637312024) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559501) (lf 810737553727979550) (lf 1044949470007853136) (lf 114910844559501)) (node (lf 105564995944592) (lf 1144008871808172060) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967695) (lf 7527172402059630149686) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852433461) (lf 8560081960708442816524) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 900825483422728227) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 7822194193255813709854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112082825364) (lf 1044957718224109576) (lf 117112082825364) (lf 117112082825364)) (node (lf 3440913) (lf 7674647256766074994708) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 882795697656070180) (lf 1597573)) (node (lf 119309428072601) (lf 1008918473160097859) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576115755) (lf 7527091324072197799966) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 1004392886789505044) (lf 1826967) (lf 1826967))) (node (node (lf 84122371432581) (lf 3539279) (lf 828760198977306660) (lf 84122371432581)) (node (lf 88255274414894044227608610) (lf 8264961079325340647440) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581233) (lf 98967589650476) (lf 1581233) (lf 1581233)) (node (lf 876647) (lf 116011631575108) (lf 876647) (lf 876647))) (node (node (lf 87420906365067) (lf 878301992559493136) (lf 855780694008774704) (lf 87420906365067)) (node (lf 90068884532266470469812234) (lf 7084387477402337886232) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7969930299079227113608) (lf 116561923440716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 936823497069035528) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944596496403) (lf 13087637548) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 837769590141796380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465169) (lf 9371864826031473524794) (lf 5436465169) (lf 5436465169)) (node (lf 8523833451) (lf 738678309348737038) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 93469226663978) (lf 2483134469)) (node (lf 12550627467) (lf 711647907975233552) (lf 12550627467) (lf 12550627467)) (node (lf 1532085) (lf 8265042151815214858270) (lf 1532085) (lf 1532085)) (node (lf 15101272277) (lf 116011631378500) (lf 15101272277) (lf 15101272277))) (node (node (lf 2885787659) (lf 3318163) (lf 828755801064947750) (lf 2885787659)) (node (lf 100616656707719) (lf 9371864802941729341456) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747322053) (lf 8264961094718503436332) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 14160920684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 1008913529116033048) (lf 101167016083506) (lf 44531361898509)) (node (lf 59926672416781) (lf 9371864807339775852568) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 7600896326860307644468) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983758) (lf 792721504743063564) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108257235077) (lf 13826023502) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170901) (lf 918839882200645660) (lf 12148170901) (lf 12148170901)) (node (lf 114912858284177) (lf 8265096213702441074752) (lf 114912858284177) (lf 114912858284177)) (node (lf 17047486656) (lf 8560226076996030562318) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 1105927) (lf 3522871) (lf 107764488863812) (lf 1105927)) (node (lf 105014166282395) (lf 7084261372214724771856) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 139649252048936) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 122607895871524) (lf 1007643) (lf 1007643))) (node (node (lf 24740957888523) (lf 3342701) (lf 8560081977201117233194) (lf 24740957888523)) (node (lf 57727649128485) (lf 6862900447727854010392) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 105565196386356) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 765699906710355976) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059469) (lf 109964249595932) (lf 127555697737832) (lf 114908697059469)) (node (lf 4362477613) (lf 819747494782369820) (lf 4362477613) (lf 4362477613)) (node (lf 112713499443340) (lf 9371900851529957670964) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657385143260479536) (lf 6494019602851450667020) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 2080563207) (lf 900819985864507427) (lf 2080563207) (lf 2080563207)) (node (lf 11437512784544503480342) (lf 1144027563506122780) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728659) (lf 116009886015530) (lf 1728659) (lf 1728659)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 10738368620) (lf 22541666230281)) (node (lf 123705863905425) (lf 100065222246416) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 7379562412976084877352) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 116009886122026) (lf 778319) (lf 778319))) (node (node (lf 112711552835723) (lf 3506553) (lf 1044928579286925354) (lf 112711552835723)) (node (lf 128105521160357) (lf 100065759117336) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 112162668904506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 860201) (lf 792708308456046600) (lf 860201) (lf 860201))) (node (node (lf 114910844690577) (lf 864780749256523806) (lf 127551134335080) (lf 114910844690577)) (node (lf 32439284441139) (lf 12885426204) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 7822347328837284118582) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040503) (lf 828760197366693900) (lf 1040503) (lf 1040503))) (node (node (lf 10330573011789929414664) (lf 918839888039215168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 102265185058846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 116009215295500) (lf 680007) (lf 680007)) (node (lf 3277077) (lf 936849887495585812) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 90170691846180) (lf 1597575)) (node (lf 7969822186296669536392) (lf 1008922877850550356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104751532957909018) (lf 7379535385880762466334) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002143725928598) (lf 950367283447365652) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110512261111941) (lf 3424597) (lf 882806693040783396) (lf 110512261111941)) (node (lf 99517413531813) (lf 7527109330774125920272) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 14161477740) (lf 1990885) (lf 1990885))) (node (node (lf 113810124972175) (lf 918841536031588368) (lf 8781587024572645507120) (lf 113810124972175)) (node (lf 1053936882281627786) (lf 8264979098121896673304) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 123159127523406) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742797) (lf 6493893502061884063756) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190542357) (lf 12080144436) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 927841584031383580) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 7527172407557188288576) (lf 6510223437) (lf 6510223437)) (node (lf 14093884496544902529118) (lf 1044923084010487822) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 855780696961564720) (lf 4630814725)) (node (lf 10478164980977407000588) (lf 810727101253779472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581229) (lf 9371873817837565493278) (lf 1581229) (lf 1581229)) (node (lf 15101272217) (lf 14161281132) (lf 15101272217) (lf 15101272217))) (node (node (lf 9597722763) (lf 3473761) (lf 828760199111524390) (lf 9597722763)) (node (lf 1035927981128999074) (lf 10200776728) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111478853765) (lf 7822257251347178405932) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 6493884492663606050824) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 92369915805724) (lf 936846586813218866) (lf 26939175837705)) (node (lf 11611234469) (lf 810734797835190300) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 7527136372163099492404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017630414) (lf 936836692819181580) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 954846693886673028) (lf 15033172003) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973625493) (lf 1144019866924613660) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 7822338331533634011208) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 792721505279934484) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3244351) (lf 12349341812) (lf 9597689991)) (node (lf 8191075032088930599054) (lf 9371657637358869921808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405471) (lf 7822230227550390878248) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 116009483534372) (lf 1826971) (lf 1826971))) (node (node (lf 42333143965709) (lf 3457393) (lf 801734199408476202) (lf 42333143965709)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 116560312827956) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 936836692550746120) (lf 16040927463) (lf 16040927463))) (node (node (lf 97317584773263) (lf 116561319460892) (lf 12348981356) (lf 97317584773263)) (node (lf 3288670225) (lf 918826688060915740) (lf 3288670225) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 8264979114614571089974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 8560054939110678544396) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 1008913531129298998) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 92369580261406) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 122606285029384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3244301) (lf 828755799856988180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79790579942186610048679940) (lf 3408201) (lf 6567806592340562624548) (lf 79790579942186610048679940)) (node (lf 1008911880453079184) (lf 113259361976336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028272) (lf 8265006128515753967656) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 950357389721616432) (lf 1827023) (lf 1827023))) (node (node (lf 112711552835717) (lf 3416479) (lf 7674647272159237783600) (lf 112711552835717)) (node (lf 128104984289417) (lf 112160387203096) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 139650460008506) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 801715507710803976) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252850316) (lf 1144001175226703902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 92487031319405306755432466) (lf 14227767324) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125265038) (lf 9371954895824997842998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114783987) (lf 936849886958714892) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122774184073) (lf 954868679756480547) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 116558836432926) (lf 101717107974297) (lf 101717107974297)) (node (lf 581655) (lf 950356287794053132) (lf 581655) (lf 581655)) (node (lf 3424537) (lf 882786898073387028) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 81371645968404) (lf 90119)) (node (lf 101715631349909) (lf 1144021520621748288) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288604825) (lf 7379508364282998194206) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777863) (lf 1044951121422778380) (lf 1777863) (lf 1777863))) (node (node (lf 79791760605869320014209028) (lf 3457357) (lf 765702104391434276) (lf 79791760605869320014209028)) (node (lf 417827) (lf 7084360451406527102992) (lf 417827) (lf 417827)) (node (lf 106115691389105) (lf 8265042157312772997160) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 116010288775216) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891447050372) (lf 3473791) (lf 882806693846089776) (lf 918828891447050372)) (node (lf 8560118005452542083208) (lf 6862999526919656341528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541313192) (lf 101164197511176) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10134659219) (lf 864783498371137576) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 864790088797028380) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465229) (lf 8265006138411358617658) (lf 5436465229) (lf 5436465229)) (node (lf 1144050111280365750) (lf 7674728317161321299980) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 91270203408422) (lf 7158066364012550996100)) (node (lf 1946378251) (lf 83572547584016) (lf 1946378251) (lf 1946378251)) (node (lf 12819325083) (lf 7527136360068471586846) (lf 12819325083) (lf 12819325083)) (node (lf 5973385241) (lf 116009886548010) (lf 5973385241) (lf 5973385241))) (node (node (lf 6198790635083801870468) (lf 3408215) (lf 7674701308757696561188) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 7600923328666862616592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 139649520484396) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 116011630952516) (lf 1892547) (lf 1892547))) (node (node (lf 927820697673220230) (lf 13087473688) (lf 1071953475720282160) (lf 927820697673220230)) (node (lf 26941055131661) (lf 7822284261949826400280) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 6863008549512073887796) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 6493920523659648335884) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83418980840614172431630340) (lf 12482723875) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1387172460461703204) (lf 900822184887795740) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5436416017) (lf 7600977398250670227520) (lf 5436416017) (lf 5436416017)) (node (lf 17114783983) (lf 7674611224670521081870) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 1071953479075741744) (lf 10000375941)) (node (lf 1302559) (lf 927820693310242832) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 100066832859176) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 950352990869733412) (lf 1007709) (lf 1007709))) (node (node (lf 11476787339) (lf 3195235) (lf 101166210777126) (lf 11476787339)) (node (lf 26940786663461) (lf 900803493189877784) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 9371846803936382615596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 6493893499862860808200) (lf 7852564549) (lf 7852564549))) (node (node (lf 82209907429028706310520840) (lf 98966985670684) (lf 104465953620030) (lf 82209907429028706310520840)) (node (lf 11879686285) (lf 918821190502694940) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 7600959377255090946100) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 6493992581253686394892) (lf 7449944113) (lf 7449944113))) (node (node (lf 1237015) (lf 878301994975412276) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 1144024264971190300) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008921229322158224) (lf 9371873840927309676616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326211) (lf 1044923084413141012) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 107762877825092) (lf 13355835527)) (node (lf 88521357598865) (lf 9371702673355143708688) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551833759) (lf 8264961092519480180776) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 950356289807319082) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000833945388945089052676) (lf 3309941) (lf 101166479147050) (lf 81000833945388945089052676)) (node (lf 101716168335497) (lf 94568200896536) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 7674593206973476683784) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697043081) (lf 139646432993308) (lf 8560226106682844512324) (lf 114908697043081)) (node (lf 864788446778294416) (lf 837764092583575580) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858300559) (lf 7822284278442500816950) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679221) (lf 828759097855049740) (lf 7852679221) (lf 7852679221))) (node (node (lf 12282224791) (lf 927843788759089210) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 9371702681051725103134) (lf 105015642841239) (lf 105015642841239)) (node (lf 972894631594852500) (lf 122607895642120) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 792714905525813268) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 801730904363253796) (lf 1138821)) (node (lf 119309428007061) (lf 1144024267454660680) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495894168) (lf 6863008537417445982238) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023635) (lf 116009215361044) (lf 2023635) (lf 2023635))) (node (node (lf 92919001325703) (lf 3440975) (lf 7674638258362913259556) (lf 92919001325703)) (node (lf 1466531) (lf 6863008529720864587792) (lf 1466531) (lf 1466531)) (node (lf 12953526433) (lf 9371864816135868874792) (lf 12953526433) (lf 12953526433)) (node (lf 15101272225) (lf 950367285460631602) (lf 15101272225) (lf 15101272225))) (node (node (lf 43432789811215) (lf 107212047613968) (lf 101166881865776) (lf 43432789811215)) (node (lf 10994520700901422022666) (lf 7379517368183718068248) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8560226073697495678984) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 11543085091) (lf 12013756563) (lf 12013756563)) (node (lf 133603213598867) (lf 954862082686615580) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523123217) (lf 9371846811632964010042) (lf 44535523123217) (lf 44535523123217)) (node (lf 206716105719896) (lf 1044912086612508684) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 882798996190953514) (lf 2483101701)) (node (lf 10671579275) (lf 7822104113566684741648) (lf 10671579275) (lf 10671579275)) (node (lf 855786745484361882) (lf 9371810767442782191646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 729161) (lf 12349341779) (lf 729161) (lf 729161))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 936838890231824420) (lf 7379454317793767399556)) (node (lf 10847144912192706764834) (lf 7822320286348798918672) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681079912863791333380) (lf 6863008545114027376684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 127557509677160) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 864780748853870616) (lf 936849889508851762) (lf 1187857)) (node (lf 59926403964941) (lf 7822320290746845429784) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 9371765743541136310324) (lf 15772246155) (lf 15772246155)) (node (lf 8523735119) (lf 738678309214519308) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 1008908577555300380) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573325) (lf 7822347334334842257472) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089185) (lf 828760197500911630) (lf 2089185) (lf 2089185)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 97867273175090) (lf 13221666949)) (node (lf 10551960982613777367054) (lf 6641539514444890226704) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 113260972589096) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 950357388916310052) (lf 679963) (lf 679963))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 6567833617236861780010) (lf 7453250302387237781643)) (node (lf 57727649128487) (lf 1008889885857382424) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 9371954890327439704108) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 666607518889443336) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 105564055535644) (lf 1044949475108126800) (lf 79724190736521)) (node (lf 35737416605737) (lf 1144001175226662940) (lf 35737416605737) (lf 35737416605737)) (node (lf 114362968260804) (lf 9371864822732938641460) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315529777) (lf 6494001588452941152268) (lf 7315529777) (lf 7315529777))) (node (node (lf 3691192343) (lf 1144021519816441908) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578662) (lf 1144026463994478620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745107) (lf 9371900864724097204300) (lf 1745107) (lf 1745107)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1071984265401319528) (lf 1122313)) (node (lf 123705863954577) (lf 6862963493724590800912) (lf 123705863954577) (lf 123705863954577)) (node (lf 1144019871287689374) (lf 7822257249148155150376) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241820701) (lf 950367284923760682) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 882798992701292586) (lf 81000834017453136398098436)) (node (lf 97318121808009) (lf 7822194189957278826520) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 139650191573046) (lf 57729259970569) (lf 57729259970569)) (node (lf 860263) (lf 765686710691774472) (lf 860263) (lf 860263))) (node (node (lf 97317584773257) (lf 819744752982736926) (lf 8781695128555888640080) (lf 97317584773257)) (node (lf 105564995911824) (lf 12080021532) (lf 105564995911824) (lf 105564995911824)) (node (lf 131405532717255) (lf 9371846809433940754486) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724904574675183108148) (lf 792710507479302156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1261021641035644936) (lf 900825489529700416) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925158) (lf 9371720695450234617886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 116007604420616) (lf 729159) (lf 729159)) (node (lf 3457297) (lf 801722104780570644) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 936838893184614436) (lf 1138823)) (node (lf 6789122479188201341064) (lf 1008918479804039244) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67623924949035) (lf 7600878300367170224158) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023623) (lf 950352989795991572) (lf 2023623) (lf 2023623))) (node (node (lf 92918464454789) (lf 3342673) (lf 7674647265562168016932) (lf 92918464454789)) (node (lf 88255274378863047984037892) (lf 9371765723749927010320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581217) (lf 100067101294636) (lf 1581217) (lf 1581217)) (node (lf 106994141370981130044981282) (lf 127555697705043) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431691) (lf 864780748316999696) (lf 882802291236175920) (lf 113809185431691)) (node (lf 129204227498123) (lf 7379535382582227583000) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560226109437932765320) (lf 123158993305676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 1044909887589253128) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509587) (lf 878300894926897196) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929061900174174208146) (lf 864791188308672540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395977) (lf 9371873833230728282170) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523833403) (lf 792721504877281294) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 93469226729514) (lf 4630618117)) (node (lf 837756402512576650) (lf 756683904920027152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1532077) (lf 9371846796239801221150) (lf 1532077) (lf 1532077)) (node (lf 14564368585) (lf 116012436684880) (lf 14564368585) (lf 14564368585))) (node (node (lf 2885804043) (lf 3375457) (lf 765703203366191142) (lf 2885804043)) (node (lf 127005875314855) (lf 9371873810140984098832) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 9371765739143089799212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 5239505895649074839560) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854089) (lf 1144021517937393688) (lf 7674701316454277955634) (lf 26939175854089)) (node (lf 59926403915789) (lf 8265096191712208519192) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8264979113515059462196) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663206) (lf 801728703997820940) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136316053) (lf 14227767331) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 927847081589604380) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573265) (lf 9371900858127027437632) (lf 123709085573265) (lf 123709085573265)) (node (lf 3162371) (lf 8781587005880947834894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 114361558630480) (lf 1006706695)) (node (lf 105014166282383) (lf 7379409277394614468624) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672799) (lf 7084360464600666636328) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 1044957720103157796) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143932939) (lf 3285391) (lf 792727000153718826) (lf 42333143932939)) (node (lf 57727112224777) (lf 7084261376612771282968) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 109963242962996) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 792721504474628104) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417992841) (lf 112161125400604) (lf 1071984267011932264) (lf 88520417992841)) (node (lf 3288702993) (lf 837761893560287260) (lf 3288702993) (lf 3288702993)) (node (lf 114362968211596) (lf 7084387493895012302902) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657385143260282928) (lf 6567806579146423091212) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3691241495) (lf 900819985864613942) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091763) (lf 1008922871206674460) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 950336496316022792) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 738671709997269012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 828753601907441700) (lf 40133852274697)) (node (lf 123708011454617) (lf 102264245534736) (lf 123708011454617) (lf 123708011454617)) (node (lf 175926223028272) (lf 7527136365566029725736) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 122606955888682) (lf 1040479) (lf 1040479))) (node (node (lf 95117487743109) (lf 3539321) (lf 93466273873962) (lf 95117487743109)) (node (lf 128104447385737) (lf 102264782405656) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 113262180548666) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047028777) (lf 8781442887394336833544) (lf 7047028777) (lf 7047028777))) (node (node (lf 6493974569610265067656) (lf 864777994370547742) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 63225610018867) (lf 13422362652) (lf 63225610018867) (lf 63225610018867)) (node (lf 8781650092566125297862) (lf 9371873831031705026614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974951) (lf 801717706734059532) (lf 974951) (lf 974951))) (node (node (lf 1261056275853262856) (lf 927847081589604387) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 950349690724188172) (lf 679959) (lf 679959)) (node (lf 3293461) (lf 101165002752020) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 765703206855852070) (lf 1204363)) (node (lf 7969822190145161576584) (lf 1144030864524427348) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751532957843482) (lf 7527109338470707314718) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777753) (lf 116008409726996) (lf 1777753) (lf 1777753))) (node (node (lf 92919001391241) (lf 3473749) (lf 936849888569327652) (lf 92919001391241)) (node (lf 95119098552453) (lf 7600896307069098344464) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 112161729380396) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 14966784108) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 1008913528579162128) (lf 936845487301591088) (lf 113810124955787)) (node (lf 8633913990596238000266) (lf 9371783742546483036184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 139651802185806) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 7674485122781442850828) (lf 7315742765) (lf 7315742765))) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 954863182198259740) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 7600959383852160712768) (lf 53331750395921) (lf 53331750395921)) (node (lf 14093884496544902398014) (lf 1071944681774759950) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 882802294725836848) (lf 9463472261)) (node (lf 1279072873654468628) (lf 819734300642738192) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1482925) (lf 8265096195010743402526) (lf 1482925) (lf 1482925)) (node (lf 14564270233) (lf 14966587500) (lf 14564270233) (lf 14564270233))) (node (node (lf 10403029131) (lf 3490145) (lf 801732000922091558) (lf 10403029131)) (node (lf 1035920284480454790) (lf 810731499300290584) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377247941) (lf 8264979109117012951084) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 828739306377019400) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 107213926793244) (lf 97864320385074) (lf 44531361882121)) (node (lf 95119232770189) (lf 819741997224149020) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 7600923348458071916596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 1044923083876270092) (lf 7449976937) (lf 7449976937))) (node (node (lf 954862087250813074) (lf 15033172035) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148056213) (lf 918844280247222300) (lf 12148056213) (lf 12148056213)) (node (lf 123709085524113) (lf 8265060189303468556360) (lf 123709085524113) (lf 123709085524113)) (node (lf 3252619) (lf 801728704534691860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 882809991307231294) (lf 11208302727)) (node (lf 8191210140627843104918) (lf 92368640737296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 9371756729744811786280) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 122606553301028) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3482023) (lf 855785095679164458) (lf 42334217707533)) (node (lf 128104447402149) (lf 6862945483724127797272) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 123157382692916) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 87970057912328) (lf 16577798375) (lf 16577798375))) (node (node (lf 114909770817679) (lf 123156241842204) (lf 130854232686702) (lf 114909770817679)) (node (lf 4362477585) (lf 954855485616750620) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465358) (lf 9371783759039157452854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 765688909715030028) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282175639) (lf 1144014369366392867) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 7084306415907579953182) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 1004392885984198664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3293453) (lf 765693307761541140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3424585) (lf 828755800930730020) (lf 79791760533807327459983364)) (node (lf 1008911880453030032) (lf 116557896908816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 21475369008) (lf 9371810772940340330536) (lf 21475369008) (lf 21475369008)) (node (lf 2089183) (lf 116010826203184) (lf 2089183) (lf 2089183))) (node (node (lf 774698310208405636) (lf 3359103) (lf 8560090987698906873904) (lf 774698310208405636)) (node (lf 128105521160329) (lf 113259898847256) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 109964048269376) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 801715508247674888) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7674638256168252850312) (lf 1144003926154002462) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 102816619602099) (lf 15033171996) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 7379562422871689527354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 1044936278015803404) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 954868679756505152) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 123155906297886) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 950357387305697292) (lf 974871) (lf 974871)) (node (lf 3473689) (lf 8560226080294565445652) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 747687708834709540) (lf 155655)) (node (lf 119307817394325) (lf 918844288233209928) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084382990303170461848) (lf 7600869293167915466782) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2023641) (lf 116007872856076) (lf 2023641) (lf 2023641))) (node (node (lf 84122371432583) (lf 3490125) (lf 6567833613938326896676) (lf 84122371432583)) (node (lf 1351843) (lf 7379508356586416799760) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 9371846801737359360040) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348696) (lf 116010288840752) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891648401540) (lf 3506559) (lf 936849889374634032) (lf 918828891648401540)) (node (lf 8560118009301034123400) (lf 7084360455804573614104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 139650862661696) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108407095464) (lf 855758703239348232) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10403094675) (lf 878307491728326696) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 900818886352863260) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523155985) (lf 9371810782835944980538) (lf 44535523155985) (lf 44535523155985)) (node (lf 1693418338862825560) (lf 882782500026875916) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1089541) (lf 3162407) (lf 792727003643379754) (lf 1089541)) (node (lf 3959660571) (lf 6715299469142098378768) (lf 3959660571) (lf 3959660571)) (node (lf 12550824107) (lf 7600923336363444011038) (lf 12550824107) (lf 12550824107)) (node (lf 6510288969) (lf 116010289201200) (lf 6510288969) (lf 6510288969))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 882795694166409252) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 8265006115321614434320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 6715425585324827770924) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 116011631018052) (lf 1892515) (lf 1892515))) (node (node (lf 927828394321764490) (lf 810731499300347928) (lf 96764808757296) (lf 927828394321764490)) (node (lf 59926672416811) (lf 8265006119719660945432) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 7084369478396991160372) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 12483584058) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387172460461703188) (lf 918836583665713180) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510223377) (lf 7822338327135587500096) (lf 6510223377) (lf 6510223377)) (node (lf 17114783935) (lf 7674638246268285353998) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 96767761612848) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 1008885487810871312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 102265856147496) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 1004396186398179364) (lf 761883) (lf 761883))) (node (node (lf 13624270987) (lf 3260771) (lf 8560226090190170095654) (lf 13624270987)) (node (lf 22542605918217) (lf 918817891967795224) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9371864818334892130348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750796) (lf 100066497314844) (lf 1044942878038360132) (lf 10035389090457605750796)) (node (lf 11611185293) (lf 927828389891653660) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 7822320306140008218676) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 828752500785184780) (lf 7449747505) (lf 7449747505))) (node (node (lf 1677910035) (lf 878307492533633076) (lf 1677910035) (lf 1677910035)) (node (lf 30239992635415) (lf 927853678659469340) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229187940496) (lf 8265096218100487585864) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3350935) (lf 87970863218708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 1044949473497514064) (lf 11208417415)) (node (lf 106113677910169) (lf 94567664025616) (lf 106113677910169) (lf 106113677910169)) (node (lf 864796144299327646) (lf 9371765736944066543656) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321741) (lf 950357389318963242) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 1071957877793341482) (lf 81000834017446539126980612)) (node (lf 128105521160359) (lf 6641602569237720039448) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 112162400469046) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 6494019600652427411464) (lf 16577781927) (lf 16577781927))) (node (node (lf 97317584773261) (lf 139651063988252) (lf 1044942872938086468) (lf 97317584773261)) (node (lf 105564995944616) (lf 954857684640038940) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405666967751) (lf 8265006136212335362102) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564565) (lf 7231916387398939181068) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 94568603549726) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761551708308) (lf 950373879711924232) (lf 118761551708308) (lf 118761551708308)) (node (lf 3375377) (lf 792714906062684180) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 101166076919844) (lf 1204357)) (node (lf 101715631349897) (lf 1144024269602144328) (lf 101715631349897) (lf 101715631349897)) (node (lf 864792845361676440) (lf 7084369466302363254814) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728663) (lf 122606285127700) (lf 1728663) (lf 1728663))) (node (node (lf 110511187370119) (lf 3457359) (lf 792723701618835492) (lf 110511187370119)) (node (lf 1351717) (lf 7084369458605781860368) (lf 1351717) (lf 1351717)) (node (lf 1581241) (lf 9371873823335123632168) (lf 1581241) (lf 1581241)) (node (lf 15101206689) (lf 1044951123972915250) (lf 15101206689) (lf 15101206689))) (node (node (lf 9961376916589078724614) (lf 9664225296) (lf 7674701315354766327856) (lf 9961376916589078724614)) (node (lf 10994736881380184383522) (lf 8264961083723387158552) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668971721) (lf 139651399532616) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 936823496532164616) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 1008905279020367900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510223439) (lf 7600977394952135344186) (lf 6510223439) (lf 6510223439)) (node (lf 206715971502168) (lf 1071933684510982156) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 936842191719497770) (lf 4630585349)) (node (lf 12550660251) (lf 8264825971336519286800) (lf 12550660251) (lf 12550660251)) (node (lf 1581243) (lf 7527172388865490616350) (lf 1581243) (lf 1581243)) (node (lf 5973286937) (lf 14161477792) (lf 5973286937) (lf 5973286937))) (node (node (lf 1138699) (lf 3490139) (lf 90167738990628) (lf 1138699)) (node (lf 10847144904496058220550) (lf 8265042144118633463824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 7527091331768779194412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1071984262045827155) (lf 1990851) (lf 1990851))) (node (node (lf 9346855575561) (lf 900827138058944536) (lf 101167016017970) (lf 9346855575561)) (node (lf 26941055082509) (lf 9371846792941266337816) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 7084387492795500675124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485263) (lf 747685508469276684) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283283) (lf 13423370312) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 1144016568389681180) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858316945) (lf 8265069192104676802624) (lf 114912858316945) (lf 114912858316945)) (node (lf 2089153) (lf 936849887092932622) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 97867273240626) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 6715326490739862650896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 116559507521576) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 1004400584444756004) (lf 1007691) (lf 1007691))) (node (node (lf 1155085) (lf 3244397) (lf 828759099868315690) (lf 1155085)) (node (lf 57727112241161) (lf 1143997876691763224) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912811079) (lf 100067638165556) (lf 6912811079) (lf 6912811079)) (node (lf 15369543845) (lf 738678308946083848) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992845) (lf 107215269134364) (lf 114361558204496) (lf 88520417992845)) (node (lf 3288703017) (lf 11274616860) (lf 3288703017) (lf 3288703017)) (node (lf 936861435992506508) (lf 7822347327737772490804) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7047094321) (lf 828753600296828940) (lf 7047094321) (lf 7047094321))) (node (node (lf 2080563219) (lf 864791194952532022) (lf 2080563219) (lf 2080563219)) (node (lf 11437512784544503578646) (lf 954876376337989660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 9371900865823608832078) (lf 1728707) (lf 1728707)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 127554087190632) (lf 13745036271623)) (node (lf 123708011454623) (lf 9371720687753653223440) (lf 123708011454623) (lf 123708011454623)) (node (lf 1144019871287656606) (lf 8264979106917989695528) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241755165) (lf 950373881993625642) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743115) (lf 3449251) (lf 8560226092389193351210) (lf 95117487743115)) (node (lf 128104984289445) (lf 9371720692151699734552) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 105565599039546) (lf 57729796874249) (lf 57729796874249)) (node (lf 860261) (lf 828759097586614280) (lf 860261) (lf 860261))) (node (node (lf 114909770817673) (lf 878301993499017246) (lf 1071971067906326608) (lf 114909770817673)) (node (lf 864788446778294416) (lf 12214255644) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 113813078204559) (lf 8265060179407863906358) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 8781442889593360089100) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 900825483422752832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 122604674187272) (lf 974937) (lf 974937)) (node (lf 3490065) (lf 855785094202769428) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1044925284241702948) (lf 1204359)) (node (lf 7969714099905612644488) (lf 1144026468625399884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11584834533905444192282) (lf 9371765731446508404766) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1630359) (lf 950356288330924052) (lf 1630359) (lf 1630359))) (node (node (lf 92919001325701) (lf 3375445) (lf 801730900873592868) (lf 92919001325701)) (node (lf 88255274414891845003001860) (lf 7084387473004291375120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288670369) (lf 102266124582956) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 127557510299752) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 878307490117713936) (lf 8560226095687728234544) (lf 87420906365063)) (node (lf 837764100167843978) (lf 7527109335172172431384) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262138234951729288) (lf 139651667968076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 74774576201736) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496389) (lf 1008913530458210348) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929061901273685835922) (lf 900819985864507420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436448841) (lf 8265096210403906191418) (lf 5436448841) (lf 5436448841)) (node (lf 8255266875) (lf 101165808336910) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 801737501433020464) (lf 2483200005)) (node (lf 15944730714125) (lf 774698303697944592) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953493677) (lf 8265060166213724373022) (lf 12953493677) (lf 12953493677)) (node (lf 14564368537) (lf 127557510103144) (lf 14564368537) (lf 14564368537))) (node (node (lf 5033287691) (lf 3408225) (lf 828759099599880230) (lf 5033287691)) (node (lf 127005875298439) (lf 711652306021744664) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 7379535393577343860780) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 720652915320127496) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898505) (lf 89620801110044) (lf 8560145031993947045938) (lf 44531361898505)) (node (lf 11879686315) (lf 756691601501437980) (lf 11879686315) (lf 11879686315)) (node (lf 59928820162573) (lf 9371783757939645825076) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877774) (lf 101165808320524) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136283269) (lf 14227767363) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622757) (lf 954868679756480540) (lf 12416622757) (lf 12416622757)) (node (lf 123709085556937) (lf 9371954901322555981888) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 738678309751390228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 127555698163816) (lf 2617319431)) (node (lf 105014032031895) (lf 7526983229984559317008) (lf 105014032031895) (lf 105014032031895)) (node (lf 11732696719070832541726) (lf 7379508369780556333096) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1827027) (lf 116009483468836) (lf 1827027) (lf 1827027))) (node (node (lf 15944059559941) (lf 3375473) (lf 792727000690589738) (lf 15944059559941)) (node (lf 57727649128457) (lf 7379409281792660979736) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 112162266251316) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 101165808287752) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015049) (lf 112163272884252) (lf 127555697803368) (lf 97316511015049)) (node (lf 35737416572945) (lf 864783491727163420) (lf 35737416572945) (lf 35737416572945)) (node (lf 61028197556239) (lf 7379535399074901999670) (lf 61028197556239) (lf 61028197556239)) (node (lf 1657385142991847472) (lf 828755799320117260) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10268893331) (lf 900827140072210486) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 1144030862041055260) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 1004379691844468744) (lf 51132995510293) (lf 51132995510293)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926016521) (lf 3342661) (lf 7674593222366639472676) (lf 40134926016521)) (node (lf 864779649745617040) (lf 105562780467216) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 21475369022) (lf 7600923341861002149928) (lf 21475369022) (lf 21475369022)) (node (lf 778271) (lf 1071972721200316458) (lf 778271) (lf 778271))) (node (node (lf 112709673787525) (lf 3187075) (lf 828760199782613040) (lf 112709673787525)) (node (lf 101716705222793) (lf 105563317338136) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 116560715481146) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047028777) (lf 828760197098258440) (lf 7047028777) (lf 7047028777))) (node (node (lf 7674566190327676371080) (lf 878307491057238046) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 63225878470707) (lf 13690830876) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191291231262545068174) (lf 8265096208204882935862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974903) (lf 855785093665898508) (lf 974903) (lf 974903))) (node (node (lf 1261056275853246472) (lf 927847087293972544) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115288719541) (lf 109961766567966) (lf 106115288719541) (lf 106115288719541)) (node (lf 778263) (lf 950350790235832332) (lf 778263) (lf 778263)) (node (lf 3375385) (lf 101165002817556) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 792724804620124198) (lf 1597579)) (node (lf 7969822190145161560200) (lf 1144030866671910996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124557991190806554) (lf 7600896314765679738910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 116009483894820) (lf 6510288981) (lf 6510288981))) (node (node (lf 110511187435657) (lf 3490133) (lf 1044936279626416164) (lf 110511187435657)) (node (lf 6641602578041397330052) (lf 9371783738148436525072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 113261241024556) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 14161477748) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955783) (lf 1144003925214478352) (lf 1044931877821808688) (lf 113810124955783)) (node (lf 1053944578863022218) (lf 7379562404179991855128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 123159530176596) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 639588120148426764) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004465157) (lf 12214255651) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987412501) (lf 1008906378532012060) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 7822320312737077985344) (lf 5436448785) (lf 5436448785)) (node (lf 14093884496544365527102) (lf 828752500919402510) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 936845490254381104) (lf 10000343173)) (node (lf 1279072873654468620) (lf 837748699420655632) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105565599989932) (lf 9371954882630858309662) (lf 105565599989932) (lf 105565599989932)) (node (lf 1008925627771322520) (lf 130856044986478) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11476770955) (lf 3514795) (lf 1044936279760633894) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 819738698689249304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 9371783753541599313964) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 7674476113383164837896) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398541) (lf 1335324) (lf 882809992917844030) (lf 44533509398541)) (node (lf 11611234445) (lf 837756396002066460) (lf 11611234445) (lf 11611234445)) (node (lf 100344827885064449117683724) (lf 7822284277342989189172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976913) (lf 87970326347788) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 828761849185206420) (lf 927851479636181020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008921229322191048) (lf 9371864833728054919240) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3285391) (lf 101165808386068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 104464343007294) (lf 13355786375)) (node (lf 8191210140627843104910) (lf 7084306408210998558736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911309471) (lf 7084369471799921393704) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 950352991003951142) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932933) (lf 3506545) (lf 882806693443436586) (lf 42333143932933)) (node (lf 101716705222823) (lf 7084306412609045069848) (lf 101716705222823) (lf 101716705222823)) (node (lf 8486430125394151096454) (lf 139650057355316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 828752500516749320) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559503) (lf 123158389325852) (lf 8560226103384309628990) (lf 114910844559503)) (node (lf 11215908654132547092496) (lf 1008898681950502940) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100949364644900102929432590) (lf 7379562420672666271798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 8781415867995595816972) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 1144021519950659638) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 7379454321087469649950) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 950352988990685192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326221) (lf 6567833605142233874452) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605864921497911300) (lf 3457353) (lf 7231889378995314442276) (lf 79791760605864921497911300)) (node (lf 303139) (lf 123154966773776) (lf 303139) (lf 303139)) (node (lf 12953575609) (lf 7527172394363048755240) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 122607895969840) (lf 1826975) (lf 1826975))) (node (node (lf 918813498284261508) (lf 3383707) (lf 801737497943359536) (lf 918813498284261508)) (node (lf 6789194545579406164104) (lf 116558433779736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 112163071557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542568) (lf 936849886690279432) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7674638256168252833928) (lf 1144001175226966046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617462112403) (lf 17046683676) (lf 100617462112403) (lf 100617462112403)) (node (lf 1712209) (lf 7527136375461634375738) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 101164465881100) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929289) (lf 954870336271843392) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107875993) (lf 139648580960286) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038938879508502) (lf 116010825908236) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3490073) (lf 936830093601931284) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p38133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3400b83ab07250c3620883d7051a379c6f486a3071a1d7c1c282c11e26002c034806700c6186c763921f10763b84363827f064602d4186883311ce207c14983a11d9608340dc475b800a0f5c146875b0d460b0400b83ab071d1d6e14683d707560e42002cee51de20a3441d8ee104fe379c6f4800511ee206c1d588e3248e0a540138001000600ec01b80331e163b2c75f84a1031206e410681fd040a1d6c34d875f0182186c01284d700ca13142a48663085208d41c783d504c11d6e0c4828d10763b8413f9179072a0f04208842705563bac4148831061900167728ef1000a0eac3ad4005905e209c146883b1dc209fc1e0924505561a4c36b800500b23c4476388e306223bac38a80c5084e0c7a471c28d10763b84190832f06463afc77580bf084e0c5a3adcee51de20a3441d8ee10eb60e3c925883b1dc2104413f921f105e209c187830d0d260014157475b905e3bc4146883b1dc209fc0078023031606247658037188649241c8869b0eb61d7c78986c707420a5c41088d511c63c3c3b68de71bd217542ec8f0b098e142c90d524990763b84924924b8646487a924c41110763b8413f830f243d310e41d8ee1105e209c7728ef104fe1a4c157800500b23b1c6218411243e09fc191830c988720ec77081891d96062c00e828d07221a6c351875f1e260e8492483031885492641d8ee107421c246f38de9063e3bac3878f110e6e15cc30d86fd0a1618d478585d919b5491641d8ee104fe0f041eb8ee5058a0ab2920c81b10763b84019827f2482491414c5241a4823b94466881b061620ec7708033019e379c6f483991e1e0d2438686c322ee0b0c1648eff1e1a122c789839d0742489c77c8ecb1e161b2c204840f07b20f6c106850b0c361b7c38152438c6a186a920c81b10763b8401992431e1a490477c924722ee0b0c37082891dfe0f5c15d524790763b84922c6c31e1d49069218f0d0dc2206c41d8ee1006609fc920829905221ad416186fea4870a2440d883b1dc200cc13f86bd22ee0a641618eff1e1e1cf478886e505760f5c77c924190763b841ce8f12a47f08cc1188024a47b018c160483b90763bfa3ecc8f90fb147be41987bd23d520ee8f7883a8f6b1ed400447b98f72002291dc8e7119d48c624d86c50bb212c290ac28700960ef415351fd8c6a179a41dd21523fa3bc478783331d7e48c4919480191ee20ea3e5c7cb100148e63b681a711cb1f0c47244c98942132291bc0690c351c0636d870090e7126c258876d10e648d646a88e2a42b4854918c3b71dfd48568fe8ef1242a48c2919c287008e0d1c14f52319e2648a478586c509360a1c15082a506760d1c013804b1dd63afc7878ecb050602cc38685390bb20c44258882f11ee21b2917c063057948b615d86e11e1947fe34a882911f223123dbc7b723fd1f1e3e388d2a45723dc4135229850e013c36782a4a44f1afc29c872490571b6c37f47bd8f7a20aa912c83711971a543e388caa447081476d5221894601942b986e309bd48563669214a43f109c775521d8e1a0c3a90dc74b1e1948660f383f2a42f0a1c153800d001e109c1ca86a9063947be1798f0d23fa47bc7785215a3de3c32909c30f0e1a3c3a8fec34123fa3bfa420c829106323e441847bf8f7e2102908d20b0fad483e250804f0d9e1312906c7a90f651fd6250804f0d9e131a3e1c7c30fe9482e47b882e907b20a447c883ca41318241f952078e4a03ac468c8d1240b22cc3ee52038fb648064738870a3ff20bc18851fd85d60a1c8fd8f0b23fa47fc1db82a0a3ff012c76580471d7e009c006849b050e1a6435a8f0f1e2614e42ec84b110e21ef4467831b1dd61c341968724a3fb0bac14383b7053d47ee143804f0d9e0a8a8fcc8e7103d47de3618037053147d638b80cb063947ce3eb886d01d6068c25851f18e2a0c6a8f7c74b1e1d47b63198690a3d70a0c02c82aea3d323fc40751e78db61bf2094c6cb0df9049e09380150251479602b86d5055d478e18382ff0d9a1bf28f0c0cb0cc5477e3b9878d23bb11ec8edc8ed11de218a8ecc6f10de62f7a8ebc8dd10fd475633c86390b7a1a42383c6f118091c1638386970e09474e33c85cd0c66186a8e8c6790b5a148c2bb51ab8cf646aa8e7d08f0a6642328e6c0bf067203f2285c50b09fa186a8e5c7150e6d47268e4874f0e9a454a8e4d1090e92442a8e3d19904c6146e11680248a2b146c3028514a38b1e9c3d951c38e26198a8e0c63d043546fe31e821ca37b22dc8ddc8fb113146e633685dd236f08ec8dac89b11de201a8d9c80511f622da8d8c51f0a79404e80982eb207946be79682eb1e652246143828906091f263e488908bef17f42fb879ca35b19ec26985230b5615da8d5c4d30af546a626986790b6215da8d3c5230a991cee38a831e8e731cec3508738a34b203c47f87f6a34719dc1148795049646863ce919f902e22fc483519d844e106a10fc7170cc5085610f86090429466e21580c9063946660ef822b04c5465e1ae859f232b036c0a351938cee088c8c45191845e09728c7c373079d46361b983a6a31718c43c55189889246028c3c2170432027420451858ce2187c3328686a307097411581b8a3030754124517f8ce2169c315868aa2fb18ac34140c1817a0304331517b8d5a1a6402582a6a2f306241c9517784fe0a528bac04501fd) (ReplayFast.packedGroup 6 0x310433f825b131e4c765338ca306ae4ba697492d8931f19d43b981171882263c65182b90c524b6445e88bf10ce23cc23d878d0dee0b5c1668c9b013e3b4298dc1cd07a20b3c0fa5319833608f2924c67724914c5e1fd923ca48f11140e48477248e499298ad29303e14c4e22991a18cea4682982c63126094c4697b878aa4df19d4937530f8cfe07941178262a61b089c961530b81b608ea984c5230cc5493e31491850ed6493a983c80f11fa0924329879ca60b07c4785878a87db068c336876b24b50fae1f5861907d946868d08248a607077431b8218a6031bc43ab52738cfe49ca97fc773088e49ba97ec817049149069208478a53f042494f52fb88c249ea97cc09f237d4bde8dd88eaa5eb024c0438024a5e71dac3c552f1879e106c426885791f6215a977c8ff1095499e2e58665230a1dac93352eda4fa23a2451c8ff114617fa975c77b0efe1aca974d28308f549d632992748bcf18dc2f352e78de2415a972c7450f1921a64358868a5c72414447c8dd111d4b8603a81f4a5bf066c0f852dd81b63cfa96dc777231d4b6631486690d0d4b5e33887770f2a11443ce927f0d0d4b562218476a5a70dcc8ce52d18cfe118c8c852cf836a179a966c62d25971bc43c646838c4e168434152c9823646b2963c0c100494b162fc84f6a587066411e52c18d9a0a8222dc67f08b54afe33f845d257e016c13052bf8cfe117494591f70456009222dc45b23214af63349270a51f217c43388ff117e203c45e928f04914aee93881c91182092440cc86b10314ae62dd8690909f23bc42752b78cd218ac93881f1256b22e4959c8ef0ff549269248248a56315fc27b527990be219c47f88bf101e22f412486470d0d49b6225926d24f1490692088fca51b217c23a5281a51a203a3b0c5d10ec1205e40b928108f14abe33e84630f554ab608d8576a557132c30d52a98b9a179a953c4b30bc54a96067823ea5470d9c81c52a1847e4a7e0678174a53b17342f1529b917e22f294cc189071d4a5e113823ca52b08f4949c8050ff1487e11181c9243e0922948d1a503e102b60e49264815702ac00580aca51f17c4343525b8b96496a92ec67524b94a3647f88b4a51719fc22e81e504b9497634388b511fe203c47e925ca51308b4089825aa4bf18942e5925e90a721ac4295287a30a4a1623b9283917a4a0645f8866a4ef199493b527f916a49f647f88fca4f70df41f752798cea1de4225879ca4ef067493052758cea1de422a879ca4e7117c0f29190a4e318ac343526f8f3a49b647e88ff24d7217c23b526989a61462933d1bd0bbd499633b84450452092244cc4f910f7226447d887aa4c70dcc20d489b91de226a930c5cb0c3e177c8de9184a4bf177c0f8889911f61fe292ec2490bfa1e7292dc5df113623bc92cc8070479495e0ee8218a4ab04340a45253917e205a928d1b30479201647d8804a49f1e2c926c8bd117e23ca925c4492326492623b9247901e490647f885ea47b07743c083eea4471124828521f847a487640788ff1005484e0ec9190a3db19e48f651f7845a097214ac03b05293c4e25985e4904f18c40fa46e980fe1b9e41388f70f9912c637486e70c350f86144840907c2186c37484b09e231aa4356818d07293c3e02281049e1723cc775c8bf0ffd3b1e1dc8ec69d7f0a2c05f833f063937a60a880fc9bcf1b8491e41078192198a081c103001a041a469c6e105c61bfa002c0051dfd20be38787b6903f1b84171922e8fbb031c2b7812100c2186a3dbc0b5062112c603482bc890b031418d43db85f20db2013c49b0a7212c2002c02707ae12141ed83d90822001441d8ee104fe379c6f49247084e3bac9098f0f0e1a4874419883711ce217440f88d30f6e3afc1a287dd105e3b960228ecb81820412417c83b1dc209fc7658f1123ed1f7629887248f6f20ec770827f1dca487441b885d11a620d445987dd1066239c40f882f11ee1c342458de71bd200cc05992410f6e0a541648f131e1a0e849138ecb1e160dac250804d0a161b2c09684c5243714c40735213890a109c775883b24363b82013c48510763b8478780270656487a013cf0f10763b8478986c7090a1044002827f004e3afc01983ab084e122c775870d01660c4c3db88330742239c765881f052a0b0c9118406804f00141a2848510763b846f38de92426009c01d8f0b0852491633180c12495484e9098f1310763b846f38de9248a49241cc83a11d9601140e081b9041a198c06085e324971524082524990763b8478986c7090a09fc14c921f103623dc4178f0f10763b84242841104fe4872922c429090921d64598874a45b48ac40d5213890a20ec7709213084e3bac90dc32b1e1d484e41d8ee103123b2c01b84850822491c2138eeb0f6e3c461d08f129de30b2477247b790763b8413f8299103623dc4179212890b12141d5800510763b8413f848b087e0d1419b8ebf1dd63c3c38680b30f6e4902763c205081d310e0c488e3808a06e23adc5490cc5121600283ab0642122c21f438d8e1a1c921c2c48506d90c3e26b8024861b126c2ec84ae800b3bc441d8ee1000a0b1477282c307ae0a34169922c800b3bc4002875b08220f5c146883b1dc20c341c282b905820b9c3728f0d1e221af490f828d10763b8413f83230e1e0c3c41988e7103e0a4c14a8399006e45e4765438587ae)) (q (ReplayFast.packedGroup 6 0x186a9cec2470ca2156a9c9c4d30b66146295ac51f0a7545f6315867103ea4ad48be538f8a4615429c6d27100494e0e35186fe8973173425c5363833a4d8a2f1c6f70bc54af633d84d30c354a2610c821d035a4bd2938c67f251148ee2ec8e86917b19e42db869086b70d6c3ab4871a47621c2443c8bf110d21fe11e85d909e121ee43d84f08ff719c493888bd117222fc47788f30ff64e0a2f2c6712579178e2e680790c6217942fe85f903ea1ff446e887f09ea129c2f153898226045c01253838c6201e437b9392a6ff076496846878ce21a1a991c7770f151ffe94a81ec8bcb173431886f725be1e342fd88f111e6237445f887f0ffe13d40f684a70322179296fc63100f21bdc967c1f51e161e32960c2690431332e2d6854c998f09a49394cc58cf209a49094cbb87f606d49814cb78cee07241244cad8cda066c94b4bed8b421d5a577c2872581006664c8019273a1eb46514aeb8de64d82407c6712645006664c80191882203c577934915d64e3c31c937e95d732f431c8aea95df325c97f8aef06b21bcc318847d10c623bc47687fb0f1a17f496f81f119962fa60c892a8901f326400c8c41273e203c31d863d2711203e64c8be9044e4e7c00c8c41101e4bfc66683590de64d541b78cad04d22fb465ac445249217c49b04cad8cf2331c348480f98821c149c192ff198a0d64379862d08fa217c43188ff11de203c476936d0f1a32d42fe926517da09a49c6905697d34e7c64c8019188232fc65e83590de632dc9aa836f087e4b3c65d862323be11342258be9195a09a41fd9038996f19e462086f306b232dc382862d23be11042268be903b209a4348904104c2057c1b753a18b5e15329cfcc99273b31049a4c671269121f6477887ca7374ad40f65399931e07d29cbc7fb11de4e564318476a717230494b880d90d620329bfc63325fe2bbc6628ccb00f219b40cd81ed25264a5a575d37f0c3a32fc5758cb7197a1dcc03c86f70c661e3465d88f3033622fc3ff81eca7134e2c6615383a712330a9bfd37f0ce218a496c9383117a22e45778cc5117e23bc03c86f711e61fec9c9d35f03e94dfe9bf8cb6a7230764132809f042d4e3e97f8ccca71b0fec21f52ff8cea4bfa9c5d38919794bfe3ca92fea713333437b862d270f1dcc3ca8447270b1e3447488fd91fe19d447e879ca70719a49c0c671088e4a14343483f91ce20fa9bfc6270ce232fc96c86f70ee64df6926878ca6f7201c9bcd2b303d94dde47f88fd26eb1e5433a84510ef21e7292ec6690f2a089c229925d26e717c42f791a0a6e31e5422892d29e77036c79d536f8c521e54229925ca55b19fc26985b325594db63bb878ca6d718dc967532581ee00922eec5cb0bb94c7e06d823e8033006464c931f044631043d6932519494da60cc9367a66611f2992c44d06b24bf42f89324a6cb066433693638ed6497a97ec67725f9331e34785b70206331c79953618cee11ec42f886311fe23bc40788ed04924d7e2fe878ca6bb11f411e935b900a21823f5c87d11de1faa9acc4cd09ed1f9e0fb87e6a61719bc98553578eb223b447788d8a6ab09cc8ea535386b211ea92dc1a324b54d4625484f0a69f068c11e534b873e08f298fd34b19454c1e22687730cee0724318931f260d1f0600488b30f814ca62309328a57719a4111867725754d2e00c8c99269631028f8c28b23e14d360e481f0a69719dc9a4d2d9117a22fc433934786b211f22f3c5cd0bcd4d162268476a68701cc0fa4cc794de036c6635341832208f28c0c67708aa460299fc215042e0774204533d819e08ea99dc63d013e05fc0be80bb020a012402285132673185c10b5337900a1fa2997c4f7078b475c3fe4019878a00645f3532b8f1a1cb499588f0913f22fc44f47f190d61fc2444c065024907de47f8888803300641178c99188207dc1368433081e19e4997836514ce39f4331868f220e164c2cf8c9f0a463272992c6f323bd07de939840d03ed4a8e01e80fc83ef31041ac92a2803332641178679188209a431d81d924e6484c348825b088215fc084836706b207dc53390391c4e11ec204866310ca031c2b288dd024a1fb400c805b02924c9410b82c70776402a0fbd27303b2056410b821d077210220f6c1f70be207b21e2c3c517cd4cd6329864504794cce0f8898fa566218a1e2c433078a324c64c8c41131e328a98ec5cb0c46068c3b5866d0bbd4a9e2e692a6a637036c2c381469e2717347894ae790d211f24c7c6710c524b6445e88b9117e23bc43388f30ff611f41ab898f15ca066495b81f70bfa0b5c3c6498fa4e6099453343c5993210cc620898f078a329c6558ae70c521ddc3388669039a49c445e88b9117e23bc43388f30ff64c7423e43c5878a328a425c44b08ed0f1633892d9266222d445e88b911fe22fc477884b11e61fec31486712636325457283c503324ada998c671250a4b624c7cc99194631044c7867f2426099433892d9117a22fc433847d265f0d5c533498f88c608bc4c78ca4a65b12d42aa532b8eae236e46e88daa6530df498b52e98ce24ba225cc4b90bc54c6e64a8ae50eee4c6c3c651fd8b9a47f2993c62525bd4b3e2e692cea64b19fc12d901f00c60ae2991d2d9264322f445f886708f94c7e47f885f11d21fdc23d931d8f1a0b5c0fa498f888219d4620898f04ca4c724c7c1d90cea) (q (ReplayFast.packedGroup 6 0x51fe8d98686a8fb4a6c343547b83b602a2a3cc0bb01f951de454878aa8eb077410e547389a615d2a38d27111f551be111823ca8db181c30c8216a8d7012426154698c320862a33c4cd257d4f5e332861f0b2a12a49eb546582320092a31c6f726d94f9e27486eb09da4f9aa30c09d0429517e04e821ca8bb157c09a8756a8b70e243b054598c0a185c10d5457838a091aa2ac6cf0991514e3bb924ea8a3076410e544f8bf6156aa26c583257d512e2278229275d5126396855f0aba17eca23c651048d511628984a70bb9510e22094418e4e1eaaa1fc4a7253950f63fc943b81b6504aa1cc1cd264d50de232825ca86b223c48287a0913312a433588990bb950ce08688bea6234c442ef543189ba474aa17c55925c61e6a47fc4cd021a23fc43e84f6a85b07943c0846507dd50ae25381910bd14fe69fc84f2a853033c2a954278f0211943d55425910a20229e5c2292795029e02d80a6a82f1dcca0b5423814e508600b81b8a83f223c40a541d8ad61eaaa0dc1f1283317f43c554178e5a1e6aa0ac043007a1552a09c66f100a220411d94118ca214f2a07c04501f9503629286b2a8174c743b5931087031df41c08760a8131564a03c64f0f355016329879c82030304080409b813612ec2895403a3d249f493ad27523014c163b5819d260950063b9879a8f8b172c28c85150996129c3e291bb0bb54ffe9f48f0b26d94ff61178262a7f700740dc437f83c20dfa8f8c0c523e123fe409888d11fd4fe62fd81f4a7ef17643c353f58f2a4fce3b9879ca7e3129c2aa53efa38615c429753ed89a615da9f5c5270a9d4fa60e681f4a7cf20ec18453e58086130a9f1c5250cc5460e0f39182a7c346f42ed53df8cd21a1c11188b523d2091a9eec4a90bba14ec9edc88511394f1e332876b278d4f66084855ca7af17748dd88b70d0921ee33584a910f617723e4c5590ea21f2446f529f8ab64a7c2a053d583be00929e9c25b045e11a29e8c0cd00490dfe1bf818ea79f033c0848176a79b4bdc2ed53cb8f2a113c8d053c98ca2156a9e3c685237a177a9e2c1df031d4f0e8e18736a65f4cbc0fa53c18f8222ba9dfc6cb09894ef639e8558a7774acc454863126be4c9a9dcc155012a237290cc2b324314dbe9b784a70bd54ede02786cf054d4ed6926868aa73b1bc43c7536f90fa22a437892d989e24b5e2fc878ca57f147c2ac52b7876a0b741f8528f89ce1e321bec37d07d54a260fb8558a4f34a7495481b70989498694e925b809a131290fc5230aed47ce3968558a3cb1b2c26051c78f721f3a8dcc03f008617a28d1c1e700be186a8c1c1e100493b1e24d91f291ff19cc9ce48fb8c6e4a2247cc66d24b523de0f292be8ce319c495b48ef8ce249e2476c677243d239e338928e90e71b1443948dd8cfe471a46ac5cb2371232633f9182918f08a49b748c58cca4982461c62925ad22fe22991a2852b1b2414a48b38ce24b623dbc2810f6d009e3608026891b1234763486b859e4792125c67704950aae14082aa8d1719c43454379850a0de21bdc28506f50abe14082ae855b0a04156431185060c42189c283062512b624d84ac895f126c257429384fe0a4a14cc27f0531156e339855a8bbf172c2ef45db8b96176a344c6710d111e7633a879c849f19dc12742478cee091a126c67704991e7e33a879e8f3719d43cd47a38cea1e8a2b0c6730ac1157e339855e8ab319cc2ac455d8ce6157214bc27f052d0a4613f8290909321ac42448ab917e22aa452c8bf11491fbe45f87ee901722fc40547bb91ce1eea3e8c8e70fa122b647c88ac8f7323e43dc486f91f221ba40ec8f91039221646e88848fdb23743f645ff91de17fa454c8ef11d9229e47d88a6910323ec440484591f6211244ac8ff1151215647f885490bb217444a487790ba21da3f1c8b30fc51f4e45987d28fe723543f948b191ee22c23dac8f70f691a5646386949163230c34a48af91921a52456c8c50d2919564588654915722bc32a48a991561952453c8ad0ca917fe45385fe914b22a42ff47c5914a17fa004c7c500111eee3dd8008a7671dcc989c79504524c4a9d8c6d505630a0415846838ce21a0a9d7c1d5049319dc12446858ce21a129d6c01d07294a9e31a92a6a757076412e47a18cea1e829d4c7772315462633b9188a57319e495c53918c7a4e428fbc67f23ed4a661469298a42719fc9095231807248c26f3c2891bcd20be141882e890b0a2c242522f851248ba8e5c6e523951cee145873a854f0a1c15342a5850e0a92260c4a10981131e25084c6a3370a2c8cd418f8ba6063a150c28705410a8e14382a2853f0a1c14f42bf85120afa160c28905810c5e14583168d2319e434842bd85120af215dc28905750ae614482b88bd717342f545e98b9a17a2297c4a50a5d130e25084c2898b128426245778cf615da26fc4a309bd0c7e145831e86330a2c18c431d85160c7218dc28b063515e633d85788aeb19ec2ba457b8cf615ea2bec67b0af91eae33e87aa9dc320ec7704ef9800a3be21cac28d07290e5e146839687270a341c9438f851a0e3a1c8c28d072145e6146917884c319fc130425b8cfe096a8c8c67f2321097633f825c84bf19fc12f48bd8c7222f2987c45f261d4e9e3bd8760903f0a2440f51f5851647d28ccc67f23314e960eb821684c719fc13153a3a2b617648a4539f89aa) (ReplayFast.packedGroup 6 0x111c5ff55d7807e02a2aeac6e10579574e097805500f54f2e3bc93caa8bf100ca2f4c0d889a112c2238c0caba319e433f827aab9f11542288c18ab9b19f433f8cef17ea114c68355cb80ae56c2ae4c44f1b0d571e170805d2b8b1b9415e55c3816a0c42ae0c67d0cfe11b2adfc057056156f633e86790f6556ee23987b2ab731c3c18855b7889a31c2adac059055d56ce1fd821cab631b5c1574c4b89de312aad7c0c50e7556b61118669047556ae344868b0c8617b42ad55a98c521a2aa58c61f2961569e05a883190620d7a901c6e5245d0a4601982909cff19ec33f80c500c604aa1e6ce991cfe0b4c72943cb879a17f41e540e5806a12b490180e4ab4b00b48bb483190620c42ad1c8770fa956860598310ab3f18ec13992b8aaa700f40a695529b73166c6dc559d8b0a162c6de4db98b1e16846dc559b8a1a1b2c02184c6ab33061c0618024ab2f189c3455595963e4a9c590559380c65502ac8c5ed0bf61a149408248ab1f079422e826b04c115664828907111e4a6c2ac85ed0d09563639691f30ef250d2ac5c637012606cc10b55898cd24a143435587a29e441c3a5914c990b1bcc3788c84a0e341c4822874b20d956163788952ab071bcc5ac558182a205ac2bb557f8c52166ca6f4cb994da2d9406d8cb894171bc45054a19943216842cd8a069433282c2c58a18aafb1fc4460557b84ce0972abcc0db029555deabb80e101b22a6a1d4c76b075155de51f80dd174d55d6023829e9faf0e7c7eb55738182503aab8c7f9100a08e2ab7d1b3047d2126928868687534c740d188a110920ea2842d085215e0c9c848556da3ea1c548cd8662aad71c5418c5569812e0234012537d8c521bcc9be8686a97352e4986556785da0a7a426c22925b6113c426507ba0f6559c87f8323212d559e193832b210d559600e81c0a0f7436c866833120f5558e060952701f93fa68998fe90742424aab0c62307d9557e02281c0909b213442b8416848719bc0708240847308e43238242aabb1b743c24a2b8b4e166c515555b8cce1a12aacc6670b361a12aabc11f023a0092aaac0492aa702ec07f555185120a1c181554f809617aaaa6c6eb2a31552e025804f0bd1552635286ab0e6d551e9be8684aa8b1a8c37e55438d321cdaaa0c2c10efe1b943d554d783aa1ddc314845529ae52d6a5a8686aa6f4acca9b53b58c5216849da92ca87a30a0414283d0aa7f19242ac553d8c6207c29ffc63127fd54de3189536a8131cb42669408aa77193c2ac553991524b32a9bcbe903e1525628f872d0a8252543cd5531a53a54c4954553586aa3ccaa99d2a9253a0624a98c04d03714a46318822917d24a428cfc455233e4602a97c4b1058154b68cc952d04c6237433084db0aed54b630b81e30aee54ae29580249e2718d478955298d421bf2a93c045009217a29c4d51327125496a89826104be078c28d5523812a0224012552181760492a8fc62b0d0d547634d8390aa3708bc12f55198c12185c28b55178b721452a8ac4db023215daa89c22b03be0972398c73109594f1611593c4aa230724a60550f839219c2a5fc0d7297d227e98e81a306e6227aa86c22b0cc54c5698a930c8b8715ac2e1550b839a19c2a84c03d01fd541e2c195058a3e1572a05c6232815214696d885128954f7639687a0a7ab078c9ea51f38b2e147c26691f2a77b165c28f93bd27b93c8606d8f20a6e34dc442b890126e9540e311862d165954063bb877317415226a44878ca9ff16d47e154fd8c7216f428c54fb844632da96dc1d525b553e6297866290a3494c42854f7833a3f2a96dc44f25b54a460ea9291275d53d62ef889f913e0e9a287c6290a1d53ce0e49291196d4bb6976878c966b1914343450f8c4618c459a45018a1e140430d54f18dbe1b7430d54ef8b2e2262a76d2f70bbd4f6e335854127b6177a238c67f0cfa11c2a75c7730eee2a52a74c6652621539e0e681f0a9cb1dac3359310a9c712a42ee54e18ee61ddc6bc54df8f16493434254dd8ee61ddc58854db8ee61ddc6bd54d98c6222a4959878d0bfa07c2a6bc6470c8a4682429c8531211535642488f4913f227c4234831906220e2a69cf191d8604ec7ca54d18b4e1a22a67c66928ff18a4a3f546f8cd251baa66c44903aa23bc23b54cb8cd222cc8d9946ea993028c1ff81dd237d531e0cc81f0a37b46f498e41c380e607b20dec1c3001e06f2a62c19b0ce1530e37082c0a95f52bc40154c1833219c2394c7c10e5152fe06d80d1095a002643b80089197011c07e406f919601bc00448af8ad61712394c729115d52f60cd866d044652ee92885e4a97346cc2f254b7817e0c6aa5ad403116952ce2528662a9631994342519fa33e1e82a57d1e928954ffe03a86f127fd52b638b80cb063549ee304860708b249eaa55c851109e494c93ac90324e952a602382a6a94f1dcc3c546f98df21bec35954a5a40612b2a23c10d288e1572a51c72d257d1cc643b88248e5f1cc439786b2a9430094a4fc22d023a096aa4ec6f10c5a1dcc28f84cd0e5a52742ac518184464602a4ed48d1119526e084844104c152661118248a92f137c30d53cb83aa4f2aa4ac887120d524e2ed9491a5ee1e1aa47c88d12065022a46c8a90f19522e2fe8786a91322944795487894e154aa27c80323d207dca278246a90b4c6c3a08540a907206447a5481a8de)))) (q (q (ReplayFast.packedGroup 6 0x5b368fa86628a87022415982fe8a7f14fc3218542ad9749f49f956c98c0e18241f856c78de6320a9dfc507277d5b160c483af07255b0e2b28662ad83181c30483eead47182430383f12cb25a8ab5fc4d70122145ab5ec5b50a5d5aee086855aad731aa418f56b780b60292b5ac85508355ace3bb877318cd5ac61f583f303c20e52b57d10b22a61d148ac56ad8c4618b46e356ab822a5192b54cd2308a633e293ac81324e95a363b9968cad4f19ec2699242ad4b1bdc33584a9226d5a8e1598024ad431b3ca5453e18c52199c3b593e0ad3f355c03a8a8ca413181c904569d88a64fd2b4dc6290d0e22e445492b328355a6626993bcad2f017405453e18b2a12a49f08684ad2b1dac2ef56938dd61452b48c6672a3d5a3e8dc8216ad1b072498956538de25232ac3c76b2ca5539622484451ab9303660695871841474ea7285fd23a55a2e31c85b124d15a2622688ad0be2477a65ac22919694d5e9ab878cacf759ec81c568786b20d4c620526b889a49ac38fd1e924fa1c7ab42c35108f95a0e22692490ca649bab40c229088a4bf2b3cd0430d1e44629b1d67920b1474e335936291fb1e0c26c91d2915b1dcc226847b25fa217c32988fc8e3f11349f98653196d1c6e38f871b115959fe223967da48258e2b3dc68f220d469622281c92bda469441356798d1e453ab3bd1e924fa092c32993f2aceb18c43c652cf8c624b3ab39c229088a205a46fc59f01ba1c8c2a18759110e237ab38c6f10c5a19ac254876b292559be28f84cd2c9959b63bb87731ad159ae18e8699054d59a625185cf0c35599e3918754accb199c34156638cfa173406053cd81de03d401253a58c6e06b49d251638b0216545e851378c464f327fcd1371ff20e7c8b1565d85e6141c028438387065972b30c6010c1e085a842d0852cc20cc419190f4acc3449c19590d6acbf3dc42ec8f24a1a34344199832521d9434688a832d21a11c0e34c86a10e0559760eb818ea8d3181ca34565b83b601aab2cc28d05120fc299cc6052671595e26b806aac37027cb17961aab0f1114ac355b38a32144c36584c8ab0718f410b821901461022979c62325e54cae480885708354a262e5866b114d25264ac895b0049251e4a4894700491efe37895828d2b1cb434a87570bda4a2446b46958ee64caa042c7670ec60dec3df86948107020c00080848f1f0774ad944ab8b2e1c7c255853a8f131e242f7878e9133165c3788898acab1dcca82c72d0f424b8ca8256538cd6188c37884a9279b4f343c7565183ba02741ff821caa9b129caa6496f880651824b6c96d12de0092b27c1db011e085a9f6c5b327d959363b987950e5a50bab25c35308e959263c0877b0725591e31c85b10d215396318819d29c9591622384431741590e39685850ea9590633a927d1146192c9f9563f8b6a1a4430286090aee198412d563d8cd6538aac3c443088e305aa5ac669296955de3bb937ca3934724ac34cb9aaee32e2426c37310994c7e337931ea98f0734a6353438c624d0aa77c62129dd4b2e31392caa78f18a49e348998c42226243dc62110f54e76313939cab9f112cae755a1864a5682acec58f2b39026e31a809aaaf718c49b653e98c624fa2ab3c1d92af5540e0209566a86f18c4a81527b818a0c5a1fbc3f724f50a560f2943684ff09fc14a4027806a009ab1dc75f0d521a8c39b87aa88b7076422d44b98c6a12e2b1cc795088e4fcab18c72d2a761e7ab0cc1a32c61216620d885910ae494c4809618902f205c125552b8af615e426d952a88b7099c22d52438b9a490a9f7c663018e4fba97dc78125f513fe02f84ff09bd58de117867f0cc558d6117825aac6709940ec821d24e24bd2b18c6650c3e5202b17c6a50d3a1bfaa4ac5852929332e25084a5199558b6319929cac47129435584a30d4a16d4b11562b894212942dd854cac53128425186a50d3a18e42de85110a26028437f560b8b72582a0fdc1fb0c35589e051961aac4b45ac88b874122d9588e39a8574ac431cd42be561f821201b40ba561d8e5a270aabfc6672afd586e25084a30c7a145ab0cc2292c2f114cb0ac79d2c2717f41245611ac1e439419890ceac1f0c8c195910aac1b19f42e784a32c0b1e04b02560b8942128c04f863d0a2558267b28f7f064e3d5ab03c6652ade52c2b02c1dd0c35580e0f283f29f7b3ef41ce8fb6942f285c50784a9143d58063b9924ea77b0454295857688331334337862f0952066c2ee887b112e07dc9de44178832194c20b5291889e4a42affc5e524fe4dd2afec1d5048d517e34492810495180e309860328bd21ae140886a9bc3058c1b24ddd9bba3782afdc28b063a1aac01255f9817e0c5a151c6cd008e0a8a741c6790c2619fc3018e83043157de99091849c53388471e83311c5157d60ad8126abe71d741bd55f185a60cbc62055ef8fa220caaf6c229196d57ae3ec80e6abb30ba4aec4de59bca394aaf4c09d04f1579e4118e998fa601ea148ce55052137966f282d51d31579603f8e558fa6208a6f5c4732b7937766ee8deb05a239526eec2d31bb93a0e13d8161043537867258de105aa3a0aaf1c6e1057d5726ae48c2cabc3114c6aa55df8eba060c1bc55d98dc2017415f55cdabb25732aeec87d26b14b3e0e492ce9bbb0b5c6ee55db80c60ae2aecc67d0cfe576467d844d17e5576633e867f088a) (ReplayFast.packedGroup 6 0x4a861a592a0b02f343457c981703922dd4a608cd4b02f2be4219924719e16056084817cb017027c31e94c90f1e31ecc058d40a927567c68244e38c46172c3c3949311d223cc451929b09c61a12c09c8b7100a51bac08d515247d5a9629396a4a26f4ce489b8512b01f1b2c37f51cb8f0211843d583f5239610b2c06c6f316ad602e98e92f72e8960260c89754b00f018c15f5805a74a0092c01c19128dd515e69c8c5528c6349a1e2c10928ad07ce0f983c526b1600602281ba9127224c40c8246afff4a4c9a657fd8c621ddca44521f8b5e487abfdd25d1a0d5fe61b08174afef1ddc9da57f582ea03841b08c98afe71ddc6714c7596421fec63a4dc18b42163c6e057f18eee537abf7d609065a0ccc8675733897e153ab52c5b90966153aa71c7fb189119ae2cb9732810b19ac31185cb03aa1ddc33b86f72d4a518cb70948911d223ac26792ef24fa46ec1e793f329c61e4c04257ed80b60092a31c62d28c55fae3788ac4afd311e49ad823ea0a30914237c46f20a156c68ff95b0afcf2cd49f9438384620e0abf2c23d26b611e2bf1c66f04795f8623b92492fbf218c2fe9538afbb025c0d88214a8d7152ca3557db8892075497e57d98b7647b2458c8b111c15f5e33780e1047d5f560788176afa71114ac457d1a49633aabbdc1c92ef55f3e29185af0aa15f362d0936eaf970644a6c57c986b22d72be3c35d08f144de2539136a4af0fec92b57c586a211e2be1c98f08f951063b79440af83036411f57bf86a611f2bdec44916dd5eee3df9056af73549c07f4051897646e4a93954b00a15ede3788d0aa8cf1604a3357b58a3e5096a12853cae7308fc123847d019e5ce2bd9c6f70f11545e259809f2a2d5ec631686f1099a172ca4457af8a8a198abd6c6f30de231fabd5c0f902fd5ea60c894caaf4f0d740868816af4b16b434857a38b7a47b2bd0c4bd2c59537e31494deaf3f1dacb9f5673821a59cabcec5cb2f371ddcbb4c1d52ed15e663b5878895cf2b9c47a579790d22282b5ec5bb2d7950662f89418af2b5e0cb9ac35d2e695e4e33e878103ba1eac2b3861aaf235e0c431578f8bfa5232bc3c62d0c6650fcbc3544f821a147ca27823eaf1b0d74512578b969e0d5c51c57898a7213c2bc3d2a9100e4d02bc0c66f2f015e16111863308ee21844028be904795e0e378862d115250fc2fc92ccaf03036c11f972f900a2184ba05477833e17c4b9746d38322085a0cfc66f04461dcc22694772e5e11dc93787650ed2073c0e9885f10c2218c3c9927d100a22a43d0823d047e1e34369819f2f0141be38287bf20dd5e0606a93c091f3188c3b588f8aeff2db40cd8af0aefb113466f48f9844623e2bbdc777089220f2bbcc44508ed5dde220847aaeeb18a4a665773a93a36b2bb8c51f0d2b0d6434a56c78de25b1aaf0c4552bc15dbe37986f118e502160c18084aedb147cbb5c3590de61a52bb4c4cd29115cee28f973aaecf188c33585daaecb0a6c184576383b6135ab76c5fb0491227644b889d24fa2214b76879ca73f1e0c9cf576186ae3142bafc32102015d763c084610f555d6e37991dd26d95d660ee83ff04355ce60849738a51f17fc454928ead07134c2d995b2a8ef11343b9968308ee17c4a3b8862aeaf077405183ff23815d561ff9460aea71bc4b4457518de232d2b9fc229088a5cfc2f89248ae7f1114114847724925cfc43154938c46524aba7c72d286a47cab33c3532ccd5d362cb9350ae975cf459257498e463262ba3c0dd0e463cfaba2c6f30f115d0e2268b02ae830d7423e573f91525062b9ec4a920c15cae071972b00f55cee2c3855aae730d2c0ba57378de255eab9ac86308f90c3e251830e89cf139c2ff57338cd61bc4a71887b237617e447592ccae6323a4966572f8ee65a0ab96c2f9081d5cae3ec87cea87f21f4a1f84f0ae53419c82a83f90e095c9e431847a8eb31bc43ac57258dd65a2ab91c44d19f55c8614e8348a3cb167c06e87230a81418683091e520cd17ce2f988a6ae3f16d4a8a571dad1634e2b8dc10923515c662da91ecae2f1bc46ce57159a5e4ecc6a1571386b21bcc65a571183aa49229d4c51f2511213e431883d91524acc427957b275254f441383cf07a61d740c1883cae1f11342248d7aae1b21ac02b86e8ae170d4c651570986b2314241ec37b107a21aab83c44903925c160f88476ae07112467541f18eee18c442f886325de22a495983cf27520e7c0f857018a3e07dc44a85f3257d36de6db8d85089a36626dbc44508a636dab7fc17f0ad605d2b7ecd052df7111467c50039fce40143a59002acd31a9435787852cd15be634f86a70df95bde34e86a50df95bd6a7886fc9bcf0bfc6f38308ac431a9425186ab094a58828a3d1531efa14e48a356f38d3e1a9c37f56f18d3e1a9c14482870dfa0c02b77c62326215bb6327853cadd711049fa4ae187e60fac3be8394945b2b8403b8a2c91bf0d5446f56e98de25b82a2ac04f28a95b9e37996e0adcb130c260920f00861b2c18456e38a3e4a2448056e18ee61e542299384adbf1a6435086feadbb0eec02582a4a9571c8c3ac441fa95611541e7428585060a1420f56db83120e52976c77325da4fcab6cc70520ad4bb637992ecadaf0ae415d806709615b5631992a8ada7456c886874b22ad5b4639196cf86aa03747b640cb81960c7a26bc4d72485)) (q (ReplayFast.packedGroup 6 0x1e48d248738c5a1684acb88b9115221f43c685f90ee213c427b802f10e50e2627085bf20ce458c6dc8bca87075c1c1c4959f0c761eb48ea89892ca2262c1c18c57249635ac4ea89d328ee34a262bd24b1ad90e0eb8383890c761eb48ea8989013a59444c58c57044619e420197dd0706087430781db18fe11348284c7f941e28346b6923f004a5f6c33180c106965ea262bc24508d6315c201821d244607146ab93b31ad9315e62b92ff2496355a62bcd8d1a9221446b6498b871247545ba498987125c1c4c4959f0f5a475431d86910afe16d4642822318ae36dc31d869123aa1eb44c54c57990e320463f8773089a1cb43d08905120e223c92996ed257d262e2bf863b13161e3c1fd817106b259ea4c5d82b044635b41ac97da93135c1c9b583892b3e1eb48ea863b0d2215fc2da8c850446262c0b896d5032208246df967b06b226224c5d70726d60e24acf87ad23aa18ec348857f0b6a3214111933f032236fc4c4835926b926264c4898b18fe51dc62b535d889a5a24bd6866f2f0936fe6438dbf0cde0d649ae4d7b86b25a22642cbc516b21efc5de9771177d0e261c487b296a303040ba49e7a49635ea1c1c1ab07050e265a89707190a5dec1c494c92fa10e26bbd8b512e0e32144f39829071260ce68f8d9191f233721c4c4b9071236449258c64b06335dc47c8d2ab053088c99497032e125f6c97e8c650be22baabd4c0c702e95a0eb41811523595dee5a88b7caeb72d7cbbd975a96a32d443d95793889a33b2b9cc449089a2e82933c6292f252d46b838c8513ce2d449338433116622d48f488c110d222dc40286692f52088c31e809f230e0714b9c5267ae0e279c6428b5124cd1b6636c9488af7b5ef4c16847b10ce23bc94d81d5305160b61ac8b4eb02f18f40d98050a4cf5dd45b74d918b9a19f431e809f0586102476b821503660a9480782c72dae40825a8c63d013e0774a64878f042e06441c494cb0c5236445a8926716b936465b68d912fcf46145bd4d91917222a46c88b7a8713077423087811b321eac31e960d0cfa173425c924309ae562c95e84d5247e470c8e583890d6532166868c8516ea605c998579390be219c93e929b2fcd3216b838c85010e024c4f39793265236dcb88c1dd0f0211846cc87ab0cfa173431b960d0c3648fc37184df0ada198a642cc85305a5c445cb94d7178960b6c188db72e0e077431b982d042d60c6b8383fb042a60b60c894cb16e93216642979396ea5c4645988b523d2464c6724c85ae0e279c64293291b6f342c5ba88f919a936463b59744990b077423087811b3218a431b93a52b163214b068d909b330a3414483f49b2311843c087ab0b9a19f430d92211b2205dc0ba857f06964c843454d9188c21e042e6867d0c36598c012806907ea322e2e684290eb64a72642c4610f021eac2e681dd0cfa18dc30d92212b1632140bb9663086a0412642c6370b9a1184bc985be971b05d40bf81090afe156a4f3d707190a2e344f3809f191636449258445045218f49248477038a218410b880503224a5c336866f1aee4a9c6b74d91888a08a4b888b9e9917279c22282290c7a027c0ee94c9042e06446c8847710be21848f4880504964a5c11c81090cde033c0bb85b92e26322a6c8d71316bd279e31e809f175a36440ee89e7042e36dc6cc8191304311dc3b9926f2e7f2184b52c805266936465d6924b1ab5279e33e822313ce18f404f81dd0f021e3c10b8d35032223e46cb93a52b16490c18796632e7e2184402823d0cde5a946c8573fadfa11da5c6cb8d19095336222822911ce5de25c6d707013e60b41148445306253345c697752e7e5de4998876b11ce2e7433392a717312e3631498210cca19a43338b8d254e2e22c10c44504521a1c47388b5116e47a4402944b04962e040849820a99b18a49b594ccb05346145ce54cdafa653342228229173a1994c145831b05a111411486292e0e18f404f878f2ef2217c43391e92536092c34581090afe05f40bb8345087d60b6b83982d2eea3382c17c44919c160b631e809f03ba085c0c894cb16e1539622694e4b0570d643799688b047608c45d4c85990a5c1c6788d0d088a08a431497d3170e5dd4b9f9779172e49243b588630bfa2f0445486370f1a59443df4c85ae0e4dac6788229088a60ac5e196ad1b8e19b492484770bfa2184431880511524a5c3c6819112de3212c15c6292fa62dd2c14c8e708ed608e46d9818ae0f5c1c8ea8af90c625c1c8ea87ad302e2dd411194f30322066cb6a8d0ab02f113468757e3888a1eb4b915707ae0e2c04b8398170c62608c0e48b7d19ba088c9b481992e125c2c1a5934d01425eac3fc8d15100a5f8ac11c4332e0e2c04b8396fd0392491cc119248b04f0b2cae55825ad024bf4c11c2231759607e923835918dd5dee1ac8b5eae0f605cb83981f15e22aec47c94cb2ef62bfac0fc4332e0e18a4c0f8af4b04319a49508478b03f5f4c55d56578566595ac0cc6f306b21d5ab83d8172e0e6062c0ecb91033a2f5ac0cd8192d2222cc8c28b7b254e2ddac0cc1c90c5222e4959934d3032606ca6094c519b5606e5b6819d16f5606631488b925664d34bbdc19123f95c1ec0b8433303146268c488132e0e5deac0cd24730325a444599185174e4a9c5d55819839218a445c92b3269a06448fe8b71298a33dabd5c5b92f55) (q (ReplayFast.packedGroup 6 0x8f43368d1e8957596458d82b31bd610f41de970b0612205cb7b810916a2009224ec62d0cee07543bb91931dae38b4947881287a301b427b437d893a0f441ba822307120e0c3168db72e861bc41be82230c5a0724bbe936903320d2c9a694d90ffa1f2c409880723ae23d4123823909564b321bec44d089233b4226844508820fe482b84d105c60df4bf144d1a0720d4c219843d197d133e91582ae893b1ecc1e8c7ad093a0e0c1ba846f07a2133c6df8b0e899f088c8c48cea88df4ed43b7846e893b1eb41c186f106ea088c3168ab907060dd43c0846f16020e0c1ba878108de18b40e4849d086633749b484352e1512ae08480cf0bf205d40bd806d256112763c0838306ea31fc237c6f1044618b433488b30b424ed445a88b7117222ec69485fd0bf247a4402887d11b6110412384f70f560424036872725421d5a1e8d24724962c3a1bac38905860e0c316863f1e1646942378b7d2b3e18ecb2886912e7215fc2da92b703aa1ddc96688e925de0f3c1ba83d1179a2f1c266964087a307543bb92cd11d24bbc1e983d111e2475c475888124fa1bc4316864913aa59043d086450c9e1e4c24e84d1099e12acad846498de218b433b896519022f4c326864b0c821924b80935909561cac36b91ff2b9511be1c183890c7e3c2c8d292232b3e18ecb2886912e7216d42378b88a56f2e845cc949d17352e265c88b81171256345c5446f8c7e18ec1c48f0b234a5944b9c8245080611ba911cf0b0f6646963d68b7ca2c751942bb506f81f205d2828d3cd02e93c2e31f83830c5a414437893b50b42319c2fc88b911523c2c9ce876b16f5414631f83830c5a4ed463385fd0eee22d48f492651a9a2dc45b7932916d93c2e3168dcd8c6e50fa6b5c2b300d518fe55d83830c7e1c7c5bf4c8fa9b2218a31fc3830c7e1eb455d8b7d0de21684acb88b929b20644c0d8c8d8b4218b49b74c7fafc65bf2631c33520852626433929b2b2d21ce2d089888c7f0e0c31f8433069621ccba88ac090e70724b408b708c7f0e241c184330c7e1eb45d69247159918fe219868118c618fc4398c7f2fee2afa63fc62d2bda47a445a8c6698c72aec1fc8c632071319e2d0868a98c710f4923835316c9318678592cc98bb499c23b4b1b860e4adc17f4989916a565a1c4c3830de2262463f8c5d2d660e0c58d83890c5a1e343d988e92b3e18ec34891e90afe16d48c98c6318ce52746304c5d87061bc463f838309c21c1458d822313120e24316905707f61eccacf863b0d2215fc2da8cb5044631746468c8f11f219bc2669787192131fe63f89891ad536fe3bb91931af7520c9664d6b8f5a314263fcc7f07062c6c3408d7b1ad61eca6bdcb1b116622d48f49193131231126b5c6f10f0211843d58727116622ec46d88b910fa22a445b8805116a47a433482230c5a1e342fe85f9048e04242d0875709ee01b49504c7f87062c6c4c48c7f1ad61eb46bd82232fc136de3788ab89af71114adb4d6b844618b463786f1088a2ae26a6c6810f652fb63788bec990b064494b4c7f96360e0c4c4862d2fa6311a58dc989169d2b8e2669597116a07dca264989870618b437b8c7f04462ae44c483830dee1384382838920ae2b8c1fd843329c92b8e226898907061bdc63f84e10e0a1ecc1c4863b0d2215fcacf8c85163641040b58f3d15c6038423e8d4d10c623e4bc18dcc9a5322d445c91e911524d7c1244cb5889a2ae2642c98919092ae655c8476990b1114b914c7f8706262463f4c818c5a19dc5d0979b17a531fe37b8b7f305a5a22636d47d10cd2ae6924978f10c527563b99384931711142268bae93130e0c37b862d1316088c4c4838315721eb422089d52e052ae64c583830dee13843828ab91636410462bc43506cd2c6e1a68ae3886a006255cc98b07061bdc11187ad0c5a2ae4b7e970926c12ae637b8781044618b445988b5117247a4454878d0bfa092422087ab0e4e2ae256ec0f92f9d2b6e025829e93170e243d683830dee13844c5870520ae2b6c20484610f021eac3938ab916f92b6e3d6862d26d64ca456d97bd2eb62e7a56dd329088211245cf89d5a76a510455c498b87121eb41c186f709c21c1482b89d508121e044c58bad06b2168455c95970e4e23043d588692eed2ae62d098232b2d275637b84e10e0a415c3d683fb2e2621ce5d697f7172518fe222844917250e2631f8adb0c7e0e0c1c4862d0dee21cc111974313130d649b0487387061bdc31f83891af62b3a31fc383071218fc439822309ce314a439c63f07120e0c5b0871f8ee61c7cb98463f8706138438283890dee4c1c03c9057234a103c2198cfa89cf072431686770ee61c7c22691a111d21fdc65b864b0f1a209c273881287131eb41c184e10712103c38292e6871310cc1c4838310e618fc4c49713163526260e4981f2dfa6092439c62d2fa622cc45c887315ba1bc40e493bb0ce231b40c897cc90e719a43fd8af48c7f31bc9238ae287130e24207863f07050e26219838309c20e244c487bf10e62d544c5d82d196921ce43985e30ff601e433291a519ed0e261c18389081e18fe27087052f750e26219838309c218fc1cc85d50e0a1efc83789890712262c2d789d38b42419a4c5c98b15722d6c5aa9691088a4a04af6498b90e61fec03c8667234a2e9a439d71315810e261c4853110e526265668bad16be) (ReplayFast.packedGroup 6 0x4ebc123844102122354201896f2fba4be40c886170c3256b4ad987ab019e15fc393817506960d843aa974919fd23561ba8c488707064c04f863d0f1e0e0a3fec6f326d91f261ba8d048da7075c0d5821687070dd4671423b8e5a2ed20cbd36b176d064e1c1819306fa0dd40cb85bb23da08ec68185e319a519c66309326847710cc1ba81970f5a072468393b319dd065e3d981c906fa0dd40cb823b0da6178ca5e8d408bc707249b2423b86ea34141ba837d0476065c2f185e5116e22e440288a90de255ec6b2819b28dd065e0cb837506fa2e24682419788660dd411d85e3032e36146b387771af6512a0cbc37d032e08ea2f1c37506fa08ec6828781044619a42f292bb116e22ec220880511b61eac39386f10b421d5c3a8843d047e0ccc64c423b83260df41ba85e319fa16e433880a106ea1f2411d85e51a091f261ba8d028ce30dd41be85e3039219c40de840f0da6066c7df4671886619c2369cdb3298234fa11dc19b0cda072411188b5116e47a44028247279e08ea338c37506fa178c4f381c91a065314b7e45e3832615061ba92a719f907ce00880210371064e1ba819323aa07cc5908b1f0b2e1bc43d68b290a822c8c2da91ed2e95150637885970a3e1334396966f0f922c4c3918435193107ce1ba8cff06ea0df40c991d50f5a07cc67e8631039219dc2a085970de219c43b9864b0bc610cc0de8d3f1a7a066ca7f46718b2e36d4254841920c216d46d8454186ea47543d68cfd03921b4c25485970de2418420c85b513f507ce1be81930f5a07241ba854103e636ac3b993b31afe178c2198d3a8bc718c40cc8c61269907ce2a0819306fa1eb43fe84330cee0dd40e4863123da16d4319837d0bc61fec8ea81f31a7a5c5c6d881990ee64d3446a92ce83e719dc1ba81c90c6247b42da863306fa178c3fd857f0de207cc3388d4283e718c40e481f28ffb47b42da86330f5a18c40e483750cee27ec3fe966d0c96361c9488d6893f736c49d98d808ffb0dd40e487ad0de219dc31891ed0b6a18cc2f187fb0afe1ff4b8a81f383324d340f988d580da31d23fed1ed2daa0fe40db962d277e415a3fdcc7d18ee19c63b9864a8a83064c8ea852186ea33f21c1c37515ed064e1ba8af7070618c40e4837d04460dd40c985210a8236a46d9819b095258f446a88971142033c07091e90f96326412381ef06c2587a2a0c3751635148631881c906ea065c6d485211a8206649a687fd0f9631d48eb88f500da1bc42cb92c5259914862198375032e36a43378ab90c62088c0c885eb094e5bf465b8813115221f4378859725b1065e2f288b9039219c40c88c8c83270e0c1be837516a21fec0c98da91b66474c2198d4083270b0c31881c906fa088c1ba812d0bca22d48f482470bca22e495988b7110219a4a62867103ea369c4fd89fd032e064c02a859b00fe1f343e787b510de0354290853d0a821b0425747fb96a218c40e483750ff636a46d080a1086635040cc934d18eb19bc11187f70ff247a440282470476042406797f497130724a608cd296a30dd45a88b1b1b5236cc337819b15712d461ba87fb1b52368433791fd03222ae6b7e88ec8ff70dd455c43838f6607241be822306ea0e0c5c4866916a21fec63a8c7903364f5a5c4c6f10c6231fa5a8c6310bca1684640936f11710e0e1c1837d04460dd45c48b5103925304a6284331a7d2e2631881c904462e2463d8da10de612e4219840f1a82415c0cc86ff29e61dfc36d84410f552e2664094c1171132062f288b7100a19a49a04b89a3fa10cc69c438386fa0dd41c1863103921bc45c48c7f98f636a496f80790b2e17e49974b898cd2538a1c1c37506fa088c1c18b1b16a331ec6d48db30de619bc0cd93bb24b12c6e0e494c51a050e0e3188223157236841c191fc9573072467e91fd032219c24f3c1c9044632dc95d88131b664acc993489181420d84bd5464b8b2e47cc396851f099a2234a17864b0bfd1e4e95485eb0c6a483a395d4d911711b4e6da93b31b051936332819d0ed65a6a324d067048e4154255c2f9302912763b7944288df16842cd8d9a88d7215c20e43c5adf222421c4cd5f26a235921c1c1912dfa53ca1becb7306eb0e0c378846b06fa0dd411183890c5a11bc24e83c52b3e18ec348857f0b6a32d492582231a5a35c46ba88f90cde1334bc38d7888df0dd41c186f108d60e241be82230c5a1eb4255846f2e062ae21e2d24b013a088c1e2924908ee07142fe8867253622ccc1889e70c6e1b4c31f43c5a496088c226970f1a5a19a445994cb11f222d445b88c1032235e48f4880510d218dc23e8217078a4a8224ec46b07120df41ba96512eaa18ec24e463fa4de1396b9f847689a3012c0e044abaca25d5424ec6370322532cc19446b87061bc4255837507120df404e8403093a088c235834b0f6618ecb28821d038a5e4c97e446b92de0644201936b013a138426887b32b3e18ecb7286910afe10cc12294e508d63b6481d905d087a0d4c2728cb110f632ba268d6510c761eca255c38306fa1eb41ba8389013a100c24e896f03224dac111862d09c2532c2558d770cda08f44018807100a47a444d88612c7a35bc268834b2e0611e2268c7ad08660274b7e824b2c9604248378cb289571eb44b781ab0322100cbee936b013a088c0ee96510f024ca430096fd09560d2c23c8861100a))))) (q (q (q (ReplayFast.packedGroup 6 0x5202235c46b1201093ea4885de832f064c042959f06ea093c290809f0b72065c46a84ab1a82359c6d9876b0c464c8c47591bb263a1f12255c8d5032e021429085b90326027c127959f06ea18a43e287fb044619a434388b5116e47a440298030c7a027cac194612672071428c84ab048d23560cb8521049e064c042959f06ea23546a08db30ed6602c5dc48d58326148404f863d03ba085c0c894c9032e02142dc824f06ea18a430182230cd21a1c45a88b723d22014ad680cf02ee042412385fd26fa31e46578c548c072e145db89e716ad065e0cb83750326524c0424197832e088c0c98521013e18f43c780850b720dd431486690d0e22d445b91e9100a180c0c895ad019e05dc0848247038a17f40ea88d525f1180e04f863d0da616e4b05896f2c9e085c99c81c50a32144c12396f3096e0424bea8024832f064c290809f0c7a1b4c3c780850b72582c127959f06ea19dc0cb8b951772253433281d513f206440d88b890806180c97c860f03b6009429380f10cc6030c0bb4b898eee188c2e58b57301a1ff4a4488eb099646eca2249f98c462534acf8bb9013e18f43c78b950da616e4b05896f2c9e4ce45ab85130ffa12dc479802525365a0ca58858f176927d62c78d9c913b148c2a8814d0aed1fee31e809f08124cfc97c861703ae144c25b81c08f8b18f433b8b85172a2edc5dc876b03aa1ddc311866526221f140c886eb226d150620197dc89c71e3c92b8093010e06ac01283838a4e03c42a8424f8a8202160c983751712138c31680851b5218ec3d686911b5615fc2da87731b4a13343969653291d02162718c6103260dd463e83830c761eb4348966d0afe16d40429671196502160c983830c76138c3d686910afe16d463f866f04460dd463e966d0c5a318437880850ff602744fa949d1a7a36b46b1896f0952075422a81912c7a225c44e91e9019e03841278c9902125fe24facd431b6a36c4658896e810b1bc465a949d1b5a27d46b189f9010932d6b36862d0cee36d46b48db10b965da263ec4e318c2064c1ba83830c761eb434896510afe16d463e958719675dcc6da4c7d98fa1bc4a4e8d3d1b5a1e3c92b806d032253ba63ecd431b6a31f46d892570dee32c6266819110f50e0e2718c6117120dd41c18d412b0e36ca640c60f03b64b1a3fdc62d0cee317c0ea87fa98c30dd40c98b890c6e138c6308da90f5a47b46d5857f0b6a1dccbc18da5111a240ca044c6189c60dd463087b323da15fc2da8d07293a340263fc375177652745da44d989b2186a63ac243193131861ba8b890f5a3412271c37509c6475467e4b8986ea2e2463a8c6118fe3584a298da698ff31845c4868109c60dd463f4c7597121a04271838303260dd463a8c811b4e2ecc657d1bd230932061ba81930d020e0c2718b8918ea31fe9f08d0298eb18a469d8d3f0b2a199c9eb84a90d0a064445c9755115221f462a86f725b12e2634084e306ea2e2463a97f71ac131d631486670d02138c2ca868506ea2e2445c88a90de25fcc3c64c6186ea1a041c18cd293f727ec5ca4b8986ea064c34084e31a9a18dc0ee85cd0c5219f43c0861b09961bc45c48bb30cd21a1c45c85a11b992e2631485950cce1a146e688b896a31cb4a1a92be93fb53c437f4755809a144a271c7c906ea064c271809f19f9138e271875493cf18a4332876b29da5d123aac37519fd138e314838303260dd433384e30eaa279c5a889fd04461a1c45a88b723d220145c481912b5a033c0708c9906c205fc0ba857f021257f463a4b898cce18a434388b91152064c1ba958317121ddc66992f31a0527f61c183750b3631840c889fd176d31d669393c71ac9318631486670b361a1445c88a903260dd4ac18b890eee2e149798bb6971322e445488b72376349c6b2876b2ece55343c44b519a72357c6cf87770ed655fa4f3c37503260e0c27187550cce18a44f38b1b03220df41118687116a22dc8f481f7100a56b406780e119320d840bf81750b66042412385fb03aa358c28f8b8c9637179c0c949e78c6e199c314846f0d0a22dc954880530062ec23aad4c92ca25d5469c8637032211bc9e38d9e89c70e0c333837509c61d540c983830c7a4cfc0c886670c52166c34288b7100a51bc2cd81930c7a4cfc0c8837513ce27f69e38b8493cf0dd45db47558c5234e46398d9f08de1dac342924d2e89138e0c9863707064cfc0c886670c520dd4a408b7287134f1c669408588aa02121c1c7b30f920e0cbfb87550cd20e0c3168687117221f445484e103264dac1ba84e31aca35849eb8595032225bc62f86f725ae0e22271c7550cd20e0c3168687117221f433e84e103264dac1ba867703ba1e044f3806d013a1c144fe8da72f5a11bc27b84f91c6e132c2fd85f90c36138c1058ab98bb23f124fec62d0b2a1bc427c84a91a05279e0c983fb0cd218b434388b7100a064cc0182148eab0e0c316819326d60dd43aa896f13ce2ecc2ca955b117222a44fdd46316ad279e4f3936b0eaa0854036862d09c211bc3788bb32ab622e443e84f909522eda4f3c3fb17291d560c88bb327ae2eda1c1c3751a0a0dd41be83830c521d54a5a8d068eab0dd40c987550a412356201937d18bd1d5604f863d0f1e338a1c1c37d06ea148468281930c7a027c111936b06ea18a43348687116a22dc45d91e9100a236c1c181d52aee) (ReplayFast.packedGroup 6 0x18b437892f715ca5e0c4819639192e15945f38375089a299c1ae91de8acb076411792592c6a198c3d085650e5a327a97bd1ed0afe18cc3b9871f2f062f9c4819639192e49cc64a844b0f421cb464f85b527fe299a93fd5a924fe58e2973c1f724fa157a971c1912da94b7e2ba857909b6048296ed089213e0b3483a4fd19fa20e7c85152d9a0720b4c82b52d78962525a967c6670b3a1a223f3c7e726354b1e0c381b8a58b09a40ec93d325614aee051968aa56f11cc04250c78f021eaa2afc55f0aba17e4a034dcd8236431a6dfc3fd25f11e8e45a927d2c7222e43b981cd089620f22c8c59106fa22d46df8dcc849b093412585fb0bfa1944329856125c61e8a449c51f0b0e043433780db0446091c4498811102a22043f69484a56307641348260a557003c006842706760c7435483949d2b1b0429c8e94a54b00a435b8539254313b425652918892075411192fca50318ec3d686910b5a46469408ca48c971eb46528c9d23aa326c2cb86f125422b943258c9f0b6a4a42325c62d0b2e1dcc33a966f099a192c64b8b51038a0724220919117cd4a868ea8c9b0c763c7434885b5193d4a4664d8c9d23da5cf4650528f86ba4c84a685281993e1ce43969044a4b311042239191192d488e92e8c96a3ff0734b8248c38cd2230a8f9c05d05c20af204cc26703ba0ff48df809911ed474e3348686a37b040c96e51a583ce0fba8c4c19b11d9458e1148445049545362269676a26f08a43ca93730d150df60fb91e906f93736344868b0c8637322f6ccbf116a17b2606d4e51819431e136963e8bb7187c2ed506f8efa516a830c6292d594176310963ca07718f4b2740cb8e2e032a7d3c62d29193c762c2949c9e17164ca2e4ed98b9a558a763c63128353a5601a8ec69c73188ca7444198b0a1062716c5250e31369e114927d23d21e54b0b4ced83aa33b22f6c10d0b22369c34586470c8617b4125941f2d7537362f888929b7f191c3444893821a224c2ae4197821a16446d38689088222d43d591e903ee1c9c0cb4db785c60db22d1c5a32b2d36b61a6847c9b4f16443448cbf11692cd68f4927d0f3e1e84329961291df113442f886711de49f494d8b350bed35ee45a86889aef4a043444a6194c201d46414d7580960a9a6b8c42107e535be25284a10aa5359678e813b1f4d353e2e985d1072535062dc932c9a531e842fc963093eb16844fa4ced8ef2468265fc1f723d20434126824b0bf64f2244ec629113932c60518cb0996b4a0c34547c588061f12659c5b32d3132c631e9519043531fe30483f498fb112423d4c798b1e353a630c52701993156bab8d0a9713173ca594b8583925a0258dd1fb0d9e5d5c2634ab98b4e1a2a4fdc5a10b4e2a823a8c6f10ea127e62a985550a4617124e9c08f238123562918578914b1dac99148a3aa2a009244ec6652d291fee0e4953c8bb719942ed47c9888a60ba3e2c0a323811bde33d93088c9312fc2f44603821a51222d5c6290de2319c2d088b92f964dba0cbc1970b22511a1bec10d06f90dfe1aa94aa86fb511c0cbc5fb0abd045629185ab28e502161ba8193010a567c0cb84e106fe045404e837d1a8231ec37b860304120274b6c4603ab3e31ec37b8bb90bce36cc2efc76b263a4bdc3c4437d86fa064c08a809d00da0dfc0cb862d09c202141ba87050de216842ef8603195e340a301c7c516ad177e69f918513a622e42d7887d26b234f21bec193022a2c6c10481970326045404e86f109c25b6208ac193010a567c3e481150bbe0df41bf81970c5a02141ba86f10c0616842d787fb044619a434293b5116a17f48f486488ff72edc5ca8b850cca1dacbf846038de2180c3fd8caf276a1ddc6b247fb8c5a19dc5db8b952f3a2ed2301c62d0cee349c69e979d1a7d04562ef8197010a064c1ba8637274a179c0d985a10ff6253c4a686030b5e148ca8a802501e204523fdc1970c5a064c2f381910b42190633498130d09180e3168677172a2ed40ea87770de21334a1f9489117219043414115822a05da2efc37d06fe065c0c983752ca25d5431b8191113a2e145db85a1278d0df61bf8197010a064c1ba867706fa102410a81910a42180c2048637043a071420486f109c21c143168b9513f61ddc47985a1229a3a5445285af099a2ed21bec375032e1bc4270870506fe18b404281932b3e07742ef857f06fa19a434287b31c7238dc45c87810ff622766818caf19a51fee3168637255637323e2cbb70ed652c492697b28bbf065c37884e10e0a274a271cf0d21520b1c863437f83260214acf87c906fe064c9b581970c5a0dd427182230cd21a1c45b88b9100a22a443e93410c5a13844b787050de21e343c485f90eee35942d08ab909e1138e1bf8193010a4dac0cb862d06ea19dc4a78b95176e25340ea87770b96199434188b51172228c45484cb099a27ec5da840312de5f742d78523277a06ac8b1437f83260214acf83751a0a064c2ef806d07f607740cb862d010a567c1ba87c50cd21a1c45c887d0f661e04b2c87fb06fe15fc2d786f126b234021bfc551094a198429384e325ea082c1bf47fb8cd21a1c45b880504464a923e2c1930bbe0274036808526d6065c3168375176e2d5c33286f70b421a0c45c887d26b213dc5da84cb0b5e22722efc193010a0dd4a49837d03260fec10a8191032e148631684ab8cd2)) (q (ReplayFast.packedGroup 6 0x4b8697b92e083e307340f854a183b215042019107043a08642e0808d03565282a9bc26d24e541760e69536903319a4113881581b255bc344455f9032242440a888f021a1cb42af45f7920220443ca85f724c901c6031812480df01c40374897912e4172aa7c04f2a9d554eb1d8394aa9b09f413d81d927f9551e336819b088a23b2aa0c44d1b4e4a32a02d4052961546633293809313262423d4eb18e821d2c758550584464bf423c85fd10be218493e88050f3b4cd43ce54ff833617720c9c2790325225e44b81f728cd53be0cc94ef0472201c40292b310c207b40a0847ca9df04fc09e898f88fa263c0f6539b91d623cc47a88051dd621a40cc8239273607b29edc65127b54dee9bd8238a9db08bc0ec826504b950d60ec82652c694bd60ec826524e250d497a544fa6be1a222c3c22301b6161ca2754e9813a086a9cdc13b08f922b60e488ac8e271c4c2975357a5665c9a3f7c7ef10cd4a8633085b9096e03dc2a749fd8d9a27f2940c3b52531477e30d850504394646146828907d51ede35d92a08d2748ac90591eb0d261eda83bd19120ee0b3c2715191851e0b5427147e78a3e1f9c2ad47a18ee61e828c5c4b30a99441e2019079814646fa651d39b0d0d327e3b596ee86b71bcc1ad4c9da50a179264ac0dd0a7d3206146828b08592cd62e883948a7714ec39e84f08f9318b49ab47298e0a0be417d82148ce30174aeb434fad0e32641a7835514bd192e06381248acb3ccc0978ed48a071f245f8844317e5039627680e489ef19f4b02444f865a41e202fc50300be137a209ccef17ea113c671437588260f0c670427583ae3202137c77325e5035e12c96c281a3328c0688ae5193a0dd413a8b63003232641348be7089a088c1398a670d1e0dac1ae968908f65f6c42f8c95166a0ffc3a1910681a3328c1ba8991131a18c45b184f717ce09bc1368c9914ce1eb465287730aca06641ae936908fa072c0e3885f10c2218c93e88051152536499a823923161bb4377879b01a2035c3b287288acb324c27b8be706ea09bc64c92ff0866325a27bc3750f5a3294935849519310dd61ba8ae50f5a1ec43388ca486eb13dc1ba8a6689ef567c325437589ee32543d88c990f5a329422583750aca326a46cc10925890dd61ae83751942188c37891de9133110c23a44f78c761ec464c88d9117a4ae427b8c9b14ce226403b8c4091b3192c3d687b1193222648c844f78c761a442bf88bd257216b464d8a67193e18b437884cd09ee21f446c87ad0f62329464c872d06ba1d5a44cc899193b1eb46524899a992326c23981dd0c760ffc10c8191043a01b4533836b06ba0dd4650889925023272a72c63b04e65942a71d26708f153160b3815104b552f608d958ea9770bbc57754b5831245e422c8394a69f19b49a7437d8b260df2a59c26526fd52ae12a95f4a93b0b9caf142018426080430d522d805a56fc9169176a8b70baca2d54938682540a1efc3df2dad52462138394a91f07641349634a91b07dc93e92bf0bf21e6aa44c63113a921663ca822908a62162a42c1c10435520e0cc94baa6571e54228837326564dd2a40cc6d08f151f69f186b2911316b446a456984d218ec0f286790f02119414a92b123ee197c348861b0ad2222231fc779089618faa3dc0690579501697388b4a70318a49c048ef90be23bc473927d0bde5012a3bc77324dd44de89b8da7116932d63158cb508ed4c560cc93148f831f0441a5469889a2cd494651efa18e1e0490183f4965b47bc3db4aad8f521ce2530c6e1245d28b65168a6100f201cc5564a2d945a2cb2a32c6cb098d517e38695c2a03714cc27584ac87c30e6c1cf901a87bf0f7c1f0545d86420d9aa2dc341076e0a82189c70d0625512636694478dc21bfaa22c0fd017a096a054c015001a02a2a21d5552aa6144a970c62f25c15106026854ea86b0564a0fc22b04b5506e7df929920914d0622e81e52ace099c1fe822b26822b84303922f07de1a8c1ca54098cde5b54b168191094e5ed411c540783b6099408b825aa7d7027c31e84b31e2616e4c0b8513035a0c3c07893eaa7c30864a3d8214883f1de420f48e58b0a541223fc47f08150e36195838c834b060c2ec875d034a23943b653d387aa0e3a9e7c017003a049281dc00b002e070481d4b518b0a2d429e4c5852ca94ef60c38234a75f1cb49734bc98cca199c3348bc8a73b199c9c2c6292a8d19063148640a6e718a49ef536f8446517a9b2c26d23a94d86967935faafa051a96cd2d9201d4d76628834d1945493635d84ed0106568c25647878c521bc4341924d0f0d4d4694d94b0a683087410c805b007e566299cc041265f1b34152532d8ba617340e053218d5e004c1ca81c128d20fba98dc63703665a3a988c055005204bc03f53078d7621ac256886f10510316062831ea60b4c740d188a1101a08e297bc5f10bf613da38fc3b70605078eaa0959303c6098a028c63500a119c692c8c9925ee326c38f8be70ce22d8a97bc7990acb32648ea96470ac9464664c8c4106ce5a1c37991912082591c38252598f321eca338c77325fe325c9398c95089607343388ca106ea328c2f294c10f4519c60e694c5260a19c4651883d1936218c8ea847b06ba299a1bad1ed0f321ec464c8375193616f42d8856594ce0dac1ae919086eb1ec464c91ed0afe18cc2e686790ee6) (q (ReplayFast.packedGroup 6 0x56de07080d9156556ce3c087b28d731ae4276830cab630cec1d884272cd54d6638695a09033169c40c4a5da20e2972785cf0b26b1565e98f8d129d6f04c475b55878142530aa8ed51d054954ee379953aaaff1ddc9c2553b8b1e4e12a61c2ff29860c22a02c58f0e5a5012429c4510ef2214c9ba550d84b61984956528d8de22752694c35d089634a494641f1839a1ddc225967f03e211ea63ec77706ba4b348ed8c7c931f06644c744b78a32145425b830ea84713342c5872d2a76500296fc0750de2169496688f111e6475c77592e0993f06643368c9e9d330664c1047c180523a6205bc5f7276622fc4028857114e073c0e99297083a02dc0d087110f814b5ebc1888ca5271bc48365245801a0a9a90ec40f24060fca429c853231d22c6458876ca31f07348c74f319e624b3a71cc76b0eee38e28f5c3fd28e946f634385f124c917ce2c985f29a5349f40fb872d0b2634a2449c22324911f9e086835d112617ec3f345f3889a09322afd64d0be62402126c72d0abe043412651afa4821e7a8c4c44708f146061b796871e653c6606d8f1891ff163447f50558d020342829c66d263140f691b92d6a06b04b48de502f844651bc90e8248a05b174ca864f31a3664c7a408d1811e62204210fc21f08591f063e08310a053431483a839d2175407694981ee9dbf3bbc77182c51dbd406e3518783072a0fba80bc03f2845405605d9174913f1dac44f5013839a40266569293264d401e3bd83908f6f00bc3db4fb9813a09ea7cbc7c519853e4e85f82d3216d3ce62dc85509e63201498f44c3809a130a797c62b298d0ae615d95db05721a9400595249da7007c011823517113b3e0ce889c897718d494e92a9097623226f4c66d2311161e33785869a8f4a4ca734c59844653ca3adc42107560e4202cc05923d6043c3f1882c824f096406192df024d0a8e024924480130024151959680130a8c004905305463164193903906420cb46a390550eb63cda6a3c32123f60bbc3a490568eb705ac6a342a3801231641968327205e0c84151875b1e7246bc8fd475b876e52a491986cf20250a8e151900b0eb63cb26a3c54b02051d6e6a3848b06d50b86915886a85470a8c170410180921d6c08042a3876e37a481e96a11e65002662c832d064e40bc190800905460b841db8de91e6657d48204de9876e0baca5d92331e790b868059017091655fa151d59700120a8c82b41a58d820692151cc59065a0c9c79b832105460bbc81c400998b20cb4193902f0642002427684e91bd20b841db8ecf24660a7c0208eb69d9f0bac1788ed485c3402c7968ecf09160b84adb4ed18c6e4a726f4d02f18b237a400484e909da0cb47968321064e402c1708ed29bd3002427684e118b20cb419383211dae40e479b82ed008256ca170c16302d63b6a004cc59065a0c9c81782e10012402c7999233076e40e2004c2e118b237a4196832100123b4414f94930542002c75b8697057a316c7974ed1876e3cda004c6c109360a0c91983bd07620edc768816302a205ac7cb80b51dae41547df9049005e01540044ed1864256c2004d01b030600226f4cc59205e0cb47968de91a8f05ac6a34de9864256c4170cc59205e0b840178de91da23b3c17b95969da337a417582ed1dad37a6193900b1daa0bc481c42e198b20c9c81782e10daa3cc417086d51da240bc17086d5200e0b7cacb4d478e924052170cc59064e40bc1708d471e620b846a38ed1205e0b8462c832d06423cb47c981511da50b861618de918b20c9c81791eb0d820c8439184ad10ee1f541708f31a016407c16d903885c30b0c170805500fe04b4769c49306d53b4617582d920410b861708ed105b23b3a170c2e105da401a6f4c6c12b0e20a26a3cc5b18b20cb4193902f0642351c6f482ed1e5a3e4c01e816328f137a6190900b1e663e5402095ec9a8f0c847678ed51d6e3b0c0238de898b713b40178723260d316681595c3205a351c81790090642316417595f3204d316681a83b70d82138414f92330542002c007804b00823cc434b869b0d9a3ee4769853920621764186886d24562004b09903518b20b3c80e82bf07820f5caef902898b331649538c5a861b00e418655c3a05640bc804804f06421b3c1db82a69a8f40bc80495fd1a8e0bac8154d47abfa40bc80483211a8e40c4ae194ba9a8f40bc80483211a8e4a9602583bd053d351eaf18ed3205e402419091fb205a13b47dc96051e624a94436922b2bae003cae182a1206a1a6c2ec902b1a8e584e1cf902907260f041eb901d0563015c36a82cf0561351eaa78d46ac0b011caeb55fda05e40241909555109e011caeb902f2012409caf9902aabeb1b34a5455f385e61d2c81855e3a05e4024af182f1205557b60a69478abc70c8402095d7853e570e1db902aab67058cad955b785ee0d92ad9c0a901f940be147902f2b2d56c6249836ea05f0cc4195902709160c84817957f85f20d9a817d57f06620cac813848b066a3cc41908749205e05ac1b555ad830657caad1c48108cd37a605d8de8ab2f403c195902aab2721dc3ea8080ab0f21bc39184acaaff40c4195906aaafb10a47885563a0d613b483244c9899247f4907555b8642040a91cc5d90072060c3ae839f24715556aaa8333065a409aaaad033064a410a427cf331e7e0c9c79841f183e2213a97bc2730109) (ReplayFast.packedGroup 6 0x1dcc12287b30d1e25b44998221049232dc2fd8b51128e24bc48c959f140d254e49583f7112e09144d986ab0d4a28043d68a050e661cb4347893313e2251eb1484a104ed24ce270858b0de25bdc8b6492b87ee065c44b824513661a0431495f50f66163c34588b7237624ac4a78669126627443bb9577130e57cc9c24933a652584c4e3931d13fd24ae44b819707ee1a043d980130046007c00d9775125655244a3492b912e0fdc34089b30f6619a44959549032d17fe06c814687ef1ec44df86ab0d4a065c3d78733112e26cc31483f7124a09c42c7868b116a47a40fb85ff124258742c845ff8b1e180c48843f78c521ebc0e489331132242c2ff91d3298222d445c81f724fa22a44a989cd141e1bc41fb957b13bd254ea6b942313ae0fdc4e445ffadee19ccac2896712a61cb43b984cd13023abc2ff4933928607a431491d3116e201449949c59346535c4e14981911a240ca114979abb626a244bc9692bb6065a29ed54d2a3508dea33888b110219bc28f86730952225c94482370a7925b633c8b88849b164c126424b8446092a4afc0092085256e06e8f8a92af5f0ca73493d813e47022acc6670a3e1564a46879b116a17bc3424931837624c20cbc197135124ce11189b912462492498c72d1f923fa4492492b935a250c4d191930b1e35da489d29b2ab1065e4a18913032e19a44d986290b1e1a1445a927d123a1ebc4e149238cd24c62250c63d0942128c2888513014658ba48ec795282d244e4df87b1032d0fb617996dc872f18f4b28961a832f0e5c4d689b30026173c01184a3003e006c0cb891d07da163c49589471226248c31e84f724fe259a489c013004626cc4d68397032e24741f6801f0036163c49589470c521a2c93f88b512ce47a405689129257110c4958cb5124524ae3bb84a1094618f404f960b0a2e255c375939c87db18a40098023003e006c11388b30cd222d445b88c123d22014434823d25aa064449883ed195a24cc49589c52c364e443e2896d038a4992499c669044e22cc45b8805047a0644492863d013e5d64b0d4931937219a411388b3116e201411e81910942256a48ec397032e58a44df491b84ca076497c4197872e26b44d98197127a257c1138931123a1eb4339892126721e54b1c96e3123524c64af866d044e1284252893106ba25e4b3f8933144218f4b0689db08865fa406780db0aa62852498c95f044e188c1f6866d12f20d7499c967f0c7224c44c087ad12692606009801f06ba4ce407f967f0f5a07744c08939139a09a406d9107087a4602498c35d2cfe19e449887ad2c6226024bcd72f195924c611389311256036c22197e892bf257c486835d2cfe1eb44b3493d832e26b449e8a7d14360d74b3f87ad143d24f648583969273288499c8d16832f0e5c4d684a1032e24e44598669116e201494b8191127a256e31a85e8927b22cc46088692e8229f249cc95b121718d444cc4a12539065e4d683971366004c011801f00361994485890d0b1e0d749c0868912ce230443481971132251a0cbc781136619940cb8913ac0a24e2485c6650b9e128c11388b3270222dc460880510d232b411f92d5127a242c4908949122524f606788b3118221a496a85cf0946036c49e8d6f1a2e24c44a4c63d09ed24f625084a50aa627622abc795088e1cb48d74397872e128476885568b1321148c6455794120e5c4df89b30c52163c34588b7100a10540c885890aae248a2c4c5ab12a6155e3349296882b12842f5439794120e5c50c85bf2dee26bc25086f122ca26c425489b8872f26b450483971436370420a867f0942004c2528023003e006c5c48949044222cc33488b7100a50a411f4415943610444bc8445226e287c33e8ed2872f26bc2e58a09135a4184b7b89b315c64a4c33285890d0a22d445d88db1bd656dc33f927d2c7226cc20886730942129435586af0046007c37885530a9a03e40b5815312ce24f418e83532c0a2e2498090d31f520e5c110855721fa105444a55b7894212942e2854c9bd726b420884a50b9e008c00f82351bd6198a949ca0912bd3ece0868fb295c728244df822713661624b0380cf1add14ee2c794b1117221f445b88810cca189c266851f095214ec5714a098f5a2822831d3bb100d3e160e697fc942f1284b164a09935a26cc50492ff130357b44c08445248e5e9c49a92f7124128264d686ab0d4a1ccc33c96f7136612942e786630442285c3ca96390e5a589c480826d252619cc250962b2c5a28245034a178cf212942e786630442283c378862d1366162c4b396f70942004c252801f2c5a287c83183ed139a10f407e90550aa656dc2e08a171f09418e250826d2c56285c831563183b259a2b13d63912061dcca9c844712320d74b3e53018b164c02b0fd06d1f361cb40868920ac2f02144b456138b9e128c31b84f6ac0b1aac3528737284d57f613697d8abeb1a0413c55f38dd61bc4b1389f0a673128425285b70a993c2e2c9862d0de213347854fe9833626e27e8d3391fd20e747e855ed8452089c49c4f19821a3c62504c51f251228223cfc7950e5a1e7aaf1c373088644a2aefc223252a4d32aedc67f045e2e22aa4d5492eb9575e113866928ff51fc11e53399fd23fdc1cd90a285eb0bd499c5377a6ee200a7abcf471eae0cac7bf55c3affe08e2308c6110c1a1c5c18b842b0cc5)))) (q (q (ReplayFast.packedGroup 6 0x283c0f5876d06f24024221928716d117264dc8e6487930a4c41187d3188239cc82a8e690b9a06441dc899d195232ac6fc80330e9639a473882fd05ce377c72f813b00ae01ec395918485a739a424785cd05860b4c16282d1003239c472f8ddf2b36576473683d71cce1b1471289251c290f1e1d58e66855f015c2e485cd15da2ba431183c9078e1b641574a2f9cde270e0b98e24937f1cf473949b98e9639ca4d8c4e109da13bc736946b1cdd26be02a813500fd26b63a08e72935314243a78e6e93471a3c2e3499d808a4cb24c9c1611c4924962e685d3007e24924c1c12f0276382c71280611cc925e63a48e729287250c7124969807a173c2e980bb2fd9250e2e685d3124b080c0dd46e78dce01ea488d7ef2c120c9487248c7afde442a439c873065e0ccc192908290e721047a483231eb9210619383311e8520be19783331cad11b6190836a80c30954243806102b60dac21a846c8fbb10d482a4061890e056c12a827b0d1e09dc31d94ab0f4e018433d865d0fb9049e29c8ea280c3056c3d48127295615bc3d4815b04aa1a3c2ba865d00c11c3e29b8ea48d5710847e8469d8d3a167c2cd8aae8d3b2aac2d38dbc8adf19ec305856f0cc5048600b801d02410186030852b024117fe30a83f080c30184032868d0bfd1a4e4fc85c68bff19ec3d3861a87ef1c3c1fb44158e1e02cc1fbd5cb10820c4208ac35d14fd02b6b2f8f66803f482c349882f2195006e00d87ad0159006e056801b0f6226b200dc1150fda21940568a011386006c00f8a070242576c1fb89a8822b02b450080130946129435586a50e6a15d42d689b11222281c0849197128502b600984a50d56128c35289bf022a17fc4d680ad0e6a281c4e185750212046c2d98969135e453443940ad937e045400980ad0212046c4b488c700260454056811b12d204244df85ff1286585c459937302ba22e42fe84a111524b344d740ad928602b449281150bfe26b44df841512d2129400984a30aee15fc352869d0b5e26c42be872727da26bc4eb88bb11b6599c4c988b523d2173c8c989a32c2613dc37e961713720844109981902e623e44c19765133902b608a85ff135a26fc20a8969002612949f689af13ae22d48f484a30aee16bc0568ae3135110564df8013094a4fb44d789d7118221a425185770b5e26c43338943145e25e449289bf135e275c45b8805252e32b40c88415137128be13294b303b226a413092d508ca268a463c9250c5607249ef89428bff17fc4b481150d4a1aac4df8013094a128c3d78735138615d42d789b10cce231c21789a88bff0454009811b1661045651789bf122204544d789d711821fc42d38b310212250c2ff843b132517fe1aa85fe96631ebc5034115922204541aa8993087628ba08aca2f137e24442d395a911821fc44a187af00261aac3528735140e0454084919513612c6e334928e945f26fc48885a72b5223044348a2f08fa26b2571c9bf1362166c33380130cf6250c34488b7100a12942e7866304425f5c21a8992945f26b41ae8910895f13b425740718176054c2b5807091df113447744138a06104a515c02f260d2886017924c8e6300ec3984a1b8052574a50cc63129cd1b1636292388d871894a7f438d8d860e3250ac32728bd282650495b0941f0e7cad6475b87aa1d6a186c6c5061928261d892aa8123079c0484a07ac42004a500d623002527fe665801293bf18b4a1f449b893652fa4edc63129e5180e2c98602849f188c127466b8c4619aa4ecc2fd2cb9107e0278b1a86ff167c1bf41d583aa107a452c6231149275e3138c6681230244b2b49cd889a57824e4c3bd009606e24e3c301041e0c0a033c4710582019c91b49c58b3a4d824d9c1d92b164e224c3c03d28f125b6584819b17211cc6364873104fd0eee02583bb053d254eabe91c2928f0cc41998f2c92730b2c76f4935926a3b8c85b82d7217d24d649a82cb059a3c0249aceef059e4422499c93512664b7249acf9320e924ce16282c9221124c65158a2f0b3e2cc2497c6c32b4924ae838892b0e821d14835492ba0861cf4820491987364122486c22d0e75242e0f28ae0912f1a6c9c145ed8cd24dba2c8d2d10c324aba224c19127210fde2238476872f163c6b9434d838200940ed88fa832f0d344074123880653a2009c19700261ebc09183f7112e26cc04283971402253c48b86290b2204349ef872703aa5d744e84397832e004c3d78123112e0fdc355808513661a9448885930e6e5d744df85ed0892268a009c9b3112e0fdc09186ab0d4a1ccc4a189c3137e1cb400980230c52474c2c888b503ee49f4a1189c5122226bc1cb890b1261048e1fb86ab0d4a1eb4399890d112e09144d9801f00361ec4502872d010a048c48b810d1f39243644b89b3123211cc4b380850be6243248cc89708e61aac35287330d0209144d98013003e006c042812312324ce407f892b12423c6449c492b8be6244248cc473010a5bdcb0f86f1141e17cc48c43f792560fdc3d689be87ef1aac352873312a624ac1fb8897136624bc3968a210d1e26cc44b83f71256254c35586a50e6624bc3968a2112ce09140098023128e5bdc507858b0de224cc97b8a17126a06ec50f819b1ff924ce44b82451366007c00d81231f662482497c245125e28843478933128e283a497c773089a17cc9ee890724a6) (q (ReplayFast.packedGroup 6 0x972157c19913b50a661ff83de852f105c149c85510bd0a461b883f4824f174c59a40ab8156049c75441eb87f6086a0d4c25502ba09ea0d3c50927c9069670e8eb30bb23a920c1c65d0b9a51543fa85070aa105561808933188102ae29a870e80e33a7c2ec8e92806f095413c4007800e391401b80ab05ea0edc73440378156001c7228e69076e377c01b8e650cba173436682f300e239e491992292dba002c6fc8e6d0aa6385473985390bb232246a582cb073e397c73383d7293902ae73880370b91029e02583bd038102962e685d30c1e1804a42407185e64cba02ec5cd0ba6134201bc0071c8a0d0401b403b89c21fd201bc0071c8a39e401b803b05d639a201dc0071c8a0eec7344037800e391473480371ce21b34a2d40379c2a001c7228e6905d647ec73685d9006e377c015860b0c1e180437584ed0a2e00ec0f48217092e01746fc8047053e39cc1cc83ad034a399a02ec5cd19821974067805d1b76153c0b9836e80bb03845e0403b8c16180401b86eb0a2e377c73684ed0cba17345168e2502ce05cc6fc8e6f0a9e14d46dd40379cd2001c7228037076e540a01bc00706823912003c00706be3852003ce7900e2001c01b81551c4900de00381eb064200dc01d8e710d7a0e8414c882310ea01c4052805d1cda0c342748e6f02de389202ec07103d6197c32e85cf0ba6010c0558e5f051201749e693d0814b001c1488070800f07ac1908037007639c435e83a10532206c91580711cd2001c73680a51cbe02ac17b80a6815700ec73886d5059201c4021881b245607ac14785cd1cca56d470580ab1352131a055c69f12d20d22053c03b1ce21b5416480a72b6a382a053c07100860a5c73440a580e2010c73482e500ba0abc052400783d60c8401b803b1ce21af41d08299104621d441087f3103648ac0388e690ba217342e985d924620c3453e84e101560b0c1728e5f0daa56d470581a9014e00f46fc80db034e001c0c193b11cce0f041d58392835339a403882e505ee00ec14789c71c4902ae29885cd015629f201dc07103d60c8473485cd05fa566c736803b0d920a4c1af8e151cf2176453e83a10532208c43a87c324620c3429884e1015702ac05481e90352036ca848df886bf01c401f8942852f0abcb5b42938526389414781eb00e205b41a44293932601c2148c16d1c4901c61498e6f1bbe0a5c705813700aa00b41af84e100e25794400407185220a4c0388e651cd20be43ae435f80e23994734829105a30be4382429780e23994395829100e2399414b83db1cd10a5e03883c91cc90a4e0388e651cd20de414880711cca39a417c836d00e2270c732429180e239941488ddf005a39a473882d51002208c3e98297025a0b4427084ef052601d47378df91436260c705848b0c1a1ecca0e85c485a339c44bc8e6f05a226fc73b42d19ce20a5c0968ddf005a0b5440088230fa601c473282911cd20b447058055010238940f4849704f90b460388e651ce20a5c0968ddf005a0b5440088230fa6206c91582911cd2170c2608df9130639ac245836d05be397c02b93b101020f041e181e9078e102a14bcddf005a0b5440088230fa648140388e65052207ac1908e69052e39bc4df8e7705a201fc02a80571c16397c16f920285a3377c27082931bf20b4429880e70162382c0af88ae85a313844e185c6852f13bc03f805500ae382c72f82df24061d0c73b407180e239bc3a68e7280e3377c01682d11002207441c88230fa6206c915834b00e213842a58e71052e382c02a813500f60d7c4928e5e86bf07a40f583211cd20aac1af83c108e610f4205429780e2126427082910ad60a5c2e24499935a39da038c34b03d60a3c1a48ddf05a200b440088230fa626bc705829102a601c426085c31ce2377c01682d11002206c9158e691cee609c24c44c183d60c84260407185a200b440088230fa626bc705881b24561d1473b807110d6397a2a5c1eb051e0a4c1a4429782ba3892148c291052e377a260c5310a961cc473642979cca0a5c26049259cd20b9c38244c18cba1734737874f1ce2249427084eb1cda1b2ca3284c100921542492ce69028200b4168880110461f4c4d7807f1c16015c24cce5f05ce2982148ce6909320a4417c8e71052e25e4737429185220db2400c1eb064245dc3638e7885230a4414bc68f1c490a4614b8df903d6377c1908e690c161804737869104e6056c705875d052239c4a7e8c4a85231c1420784e107320a44988475d9bbe182c30082d5058e39c472f87050dc2603c28946c58d96144a14bc60102d6059c34842938b9a26c20f5ce6903d61d7416f8e5f05f239c44928ddf1cf21b1c016880105260a5c41187d300ae1b141b5812d00fe13bc517492590021b140f58e6905ee31044928de11bf1249619a8e7290030b0c3aec6c506ce07aa395c15b1c491b662768a2a8d8b07ac1e4ce6906f3125c71242d382ce09f2157c20f1c4907ae73c8e6503d60cc473941eb9cca0b4c62081eb052739a42e68399073a0e847338e151a9e0ffc0de41eb9cca0b4c62090551cd2123c64c86c70526206c410922b100248d41e48e150b9239c417e82e71bbe397c02b81eb19560abc1e082aa855f173465485d10ba60e4c6538e6707864a1a0f5cc411cd239c41738e5f05fa377c82a848f1932374c1d583f90806399c157875d0306) (ReplayFast.packedGroup 6 0xe5c6bc862929c2010c34288b911521ff4648848f20f24b2c6e440438afe163c0218dce8127099c1fe845d25160eac138958f297a39a4330815902be054c049804d1bd10e5e13381d90cd218a483a890725361a142bf80431b820e5c200891a808749c4291811b2a2a281c12d857711aa08ac02186e30e6a31e63568024872f31e49b88396a0eb4dd467443d1a52e1e340c885f907a20852461c8c319d109c61fe827108ba4a2c7348661012603dca2050718fea0d22830cbfb24ba348282bc13b2071408611397c0886f3e7421b8aff075a179446088691a06408466d504188fa0d646275021af7e3fbe21e8ca0886f3fbc7ce87af15fe34841d685e50f2a497466d88b517f649f4a0b8d19297a29f440c84371941024604888dc9fdf3e747f78ce920422bfa7f7c7af1fdd40861bc8d029ffb2bfc1d68cda9fdf33a457f95ff1a413e767ce8b7a9fd309949394f9d9f3a33da7ebc4650f0248640ec826311ba197c04b81b128b213da7e6c355289d3f2669093311f8b112c6744f9d885e3e727d9c0f906913e7668188b3118221a47ce48158b4e20527d4c7af1a413e76bdf843519413e562c792e69f2722dc8e94f61892a08f4110928a9eaf03c4992471f8e3e0c1a636c44b0c5611dc636926c9ea7036411c4c6d8c8a31b2516cab925065f1a1f4c09f14590f9e1f383e9207929869398a608f3f114c3cf455f923a147c2af4f45af062602325c63b04d2076410b454b80ca182c331856f0c950f1e2a583c7158539761968f029cb73f5c85d4ca39fc244341cf90f692d318ac651432992d243947ab83292141393e2e695271d9539361d091009c233844726839f1cb5384e7278e13073e39727a1cf91073e3dd278cc4ed10413b7e16e86e1300d15d625184a50aea004a761c4a72d253abe3b58bd69d535aa45fe4ea38ce64ea2082c01d001e04126ddcdbb1f9d39e62e686628d631ac43be802507161d8273bcc9719262d8c57283ad01a136fe0d1931d236a090a5c4cdbf171107ee105932d03f539ce00b800b038139c606c8f369cdf46dc98e4e6da1ee424c198912e98c7124c2478495085e10ec21c8e6d18c6213a736d5f91cd7002482c4e69a32252f4009938897132e248444e67808a011c7e84e658c6e378272fcccb277939162cb84a90a7d38560048e251c2a410a712c00920653856191901898c70c64afc894798c6251c80c832f1e7d318e8058c631e65382ebbf8cda90e700f44c39444889f21cc2274df9862e49ec6f5c0c904b537a624a817f0aa616fa6f0d3b72539377e7ed90e9073e43626eccfd906663c8a6e9d0d71ec20ccc87a491192220c941968fe492233c941938f2a86330c6418b869924890c7618e9216918f244446349b988a637a2227c9b91ba60cd42274dd39e8a0cac7a94dbfac2241f419390a09b772d441938fd49aef4cb43314d73803a003c07e4d4b9b4e200a665c00d2ac93306101803f037132de1998e7c996b0ccc850431d8d321a6c9d6831c995345147f783a12131329e36692149913010414f4c67a25e0e748ad4c4b86563f925c4d60f219d2da606493bc96a33f747ec83311f992cd606c93049663066431895c2964b0d2c0a081351ac91cce399892a95db134496394f88593408482b82c9201d2ba62d3935f22fd0fae7e38fc90e7a3f1215dc3eb0dca0aea571d42724060982557c6691557533c11f42bb85760af43c091a494c3544c0f282611216406c917409384e2024c10a49d383b6274a517c5b90aa90a4e22192d3052611da516c63d2725010e33080f70b5e046c2a7804302ed127645988bb11b619a41ac937d303212749744a2b9166230443497be941f148c9d049db880a55a410a49c7918221a4ba049c38bf654f24dfc7732a7226024dcc873211e43541948f6c910f036c405888728224c7a438c6c1095a21c439249b18cd24e2c8c249af95ce1e324d6d10322861d2c8a049a9a836403c1ce905a93274adc5a54233863652b418c82330cc5260e8cd96cc909f55544274979830e4ef421981c092d33d5c196833520f9250e9f7826292674434844839d21ed2496b16925b2da907d6be181f48c5f18bc43e92b327f112b63608035095920e641c813902823b0a41cced5026e3e5235ecd0f089a2fda275c61b1072186c0af81510cba154427542d58d7a0b548bb44eb82b6186c0af84eb1c6a14dc71d44eb82b6186c27585cd28aa24940ad815f126638d471d873f1c7e0cdc8f84933825a055c0ad85cd28aa001c0598dd91c3e38ec01480e70fbe1f1c1c649259c760cd470f44eb82b6057c30d84eb1c6920861678820915f02cc163832907ed13ae30d883902a2057c32e854f02ae144c0ad8dd91c6613ac29a8d08907305440ad8df2904300a4b86481d82a25482400c0091e7e40cc19490188fe71fcc2d08d088fe716542ce8a7889df015c43584ef00561ba23e1d53103791d7631995308d8b1b14382472ba8f2002ca90470f80165082364c1a329e9173e11395608b930ad41f9454b8346066459244d1801a4fea260c1dd207a0fd224cd4072719125e25883f487930a1c36787f5273e1aca1e3c19d176d0f0e0ce876b1fed0a6614c83f487771b2c94e43ad8cd252e21d5c27103ba36fa1bcc62b088656221afc44326610c361ae8a7080cf12c4033430195a2111457a42f7833a2b32172c1d904d2))) (q (ReplayFast.packedGroup 6 0x12c4a3d4cdb8c164742664c44b26ae50e2650cf5320a91f8e2238cf8821f1f8c0874c91833618942a04ae3886a0daa1e9c1dd07f61e04b2c846515fe09941308ae30236004c1e9461984d24dfa091c6070c32048a627c5ad271d30f6222948097f710d4a564beba3320e4a57fc78108ca580a574c6db2a8620aa531c463045e10b2516c73b2b5e37aa2b4c5470cc5075e00b81d7292d0a362ea856883770a340088021050e06ec1df47a38d461e8a4e2c35917b501a60ec83f3284e11940ec86e524060af413180690cbe13da4dbc35d06b2298a4dac19111b34a5ca378bf28fe3110c57a47a38d521cda3b6c11b243d1c7e0ae85548ad3068c7054541a72e539a12fd49f023e00920cfc25f04e21c640cf863b0a8215a438f8a7d0eda2fec13492c5021234846748fc52f8e34a44328d190fda5e948cb8d128edb1eb40cf471f8c7609cc38f85b50d211c7e2b487ad2b3e344c6908d1917f63f1446c93c88ad34bdc53e835d252233a22a0c25f033e1c6413885410eda29f41ae85690e3e331c5fd45698ad22fea3b6c63b04e653943d693550d225b1c38285b50e7232448364541a5ee29f43d6835d1a4211342f985411a311c7e67b967f1a411506111946908f2205c39388610212201444495968803088c22297e8833f1c6412f819f1a3e09c42a088b311821fc443488b523d21004674919317f61c7c53e97c7232e1104084853c8e3f52cc7e4454199d20d7c67b419f8e32067c2a08a7d06ba347c20080db138a042438f930f17f51c7e459866901b622dc40285c319ed15060cf871904be347c2a08fe917f5150645988b7100a19a42a09349189d15065fd8cf704ca602494b43d384ca5944302975507fe02740ee92710a8206ac9c496a3004a0f8c035c11700d5067e38c825f0e3e347c20088b3118221a48208223116622dc40297d71176236c45c887d115218a433489b5136e32842188cdb2996067c11f81911a425d5cbae8d0b0e4e0f4a38fcd1f11662304434977919ed170e113823e8a1f118c29e4437a6b608e212fcaff0a1e1c6412f84370822170c3d68777039a348422581f11d3220f41ae890314fa1e846e68c908b87492c5fd450f95fe1c6412f84370a1e33a411786790f5a54dc219930f14fa04241ae854b0b861dcc96f8cdb1a1606649cd847d131e59d442f886100da1bac93e88052d164cd4a0b8d188b870d743188d5327364da423e898f0bfa219403680752cea1fb46e486eb232e18e468985b70a31143e38c850f04bd1646bdf935b2fad143e3d68d2124d62fea21bc71904be1eb45168d2084bf2bfc3b6871904e210dc2878a7d04fa0d749ff80db0b3e4a440f8871f04be024c5748441021214f45fd425f94fa14c46e38c3d1ba208bc2c892d108c6097c30486170b86510c79d471f94fa37a467b450f8eda1ddc38c81cd078210dc337850f17d6104468f85e50b3655dca60917d270a5dd445c88c10f4620f403686eb10d21104bdf8bfb045e34846278ca119b6078c1b0871e97d72fac1bc8cf697d707343378d9725aa4c544308d51100a287c21e8cc88edb2bfc38c84371a3e1db453e866f251d1db668f84370eda2fac674930f0212046c73487272eba3242734c5e5116a07dca838d1897d709c468f876d04f21c642f288c110d25efc1388085086a2faa3b6c76d15fd37a611397808edb1c6468f876d19ed238637583f92ec91db62f288c110d25efc1d68fef19b5157e3fb87f924fa201499a9416899f1e5433a855e87a7166c37892cb0ea217e4bc4437790be218c97788a925660f4c1e787fd264655ec9f4805706ee1bb4377876d099e23826e0c6730eee1bc42c592cd099a23a47c281f72a7d28b697f8cf692271bcc9a185fd2ce91c661388d028ab314a438c427196f610bc138449d80364e22138ccf7145a370424e8d130ab229f448987b104e2347a489c7af0f62036c113866f1ba255bc46145599f52370424e8d131bd2166c2ac9075120e18a448945598f2a1e6468994bd1922156468c4de98f62347a6e7c805143d370667b8bfb0f623ea492e8d1e81bf037c9e04d798e464152648cd210e5a3462516c7b1085e28b262ac7231efd28b667b8d1f08723ff45bd4a1f844e5f5a50ec6c50a3112763d8849c91cf57744c04689847217b699b814a893b14c421bcd1f0803010c5bd40938c5228b2021cf9d1a2610dc02184010bda340c04994270e4e127423288e703b21e046cc866904ca0a54130811b00264e249508dc10d1222dc402929703225d54515801891cf509c393841111aa127653e86690b4e53441ae88b71176201446d849d252e1d5c62781910de2315246ad42708ca07643c08d9901f209949388d6f052a098439d93890cc215442a992a102be41c2461c66929a11cd606c83512fd117b67ce8ce906be010c68144019f3a010c6818bfb0cd253321e8c2270cd21114473847907a208fc09f81310bd90f46401880523d222dc8de4397a4ba36d2049c6691a424e0468140438f5e344c7ce84370cd241840ec8267008629f41388a1f143a169c31488b3116e22e440288a910fa0e5c1fe809901250e5e45988b910fa22a445b88050c5219a46bc95771922123c83c809381263722138c8c30b4e22cc45c887d115222dc40286690c520ff422e919104ce006c04c8d0b01271bc41e8404384ce076433486810126) (q (ReplayFast.packedGroup 6 0xabc68b866f149a2b5cbc18d0e95af201c9868cfa949b1eb42ad953723a62932409c55b055e1eb4409877325fe2b5c588ca7525be33c256bc55b055e18cc53d8a79110e342253dc6f122fa2936431896baf7e1f72409c6331a2e221c55886f122fa2c422adca890ab62a1c57c826d23da15fc6e686332f061c1e4c08afc8ab70abc51286331522221c59542afa54e29ec3d6855b142e30141578ad71026337c97f919f18021c1c4b5917d220626046034813949a467c54542af980a29ec3d688130b760abc74c86bd0ee6066431886f1259a45f447888f310c6201c48191d71dd611f411c93352a7a033c3cd85fb0e8e4fc427842af980a29ec3d68d2d186a088c35e82ae9a5b1eb4378917d10c65efc82a843517fe491c67d4813980a11cc3198a7b0ab609dc8f697a50afe204c9358a551e8a2962409c55b14f61eb46028a17123e296c1119247055e204c54f844104622a52602ca7b15132a1c8cd8ad0950f1eb45814a7b8f5a156cafe8a250b9a29ec5438a8b0de24bfc8be8a83130208bc37b8a8894f7156cafe8a790ab657f451281990de253644038239019e313c602898114f530160cc86f129b22c464318b0da11e11f22add2a70ab52b5e602919f1a91156e3198473025a156c13b91ed0b9a19e494e92a90eba15140c386628ab72b5c3d68b0d0ab62a44317cd3125fe35222adcb1103322b5c58686310f5a18cc2e6867929de4a743ae84a704564c24317835d2e82263c9b3885f10c217ec0fb927d100a08e499a812f0ab64bfca0b8d8a8ab736346e2855b261918be09680750c5e218c23b844120e134a63c184b1209534962bf814696231eb45888d25152316945484d25962a4bfc5974b1195ae2c3650b822f08be32041184ad7825a18cc2398b0d04ee1eb4bd28ad72106349256bc473025a09dc8f6857f15ae466c5884d259a4a474cb9a4b0d8f5a420c5868d290b5a4e3c0678d2d0ee64bfc6ab92df1a6134b68e98863100e11dc11c81991a59474e319905d22fa1bc46b64d29a106474a692d2ff1aae34cc6948d249aaf1dcc9cd8dc72cea1bc46ab51d38f5a11cc096863308d241c4a984b0da9ba5d0442f886324fa22a49668b0d162a4dd45975083886a41541a88ca095673dec79b4a9b95664bfc54d49b384ca26ca163c2c7245915d62ba952a9f9309947e44a2f81f228ba420c333108141de0a79478895f1aec25750358766420a16ac02d05a912b629c84ac930f05344c346c38cda1b0a5dbc271176d192631b8648907b073441e47e79f925282011c02326411f8e22d93408cf714c481a46118c7a477a2c0c61106350ae62c287e684eb184c13a40d78cf6035a11bc581046d0a263f18d22816b0a2415c4059816a016275bc06d20ed17de22985f68acb534c2b281351d6d474620491d095af2a4456b51d1a3b25b628e5c0c12f71328623e8861100a4b8c65048138c6641744099192a37b4bfc5f951b780da07b28dac22317fd46be3c19430a34b4bfc668519f8c62088c22692e329e508c631986790b9a54cc3ae906f2f4208c40f08497a0be1e0c24b41eb83ba07aa8cdc44d25c66082548c6332f2913d6378862d09e9295e548924b14ad2a6654f8a9922ee2a728cad2bd0e6d3216bbc8861100a3214b6a518d8de64d1c8be8862a3130c3423e51818a0611da8bed2e329b145de8b28980a2db4edcb1651658c66162cbc14c8f8de6323c9a351418b0a18cc96b94669a8f351c94b51378a8a58b21ddc3bb0df93dee3478f7a910f036c2cf866f2e8221844338805110e50ac11c512981c210de21b97bea20716ec2e685230dee5c7c1188f572e6648fa2adc6430ab5136633d878309b1440635984bd1da115cea93954b069106d62e6863709ee58343c081dd0cfa509c23286e31b3206d47eb8f110e6e15cc26d88dd03664aa27ebc1dd05330a641f741b58f0207742328d990b9a18dc27b960d036a0fec10d8069014648847eb50fd83b209948c350d78b9a18dc27b878103ba4af426d971097f72fec53144bf88c608bc640867f0b9a0794939930f284e045c089811b02ba053c9f791cb070e009425f8554a197066414950998d465b6a828c36120a1423e1ae8a80a0bf087c359504badaa1d74a99818507e1411e13997188e6758b42da85bd0b7624949df86970d321cca81bd14521320e748945011a0be40441ce904aa01740dc823839d2015420e2109298a0eb29f479880429c5b38b493092a89623492c588464983661922817d23f23853e4ea37902f100a17c47c95071a79e4662272d20f06910a4e22184e505250de60e694c106f13c4678891c2a0c34a149675041889656322f7c4e524de11dc2fe85ef2665371e0cc863e98f3076413292710cfe08bc6e394070cc631e429745778aee004a7fed29719f50de61bc8cd09f73129c7dc4fef8b4a052a7e4c403013a51427e2c26d2a6e102c7df4fb98a3a15327d4d2f50d213e767dc97589ea7108c21383ee9e770274bac4d2d9a6e110c6964365886a0d92734c9c11bd7006c0124dd18fea15526e4cbef1b2f365c6688da710bd151e2a381029b8f046ca1a4d97861a46246684d53a4824f726a8c779233d348668583f09a33088c22687348fd7076c043821c8deb1134a82462184d25e9227cc5550aa212d4a0640778b3e188403b86f5095255e43f584f88e6b1cd482a4d0b8c36) (ReplayFast.packedGroup 6 0x6dc15c8a9f190a19bc9538a9a836f11cc048843725ee03540db8ab1153e1114bbc97df112510de04884370c3218ba31fc7ad14b518669aa86188c5f10dc317855b012218cc0ec82690f5a47b498d857f2daa06b431f8dcd123e2ac4490978304be218c9588441211e11d231fc09104d247b42bf87ad03b24c6c31985c10c7e539468780132f06218c4e08c5327120d64bbb463f812209a48f685c12daa06b43d6863e8d2b08f49ad84768c7f09a40ec9271263611cc96281171cd118be21b80912b3e18663d68a80886f18cc4438a91086e18649538bf88c3318cc4438a9117ee10de04882690f5a47b468b85b71a1d037e5f4829281ab10dc8cd809101be4d5484180d51495037e21b919b0122035421b90830c321dcc06f862f208e295496688f510d225aa317c62f14aa30c461794e50a3e16148ec869517bd18be3b992cd11ea22a44348981268e2964a728be08c33567c52545ef886a34622ccc72d0eae235c0fb927d284510de21b87ad08e6024406a855b25ee2a022adc7ad17fd10de3d682b98c66221c68b92a70f5a06de5488d0e81bf024423980df25ee06dc9258a72836f06dc06f835d252218cc4438ce6836f037c1ae929115224a9c67240df857206dc04880d50c66037c9aa8a4f17d218fa06fc2b9036e037c04880d50c6610dc823827323da15fc2ad8c1518223c74609455b8ee6112c425885f10c649f4bc193dd186110de52b8a4f14aa212c2cb979085731eb40db80df01224dac06a847314b6345c60b9355208e09cc3378777186a30ec8e8862d0de2165c266851f22ca450404e89af111a220c1a58741253d06de31980df01aa221c5fc40df81220354acf8a4b01aa2a449538bf681ab024431985cd0cf2576c0ec822f04d2331c662948f0c324c6c33191ed01ae031c02f852f0a8a4a7202fc5cd0d421ab435487850c36019402f98048123156c04892ff233e037c5f980df01aa5b540c8809125fe06dc9539365087a415465c8436836f156c04880d52daa06dc0c88a170572249434f859904da4e2422085ee8b33037c2ad809125fe1dcc58842b981be156c04892ff0ee657f458840918ab618c406a96d50322037c04887ad0b32345c337862f05721af41138d47248e4a5c8c687ff0b22305c4038be500da41548be836111c11af606f87ad19f50ae623982772c8e0ae49238de914b50ae654f8c2105723652317c0910f5a166468b866f01be156cb6a819115ae201c7fe459981aa02443d6855b2daa06449538ad710c65efc23dc43d20a9024606f80d52daa06dc0c88a170c661eb43178d170cde02449b2826d24f247b434f857f0e664e241a5844108f6218443188052f064a5c6c6409181aa1eb43178d170cde037c2ad8633253a129cb6a81b70322285c2cc8091153e4a5c40288611619024606d859f1bd2504c4f4886111d61fe43f497c72a7a28644899197088207146ae8c71021202422ccc7ad0c5e345c33780df0ab618cc94e84a72daa06442cc8a9f15624a5c378917d100d16666f485991b1918be3d6855b0c625b540c892a72bfa18bc82a83532f7e4d9c43185fd115232849668ab08c5f10f406a459980ea1664a1e81ec8ab7037c54380d52daa064435e855b01be2a1c3b9879901aa5b540db8a170c6618bc6e6936504da49e48f6869f0e664e241a584412cfe2c5c58c974f1629156e06f8a8701aa5b540c8855b0d7b10f482a83530dea59fc569462f950e037c157455b81be2a1cafe82afaf1a59fc57a40df8866035606a82af01be2a0c3d680d519bd0abe06a855b055e4d943198cd7110e29c206fcaf101ab156c157862f0f5a1af454480d501be222e93591bc8b7b1dcc44540df833218c468b866f2bbe19bc2de918d033218c43198c2117ca4a5c98a80a11006201c40285fb03ee45f443086eb08fa49a43a78745257e30ea06ac6bd033218bc15780d501be44a43ee40dfa4d62fe206ac55b151216f435e81990c6218bc3d684b9055e285c31985cd0cf2293468b88a9256645f482e8ec7269a07b4a9e86eb0dda1bbc60b876512fa25ec4bf806d038a071c0e5906f24d24e7c61d86b30b0a502438480d501bd2a2631786bd055e18cc544926b17f2221c5254a898d7a0664318862f0f5a0abc3198a4d1a2e4acc443934d14b51af6544862f8ab60abc9b2862f0d7a4bfc55a8a749117147c39685850abe54f42fd92bf285e5a944454ab5a5fe18cc4438cf28d7b18bc35e855b26ca30043d68633110e19bc0cc8631153e089c94b93150ffe200c40388050bf601b40fb917d10c21bac23e968b0e9e1d1495f8ab498030abc3d68d168c5f1af42ad936509720abc50b86330b9a19e41178c011d32371c2208c81210618bc5394c018f5a4d943198d17110e2a0235ec55b26ca0abc3198afb110e2892317c1e5273e41bca99905e8ab718bc35e855b180a2a0e8cf8bee8c5f1af42ad82af180230143cc877325fe18bc96f92cd150622a46e689811a65301635e88129803204c3b98c011b9a54dc66c8cd519ae41046674c0199aa29ee96f8a7090271eb466f46bd8ab6204c600926b25fe2fcc2ad8c011d321e6440986bd14f6156a600c7ad1026156c0cc8a4d15af18c4959917d269a1bc461a4a4d855e345c3378199100e46d411e48138ab618cc409826d149a3a6422095132a612936409826d23da15fc31987ad0ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201445a81f7117219a498e819f15ea4a5c0c88c8d15f23c4cb53924315f62bf4265944c817310f45784091886a024405bc0771601024645988c110d211dc3f88af280ef0ae4048847300ee02e497b819f0cda088c186844d01a602dc82a8353080251a440b97e90e4e1cb408480e11632222458b40b7864210f40698077061a11343b9809108e602e497b819f0cda172c1118677036e2c1449389290f2a02da069c07701724adc347841100ee0c34c15844d0ee602e495b8091033e19b40968223036e1a0421a905506a6592ca3486f5102e4bf4bf4885f10c61cb40d081950bf6074c06980e124fa22a443e811127e61f843f28791107e1f4442e837b00f61ab42d48ef902da43ec210910e861b1eb4239807701724bdc58142b9812201dc0cf82af8cda088c35040b980ee088c04880b9089a0abc53e866d061a0ae482a83530802205ca3497e902121c9c3968cb911122a7215cc43d0571100622682230f2a17dcb3f880510ae170c192841c861b10cc15cc2af036e29c2157c077017202440cf866d1a3210f415780b900ee09140db8dc8855f02e403b8091033e19b42f742858cda19bc68940b98f5a0a14048819f017201dc0db8a8b153e1114aa397131462299431d908f24962a54336822308f24bf443088630bf617f440288a910fa08f40c881eb2eae01b43568ab0850b1eb405c80770122067c336835d050a345c06d82ae850b0a141ae8091033e02e43368077189e033c157c40119f50a1605c8d1d00ee088cbd3844519f502e6219875880ef0ae403b91bd08660ae431080778f3219d40db8091055e18ec1348691033e172c336830d00ee4d946e68a012b3e106424d82270f2a58e4223890110ae229c142841d093e1c4405c9639121221a448188a9088e188c3b9878d294e592c37786ed0985126e2bf8d311b1636247e4851f2ed631aa20cc6230de24e1cacf8dcd0ee64b34454898113ca363c97a866b0322192a03bc30d01220abc0cf826903b206dc03b84190935130e3b192250621126e3118a750f2a111c4ea8a7114f21bcc52e441980ee0c34048819f0c461bc49c38a7480ef0d74b3f830d055e09a40ec81b700ee18ec348857f19a233c4b2388bd220e33d4679976d188d01de1ae967f061a0244157819f04d218ec348857f036e166400d8cd1134e33d4bd28cf30fce01dc623430d81220abc0cf863b0ee606dc2398cc5198e523c2208109061a4d946e6959f086643f40c88cd70cd623946a2430d861a06dc2198a70861b0abc66284410122067c33684350e650abe20c92ff061a4d94678830d26ca0abc20c8091033e06dca9b875719c90c361868091033e0abc97f89a514ea0d7424d430d8122067c15781b708660c34538899909350abe20c82af26ca2be2157c2af036e10cc578447b8b16166220cc4191b9a02440cf847b25fe130c37893bb130233d231fc8a9130111ee20c8dcd0ee64b344548706883318fc20c847a898710d426145998de21662399d0550e6a5f1432996cb10bd10663b984188c7f18fc3b981b714f5130e3b9905508334b348ed97be857306dc04882b9033e188c20c863b26aa567c13986910f5a15fc2da8d170986302c61a8c3b0de212a4266887b09e206448eb896f24ae23c45f287fd182d130e13987ad140218ec34893550122067c31181b7098635245068fc908664bd46438d8d0f1e1ccc6b644c381224d54acf84c3036e067c3d68d170c761bc42548cdf1f921c1421e8d7922cd130e9f284c30c9510663d6841917fd1d9e76186c288330ae420c87ad26ca02440cf8b03195a402440385fd2a72343a20cc7ad057209b46e693650122067c2e5876708662c746c68d950de21064339858b099a364c7c285bb2e5235723b3c1b7012211cc69b81bd12da3f1215cc7ad057118860db8bee85732a0431090550122067c33682b919f65cbc8104621887a1e122adc66d0c410ae615c87ad211d0ae60db855b0f5a0ae4663843318150ae63d682b9036e10cc58489cb09362a2a2adc7670ab610cc21a847910ca1fb482a8767036e1eb431d8c0b151609a4a4780d90d220424692455b888233142ad4785836e337a3b3c2b90c462a1c0cd89570f5a277424d8a948eb306dc4094757a5fe188c3b9844b199250e441e87cb120623d497287a08e67110c35ec7fd23b64d4a356c6230de24fdc27a46a183364a54311819b26991a7e2c587588c7f06dc578462fa3ba4c8a310c19b24be17f4b77461995ce1e2a24dc19b0cda188c9b3847d0bfa071c0e5886110c65bbc40291bb25664eec3b382390d8607b4276849a836f02440db843791f2067a0dbc091086e06dc0cf81a3263a177ca0588a10de21bcc2fe87cb2a7a1864310826904e618fa310c63b0eee1eb43109355190e59446b64621a9d62ac4a648a648c3318643d68ad88c33186413691d50f5a2cba30cc7ad146106de04881b6886f02440cf97412f2e4c7215cc091033d06de3b9940b033d035622f840a812306dc8cd81b725fe024421b93550572035453a4437886e06dc15c80d501224bfc30c8a51183a306c8238f1d183d18660db92ff0f32035404896d5032260842208a751402269c4d94437836e0ae43cc80d501224bfcacf863314a2188454c42b9836e035431992ff0572221c9538cf2857306dc97f80d5152233c20dbc7ad08e6024421b92f701aa) (ReplayFast.packedGroup 6 0xb560db8091034207740ca88b3118221a445b91bb26624c7423e844106021e040cf8d990122584c31b806906ba292c4e284c303663cea0d0c1a1032a22cc460886900d246020dbc06917dd06860ca81a1299606440ca88b3116a47a48c98091199e23e42f38ce8834301a40ca88b3118221a423e8353086a2f9a0cac07708e649640db809100ee0b541b2837b0a3e152c2d4819f11f20654b85843d19b9065628f854b012216a40cf866d044601dc2f796fb099a0644bab841d0c4211e440b92fd2fd2218443185fb0bfa074c06780b1100a22a443e97cf0342065416180770cee36f4beb843d198519de31186f10d5a5d3450d8a131422471a310c0771b2117de3dc86ad0f9e286a266c66d2fc9107603b96fb0cda188c11180771a36343423c84cd0de2162c4308863083a201443e887e8bdf16a40cf88f900ee4ca466e45a980ee07743c083ff2cb2584c31b8f3b0366130cb7d81ad0322173427b936b013a19f411185a906965c2c2f796ab2d4e136c56e93cd0d2a11dc0bc866f10c615fcbc18dbc8bdf0d2c03b96fb0322173411185ef254e345433786948bdf40f41f8909923c516a603b81dd0f020ffcb2c96130c6e3cec0d984c32df606449b5867d044611cc23c885f10c2218c8f48855100a22a4124823d266a17f433785a92d4e17bc9668dbc8bdf2b7421f45a980ee5bec2e68cf9233a0dc41f783f107ce4a9c68a454b844602440ee80770a96067c31188f919ba0fec97d96fb0b51152e03b97090446152cb7d847910be47a412485f10b535c245758c508a9707742e6867d0f0218dc685847308c20fcc04282052551147e03b8a7e898718dc2e684f707fe1e0433e84612eba435c90c86e3093f40bc39b441d90be218c8f488a929160922200c07717f906de1b2841d036e01a403b8473025a09ec048840119765bec08a822300ee11e497e881719f2347c43088630bf617f4084810d0cda2014454887d1a365fa498f9297025e345435691ad1a1910069258400883b0d940db822300ee33e466e844508ee23e4924886110c6347c2f885fd100a22a43c6931f0de2345420cd2a71a190d9603b806917f90c361ff836e836f06dc0968069012201dc16a83ff022a01dc239812d04f611cc571903885ab01a403b97d117f90ae601680811caa0b520dbc43300ee5d8423e809100ee04b4034847304f65d840db81dd10be0ae46918cdd2eba23e4393819f26360df486b8d1a8573219446d8861237601dc096806908e609ecbb081b7012230fc5f18c090cfa1184bae8781263a1c9c1b6819f3032167c71386370afe164c61b8fd719164e3c61c41b788e610241b2903881bf004c08d8a0680d306dc06f8a2b00d10a4e2218cf8836b562cc02406981be02441bd806903b20c84a5982651bf2002420c81b5080641620dac07703b20994a5983211bf211cc9ae836712bd01a61bd80df01220c3420e8069080601dc33f8a7f00ee0c840da847306d60364149406980ee06d404881d905720fec232878115fe01a431b9427033e480c3368263044211f443088052f8229fa15cc09126d6067c311866d00ee29fc15c886110c6201445490211ab61ff46374293864239f47b295f901820a4a20ec433061b0dec06f8091061a10662398321087d0c3603b81b508e64dfc20c8205042601dc0da847d25522184186819e8833143c117832106d619fc73e83210cc6442ca5680c72fde0a4e4658b88836b0d4453f40df8122037c14983011636106420e81b507a610f453341b583b2119433488b3116e201494b8191036a0994baa82612a26046caa991ee836b22cc45b91bb08e629c498e81b514f9107645988b7100a19a40488419252e06441af8b1b237629cc132841d12de126e9a48c44883b11cc66790fd263a18dc67444199636107453a83d30832334220ecb1b116622e4454866903b229d467082650eee10646689577259a311c8838cf08833269c00d88b3116e46ec998931d088226cc67b429381be02441498fe9163610d4533429381be0244180843308e652cc03b850f116622dc8dd8b1b0526067c98e8a70852752cc11781d90cfe173431b854b0cc6186c5fd877b22f24aa206fc09100ee11cc06f829306f606d40cf841904ca0f4c14a82212ac2337220cc091083a11cc0da8419033d02de3368623016d106603b811508fa2184186d1bb263a3372149c22f1fd24c3c33f807708e60454180975d086a0dac00c83ff1cfa2bfc8e18663056a15c439b40df80ee33ac04880df061a076403b8777052633e496a843d08310a4e03b847319ba33e444f8293033e064431b90fc81bf0c3403b80df19d510c62d2978281bf037c20ec43d01a1106643188a910c220149b5819f0cda01dc2398cbd00324a5c96681911f2d037e3bb8077022a024423e88631152337467c92cd114a34340cf863d01bd100603b8cea861b024403b830d2966348a1bdc0771a450c3603b8ceb00ee045423e88650fda218c45484730eee0c04287810901a229fc96691971a1a3454186843119b90c363bb807728164a9c68f430180ee56ea15cc9b708f902de3b586c8812302dc5158ae5012206de03b87992b75034e3968f94812310d405b809100ee11cc13c80d3256e2b42069d78d0cd218a418094808173140437e4091886a2c0c33e80910f0202dc0f294270e4e02e445988b72376)) (q (ReplayFast.packedGroup 6 0x1440e5d7bf17cd02de45988c110d2014405b84c2838f014464940b7845e19fc45988c110d222dc4228805117219a4028806929821934998819908fa07140cf844112d2536411c834b04c601b437580b71cf252b4216837107460a3caf8830307ae0c2205bc34b00d20664117867f00a207a4239840b1cf252b4216837107460a3c6f395f081230144034863100ee02440688cdd19f2089cb8595610b2211f49b4819f1a2a218c2fe88a9259a1062048c30100ee02445fe975d00a201a40f4807708e64c3c93991f104fa298c0ad814f2bb60dc4b8584bf033e06f40cd80b71fca3c947ec832d195502461808077038e02445fe41c780d201dc0e5409188c608bc0f1867d00a201a431880771cf25c2c5fd847d06e2218c9598091298e3372048c06908fa2184422886303d211cc20580771a5606644c78c8f29b20e8c0368c650dd60a3c1824051887a02440e380690c620144be9843519a1074e8c196a680a302440288bee8123071c45988c110d222dc40288b503ee19a404883010f0201dc03481e908e6014413c94c12a224cc40cc83ad036e11f42fd844112d208e4328834b0f5601b409d80cf14962e34b7f8435183d071e03b8cdd00ee01a40f4847300a209e40e3808517f9071e02880690c6201dc20081c9022a4da2028c43d00a104c633f894280a302440f28069026222cc45b88050602509c2328727038e10d40e78051033e32b4668405181220794098830108ca509c39381c7086a073c3c08d990cfe074c110822d045622cc45b88050cd201a411e81910b5633549218051061d074e2e6809103ca04c4180846508e6509c39381c700d207a421a81cf0f0222cc45c867f04c6470c08d93ef243a1cdc95386a3056a0fd4b6d8c8d19a9073e45988b503ee01a4a6083ad036e17ec110865104c6042408d856119e9071e048807708e60c0409888b3118221a403481e904fa0a541109189036f22cc45b88050cd24b0c034413180ee11cc92c809100d207a403b847302620dec3c0942708ca10d40e381b70397067c2ad876b19b9071e0f28d9924e228b4a8982610236045c90e8013279a00941b09720836f01dc66e807700d207a40488131284e10d40f284650f0236640cc81c706965c240db82210cc208b411582510e76073c3378d1501f215446b7816f03ca3664a9886051ad6072a0e7c069033202440f281e900ee08f43ff880700da5364a9886050c6a35ac50581cb91ba4f34b9041b78b9a079433f82632386046c0a795af0e6e0ad41a483f5051e0dc41d18843108e21140fb8eeb11d654f42fd85fd036d071e034819900ee11cc0f480910262509c21a81e508ca1e046cc863126d211f44c785fb0bfa217c430886300da07dc40288a929b208e406781b7044208b41158251047a1ceca98866f0c0a18d450581c706c235acb9088dc838f103cbd682bb15ba554a0dbc5cd0e4e079433f82630cc6042408d93ef0a3a4a9c2b092cd1b8504c6048806903d201dc239827d022a49cc098847d052a21841108805036e414c0cf41b7812201dc239806903d209f4939813108ca045414a86610442509c66e809103ca01dc239806903d209f4130810908fa218c430880510be07dc393863103324da411e94d9047217ec321866f019e12ec2b086f11b7a370c2b58550834301a40cbccfb075a337a0cac2b3060504c603b82891a4601a403b92ff1d3234d2091c6eb2ce9044667c92ff1a4502460348091022219a4459835f116e20146569297033e06448fe85ab19c9044603b8ceb012201a431887772196073480992d508860dda048c43d00d20c043cc80910cd222cc64e88b7100a0444667899f13425304a888199038e072c22b8969047a08e442d8029044a1eea088c069086a0de2048c077086a33e2034c111032a22cc45d88db116e20143348069012206dc0cb81a102620f4446c81910246073c2208503089a1114bab8cfb192e33c43d5872706a62fb20e7c195116622dc40280690cd206841e888d9036e088c11f8191012204449b58197058622d48f488c110d222e443e88a90492092c0e285fb0bfa073c0e987c5033e592c0588031132226342fb8c9a826306840db8223032a22cc45b88050cd20f44098844514ea5f0464b4131832a22cc45b88050cd20f440db8223047e230443488b523d2092c23c81312c96299a0cbc1b7032a19a4314847305aa0f4400c819706a630f462343d1887a044216ac09102220b541fd81dd00ee11cc97d87b285ab065445988b523d206dc8c9849a836f04440ca88b31176236c45b8805116a49f43348069012206dcb1c835f252e06445ff8bf10f021334bab8bf707a211043d5872717da0d4c16a43d180d206544598111118221a4b2582d5887a2f9a0dbc06917e60686219811185aa06840ca88b3118221a445b8805116a47a43348069012201dc239851f0a9606dc668899b13320f4422285c3252e49948b1964b006206440e781d301621ed43dd975706ca1f5c3f08cd5033e039c29d8110836f06dc2a5c195116622dc8dd931d0a3e0b540d088050cd201a4048807708e6067c4da83648a3f133416a8195116623044349779268e311a062c0c502f11336266806913891336407819485ab0b540ca88b3118221a421a84c3af7e324a16ac2d50122065447c94cb032210762f3819e86cb0ffc31b8f9d2605) (q (ReplayFast.packedGroup 6 0x91412f8293189e03cc2e686f706134ef42f342938ee601446c08da711d20a26966835a84bf1dcc028872d28660df447492a7259a35f2126c22300a2360416a8da4849701442c394331afd07862e691ca83ab014468041a18122088c02881a103aa349c22a92f7150a2044a018ced1a76200c322823f049a033c6278d3c83ab10dc0ea81a10c760244028843525ee092c0f09371152d092e4e6805105260934144825f049507560d0809103aa0c2421b41d584e6088c02881e108aa1de4a018d5119da075447488030c8a4d2c3c497450e5a4b343758a5f154a4aec55043098c76088c0288435139a0934149828904be35846aa82d59a964c7a12fc22300a2097a144c05105aa357c6b185b705110b56028937105774a9c6be42938b4a18b437896e11aaa5e0c93a425fa6e220446bf41a1886a0682127c527052646bc012422ba5ee29f20f0cb0b25ee2a3a03cc345189d008e011843b01a1008e01181ce80ef19b42e591bb114e1b0c28e94868047008c0e5807900ed036e0cc81e900a2294c13b81b70ee630a48f692df184616dc2d88c250b7a309a03cc1e100a2326403c824e816f167c67f407980a2326421a80b701b501ce0398a5f00f22a82039c07500e631ca06dc19f036e01442e78d86816f014464c81e9081e10d433c81e92c5a1d741158e79016e19e40f4875d045639e428e8a17002e0074b6a962d009a1ac401084a70c6617340f2819900a20c2433a877304be089c3ca82d50dee136429486b30972036c15d8aa281b7014406d92df1b350b56113962d094e014416a8aa5123a240c8b28aa1254e2a8c3378585099d0b56113877300a20b5406d92df1b4a0d6e9538d9c84bf014412f8a96861301446c38227061102de0f2826d26ca57f41b091ed04b6032c05b43098a3a58b425396d50c66173433c81e900a22aa406d8dab254e0a4c2a28da3202e53c437885a500ea3c320f0c05103c23262159c72d1a010a26291918a83c3093c0288435056630b460c81e1036e30a20f0c7950cea01440f4897312ee19e4b16875d2daa013400b801d03c2061c35882891cf214741498c25057719bc15d42b3886a0acc12740db8cde036c98f859f28490ace04882b3060306dc0cf42b38cf207a42e682b31b9a4d94afe82e5ac5a5b54492804d0d322bb2159c09103d2285c319867503ca19e4028962d0eba5b540268017003a008411586b11cf2147414482932f720acc5518a970cde1e5415dc22703324c344018807112a4acc2fa953c8567285c31986790332097c50b82930a3a06640288773057612e4359852905aa0acc6d242d58b26157c4e1964c8577014496f8d9b0567036c2cf8ab285275e84a0642898c66173433c8d2884bf1734028877325be35f425c939f254e1acc6bf85290b7a3602127c43501220144127885319c5093e0288cee844b35546c08d7d0e5a37020dbc773193d02669ba905d1205017e40389030f39008e02f8225049e2ff422d81d904ce097c138866d051211741fe91910046026421d8ccd1956330c3b981b68513097ca6d82712816337212fc26703b218dc98d825f08ba0ff48f5919111ee10ec4cb425f99ba348c12f845b19f1097e9b88cea849f017c0e542259602017e02f82248497358cb238d5e80bf1ec40288bf50492017c0cf87b1049506de0d1876b0de2093a02fc05f049209a40ec931b0c761a442bf87b100a206dc00d89ab19de089c1448d011b9a5e9453b8cff2daa19bc06d8191035a090412f8803256249f4b7542898e5a2474481890510fa223c46d828919fa5e8ca648a7706b63122144c72d1e3a3c2c67f959f14ed06de028846905ca08840db405f8f620144124805f033e092e3b980512816334a02fccc50c7609a4348948f198e08bcaed857f03b21ec433c85cd263639e406b80c700be14bc2db8cfd2f06260468042498f620242112c7b100d1073e0288cd28397014468241c796062bcc578937115e906de6718cef2656334a0d0c05116262c1c585937116510456028966d1a86502c6da40b782a61392048c0511a0d01de0288bf480d32bdc028c07700d207a42398091048a09e40e4822300a202dc33488b3116e22e44608085100a4acc434823f104e11f409d97bf14cd02de03b80690122072411192492df610cc048847300ee01a40f4824504f202140e48631022a4da466e4091816e22cc46088690122089205bc4010123024405b88b3118221a4bdf8433116622dc40288b90cd201440348c97195a4a5c0cf819123fa323464d41118f06172205bc091073201440348077022210cc05b89bd137633e411381a119d65c2ca13847d0e4e1644430886310ca345440288a911b632b40cf92a71a1a4b3437887750ee21d4c3c487210e3a22c20d0c07719f201a4318829325aa32442a08863033e064445491fd2e6e3432088c43300ee044205bc05101a102460288091016e068445988c110d2072a0d0c1a11166230443497bf038d068645988c110d222e4959866900d207a403b84732982193499881991e5e06dc23e81c5033e11044b494d9044201b437582d704ba098c13e811b0026068425f90c70e4e073a0d0c34b08e6102c0f18307188902de04880b7049246940d042499166230443488b7100a22d493e88b900d253040cc847d0bfa536499a81a10e8a1e6a05bc091016e22cc4608869044b) (ReplayFast.packedGroup 6 0x2dc42218b6e8a972dc42238b7e8a832dcc1ae8a388a7f167c2cb8a428a7756746e185971b95147eaa08bd289cf2ebc5d294770ca6139a281cab7167e2d3427284470f2a5222272c6f11685133e5e684a9178913364c58b72898f29040868bb4897f12fc6d584451b25130e68b84bf183a111c61244bf889a114c6bf449b877a1e4a24bd1f50a9a154402484c70d323afa121cfbb1f6e0cc47e3422580a20894113824288d309b40f28df88833021460c424d80a20934125424380a2089420c89011206201445482431ac25cdc6cd445780a2303cb468d5488ab19d402882250f2a10641138077120110663ca9375282e358a03bc19b0cda201499e8076864736ec5a88323189510060288b210cde01445908b1301c21c8c3b98795292a2c8c6e68ad52d3a0c066e78900851319d42a88c4f0a3a2c8c4558907282d017e113866d033608f43368795044e19d40288803100e203493e889b00be24742d68aa484bf35f46c083550b31072e2aa854d0cba55ca08ac0091f8d036e3ca8ea312021e7a048cd733001017e2e586c31f721952011c63b03b24b02010c0230042318c0e740218046318c0488023022a072c12f8301064258b433c85cd087e5b540f4875d030e0a8c010863301b654dc50b916d00a20a2459884190e46017c1188c2485130c8433c843f2daa07a43ae81871cf218cca9980db2a6e0384144805f8ee6066402884410496017c61288a9259a4a9c61140db88aa06640f480db049611041808277064210fc3198a1708024aa40f9823088ab0c8421f8301045e19e40f483211cf218cc117845f2a660a26a56842c84bf0c8421f819903d201445018a050c62097c5549537185a178c5988c591b6a038422082311b55097e0288a05140619e40cc81e901b22cc411c9305185a201c6da845f045e079495985cd0c6641bc0f680752a66368c25c8496822b008c0488115039506de2e683211bc24a741518328822b045419081e9081619e40db819f0b9a18cc8b6825e850b0cbc65a411583d2102c08a832122da18cc2e6867903d2097e954929d0eba061c73c82a3295a0ca2048c09118c6008a06bc1910bcd02de2d7852330221bda048c1cb0f62024401180d704460a2405b8285033e115497b822300a20d7c22b825f1a760d543918587263e167c69e88090fda221446d95791c8a0dfc03697251a71115e1af8223034639ba22ac051160e36fc59040b7816e4bdc190916d0c6619e40288b0716421c8c0708e4f0c661066a998f9106f73d241ce8f74816f088c028835f06f602dc12f8d3b06aa1c8c2c3931f0b3e34f440487ed110a236cabc853f06fe01b437584ed2e3902de05b840186be0c84081916d087e0f467968f4110020e742138f34816f0d7c190810300a202dc55187232daa08147bf40b786420d7c08180512daa081405b8f7a86f70c84122805104ee28a41248b2085130a24028843719a50a2614480512b3e24b42dd863313fe0c848b685cd0a6219e421f91032daa1d74bd092a72b2a2c8c0c296f50de211ec2c590a9066245aa144c3210c6619e40288ed90512313c55292a722ee2a82144c0d90c6619e41908ed9189e014497182391006201c8f481f71152180c3b9828885ab0624aaf40d78122008c02880690c760b541bd8691033e15fc1e880d7180630940d186230ed603846df872327b5035e011809100d20f4416a837b01ae0764938863b0d2219e4190843f2a6e50d4117918702be054c1bec37922f6012cb5e8d7681af0c84081835f0c761a44190843f2426523c211836b06fa035c0038dfb064e381a1afc05106bd0f4631d82d506f6014445e97a506b6567c31d97a500a222f41bb80d906fb0c84028843f2426523c2118aad06d60acc3958f8f1ede0c9c7af437b80a209a41398c0314a62cd4614435f81b2038455142d58c760c8402885cd05aa0d7cacf8a01208e5e8c1ad81d926364aa40d68c79087d0d7e16a832122da47b4028835f02060dec6018a53184a0364337872314a60d5433c83212daa58b47c88f6d1e92129c1ce836f11be3dd47bf86f107fe07f4b628c230ebe13ec921437b8642040c8b6836b06f30c8421f92130846113a1afc63b05aa47b41908051117a5e941af835a86ef2a944df8aa086bf173421f91372c6d0d6e61389bf18450b56190805104d209cc52980d900a209a41398a530c7619e476c96d5040a3dec2d2859f18464a9c61242938e4614fa124c7230cf5068602880d901c22aa4acf8daa81230924691402381a2024401187b119b9008e01181a101220a4c3d8843503320914754824a852702443d88d228123008c0d0809100a2334c0cc8051049610d4126c45319dd092e0e4822311da19143b991a08343034421d81a084572b8480d82bc8343072c01187b120aa0684048805100d21f74125825f049a23e4115425fa5ee2a12126c24d0446014497b8a9715465a743ca84530cde240442b841b2d3a240c4548901100a088c9d9934b28310936028959f152e1dccb4e890311524b349538aa08497088c028824b086e34bc69f87731b4e19b4a198803047e34f498f80cf189e34ea125c25f0ee6092c14982d484970774125824d11fa088c02884b90b625a9c250877d06b64c7c4018da719dd0d6e4f98d7f0d6622fc294971a85ab088c0288d9b05aa35f2149c0510c5a1bc4b708cee84bf)))) (q (q (ReplayFast.packedGroup 6 0x1f22186c05114665a14149c77310c2218c44088a904de4b345a48b43253a12cc2538b450b3e0374149414780de11cc97b843520aa1eb4037863b00a219e4186896312ce2e44524835308fa21844318865110222a43f688db0a7e2e840ee906f0d3e2f141bf8bd30b2604340a380cf01ba2f342db855109f219749cf469f91521bc42d297831d5e1e221bfd68b0dd60dfc3c48bcd0ed64a9c5eb46518b2632fa29fc35300a231f4bed88a5178a191c3288bd7254e47945e6430d886a41540378353089a11cc3b9847510be218c93e88a90f424f7496696890a7e1d0c39e9679061a4d8a29fc0512d12500c3758b9b2d162e5a26ac7ad09a907ce028982b25fe2d52091c593275d01be0f987310f5a01bc219843520aa0d4c29f847324e6102c091836b207114fe0f987310d6e1eb4037843520aa0d4c21980510d1e1a34136810308fa218443188810d3e1d64b6a929d0322129ca6c86f1177a290c391853f19291a7e1a9847d10ca236c43188a910c22204318805102161c8c34f8a490b3e256a34fc7230ee6590c3c686eb2d16145452284a70b3e3252085c05116ed01be0f987310d6e1eb4037810a8a0718c402884470f2a4a345ba42e5975e2e944df8ba882171df4028810b1b9a4d94091843d20aa0d4c391876308fa2f145e9886511b61a7a091d3651b9a19e439985cd05c9042e3be84e7021610f482a81032e8d042e3ab86332daa4a743ae91ed032213443878187009a077c9df877104b65a2c092406f83e61cc435b87ad0d1e1a3413684e70efa167c037843d20aa040c281406f89ce1df42cf835d08fa218c95988a910be49f40fb80510cf21d5cb6a875d032213440c381810ee253640f68ec71cf2048c37586ed0dde5a2c29787090f0a58e44b0896517222f4c3b2973b021601ba3c2cbaf29462ea23bec0511a2e4bfc5d3473183e61eb435b871d086610d482a835300a211f4431886525661cc446d96d503221feca6c8b45169a1bac27287232c865a2c5a3473586d6113a2fcc59f0a071c8c4ad41f380a211cc3d681f30e6a10cc21e90550bf222f404285031b9a1dd65bf876386a601441088ba508f62ea22fcc05104da117c1a985f900a222b497f8b3e8e6b16ec02884730e6a22f4bec8085037a1d8c3ba8dcd0efa2e445e28bd7303a2f4c3b5858b20011df66e692b90c125f640de88bd0b760144239877d01f2415421f8353045e49cca62840b16f60a347f0477d82fe0d2c3bccb7508f62de2399c473010a1d8c0de80510e662e445eb981d0ed63f2a399cdcd286e06f402884730e6649cc2058b7b07862db2399d2ff00a22e94399863f17511dd659d8b490ed653da3b1c051159e2af455b8ac515961dcc6e692f30c7e2b2239ac05104da1adc38e843520aa0d4c23e886325661cc495396d503221fec27294d88e634acc45480510e621cd459d826f16911c76028888b0bf32d349238bae83e71c740f9435180a2139c1a8847d10c621f495985f88e3b1eb438e45f98bf21d8a38ec43309ab014438e445f80a22b3c118cac104230d4cb3f41f38f5a19e435b81f3117a1d648f696d50eba58b40c385451cf107ce3d682110d6e18c44ff80510cf21a3c34684d50eb25b540c881f30ee210d482a835308fa4d9c4ab88630bfa22a49668b9708be08c23b8c63100a2139c1ae93670bfa4b7c3b1cbc525fe2e923acc63100a21d5c21a905506a611f443188a90e621dcca53875325be2f043b58b868eaf18c4273835d08fa218c45487330e61135602884d506a60d7451b843509cd1356953863100a211f443188a90e621dcc0f887332cea08bc37585150a3212d430584d50eb209bc4ac875717391d664a28b810eaf41bca3e4753947609bc53e4731a56622a40288b910e622f5a399c05125fe529c5c1876b1755139e0288a4925fe28fa108c05108e609dc45e873309ce10d482a835308fa218c43e92b30ea622b40fa821114911d4e0288a330bf22d0a39ac051115a60743fd44e780a211cc28184cd248e139a399c051159e2adc51197eb06ba5a22398c76b0e6117e637880750b4a4b82091c4cb0bf2048c28c4731833a3b1a380c2690e011cae340802116e51c862298a968e3b2dfc388c05125fe2dc2383c05116fd04fe09c813f1d6904f609e8f1a8deb1bd475e47018c76192c1dc94508deb397477446e380a22dba35bc051157507d631881c903e915ee35b857a8d93002476e46b78c0a1a42358c08516711ab60288b4e8d43166c551469d85c21f32257c02f095d08061008278851b382c146819d157515de0c5838e8a7736e429d44a583be507a251c4a3094a15da34ac0511b5d19ee007838e8cef183c10d466f85ba512218dc321063504a62598128867b02fc19e88ca8cab0d0c4654653826e190a016c02d2bce24ba321ca7700a228e2310d5eb0f9d170e02b85c28bef09ec2fac1d904c517be68285e380a22df22e7c6cd0e0117262d2869c8b0f002c2c340e580c62072058c0b1025e0392108cacf00ea2f120ffc21103fe186a076c201081503a69ea8262800703a400180ec8b8700a403f45bd8e1a0cb459645b18e2a0ce619c94b68b53141c90745918a661cc22c3c697057914d601a813f0a6a529407640e58d6e14e4072455f8c4618ba11dc23b1775112e2af9645175e112c5c9456186420dba2afcba3177611445ca455b96e6) (ReplayFast.packedGroup 6 0x1036611805116850fae550805114850ede4c1844e862f2e4456781bd0785036e11480da849b067cb6a8191049a341a157c2af047d0aee0428ad4828f03742fc8723028d0ace3988d16849f4fd42209191049e33fa157c2390cda1d62144c43d0cf218ccb6a8ed9077a0dac4a3424f849e1542125c2231831090e78091551efa438c84f88af217d08961f0904f074240320edc6992a51074e1598d06822b045458941c38f2a11aa0ddced720ae3cda037c06f2b9235a20afcaa90e42294a037c9cd0e65017e02f806f020f1ec45b9405f80be1a04048c7ad0041017e037843900be2dca03ac10301ba3152039ce2f20b2403cab983351e6d017e21c806f00be0ee4b6a819f00e601d4048827304da10cc58982af183101d6208807300be0ee4b6a819f0c460edc21c806f020e1eb421e8c9902be37349b282bb033601d423483f906ce0c8a03ad66d037635a46d88da3039a01d20ddc19b08aa08920afc2270cda188c0dd815f07f2070c157819b17ba08f4379906283872b54b738ade83772ca41578c2c82bf089c208866d022a066c22b93770479045656a93cb1615041e037870125ee057c20187ad03a501ce0378439087a326421987ad00be0ee4b6a819f0cda188c0398a971b0e036408387011626066c11c872d100e07349598d5503860fe46344107952e041c60c407380de10e421e8c990f5a017c1dc96d5033e19b411381bb0e02045434786d3033608f43ff88072566226c9dd94390d861bac37884a70a2a01cc1fc8d5e822b10f42198c9907725b540cf83b70cf204541fc834f06de389c4a38e150206260cab688bd0e0624aa08acc990cda103408a819b03b62ca208ac243022a383417c956d07d5076e5148b0b26ee40820ddcc990cda188c12581bb04ee22f408181db055e066c5298f211849076e0ed8b28849732641fd840303a61774b7093cb0de6317a0e9cc2d181e2f743ca845125d9017e21c806f00be072e2198cee812301bc3d6843323aa361c20c8d7d0ee63734966863f1b01017e02f843900de19e420880910d1e1a34139826d0f5a10f464c81cb033e5b541de81d3254e393c19491f516d239e20e9c1d317ea092c68341d396522c7c56a879508a618b494641cb84da072c1578bf4839719b431185cb04da09cc113841116522b543ca84012dc20a243758167239106ee31181cb055e2ca4b748b1e81ef32cc0e940918822017c21c806f0cf202442e686332f465f6424d843d124a393c64c869913060ca2048c05f08720214113841100de067c33687ad087a47545008c99012206ec0e58dcd0576066c18b85bb092e180c06780f704824e24401844124fa4fd468346039ba20ca218bcc9919fe1c8c82c42bb96522c7c4df8b228397188c113841115aa30b4611819b0cea1dcc3ca928d0cd64b34261807711d50246042959f0e020854612875d184501d633997b080bf10e4037867900be18cc03a80910d1e10cc21e936b1db22a5c64c85f905750246219843d1db22a5c7388c9880eb017c319843900de19e4208843d2daa3b6464c83bd065247d473c80c9062d017e21c806f033e188c336805f01221a3c3d68433087a361c54b8c9901b2041c60c87011626066c03a82391afa201c44d87672775041e3b98223047e200c40391e903ee22a4301878d259a3604375968b1af902460cf843900de10cc21e8a971932041c589819b0121017e0cf866d087201bc113805f0d1e1a343d6843d1932072c369819b047a201c9dd86eb0ee30dac8e446d3844e19b42e58b29145219d43b987952042200c403927d112a22a448e94010a3a4b34591872728e62c7a0e5cc99044e19b42e586790e02072c6168a530cea1dcc3ca90211006201c93e889511522474a00851d259a309c39394731845072e64c82270cda188c3698191039608f4081835f10063dfc6d387231a2d1b4e10d81eb038a59b498985dd955235a4a579020839719b40c881cb047a129c403889b0bb9017e208819f087201bc3d6843d1932041c57b819b01222aa402f8aa302060d7c62a41db94522b540d8cd4b2041041e33c863b0da6085410e81b1077a183c0ed9573065247d408395fa85772c4c6bf807505751d760c8866a812307a406c8f3701223efa125c4531372092c3acd2e3033d1cceae78c0e8e634a9c6d140758b4a01d477f472d833655c499346ef86de3db2327c05106a62d8a0afc63b02bd192ebae930f0e4e4f621f7c40306dd0ece1dc83b307dd14fe028835306ba28da1bec0512f15057e139878e828f1a3c79f406f8f5a1c1c037863b028e09a4348864b03b21c043d684730cf214fcacf92710c9e10d4117948f20aa3c3c0af837c8c9f14fc9aa8dcd00a21dcc1729639120622a49668b748a7f18ec13486910afe0144239853f2426523c2a08441021211d442f8863275e22a40288773259a2de4b238b748a7f09a4028847309f215041bf44f980a2152a1bfc77300a211d442f886324fa22a4b1c93dd259a2ea4b238ba4828f1eb40288147086610f482a837f09ab2d341088b3e86ff01bc23992f7086611cc02887ad099a10f482a8b7f061b0d4c028954128d211e451f87270e5a217c4308ba924fa453444093f302121914327888923ca2e9a0a3c7ad00de18ec02884d5086a41540a38b4d16761dcc1a9830d2b3e09cc9aa8b450d222d0c27287230afe)) (q (ReplayFast.packedGroup 6 0x8421e8c9908660914036867916522c4c08a84011b4e4ecc1c085310aa2155443c81c50bf619748fa8525094e13d422795950791016e3d88681004210f464c84330446006402f806d00b60724011824c80b7088c5148b29162603646d38803055d008e31290530336407200cc7b100be18ec01180510f5a016c0398079086a415400c8d17169a1c8c134948f0d22261c0ac8a4906d65b3a00cc02300be1ec400c87ad00b601cc03c843520aa0d4c028863b0ee602f4321809d013e09cc64486910afe05c40b28379012d02f6028812d02060dacb688b76812f2d145a184e50e461f2203cc05116fe18ec0af869100a201e404b809d013e16d43df82e50f2a111c08089d506b218b45ac40978ee6014451f96390202240c1be88a901464b341f5407982be01441ae854b06fd01ce02d87ad0046014400c863b0f62017c33c92f7012e10d482a853f020601e4524844d08ea218c45487531bc25b540d68209198201ca03cc079028e345a03cc05100da1134c15807916b65a2405186f11779025e3d892f70f5a008c028801900be133404b8a49147e1dcc0f9969d0146240ca9c83ea812f036c028863b06ba11d44318711175e1a7cb898bc501462d8203cc3530b3e037423c87ef0295016e3d6802300a2006431d87b100be567c03c80fd086a14fc82a80bd012e016c13497bf169a0a4c20c405b80461eb403c805100be18ecacf87b101fa10d405e853f20aa22f4348857f028a0764662948f10e60dac211805b024a113c46382f1015103f6acf80510c76057cbd288bd01fa0fac52489bf1489057e0288269021b2cfc97f8b4c81fb0d74086826901f904361ae8051117a0b945bf8101888e0dfa04bcb8b16762e4423d8269117a2e1a03cd59f0f5a008c028801900be01e421a853f20aa02f404b8a49148a1dcc2268d52817b16b405e409780a218ec03680972f7e218c43288a90fda040410196d5021a2f4c1378bce821b164c92a410180a222f4348857f029204345e99753177d01e6acf87ad0046139c01180190f5a567c06d80510f62133421f863b00be0d7423c885f0ca20404bd28c4f00f2083c10183471fc244341d090888203014428f8ba881b701446cb8b90812f01445c585f31721008e3d687b10e56006631d87b100be00640288023013a027cacf827325ee1c143df87ad087a1a44500968720aa15fc0b885b5223e0514391845725e9008e00c80510c761ec402f87ad086610f49b5905501b609a40ec88730d220404011815f1492084451f402384d2017c0ec88730f62100c0518097011a008c2e083bd0356527cafd873482bf01441b796d1174e084468b41018e0e09a445e863b2f4a1d8a06dc53f0f5a01443d8805f0202040c0af80db0d1e17e468b8b4509860c3206dc15f0d22069c06d415f80a2292451f95411465036e02884d500a2133406d830d2c8e345c5eb84cf01ba1c8c7c341018a7e1eb402887b100be057c34780bd01fa133406d830d149103f60288b4d167e155c5a340bda82a19e42918c4f0a9a261c07e80bd19b604020afc0512f4a22f4348857f028a036c5218a490b3229120a2cb4d168e16645a140db80a213341868baf2ce62f4a00cc63b0f62017c06d827325ee00644a6894f1f522d0200cc05f013e09cc04e863b0f621eb421e80190d2228040b881650b6a051497a82870516113a0a2c35b1859036e3d8805f01b629043d68433087a4dac64c8bb7028a2ecc08180dd0e4611acb6781a706de3e1c05184a9176105165d18bbb0f2a290431d815f04d25e940a294171769057e5d18bbb0f2a1dcc520863b16825a7426682291202215c20d8371028a1a3c107820308d222fc1df84c7083e469a0a2c90511b6223c481887d2f4a22f411d8bb51e162ec206dc7ad0c761ec402f806d086610f49b58c99033e188c33680db04d2076443986910afe057c1af81a7028a2a8c48b89150e461f9c24d41459932188c336857f02be0d7c0ec82690c760d540d08191049205145018a050362345a124cc9913c2278c6bf81b18fce1c8c1b796ce828b089c0a282408343008c1f780ac828b200c404927d0fda4fd4a4d814482bf09a431d97a5117a057c1bb8aa882bf341c06c8269117a18ecbd2877304be089c0af89011206201445482410322008c201976f0f19057e3ca94171a01036e9b5819f0cda32640d0810301b61a3c0d8815f15462aa4228830127e906c62fc8d7f184a06c46d540db9932036c55482491a2d036e64c835f26d6067c2dd815f1546114452993f50e46036c4808aa51102591c72283ea8b77040c64c835f26d6067c336806d2a6a0dbc05185dc83434dac0cf866d0c46326403685bb0d1e083c10185cb1552361c61681a106aa408440487ed0286052c084810d0b4a36c46d185232351172e64c936b033e172c33686750bda057c2288a5327ea1e5411393cb1b4e21644808a8f10060dc4453823f077e1474067841f0a9d17b667790211006369c5fa45dd81b20d542ee8c191afa088c2d285ed055d177606c83552042200c4048da70fda3fbc20645bb8c761a44bd288bd0afe16ec5548d87185a368c6d886f111fe40842fe8fa7100d16ee1bb835b0362097a24dc34f0ddd125e0288b7a88d72ecc64c85f9148111a65a093cb1729115e4f9805112a9115661480511691114654b8051147d106652980511465) (q (ReplayFast.packedGroup 6 0x75a0e5c03f03f506860938f10828714e44384123859e13ba08ac2a91271025e00c8097087217ba04bc09726d6048c028843d086604545b28bab06a657da08ac09726d6050c08a812300a210cc21c855a822b045404b936b0287048c21e81430c9e11e20a1c12300a2050a08ac1a1024611042228097024610f4327878103ba0fec1f990c70e4e0ecc9b5812300a22ce45bd8115230a2dd445d88db17d9068604b936b024610f40f581cb034201441a9951916cd072e04b936b0246014423c8867253646140e58bd683d7048c02884330a95072e091844729c50686028835316d5025e21c84330246014404b855b087a193c23c88672536068431494810cce218c0f592a70c6a2aec82e8b988343461424b4097834210f4091864f00a210cc04b41a183421e0421e81230c9e079423283b3039647f40f5c64f00a211f4433929b13ae2dd20e5c051028611f20d0c43d0246193c21980510a9611e49338b7e8287219c94d97e68247048c21c8b728247048c3348439087a326421981430342306422882231029068621c843d1932206421c86430287072c21c843d1932050c9b581a1033e461445b8805143e33fa0d0c14326d614c40219185116a47a40f8944b044e19a445b8805047a064421c81a10c7a027c0f58ce2834310e40a1936b0a62010c8c288b523d2089c33488b7100a08f40f8944b117221f4091843303da104c6af85a1034107b621c843d1932050c9b585310086461445a91e9044e19a445b8805047e08f40f8843303da033c45d88db117221f4be789f519fa06842209317218e0ec4393956b17da21043a841a18de2187c33481a083e3048c21c8bf483db048c21c97fb17e90686a4c95910bfa13c42ec87868287048c21c843d1932006413c81430342287c40288b70bca0aea0a1c5310246006421c82790576179445b880502864a9c07e85ab1845048e2198439024633ba0e5c4390395048e091822703da4dac3348439087a326483a9185116e2014810843914ed048e0f681f107a6048a0f8c43903df00643d941b7836e16846be41ed887210cc67781ed087210f457b85e5116e201464c8a1f0b56050a0f6c2270cd210e421e8af70bca22dc402823d0322326450f814323fa33f20dbc58f0b3636049648d7e824710e40918b7319c633f433481b18eee06be2d086f12709057e226815e8357359c0288b9e834f2d340288c2c834303f4612419b985601445a54193803217ba0afc85f11de47a493e86470c8a58520a5c62b1575051e32386452d6905167f291150bb2449a0a1c043044e248a092c0190bc5048e9c883b912350456bab89d3057a1b94a13410ba52a2862083cb492eea2e72081c58f16f1040600c8d0481fb09140c940db82361db430b8260817b1ddca05409988160ca204bcb3916e22e1455d40918ed62eda03cc6150c0e287203bd30f17d501d6318819918b101be0288a7680bf08a45d1405b8db602e2011cc0d00dd00663d6805b00a2008c03c843520aa0d4c00c8dcd26ca2dfc02887788033016c03c843520aa0d4c011807500a2017c0368077003249cc987868f0212261c23e885f10c622a495981ed03225b54c0e8753024617e40858c4f16f1006602d80770f6201e421a905506a601d401180510032017ca80840b012e5b54048831717ad025e21a9055045e19e480b81bd0c7239e4a5681b681235b54318805103e218645c0876b173901e6011805b00a201e46e6936500ee0b942818b7e80f301d402d805f00da01dc27387572e825b54431819126f101d6011805b00a210cc21e905500ea37349b2877480eb1ec421e90550866016c028801900be01b403c8091012e2924ba0835110c622a49598827122617f45b0967507f21bac04c80751a2d02662db8770812f01441088b70812310f482a843300b6006422f407980a202445678a490c6201e2048c35300a2024410881f11725024602882308047016c0288023167101e6028844b17425f1c0e6939880ef006435b805b8f622dcc3408091004600643d8805f0cf2016c03c87ad086610f464c809704da4d9403b819f0b9a18ccb6a95fd23da0ef44928e4f02e21a641db407799de341c1138dcd03a64d9433a87952802340467e8901046e01dc67f40978f62008c5fa40798f62017c0368ad50f5a37349b28b2916462c7c31686f10b16239a02dc0bd2daa06bc1dc81910cf210f43198ed911321ec464c84330f5a01e4144868f00b60e040f286430c66017c8dc87b100da0d5406c85f90d1208e42d2859310062024159927d0fda050c12781091afe35f48d68d8080b702f431984330f5a016c3d8809715522a5c04c8a8e812f02f43d8843d19325b540c8809700b502f63d8864300b610f40cf819b0f62326404bc05f00da03649bd4079804600643d8805f00da294c13b87ad086610f46168c191932089c3ca835501b20abc401880924fa1fb448e94010296050c61387270afe04242bd405b8032016a011c7ad004501ce0288b708047008c122805f00da01cc0fa871d06a61f72039c02300a2006455d4023820e1eb4011405b8f622bda011c2230f62091400c805f00da19e43408021086610f47698c9900b602140b6816f02c201cc31881c90046067cb6a8191077a07bc22787f70ff247d48f488050aa253ecbeb84be80e7017c3d8808502c21a340b7816d0d02) (ReplayFast.packedGroup 6 0x37c08b82df02e9074e04f876f0eee135c4e781b483a3166c2c789f727d636920abc0970066036c03493910322076413280b500c601440ab858f0711055e0288d3d017a358a06dc06903b2099405a8013013e246c9c892710c7a18a4031867f0cd20144a6480db0d0a22dc8dd8157033e1734ac581ad07be074a0abc0510439036e03493910322076413280b500c601442cd858f1a7a27dc6d28c7727d6279c0cf4033812e00cc06d819f00c601443348629006627ec06bc685116e2014113806901ae08f206dc05100c619a431489fb04b61a12019c0970c52089c031806903b219a4028826524e209cc06d809d02ae067c31b958b274a43f40c882670d0a22d445b88b925de2154402884511525e0c4f589ef13e227b469c8d5f004a26cc99187650ed20dcc3bb8053088209041d183cf08360f2c20b878d006607443cb86d501664f02133c57f13ea11bc2d0852313e227b44514157812e09aa06dc06903b20994938862900c619a402884092ede099c0cf80db0d0a22e4454815711f6273c4c2946313d9099e028806300d209941338051116e22e48dd88a9263a515a139c06900c6025c132805104e65944baa86050c6e06440cf828908de4f1c69c93d71a750a263b689f5071109ce0348063012e076413981910512067c31b8d4d08ca1e04b068d9913650a26031866900a2096c3418d3913ce31ca139c069083a09ae028806300d2099412d826781b652c212dc06300a222dc8dd821da63a334a08ec9150b1e078c08e8aa5023e46b2037c06300dd04762bf85a70b1e078c2508aa5004a04748d641e38b4e1a820e9c9ab01bd055e9b689d081b71a042bf89f508de046c2918579241a036a0aac0631a990526385814281bf0094187806a816b046ca8640638f5e120c03481d904ce02d4130810901be0d2c031806d02921fb445d88b280c701a4031840504ce559c110815481bf01a413381d923ee544c031840520f202d404b80df0322086431b96f104e2276c21d8c630346265206fc0692ace088406f415580d20764334821d042a18740c8884880c7123c03140d38e0a18f44fe40638906018c034826703b219fcab3865f012e0554069849318c610ec6208c8925b1034e069870482ab025c034826703b2544c10e8215237e18dc38281c12abe012c249894725b210ec62041498b4e052206fc66924a2230a069c8972aba184205ac06908b6018c04b80b50876318c0698a68816b01a406f81d904ce018c05a840520f202741b19461078a120c13093890096379a05ac43b091e01a413381d9016a05540ab848904c1055604b806902aa099c10a819103b2087431b827119be279c629415580d2099c0ec821d0c6e09c404b82150322120c13081090236501466c89e7189902d6034891b0e0a025c031826702aa322405a415580d2246c3828267012e018c10a8adb016b120c05a8c6302a9065e0ec8196838f1cf488d419784b6596c28d40d394da29ac9b88a6e80c701a413381d908ba0984a8983fd23224a2c22d80971216018c06993032636006cacc40d38cd201a404b8271230a22dc40280d303223d82069c26703b21174130845b07fa544c8fb919104325b041ca86af13b61f8a034c051032e074c03485e501a618ac13540d38d02034c0cb827d24e6074c0348051038d01a60cb806883a7074c0cbc7af085e09cc0cb862b01a619a42f288b711724acc0f18199075a531c6ae8a8d2c0209c44b4969f254e18d46ac929d094e1674a1d4273832e09cc33481990bca22dc4028f6084ef46641ca4273885e078e0f18197012e09cc21d8e7684e7179445b88050cd2408466841e381a6025c5384197885e1ebc57a8197044e19a40f18f3104e62ccc45988b71172201494b81911e263234597427383c6065c1398669118622dc4028be9252d09ce31a8af90ee64ed20f1c0d31449065e0cb8caf04e106de0d189b081a709dc139809701a619a402881b708160a240cc85e5075a5304a858969117207146aa806d25a208bc23194d903c64ff4375815b126a0c1c62f41b784e6034c33f8051284e06dc117930f0226046c03485e5116a07dc1468e790a3a1c4c95389f50c9616ac6ce428d84e609dc03485e5116e46ec0cc889d033d06de06994270e4e1e040f2827704e6014414485e5075a22d445b81f72376530476785fb1b0617340db85ab1afa4a9c31a92bd1afe4afc6c0428984e601a213bc097039e09ce3d780d284d722e4959826a83a7025c0e74197812e2bc2069c1d3032e179445c92b30c56034c04b805119a609aea638ce283ab1db430586f683a7034c0cb85e5116a07dc028826b261e49cc084815d02361ce40e981d50b1e1574755851d2c6d09ae04b80d3032e014466981c7875a33ba0cbc05115ee034e0e3809701a610bc0cb85e511724acc3158273075a531c67041c7885e025c0e380d384d6025c939958f297a042413b81970bca22d40698cf5075a336213bd58f021252f43348b0315fa163c0698d7a84e7333caff8cd084df1754146426d812e254a134c4a32a59097e09685c8849f025c010411586960452126c09708fd09261388454847f4dac732423b812e524211bc097087d08c604b899c8423025ca494203812e48ca0fdc34d037107ce00a94c283e30e644d441ed8d3238b2044c089277107ae028899280cf11c403341d78ba6))))) (q (q (q (ReplayFast.packedGroup 6 0xddc3e6801f21c1063e0c781d10b0a1a545e841d19b5201445e5418f8b1e07442cd806d80a22f1a034c5ef0b1e166c688406580c2077431b81ad031e17a41ea84ff043500963c0867d002a5d8c0ee96a72c26018415985cd218e127c3c0801503ba5a9c863806126d619f439b81a100d1005631b96130566173427b81dd002a136cb888065004a1ea42b3856d00d2179c33e85cd0cc64dac9de96632db63b4434d855124b501a63d7936b0f0219f40ee86370b9a0a62012d61300c200540ee85cd0c6e13dc15987af0f021eb426d806503ae179c0d680252cc619f4295866301923b4425382210aea15fc0c887ab08825c441dd84cb046e01a434d876124b60f541f185af04f624aca3a834b068201b416481eb20b207b4378906d1f363cf481190310dae16f20f6cda117623e4c61141eb80a211e4431886710fa4a6c11592fd0be21a2c2798bc280d31ebc15985cd0c6e13dc00a84db2e22584c03081dd0f021eb403281d70bce06b401296630cfa14ac33180c9046e07b476885750afe1eac220936b09961accb6d84bd0d9e171c1a4817106960d841728d2103d601440348b5f13122d620f5d76f010a30ac2068c2513be22e4b324069856618dcb0980610f021eb476887ab08820eec028806908e9075e15985cd0c6e13dc26d96130ade56642f34065a84e119491088dc802b01842e6863709ee1e0433e81dd09be40f4032801508ca2bfc13082050bcd00563c086370cfa173403080152eba11849e18429098100562e6863709ee018426f80150cfa1e040eb9613046a39e406593c303d614bc88085cd0c6e13dc03084df002a19f43c081d7046a39e406593c303d614bc3d5844100ca468c0ee903d07761eb43d787611da20f542a2854928ea09ec11b817906960d041b082732ede090a139c05108f2219c94d822b04e6275c5be427380a22d64b898ba484572d2c4eb840c83d718dc0f6406990c6173431b84f70f020774379806912ba09cc5e18431148e08ac0f54273ad4e12cc27d8bd1179616148af83dd058901a6433929b10c618dc1fe8629012601a4aac827309662dda139c95107d64adc206822b88ca4e22046c98500a224ea030c0610b9a18dc0ee939f2b7a02340ee8061056e10ec1fe83ab08b204441b4408d80c20adc3c186a303ba4dac046843b07fa0eac11596db07e20ad41b4422b875610ecbab8368811b173431b81dd061a0186046806104560db415b408d80c208ac15b87830d460acc0ee863726d60ff41b28487011a47ac13993e086cb018c3d883fd26d60184120822b0c6e17340ee878305660fcc25886e12d2e3794628408d890e52d49f04061856e1e0c35181dd26d60ffc15a811107e2018424394b52605018611582b703ba0de49b586a307fe04443c182b507e20064030808d05660d94b6d97110f650de61ff82b500322bfc3d9406187fe18dcbac94752db60184987827a86ef3e947d083f71f690d6e93983948457077431b936b04560ffc15a835b1e7508ae9b582b70d2e0acc31b85cd0456179c76881ad24b6315c0c8801903ba13643c186a70d4a1a8cb6d8377091a56f43d9861b0982119426e8025070615fc2f7837900a24adc59c437997ea19045b943778f063484ae0901a84574dac1fe842f092a1204115436b8a4e15421adc7830d460fcc1f884212db50b1e5ee8051166d0ade31b85cd03ba1e0c35386a50d2e0acc9b5835b07fa0ffc12082b7273e186c26e85e71da206b492d80250a4e1a9c35285cd0182198c91f80c9069208da15bd36b06b60ffc12083fd0566179c0c8848d035a082436883c1056e38847118ddb1c8638a436382c686bf0cfca5b42b780321a9c35282b70dc20f741eb80251bba0d7c1b58e7f02ea0dbe2b2864286d7196c1a4842d046d0d7e32d867f017e10b4ae68c5117b63e4c5a7435b83ba18dc9b585cd06b612c415a86e104820f341af86ad18910d7e21d8c6318810d6e3c181dd07e61a8c9b583f108425b6c2f34351802617ba0e3c1c7222e447c39f9120838f071c3a487432249071e0e39118869b58943a3874d22e10c5e3a2874f22dd0c36ade939e86035d743d942e582e6268a162ceb709c63bc477042b38366179a157d4cf2fad0aa615a96c880c7318c031843b0f5e10bc5b18be724463292031c0630876318c5b1422b83ba4c0c31b81ad0fd608aa149c39d201d0a360d0873685131b348f342738ce20fc2135c1d928e1099e862910d058a0b2c16690a31e0a0bd48ab425f9152229212dce39278e16845cb40d984be0362120d2291da108f651e80131525087655f8013161d078e0c891b683a73adc00241b7aa5e0c1a0dacaff2eba480c98741578b562e5a0aac67b2a390476009802081b71d1481f40d98fe629fa06bc69b072501be2c785a7148901a62d09782802701a4037806302aa1a0400994b30a1e04240288669086a326406c85a71f9901be0348155002652cc037403383b2099424c401380a2018c67786690c52014403480630066004c06d819f01ae169c0f18f130c9206b408e40db812e018c02881b719a5004e01980970c52089c031806903b219fc334805104ca49c49c8891b013e02d40c8801301b610240ab819f03a21a1445b88b9100a22a40e9878d0dd64a9c12080cf022e55444f9836118e9045e9c881ad03b20994ac580b50026027c48d9271036a) (ReplayFast.packedGroup 6 0x1a1c2d0858f0b4e2f245e08bcf14fa283c25a83ba83eb46149418dac839308b437140fd850200642f186b708e6006407e81eb039211cc1a9847d03ea217c43391e92536547cad486470ca6091a140c28100a22b0423980190c5607dc07e84508503014400c8bac84bb06b46f5422daeea04920e7c019039e025c66e41cf812e073c0318cd2839f11cc04b81ce82272c946b2812f1ed104466c280511759040e1b3810280d70f340358dea82070d0408140f1822603c2081c25d05360a7407c8193002612640968287051e14c411687a303d60f7424e833b04ca1e9421a81e50112044417982db07ea0e54b6d8181233204240ae810305021d343a58f8921de000c908935885032dcc5bc847d0b1e0182081c1031ffe3e2c77090c921e200ac0018057050202cc3eb89410f6904460f2867f02220a34a1644358ab6102c8a291431eee437435f870d0006234439243dd8f52126212ec4990f5208b40f580f90326004c57480972452154c2aa866107ba098c0ae825c87bb07640f2840f0ab626b21b3c4990f5208b43d180970cfe08dc222822f06ce466498793fd0726183c5318233843e08ca1b3c43506ce053c38f422d8a4616bca8a81d5045a0f7224cc1d303dd0d361a68bd10b162f0a1a6c5a10b1e2efa172cdd3224e0cb47b841c7a19a0b941968f62815b02b40a24025838e00943a5834c81e303c41168c608913004c68243dd8cfe40b41438deb07ba013c2a744179dba416479f82f305b641acab18821204905e60bd95e902f10c86190841687fb0c841fe430986420c2221dc3212ae9023621d808c890f0c842a3448586422b6a241c3211ae908fe190823e89030c84a07447f8ae602321efc3df011911ee1908eca88f30c84644410586420412238cfb3011911ae46a808c88d30c8477244678642329a22fc32111950c66190831884670c84119445d8642261a22dca2f011911661908d7288af0c84afc4455864241da1a7c321069d114e1908580889b0c84952444786422bba151c3210545111619093b6887f0c84a5d443d864252a221cc89101190f2e1e5808c886b0c848f84433864251e2218c3212a0510be190933a883f0c84242441d86423c3a20dc32122f50a7614e808c854f0c841534341868202321a3c34701190cfe19f808c86870d0c0464345868a023207dc0fb01190cee19d808c866f0cdc0464315862a0232079c0f301190a6e14d808c85430c84150429f86420a7a1a4c349011908de190823686c30d8404640ef81de023207ac0f5011903e607c808c882f503c11880c0880f0544a8d44058f561eca130d42708ca07641328fe92a26098408d87a3072a48f41ff91ee880718f404f933e880344747f183a121190ff60b192a2863b2eb41b98b9e85c312bc170886c85ef0bdc5c74299863a41f2114d51314c20e3a057c229015d0a1614c828480671c541d9401b803600ca135c01b04d50fee00d9556832f006c0cb40df8036037a07bc01b01ed02de00d80b681d3006c07443f9803651f21f7c01b20bd0f7e00d905087bb006c7ab4089803602221e9c01b136507ee00d81fa879f006ca9143cd80364f5213ac01b04e90f2e00d93cc8793006c8c143c5803658ca1dfc01b2a490ef600d86f88777006c39743b980364baa1dbc01b11b90ece00d86b287632d142cb8b428757119c209901087131eac2b1963a87070e640104381984a01445a2437f93ea36842c58dae86f73efc48c900e86f309e41bbcfbf201e0e8482d43699ca23a7c1ce8e8886cf544c939839314c50d967c1839d1ee50cbe740923b1c2d0c76874839d21b10c5e2478406815b02b46e982430bb23762056c327065a02b2186cff5225e0e7c8ad4309812e0c72172d0ff1eea0c9486d42c98c525562162c42710010ade1d08ff4856b391c72c83271c950ace724882f1be90a661978335224e0e7487f4285850a0dec1ce83311ec50a167c883311ee109ce4998e6d050a3e0c1ce8f4684b342c41998f4a848743447ac422ba172445436c911e807f00fc3aa422183ba0fd20fbc9c7157107b60f68051127d07b64d58495092610ec046828b050e38520f5c4350119075e34b95428233136c08c965a839f073c5b641d38876318c04641c38a72344a0c7c32320f60e7c842415fa10e42441cf8fce81b718a4034c44325aa0dcc42f886710aa4a6c034868681a3271c8bf40c782be4d12057c45303864fd2046cb6300a2326403180d080d3191c322841a80cb505425b403384ca00cc12c938880c3217c43381f7253656aa012c34b062e0d3200fc35d14f900563c081dd0f5e0054b2c8d9907fe1184232808d003e25344a59713126d007e02889aa802b0094230846500ca0c243c081dd002a5a9c3d687af254e01a42e6863709ee005401287a91da213ec33e878103ba142c23287ad0f5e007c13d94c920d2419c1b680da803f173431b84f7002a018403280c9004a1ea406196631da213ec3c081dd2d4e13fc33e850b0bce02bc23084e10f5e05e40bb8205003e34841b08236803f04b49b583e3003d019601287a908ca11843c081dd002a5a9c25c84e10c6e584c03087ad0f5e0acc9b585cd09ee19f473c80cb00ca0c3c05796630a4e031c29686b31da21d8428584ff09f60f541f1947504f604b40bc818f003f007c1b0823f0609007e00281e904820d9c19081d30106)) (q (ReplayFast.packedGroup 6 0x3362e680430fea029c32e85531a2602ac32b860b0c1a183c30085c70b7e13ac2be8135017e029c2e6865d00861fd42a98d132f6e451a055c0ab1c02381c2998e02814f02fc74d85cd0ba6029c066413585de173a066c2110cba173402187f5019a154c1a080bf06aa173402187f5012e073c21f8e931bfe378c70c8e970a7213b40ce8b2a819b08c42e680430fea069405f8019040608440f8835509220b4a05fc0bf05d6080a05fc2eb0b9a010c3fa8097039e0d041088485088e033405f810f839e197c32e85d10ba6380426c84c31c0a0e4c1eb84c6819b173402187f50ba2174c75284311bda0694756839307ae13b473182cf190502fe175809706820a7c006945b0d320cb418d8006803f007c681408d812e11141a040438086013c2e694550cba174c3078019012e1114914808d068e3ce42a88509038202fc16d91c104fa38ba05fc0bf0ba6173404b8043009e11140e085d103d60e54a2a83470cba1544284833b000e060c0469229039e006430080cd2eb210c43d9874b1d621ea47478e6106ea3fe2066c0bf0086025c2228347030619742e694551e72023400c827d1c6e1d2c71d40bf8ba6173404b8043009e11140e085d103d60e541a081cf1c2e39ec1cf8e868087025c021408b942a04d402a810f1069010e05f8171037e010c25a84be80870a1c05f81bf0082182c30082f50a220cec04580070032023402e84e10cbe19742e885d30c1a183c0a184e3054a1a5c26f808f1bd60334021820f035210b41c9922f0459010e00c80428117197c32e85d3011605640668dea89bf023426f44e3811a028c05084df84fa010a26ec19f2f922eda0dfc6010c16145c289805d02e202fc27084dd0676001c0f58143839e17442e98395037e10c426c870d0285137636682a7088e276425f44d99be238241cf8dfc88633874759839f1d2106fe7538e1b073e3a320b8c60b0c0205c428b843f068105c617684310c16180417a851102e202341b640439be638ec7198539008502fe3058601017e145c366843d068d02fe05f860b0c020bd428881652ab60d1a05fc2870b9a174c305860109b216e42db84dd012e137c023843b087a1b3428b96bf0862028c6f581bf017e001c271827104fa0cf2271c1a5064e0cba26fc65d0aa5010e2e68df31c66390470680b30085137632e83470aa5136e5dc835d148d136632e854c89af118c24c433d867a387c0e782311c1a0e84720433d867a002471d44d5ad92144c30b85fe86cb0d947a3444f9e823cb41ce8f34875f0ebcb6d43bfaa260fec1df43cf89da1edc017959280df0f3c037859317a10ed61da96da879f01bc52340d7853e0a8400780d6862f160c95a4095a4e212941e74089812a022424e4309812e0c5a135c26504d50a2e0a7901480670a2c019411986120cea043c08702310f46227834883f70f440e7410780a2041a032c1ed03f500460068011001e0192267c19f175513365e7858d178104fe060845e827b20e481f8f99026a3b6a099cb410492177c6014113822620ec09f81331d89044e089813c8997004c5ab413f827e2c9441d422b90d620b43e9805709da1b64b68807e81bb42e488f822b01ba3c62263cc5b1bed130e6ea8dd70cc512be43784ae8983181c63f44bf9bfe32dc74d43558c0219da12cc35306aa12a209fcb25027d090e193825904863d6c62d8eb8897b09ec42744b7845e08da019c6db006512d617884788963359c0098b9489532a9c0098a408857158c3894233885608ca251cea1073a394a250c2230cd2520c0e7402d80ae00b20b6c16d02c20d2224fc19915ed126e0e7801900a201cc5a58ab724ee0922245c11d16e505060288472827307942bb413789d21aec29a4133827204cc75d4113826e044a09ecd65028204f20afc15f09163f7c1ce8fe689170e6c726435b812e1d6ca89835b072508961128fbd1f9511ce0398b3888af014457b950f17e9114e59b807316ad0a4e093836881d7416c1499048808700d404692310bb221dc3ef80eb00a2010c6d94435812e10a40c6838e880b00641f043fda13a3fcc1d0915087eb1e041fa43e1840a09e21bdc37b215a42541cf8fd286f70dec89d839b20010f76896909d07770e748a8437fa2c242941ce913486f70e741d08fea86c72ed40398b4680db166c2c7806d06c50d9e1b38daf0b262a9a1b3c5a70b1e2a9214dc1cf2c32010a146c363051a161414d43638b36163c6d2435f9856163c613433980320dfc039801906720a6c2c58c32867316842c78c308537006461c80731b5d0a3600c8c3700e636a20f8c345051a0a6c2458009017e19540f84301812e0b7e21e869906bd0a6e1468345046e002419e80bf0856108c21381f107fa0a6cb30835f039e087c70783e11c550a6e16f8345046e109c211842b017e025c205845306720fd43078613043d0a361a280970032058c1b18237001216c419c84230d3210f40f8828d012e0064180840a851b51b42024281981e02f45a041f1868a073c004837b084e115a0e4d0e322a60cb47be4125832207c2063c62903ed01ce06381c900e6073c092801500a25e7c5bd412580e6491c35b40c780a22dfc0638124848f0064523407380e60492116cd7107e107be151832880e701cc07ec47303dd01ce0e4807301fa5d7402881ed03d6005483786292f7e219c94d91852b52) (q (ReplayFast.packedGroup 6 0x12e40de8e7309ba0afc8148115069e07ac0a84115839e006404f891b022a05c4163961908a505460e780190391052636681cf1fa21a6c04b8391084e01e4046cb8903d501e636586cd0d361a640e78097092605440a4808d05c201e437d824f0e523f441c881eb084e11b415bc1670651093e7688493012e45e4665824f06c208dc18d842d29da25e40228328849f025c6658019047627e424083448477073c00c85c701b20f7210bc3bb225901e604b808d05c20544365849300323b443d981490d9a1a6c0e78705042e06448bc8369047601e40fcc1f901d508ee24981cf003215840f581c985a605ce0e781a5039206a203cc63d0d321a5c04f92f902e601e48ca87aa842f073c04b8fd107220e4c0f5818b127a1582046c1510d96124c00c8ed1012e1eccade81490d9a1a5cad981dd218e085c17c82d10c7a023411d83f52b8e342cae28db703ae4cfc32e81732a2908ee31e82f9012e431c0ee81d728ba4af40f58126811b025c00c84930f66431cad9869b1ce60814ae2808d075e0b5416281ea842f431c0ee83f305c647ccae287051ce647020bbc24f1771052624980190476052423087b2829300640a8823b0572077424995b3056e1b340e78237068a0b64ade83d505f20b4490683851a820524246817302b60dec8d5828d00a201cc0368b4a8293027c31e84e1046e1b2c36681cf012e085c81d8ccb1cbe05dc280844f1c7e38ec0a48e3282ef05dc362856f02550b6624982370032054411d82b903ba56cc15b869b012e0b6417d82e306c20fc413d96db04290b660ee86cb0d361c141b6809f25f224f40b98e732db6575426a42b989260ae211dc2b702a21b3434d809705c20b640c8823b2b46124c11b809705c2073c0d281a905da0d840e4c1e10ed60722176c70512360db2169c27b01d508ee04b82e105a608ea170c49305f21022169c49300320b8211dc69b0d9a0b640c88493088208ea15bc1510d963b4211dc019028234145b98f9317e9054624986cd0d36025c00c823b057a054416982d9037a0adc11b82e188c61eca16cc1cf012e1aac1c88fd085a7054411d849300320ae623287b282a3025c15e823b09261b3434d8699039e0ae411b84b702a23f4421684d10635054611b80970032109c03b832902a2116413e927307250ae604b82bd04760adc0de81eb05710af6249972c8573124c366869b039e025c00c8fd107220e54ad996b1103e466215bc4930d961b3434d81cf012e00640f584b90bd60b44b6d8705054b0d8413e80ea847708ec00c849304f21b3434d8699012e07b40e783bd081e12e40de83768477006424982790d9a073c168837701d6006424982790d9a1a6c04b81892db6310c11d880103d50a1e10d97590aed09c6193908080df01bc028836684b34e9c210963a848724447ec422b9f060e7c7b94221a24e3f941cf90fe8073025c22281cf0176088448883271e863e1c01c88c7096a3b041198f51059608ac7c6823d85e6111a119c3d705b6035a110c0bb012e11140e78f5d1ba63c8c1cf8f55118e12d4110844701ae0f5c121422185e60b6c12140bb839e0c9419980ba84235d7439381cf003209e400a811304062ee45db91850ed622e445d88c51152236c0c88bed2e8a2ec4bab8b56840710dc0e74113839e00646158b41195e092205dc39921ea044c7ee844d21ca111487684b501763bb2089c399088a43b41cf90e521b612d477680bb088e035c87983c107ae1ae485a886d0daa0b3c91595be817700d416182f305b60bac879822b216902b6236867d003202b405d827b1c2a0cf409f40bb846e02b4aad867d0642073c00c850f096e02ec219820308be01249bf8ed1210a0c8c12c83a11c92422c03e86f70bb2044c84640ad803212f425b80ad0407025c00c827d052a102a056c237003212f404b83d1088a08fc9bf820504b202b40cf81e180322f545db80c714f9032606491e08393006431181bf173e07dc11e41bf839e00644528e3911d6162408841a9839e00645ca8bb91c722eda0d2c1cf003201440cf80bd0961060e0e780190336092471c8b3c80c7018c524417198f601445af4163839e025c74e8e9b2142456c15b839d225e109c0c4842906520a8caaf8ed111c5056621184270465050e22090c7082504d615c8f090e7a3c1a089ca7d033e164c5e740cd84f6132c63d40bf9e863caa058c063155102362048221081d01f600c823704f6121cb1b400b86520724463800b04221bd2005c00b011a231c194802f09da02fc066832d095a42cc43b82d90faa025c0e7844d05423f6c34b922f1f4604bc02a80b1033201f2066cf4f05b2025c1508587053d02fe0058c5b011b231c19480bf065a023486f40bf918e0ca40468f788017231c19482110dea456c0469149039e025c05f844d05420a7c7fa830d0d2e002c35c80d710da0f0491582b1057a430205fc1cf05b243043b582e08157044c32140a98cfa0782053c019147a08f452784a1144d018e321806300321e641278a46814b17340538271008602ac05282ed02c602a432a40a58156011c05f80cd02ce006404b80a504f9033605585cd00861fd432e860b0c0204d42a68691019a560429d8e34826b02ac0b580cd817e02ac1a18047239a39aa055c0a70b9a010c3fa865d0aa6344c05580cd026a1a3c2e697b71c6d04d617780430e09) (ReplayFast.packedGroup 6 0x1c340598830811701440e780130c5219a42558c0f18320dccabf912f0e9a43da035c1d3012e01ac179840f08120774045409397762edcb008bb881170bcc382804305e656f40694035806a1b0429c920680d71264045807300a204540d880e7012e0bd40e9866f167201440e7833b1bbe0d1c07580b3061a0d04a16855b00d6025c00c8267218a451478283f7241a4572035c1cf0ed650b49e2805103da00642ad812901e606ac3c985e72a9e4aa404980a701e218140354129839e0064af18373241a43dc3a091308117073c08a830d0676377c386834701d602cc0738341012e0bd40e9801902520914115942d09620dcc87b91331dee022c09d8fad1dbe396c16588308457074c04b848b0251075e0e7822703ae30a48c291b3269d075e0e79619072d04a600c81d3022a039c0e781d702521ddc1b98851249e412461485e704f104a60e98b7303ae074c04b811501ce073c11383ad02a65584914819f0f26179c954812905522c2a0ebc01903a6025c08a80e7039e2ee40cd8153040621449148793255206ac1548128836304540f540e786820d1c19d809705ea073c075830d1bbe02cc3868313106a20dc90592050f8e06c47648ff71fc200a409d922701ce3fc429885370b523fca0d8c1cf0676377c1a380eb01660c3474a81cf068e03ac018830d0676377c38680b30682025c17a81b11e0a44348a5813b01ce14c429b85a922a106c601880b30682025c17a81cf073e43dc8958ef7245204ec16180e300a220c208ac027039e025c11e843f08ce0a9c21e800d118e282418680eb0666328a075c22b1e4d009e0e9802680f309e40754071876201cc2378bb8804f01e403881150d961b340e78377004e054e02885eb011b080c0894027804e02340ee86cd022a073c03c8fd100e21a6c04b811d15fe1194863823b2406094417481d706aa1bdc098408d80f201c402881150d961b340e7801903e6004c59383c30bd636ca03cc071022a009c03c86cd0d36073c00c808d036209e4075809702a65b6a0d8c09703ca0474a16878103610236038802700321bac3d9801501f6067a038cb7300e6045401380790d961b3434d81cf012e0064375825b03ba09cc7e882772b7a1ecc08385eb011a1dac311979900e208dc1ca915b221a452c479801d031a1d343a085d72536198c1fe915d0d0a10ac0cd846b09b509de08a8027039e3fdc3b5810684e700643d9802704b607745b9811500f21b3434d8097011a5b6ca168472811b1e047a9808c84b72dcc0398115004e01e436586cd0d36025c00c87b32b66096c0de929d097218240d8942d081a066c2d58ab684b7025c36586cd0d36073c00c8fd103e6509c23281b50df6075c11d856b023615c41fe854d01b108ee987827683e7073c00c8378836b06d40f2942708ca0e5490e91988363025cb6d8c431ea60f4208ac48f0362009c08a86eb07fe05440e780192f3223cc47a929b10d246149a3817082a303ec0e7801902a22ee208ac1b1091e009c03c86cd0d32073c04b86eb081e0b9c2ef8019091e56cc3d981cf0ed65e6447588f311ea2014422929b10d20454906918503e62ee210bc1e507e907ce2ea81cf012e00648c2849b05ee079414883a68363073c247802700f21b2c366869b012e00643d98107081e0b9c0d883d508ca09e4112900b0322064c22b86b10a8106c60d881bf833e2dea0d8c0970bd64a7426083af02a7109c62183d0822b025c0e78019284e5d74863827902860f5411284770322134418f83d1019e08e45b94107812e00643d98015033e2edc0f0807304c20922013c0790d961b3434d81cf012e00643758027091e102420582c30df60b9c17e87b31da20454016819f17aa2f040798bb703c2189c2d0810726da55fca5988e90c8e19145d5855b10aa498a016c1cf005a05468c288b911525e620a4cb9503622ec2016c1cf003200b40cd80730bbe2ee2016c019035607a40e78097034a2ee43b588a511d623d44228869029208dc1c8831d02be42f477e83a5227a0d740164149af7e07aa08ac0970816073c00c8191040a045407d8149173e2ee4039876b03064dfc0df414984b6073a08ac09719961a6400c819f17aa2f040798bb703c21684083957f29662f2411b831f08e103ee2ef81ce81e7067c5ce40278d9a1a6c04b814922f2009c24a80eb039d01962518e8a804f01e40e786cd012e1a6c0a4917912661b2c35a86990dd656f408a82c30df6054401381cf00ca319c8504065839e08dc00c823b13f20cfc14c80fb01e614c41b481ed0e1a1c9446688cf241647e450a80651f3e054c2e28569030e0fec9de4153847600642a6909d0a4601ba032c27f03e5009e11b82c3012e1a6c8bc81cf025a01940f9827f1046481443a8c6702a60a6419f83650a72000c2ef802682a7319c499830b02a60f420f9d14b073a44aa0a9c27f1036209490587c7142a0e3429981f302a6085a0f9cfb1073a3eb2032c12d0586073c04b869b22f224cc34c909b214207cc14c83d108e21c3407a80ef00ca569c7cf814d1bcd01960e7909300320144039831d00ca2e641b98ba680cb025c2998667213a55fc0a98169167a129403241f3812e07cc04e824f89a20c7a0f9c1f3063d072673982c082a356f40e7836903d609cc060831b1711045603c81cf0d9a025c34d814922f224cc0c886970e0a)))) (q (q (ReplayFast.packedGroup 6 0x6413d86fd018b1b6ca1387b2816f470410c85052ba207fa04ec097011603c203dc097024218f4078406b80d601ec044408b82421f0a044c001010e074c0388027012e00643d986ff0e0a225ca238aff0dbe5b6c4a481f280f701ac038800103a607ac213945d171101ae038800103a6025c00c806b03d6109c210838702c62e2419482e302ce56cc1169209022a07c2035c0710002074c0138097003208dc043807b011607cc035805b011102560648348811319fc0e9823706c201c40008027012e07b400c87b3284e119436d81a101121bf404a83bc80b719fc3d995b300b6509a03dc1d3046e0d84000808700e2009c00c807b0f6502562a186a907160f2c062834881170d8462196db09a25ae41a4407b8f0219f404b809d03ba0bfc37083e30dfa02acbab812104da465203ccb7300f62aea038c1cf00020da4032812901160f440608933016e07ac14c8fd103a6009c04b81ed00321ecc9d38071058601e40698095077a41e438480e722ea0a2c096891b02d24ef43318529028204aa09cc0db167904ae14695a71f5d039e95393e3030e557a04ad6f50dfa082c37082fe80f3009c0e98001016e07ac094808b07a201c40e7836900ca03047338fd1012e07b403c83cd01ce1bf437082ff202e05340b6809481cf073c000812901160f4404b81d300f200643d9942d1fa21c3c0de8027016e07ac0388121253a1434a614071839e01947e8807101ce034c03c408b816e07ac00081d3004e022c0e780651fa2006403c82a501cf025c3828071024200fa045c01903a6009c04588d301cd022e00c81d30f6602dc0f581cf00023f440c8806506d2009c09581d900e20d840b98ed10c6e5bd428587a7206e022c2ad4071812e1bfc382812100e104ae0e980b703d600040e795a3082640da05bc1cf000204a414c806506d23f440e981ed003208dc5c487b314c601e4a2e846d05f6058c194832b02ce05ac733846901a642748df80b7067104a60e7800100ca0da40e9812902b208da094c1d300321ecc0e78001066e24cc0f5806506d23f440e98027012e07b4094860707721c5c18a8663030e4ef43e183c501161502094d3a700660cdc0e7806506d23f4404b87ab02525b7c0ed8717062a04843318187277a095c12990790f8504a69d381cf00ca0da47e8809703da0ecc36f86e10252072c17f87050c7a07e4a784129839e3f4404b824e80f3073c00c8078824318f431a81bc8237062c04b806b0aee04560ee87c281e3073c00c827d06ed034e0f681cf1cce09d2061c01904f638c2043c1cf012e0a4a038c1cf012e1a8ca7896db06d101ae0e78fd1012e15dc09c81dd03e500fe0ef81d90f8500a60cd859b0701003e65984d30b6607b401f81b9010e37aa000c0290002045404b932f001e225c0f58394805300a424c4043883201cc53b402980521ea43d280970cfa045414e82f305ba0b0c0008341068e0cec17a81d3051207ac021807101860fcc28584352502155409891c100d5030e0f686090c2e15dc1e481dd0a2654cc1b5945480e3009c04b81ed00521b6c000867d022a074c00c81eb03420ecc14480430f521e9414e8341068e0bd405c818b0aee04e41e481dd03ce09e41c4866301860f7c1b74029812e19f408a829d0002074c013801903d6049c05591c50052029c05c85010d460ed41ca8071031a5ebc26240a787ca15da038c1d3022a00040f585eb012e02ac22082f305ba0e4457f815316e6006401bc07303364a1c124402983a6045400081eb0032025c05591c5024e19f417982dd05860d041a3833b05ea009c0f6803707822bfc05380d3076a0e5400b801d031a04840958663025a05fc2ac852304f20ecc1de920f03d21b440a9802900e20012014c02901e23d3cadf80570dcd03c6015802f1e5100a601490b32b7e015c3e0882c805300a405980e30fb61f5c3de920b2b7e56e486140d38002025c0e9811503d602ac01382f506760d1c1a082c305ba0bcc00c91c5006e0f9457f81270cfa0a74351838b0dfa142c06989c9002a0702069c2c300325d5c13c815302fe150476a9027203e3ccc20a9044806f025c0f580ab024e19f40e78019086a40d41c88577071e198c35186a9003a1bf428591c10bd61554035852f034a46ac01b811b03c206ec1e18a2481571eac8639006814f05e4055406b803209e40bf80a7037601cc20c400380a200645fa8cfd0a4217ba000c115012e01ac025932f05ba0b0c01383ed03220d041a3833b05ea0a3c0e986eb000627240c2801901a60004028808b014f09e481c90591e6e40ac0dd80a68117014400c8488800307ac07581eb0002156c03dd4d92729000e08a81eb012e01ac025932f05ba0b0c01383ed03220d041a3833b05ea0a3c0e980190dd607a4073808b01d600060f581cf003201ec18e862903ee03c40008f651dde42dc00190ce800318a40fb800081e343947bf8f032182000e059802900ae5caa000c01903d61d043a6800300023e04906855b1eed000e00c90e7241a156c86e40018e1a02cc1888833106a1ef490280e30006000401486671dc655fc155407ba25e43dc77b8f7321b242ec1ae802900ae01ec38695ef2b4103ae0e7801917722e8c5ca86290eee0dcc3c694d50745039e0ee80d3ab660fc2045c051039e0064045811103560dcc89790f71dee3dcc86c813b014f) (q (ReplayFast.packedGroup 6 0x1440398b3d03361ddc31493b5081a0fa4a8b809906c60e043339559116e23044408869062e1d2c23a403788820064031803700c602345b9406380321ecc04b81d904ca11940d2806317722edc0d486650322560c0a4406380321ecc23281a529662dc400c87b308ca06945b7844100321ecc23281a5032618a4a598237039e1af4031834b06c218bc3b58b5c80c7073c1b9844100321ecc23281930c52483400080250afe018c9b6957f028e23a2031c6f1034a073c0318b9d172e11249e340638de206945ba81cf034a4e440c88e3916f5006e0d981ad0c6e173404b81ed03b209ac132801b08120824033836102ea0d1c181402983d201cc318806303ee16ac5b880730b9a025c00c81eb02b25efc433929b059256a40378635254e54cc531802880df10341f58bbd069a08bc0ea40638b9a025c00c8111169607ac117846302b2298ca9986070c121eac9688263026209f40ad814f02060f4202fd2a90c6a00642f785ab16e9012604b840b039e012402dc0970822016c3878191046e1734000867f003206ac06385ab191e28f45cb8b53011602840908361030a06da02dc019255218d402d81570355016e0e78049888647fa019c097037a073c00c821d07862e72016cac300262c9a013c027044e092a013c05f1681007e0d9825c803b073c00c83fd0aaa036200bd08b214e0c9c83f400f97762e8c0578b408007018c02880b08003000c00b800103a6009c0e7809700321eccade800f03d6049c00f80ab238a0f543ad824d27a6029c81a82e1086a1a8c35485e7003a02e433186fd2b0618f428592bd0a5e116c13d81a50a8201bc200401f812e000c0e98019001e07ac09387b32b7a005c000802703da1b6c3d2882b241a068437e82f905fa0ecc04a87370e76134c1a4802d0cc61bdc1c48571003e03d40be82690401007e04b812700321ecc019917501fe0f644a480490136098c13e801f02a604f44988541148211445c28418805b009c36d86fd0006074cade8019001e07ac04b81a10e6e134c00087b3024e005c41582f9012a138416187a50cc2063421a823507b2252402d92ad0a165a9c016827d0a9a007c498806b1f6e3f1c2c88fc080d7073c0cc819d03c1007e00c827d039e025c2008fc304de007a019c0970032102c94c85770bee560a007c1d30032025c3d995bd0006005c0008027046e109c2148421001e00cc0f6975d0f560b843bd877f2c920f441fc81048067000c0e982370852025c00c87b32b7a009c0008017001e198c21380ad03da1b6c3d2882b04da4f0c37e82f905fa0ecc26985710ac641bc076817c801f08dc21380ad0842025c00c860d0ba2353c3d5882b05f20ffc1e88e1504f2053c11d4003802e074c013801900d6000c3d995bd001e08dc056803308461eac3068158801f074c00b800300320f6c03a8351004e074c00c87b3012e005c00183db00ea003c049840905ce0bf40ec81eb2b7a00040f681cf0a82156c0af8191040a08340b9931b0b9a06b476880952dea141c27e850b1bd6065c3d3811f00de443a04ed2a70151024e1ff882b284d01d60f58074810f2e545d18851168101d60e98003003209ec0e780012016003c375854101f6041c1d5400f83a60064001827d039e00041128097002e0af4805840b004e1eccade95b3005a150437e80510db6031457b8bf52eba050c03a4003802e00040e981cf012e00643d995bd001e103c20582e70f02000c016822504f201e62328216805b06f4090808b0b9a4a740c2850a8007025c00c81d30f66009c00b800f081600040e786eb0dfa1b6c062975d04f2050c1128191000601e2007c1d3003256f43d980170002009c04b802d041a07f404982f9001e1bf40ed96f50db61b742e682310f56332c1e88423063d003e00b802703a600643d995bd005a024c1ff82e705f207f410682050412025c00081cf0dd602d404e80870b9a06b476892a7001e142c283842f051a1e9c3d281eb02860dfa04ec19103da02740d281a8816b064400c87b303da01440398099296602d411b8439013a02dc0368bd10b0a074205bc1cf003217bc5e493c72afe03ca04ed271263606b406f40998032060c0cd8b3d254e00a45a286672afd024e10280970dd620ac2048015284e0504043402d812e074c00b86eb005a1c142049391020e05040a8402d83a6179c035801700021bac16182f905ce0ffc17e802d037d0226a298b94810f025c042813280f70a6c11182ae80e3073c00c809280d7074c00c93a70f65005e038809700d6353c03d801722f24a6421381eb0d46062400081d3004e025c00c87b32b7a1bf4090808707a20b546458468810f025c090889704b20b8c007401780f601ac038800103a6025c00c801703d6109c2108b890f66021c0f982b70e5251842014087a96602640b38406802f01ec038806b012e00040e98027046e0e3c1c880170d461bfc37e83612b0d01ee038806b012e353c00081d3004e021c94c83910aee1a8c3af86fd01e201ec05b408783a60004044807080d701c400081d300d6021c044c1eb084e11b45c4408783a6000403580c300e20064043808901921ecc03d95b302364af430d8505013a062410d80f0813b025c00c8395013a58ec83c846504f503260139545019102560608094818719fc06140c9800201ac0388097039e5b6c1bb81d3004e) (ReplayFast.packedGroup 6 0xe841e88019002e1764008827b049205a40398515176e36cc6cf829b0b2a02ec85540118426025c00c85f504ca042421980ad00fa556c0018011023a1bdc5db8bd5099a2f3c0309684808f0034005802f012e00241e881d3171208dc00c827904fa053c045403f840a310a01cc2b5054500be0e98237001a002c0048097088a00e4049804b00fe00bc01f8047040a231a023c097046e27240c4842d01aa231a01fc405118d00be04b803909061a5c22281d3046e012c049807f090a0004004800b001a001c00c8481083a00bc22a816902c21bdc2a6842d00ca145432c840504f20c1c11f820707ce072201cc097088a00040e980090016003400380190bd600e421d804705861154032827b04f20174096816902c207a428a803f1d0611ec298806b01320d4c05a406b8012074c00c827b02c200040b48515007e002c0068007039e0c9c05c80a90dee000428a803f001a002c0e98153067202fc87593e721dd0196023823703da19fc25b80c109ae03a202ec2c30002074c004800b001a001c00c827b04f204b40b4816103d2145401f8e8308f614c4884910514423bba01fc1d30032002413c83ff007d00e604b8445018600e446382e5096a08cc02e80651ed63d9c75d8c5b1e9901960e7832d21a242c48698fd91dce14e41678057013e0f3c096806a80bb3db488a80dd1de5001e04b800700ca0a3c02e8071007203147424071812e01742e88601046e073c00c843b008e11540388327086210846a7807704f63cec13c4071808e115404b843b00ba17443008237039e006470b8e87073e39f473d84b50eb6353c03b975904f1019600381cf07a2421411883230742395c1938e48801b002c0e981cf012e003411b842700ca08c402e8285056501960e98009001a025c05b8237084e073c0ac867f080a0192006c097001a0c6400680b1051e002c00081cf014a01c4062843080e301c433e815880e3025c00684450bd6074c038867f02b101c60e7801900f601c4039819b034e580412440a5812e0b7c006403f8bd6074c00c87b302a6018c5db8bb90cca0522006c00b03a6073c11b842702be029c1988e111c260562005c00d0012074c00080af007e002c25b867f046e073c00c81672ab609f42b08321014a1aac29e845d060a0d5437b80e4814b029409f403f83a602bc25b867f046e003401f80a502b100fe21184270cfe073c04b83691fa2087c20f82630c1200fa057c00903a6006413d8167046e003400080af0b9a56f40ac800a815f00240e9801904f6059c13c8237001a0d2c00087b3015e018c0ee95b31ea6002a057c019046e073c08982110191003600481d3039e006400680af080a09e42f383ff0f66018c08980c9840602265db80891771018e028807300c62cf205ac1cf0226080c04840af801202bc13281d308d902be0e982370012074c04b801904fa056c045d30f081500361a5800903a615840ad808b001a0994987830880f7073c028838300f6044a006c00903a6025c204801904f2041c3d9821100a201cc22981f5033500260e98237001202bc0068001016a03140528e1e818b19742e68097056611142a9805d097e12d40878333065e070c74040b7883602da061c1cf00720b940e3839f048502d605a81d32b7a056205fc40d00e62ec205dc53304e2473a004c1d3046e003405780090176387c71081588177003418080088173328c1938dde816f024c18d40b580120032058c427023102be006832b03a608dc058800d0656389405781d3046e0a3c0e7822504620564721839d1c5502c62138e24815f074c11b800d066a0a3c0fd40a9885208da053c0a7015244f41cd900481530e841ce8fec814f42bc7ea839f212d02668b9809922d101fe04b822f258e3b444bc400d801a074c0e7809720e638f471d901907420e747e3904d00fe200406082d5005e107411b85e1191501fe0e98427046d00be04b82d51da2310a006c001039e025c222800d058641ac8398e3d1c76419482c82eb05e20b6c76e9025014e011c017812d2ebe14c436c402f80ae13b4017869d00fd029e76e8f3f00de027e27685c30ed612bc3e7409b80ae1ba4158409994423c5a049c4d1047e332a006c1d3001a025c21d8479025a1584037d0431e7e04ec76e400d8116025c21d84790002003421380d700160f5c037400d83a6073c04b844d087602fc1508699053e003418d80bb28ba0882045c1d3046d021e8b48ffb073e44e203acf171d9a0e7c77d406f80122004364906b1e7e409422295631041019e5c98baf18da2b02031c0510f5a17bcbba8b38806f01440638a3d0eee00dc9da83ea806f1a043d980c72b7a18f401b8051147a1ddc927929d14f900de0288a3d0eee18a41cc81ed03b201a4927845114fa118c11785cd097212cc09887ab0ef61dfc1f791790bcd006e00c87b30f4e000401b85e7002a018ca5982370035018e00c80371da2129c2f387b3002a04b4906844103d256f400081cf00c601bc033819b12ea25c460786690c521ddc0d7840d07d2545c04f835f184e0e04abf94df0d0a54ec3768765116e0b1c44091b1062e038439e874b0e360d8477a87cf0105019e0c885cd0882073c00c80851f260f840d5885100ce0442037c0190b9a073c5a0808507c2021c033c1eb0846109411f81ee80c7006476884a70bce06443d980150002))) (q (ReplayFast.packedGroup 6 0x1440e980010055011e002800706920a3c0f581d3039e0064023803f093201840888067002a0ea40cf4067844e0a3c04b81ed039e00640d580bd06e61ddc6d983a31da209044218847108a4bbc40588eb25b64b346158da1022e12cc53b930b03a101860e780130cd20184033862909560a04607824906e61ddc76881af0746103442384b32536556461240678026019600a808c80c3532c60c405f800e07ac0e98ba300322ee40e7862900ba3b4400a8b9501d60dcc37883a31762211c259929b2ab22eca02ec01917722edc01788c4808f00fc00381eb03a6006402381111626004c02cc4a11831002eaa785cd03ca509c0058131258e1e4a02bc1cf044e006422084650356042c1b981cd0eee191497840558032013e0e985ee808f001400b801903a6073c1d68d04802f074c00c802d15aa532c593400583a6073c0028017093e00fe0e98b72802f014455d81910072014404b80168073074c028805e806318ac034400980a200640338bac800b001400380090691009604b8019176e360c6d9811d03ad00260c885e703a600040e780190f66002401c8025005700ac0e780190ed6188cb6983ff007e05c40fb8030807f1bcc1ac91228063025c2298261146900ae0e98106804b074c2f3801900022edc5dc802f2da60ffc5ab86f32e8a448c479874d26a100260c885e7051e001c0f581d3039e008c0d18009174600bc5ca88a506e623ac42283a48013073c0c880230346074c00381eb00e600240158b3f0ab60092004c073039e064401181a30032074c00381eb03562cf401b82650ab60022015c1d300321ecc2218063004b074c0e781910046068c00c800904ca4a1c26d876b0abd00260ec81d3032200642f38001012e560c3fa8009241a003434980248013073c9d584350011008e2f3819f007e2eda004c1911ff21d2c889839f21f100160c880230bce0024003834903a6025c00c800503b241cc82c803120ca176401f802a806348a43fa83ff2b0500be04881ce80572edc0098db2800b064401185e70012001c1a481eb03a600040e780191e7e41cc8218031073e413482c800520ca176401f8249176e36cc013808520e9008e00480070692074c000809720663cfc835803120b2103c01182f100dd008e82c8f3f0166103c20582c305e20b6c1e08edd204a015c9d8809b082e20a427087d92436483a008c0190f66509c03c81ed06b61a8c35483d5077e1cda004c191000e0d24004801103a6006413c81cf061a025c207840b05b601e43d940118322073c1868f430442074c00c820f00ea04ec008827b09520144523803707fe0df2008c191039e0c341078265002206442f3800703d6074c00c802f00e600fc031819b00464a1a008c1cf032201d4186822103a6000404b83ff2452021c08381530bb2114c16b9172801b074c00d4009800e0d240e9801900123db486a82830166442c006820f1de6004413d801b025a06442f3910b0002447c00381eb03a6025c888802b0046018c017402b87ae0ffc85c92291e324452008d10b041e3bcc0c885e703d200c4000911f000e07ac0e9809700320994008911100560f5c1ff90b924520b3c0a2803f019900ae0c885e7000e07ac0e9802f00a2156a008c3d527a609540aa81811f560b0c09780551436243c8e3400da21606440e9801904f209f40088793001a0f540054011825a073c88590d5016600c4000911f000e074c04b83c700a2038c3ed87bd081e0bc416d8ef310d642e2004c0070692074c00081cf00320024008802b04fa09e40c880470f26040cb574047825a00c41e3805121ca456c8a980b301c61f6c3eb9201241656e48ac810328aa452409b86b9229e05bc781402b8322001c0f580970bce00ac91487f50c7a028c143402b8322179c000802b1962011c38c81d30002073c0d1876b17621bc48b940478322179c9d1803f800e07ac0e98107007500ae0c885e722b645242ec84dc8023001c1a4800900620dc40c8828f03d6074c0e78097003200442f5802b007e0554023804f0346041a027cbb7009e2ee2023c1d3039e00640398047020e013e8c288b7108a1dac1d2404780a22d7c5a5835704ca291a01fc1910bd6001c0f581d3039e00641ff802f00a200ec2ad8477250e218c12f81aa807701440e78019173a2f5406d8baa805f074c0e7802f0073068c0cf402f839e0064044402b8322001c1a48009006200442f581d3039e025c1e38051002f09bc5bd4011800e074c0008019009e1b3c002827904fa00341ea84c90017040c8638498800b025c91482f1058607ac09381e90bce0ffc3fa9455086a13840028e7521e6198c2a2874f21e1001629880b3001637bc3318545000a1d3c78a400b827618840414009812e001c0f5819103a600047c88f5d1f1a3dfc005815505860bc416d8ec11ea200ac02b886b105220b443787d300123e1c00681e90bce00ec040400d83a6025c205400b9f223dfc0008f8d012e074c00c83c107ae3d4416686d5055a20a443780091f0e48a417883ff1d8209e413e8245025a048c02c8f8b02ba3c7a004c6b91d82083c178840e800f0034005800903a6073c04b8237005e0f445c48007031e0114202820508aa06e4987824d2331001e0e9800b001a00040048007005e2e2484283d1046e073c04b80a9084200fc19183a1008e179c01c820f039e) (q (ReplayFast.packedGroup 6 0x643d98001000a0994001800706c201441a081eb03a6073c04b8261001a156c2048229206d000600c804f000600041a595f6800301440038003068a074c0008019029601441a5847d10c6219c959929b0d0e1a2c333857f0012344c9c7858f179d00262bf85a100164e3c0048ac6801701b4953834c80134e3c5de863524d2078c9544005828200fc00381eb03a6073c080800b03a6001c0f580050032040400d8279004e0aec00b8a251166064479888b9191a5652002c00703d6074c0e78019007e1ecc0028111033621441018015035500160e9803f000e07ac00d85e70322532c0114003800a00fc0078009000a001c001833f03d6074c000801900e62d2c31481f7083200440308068802300645a581cf04f22adc495864d2b5e09240ba817b0b5602fc31a85092539003e004800500060c2c00381eb03a6003c0048005000e07ac039810c801312640028007000607ac004803f002600a4008401383ca1194a1395af121a098a008c019000a001c0048acd03d6074c088803f039e000404b840b00925b4c3b5803a801300140038003061607ac0e98001039e00640048061002200dc088831d03564b542218296802307641328a2d12550026003800503a6000c19f833b039e025c00c8bb900122edc017805d230a064445b88b9237622a42ed88a52e8a129c5ca8b5704c20ffcbab869300390026003801903a600145dc81e90cfe000c19d81eb03da00042e685e70c6e06cc00a8095032206b400f84b100be014c3bb93b517624a9cbb1830f011e14645d987a70f4a15fc333957f26fa156c09a4005800a0144001830b000e07ac0e981cf012e004c0128021002200ac004402583a6001c00c80030616004c13c833b03d6073c04b867d0036173404a802503e6089420583d50e7602aa012c00700060cec33e81d30036173404a81eb277a032c73c4013800e07ac0e981cf0032004c00d85e7002a064401194cb022221340d5402380a2006461595d71831006e028808c8027014400381eb03a6073c0128097004219a400381eb00a2074c013947e800b004c02a4003800a000c00d802d019e074c018802300ca001c0f581d3004e025c5578020804b06440d185e70049008e00381eb03a6073c00c93050046064411c8803100a4bbc45b88b30222066c96d81aa8063033c0e9809703da073c00c867f023a004c9828db30bce18dc0d980152cc60644258801f04721ddc40388a9259a3684bb1809d0f4e099424e402d83a6000c5b9401b80060014067800703d6074c000801b007e00b40098669004e2aaa016c347019e07ac0e7809700320444593863103324c1459882391b6630ac403805725665364a63953d0de206ac0e28da10c6a12ec04e847f0071006e00181d3003205dc001800703d6074c0e780190012006c0168ac300572c4c92e8ad48037001c00181d303d600fc008c1cf012e0474005c3ad00b100265948d87075a2eea001c005000e07ac0e981cf00a200cc0048011000600ac00d8acf0c9a002c5eb401b800e07ac00484f903a6001c0f58c5d005500460028007006603e4004805103d6074c00c877d09f211dc433929b0592006a004c009000e0d1c0e9809703da00040e78019002203bc07a83c9006200e63c081ed04f205a40a7816108ca09a413183b7258e06542078fd12c7606d2018c007002203e407a80ef039e00243c0867d00e601441a381d30002025c00c803104624b1c0de82950cc62aec020819a806307b41bb8225081e0f541eb849d0606066c1c081650142166c27290668023073c003800900e601441a381d30002025c00c827d00620ddc112840f07ae0c0c01e8011033610640a581f68063001c00c81d304fa073c004807300a20d1c04b804518864b1c80582951576136c06884188013001c1a381eb03a6073c04b8019001209f4205812501e1002600380f900a207ac0e980190062112c004805108ee1df442f886724fa4a6c9fa82c917b100c60e981930053001c0e981eb006200a2019c005000e074c0f6849900c200cc006806304ca03d424e403380a2074c0e78033048e00dc021403380e6074c00c835d0066031c0cd4033839e001c02881d303d6006401b811103561ddc221847510c622a445292cd17aa2f0c31b809c8057014400c801b97b24bfc0884005800a1262005c4f900a2418423b886724ce4a6c5e685a3254e2f12002c04700a20014003834903a60004033801b0056011c35b81d3000e011c1a4800500ce006c3c0867d0002025c00c80332a9e00e496384d11cf2002c13c80418c5201cc02881ed03ee16ac20c80bf12564a9c07b87128017553c04b81ed09a20f2400c8465001500ce0e7864d092d00a60e7867d00a22b04014864d099d006e33e8051000e07ac0e981cf003600c45608b931c7200a401d403183a6001c0f580510082025c20580190062087402d8032806301440e78031157501060398051039e04e459f401b80d2001c0e9809703da073c01b801b04ca1274020804b053a102410a406983a6018a033c07300a20a3c00381eb03a607b40e7801902222d2c033831d03560e8c221877710862114977886111d6463c23a88a5159a136c5ea801b07a5019e00081cf012e018403385d50ed606f4801406780a200645668073169611940f281d3012e2f54aa780390017002c13e88c880c3) (ReplayFast.packedGroup 2 0x400c81d306a20012000c1d316e6001c000800900a207ac0e980190006156c08385ef0c3e07dc321400381fa074c001800906da001c000800500a20d141a08337039e006400580370bdd002e0e78097002a11941ff8f77228640dc65490dd01661c3401a81890382013489f400983a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38133 : (runProg 6 (evenMask 217) (s38133,get4 s38133 0) p38133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h87 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u94 Z3188 94) 126) 128)
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u110 := (R u128 (R u126 (R u94 Z3200 94) 126) 128)
  have good : Claims4 f s38133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R Z7281 u122 122),(R u1 Z3 1)⟩,⟨Z597,Z4572,Z597,Z597⟩,⟨Z1451,Z5236,Z1451,Z1451⟩,⟨(R u107 Z2226 107),Z6074,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z165,Z3672,Z7417,Z165⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4825 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 Z1653 94),Z5383,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨Z2435,Z6466,Z2435,Z2435⟩⟩,⟨⟨Z296,Z3882,(R Z7641 u122 122),Z296⟩,⟨Z1037,(R (R Z4974 u23 23) u87 87),Z1037,Z1037⟩,⟨Z1869,(R (R Z5544 u23 23) u87 87),Z1869,Z1869⟩,⟨(R Z2677 u120 120),(R Z6843 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z406,Z4252,Z406,Z406⟩,⟨Z1284,(R Z5115 u78 78),Z1284,Z1284⟩,⟨Z2050,Z5710,Z2050,Z2050⟩,⟨(R u107 Z3044 107),(R Z6998 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R (R Z7310 u16 16) u28 28),(R u65 Z31 65)⟩,⟨Z618,Z4708,Z618,Z618⟩,⟨(R u94 Z1493 94),Z5267,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2244 43),(R Z6236 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z186,Z3715,(R (R Z7449 u28 28) u118 118),Z186⟩,⟨Z931,Z4859,Z931,Z931⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5425 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6564 u28 28) u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4048,Z7679,(R Z347 u87 87)⟩,⟨Z1095,Z5013,Z1095,Z1095⟩,⟨(R u45 Z1899 45),(R (R Z5576 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2747 56),(R Z6901 u16 16),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z477,(R (R Z4375 u23 23) u87 87),Z477,Z477⟩,⟨Z1327,(R Z5137 u78 78),Z1327,Z1327⟩,⟨(R u56 Z2066 56),Z5756,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z3236 u64 64),Z7089,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R Z7338 u16 16),(R u65 Z64 65)⟩,⟨(R Z696 u30 30),(R Z4758 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1572,(R (R Z5313 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2298 45),(R (R Z6286 u16 16) u122 122),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R (R Z7527 u28 28) u118 118),(R u65 Z227 65)⟩,⟨(R Z988 u87 87),(R Z4910 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1778,Z5475,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z6727 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z372,(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z7743 u28 28),Z372⟩,⟨(R u94 Z1132 94),(R Z5063 u78 78),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1967,Z5612,Z1967,Z1967⟩,⟨(R u56 Z2844 56),(R (R Z6930 u16 16) u122 122),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4418 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1360,(R Z5159 u78 78),Z1360,Z1360⟩,⟨(R Z2098 u120 120),Z5796,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3325,(R Z7181 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R Z7377 u16 16),(R u65 Z125 65)⟩,⟨Z775,Z4793,Z775,Z775⟩,⟨Z1611,Z5355,Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3842,(R Z7591 u28 28),Z267⟩,⟨Z1021,Z4946,Z1021,Z1021⟩,⟨Z1837,(R (R Z5521 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6787,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z390,(R Z4185 u78 78),(R Z7806 u122 122),Z390⟩,⟨Z1239,(R Z5087 u78 78),Z1239,Z1239⟩,⟨Z2022,Z5664,Z2022,Z2022⟩,⟨(R (R Z2942 u122 122) u125 125),(R Z6969 u122 122),(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩,⟨⟨(R u107 Z554 107),Z4514,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,Z5201,Z1395,Z1395⟩,⟨Z2196,Z5984,Z2196,Z2196⟩,⟨Z3385,(R Z7228 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R Z7294 u16 16),(R u1 Z18 1)⟩,⟨Z605,Z4600,Z605,Z605⟩,⟨(R Z1461 u124 124),Z5242,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u107 Z2230 107),(R Z6094 u122 122),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z173,Z3680,(R Z7424 u28 28),Z173⟩,⟨(R u113 (R u65 Z872 65) 113),Z4831,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 Z1660 128),Z5391,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6494 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3886,(R Z7647 u28 28),Z300⟩,⟨Z1041,Z4990,Z1041,Z1041⟩,⟨Z1876,(R (R Z5551 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2681,Z6860,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z4277,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R Z5119 u78 78),Z1293,Z1293⟩,⟨Z2054,Z5717,Z2054,Z2054⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7022,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7321 u16 16),(R u1 Z36 1)⟩,⟨(R u45 Z634 45),Z4741,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1498 94),Z5271,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6248 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z190,Z3722,Z7474,Z190⟩,⟨Z936,Z4867,Z936,Z936⟩,⟨Z1742,Z5437,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R Z6658 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4071,(R Z7689 u28 28),(R Z351 u87 87)⟩,⟨Z1101,Z5020,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5589,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2789 56),Z6910,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z485,(R (R Z4380 u23 23) u87 87),Z485,Z485⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5141 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2071,Z5763,Z2071,Z2071⟩,⟨(R u128 Z3246 128),Z7113,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R (R Z7343 u16 16) u28 28),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),(R Z4767 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,(R (R Z5330 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2306 45),Z6302,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R Z7553 u118 118),(R u65 Z237 65)⟩,⟨Z993,(R Z4914 u78 78),Z993,Z993⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6754 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4144 u78 78),(R (R Z7750 u28 28) u118 118),(R Z378 u16 16)⟩,⟨(R Z1144 u118 118),(R Z5067 u78 78),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1976,Z5624,Z1976,Z1976⟩,⟨(R u56 Z2852 56),(R Z6942 u118 118),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4436,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1375,(R Z5166 u78 78),Z1375,Z1375⟩,⟨Z2102,Z5806,Z2102,Z2102⟩,⟨Z3337,(R Z7185 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7385 u16 16),(R u65 Z130 65)⟩,⟨Z810,Z4800,Z810,Z810⟩,⟨(R Z1620 u87 87),Z5363,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2333 45),(R Z6410 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z271,Z3858,(R (R Z7595 u28 28) u122 122),Z271⟩,⟨Z1025,Z4954,Z1025,Z1025⟩,⟨Z1849,(R (R Z5526 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z6808 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z394,(R (R Z4200 u23 23) u87 87),(R (R Z7828 u118 118) u122 122),Z394⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5097 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2029,Z5671,Z2029,Z2029⟩,⟨(R u60 Z2961 60),Z6976,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R Z2205 u122 122),Z6008,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3393,(R Z7238 u28 28),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7299 u16 16),(R u65 Z22 65)⟩,⟨Z609,Z4629,Z609,Z609⟩,⟨Z1466,Z5249,Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z6174,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z177,Z3686,(R Z7432 u122 122),Z177⟩,⟨Z904,Z4841,Z904,Z904⟩,⟨(R u94 Z1665 94),Z5407,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R Z2483 u110 110),(R Z6518 u118 118),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z3996 u23 23) u87 87),(R Z7663 u118 118),(R Z323 u23 23)⟩,⟨(R Z1065 u23 23),Z5001,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1884,(R (R Z5559 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2700 49),Z6871,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z459,(R (R Z4315 u23 23) u87 87),Z459,Z459⟩,⟨Z1302,(R Z5126 u78 78),Z1302,Z1302⟩,⟨Z2058,Z5727,Z2058,Z2058⟩,⟨(R u45 Z3117 45),(R (R Z7032 u118 118) u122 122),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R Z7327 u16 16),(R u1 Z40 1)⟩,⟨(R u109 Z663 109),Z4750,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1550 94),Z5278,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6256 u16 16) u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,Z7489,(R u1 Z195 1)⟩,⟨Z960,Z4875,Z960,Z960⟩,⟨Z1756,Z5448,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6678,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z356,Z4092,(R Z7694 u28 28),Z356⟩,⟨Z1108,Z5031,Z1108,Z1108⟩,⟨Z1943,Z5599,Z1943,Z1943⟩,⟨Z2830,(R Z6919 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z499,(R (R Z4392 u23 23) u87 87),Z499,Z499⟩,⟨(R u94 Z1338 94),(R Z5148 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2080,Z5773,Z2080,Z2080⟩,⟨(R u128 (R u126 Z3306 126) 128),(R (R Z7135 u28 28) u122 122),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3578,(R (R Z7354 u16 16) u28 28),Z87⟩,⟨Z752,Z4773,Z752,Z752⟩,⟨Z1585,(R (R Z5335 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2310 45),(R Z6310 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z249,Z3816,Z7571,Z249⟩,⟨Z1001,(R (R Z4923 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u43 Z1793 43),(R (R Z5510 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2575,(R Z6765 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z382,(R Z4154 u78 78),(R (R Z7757 u28 28) u122 122),Z382⟩,⟨Z1215,(R Z5075 u78 78),Z1215,Z1215⟩,⟨(R (R Z1993 u110 110) u118 118),Z5638,(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6955 u118 118),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u43 Z528 43),Z4476,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1384 u28 28),(R Z5173 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5856,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3353,(R Z7192 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z152,Z3635,(R (R Z7392 u16 16) u118 118),Z152⟩,⟨Z820,(R (R Z4813 u23 23) u87 87),Z820,Z820⟩,⟨(R Z1624 u87 87),Z5372,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6430,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z277,Z3862,(R Z7619 u118 118),Z277⟩,⟨Z1029,(R (R Z4966 u23 23) u87 87),Z1029,Z1029⟩,⟨Z1858,(R (R Z5533 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6823,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z398,Z4213,(R Z7843 u118 118),Z398⟩,⟨Z1254,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1254,Z1254⟩,⟨Z2038,Z5686,Z2038,Z2038⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z6980 u122 122),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4556,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1410,(R (R Z5223 u23 23) u87 87),Z1410,Z1410⟩,⟨(R u43 Z2214 43),Z6034,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3399,(R Z7250 u28 28),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R Z7303 u16 16) u118 118),(R u65 Z26 65)⟩,⟨Z614,Z4656,Z614,Z614⟩,⟨(R Z1488 u30 30),Z5258,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6194 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z182,Z3708,(R Z7445 u28 28),Z182⟩,⟨Z908,Z4850,Z908,Z908⟩,⟨(R u128 Z1669 128),(R (R Z5421 u23 23) u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2507 113),(R Z6552 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z333,Z4016,(R Z7674 u118 118),Z333⟩,⟨(R Z1090 u87 87),Z5005,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1888,(R (R Z5566 u23 23) u87 87),Z1888,Z1888⟩,⟨(R (R Z2731 u118 118) u125 125),(R Z6885 u16 16),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨Z471,(R (R Z4369 u23 23) u87 87),Z471,Z471⟩,⟨Z1307,(R Z5130 u78 78),Z1307,Z1307⟩,⟨Z2062,Z5746,Z2062,Z2062⟩,⟨Z3211,(R Z7062 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R (R Z7333 u16 16) u28 28),(R u1 Z44 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u126 (R u94 Z1558 94) 126),Z5293,(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨(R u107 Z2273 107),(R Z6276 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R Z7508 u118 118),(R u1 Z213 1)⟩,⟨(R Z983 u87 87),(R Z4905 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1771,Z5456,Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z6718,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z363,(R Z4124 u78 78),(R Z7714 u118 118),Z363⟩,⟨Z1124,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1124,Z1124⟩,⟨Z1962,Z5608,Z1962,Z1962⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6925 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4400 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1345 94),(R Z5152 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2088,Z5789,Z2088,Z2088⟩,⟨Z3319,(R Z7175 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R (R Z7358 u16 16) u28 28) u118 118),(R u1 Z100 1)⟩,⟨Z764,Z4777,Z764,Z764⟩,⟨Z1599,Z5344,Z1599,Z1599⟩,⟨(R u109 Z2319 109),(R Z6336 u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z261,Z3828,(R Z7578 u28 28),Z261⟩,⟨Z1016,Z4936,Z1016,Z1016⟩,⟨(R u107 Z1827 107),(R (R Z5514 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R Z6771 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z386,(R Z4166 u78 78),(R (R Z7763 u28 28) u118 118),Z386⟩,⟨(R u56 Z1219 56),(R Z5079 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2017,Z5655,Z2017,Z2017⟩,⟨(R (R u56 Z2866 56) u64 64),Z6964,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4484,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1389,(R Z5186 u78 78),Z1389,Z1389⟩,⟨Z2175,(R Z5966 u16 16),Z2175,Z2175⟩,⟨Z3373,Z7215,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z161,Z3652,Z7411,Z161⟩,⟨(R Z826 u78 78),(R (R Z4817 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5376,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6442 u122 122),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z289,Z3868,Z7635,Z289⟩,⟨Z1033,(R (R Z4970 u23 23) u87 87),Z1033,Z1033⟩,⟨Z1863,(R (R Z5537 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2664,Z6833,Z2664,Z2664⟩⟩,⟨⟨Z402,Z4232,Z402,Z402⟩,⟨Z1278,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1278,Z1278⟩,⟨Z2046,Z5697,Z2046,Z2046⟩,⟨(R u43 Z3018 43),(R Z6994 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z592,Z4563,Z592,Z592⟩,⟨Z1441,(R (R Z5227 u23 23) u87 87),Z1441,Z1441⟩,⟨(R u43 Z2222 43),Z6050,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3433,Z7267,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R Z7285 u122 122),(R u1 Z4 1)⟩,⟨Z602,Z4586,Z602,Z602⟩,⟨Z1453,Z5237,Z1453,Z1453⟩,⟨(R u107 Z2227 107),Z6078,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z166,Z3674,(R Z7419 u118 118),Z166⟩,⟨(R u49 (R u1 Z849 1) 49),Z4827,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5384,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R Z2456 u64 64),Z6476,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z3883,(R Z7644 u28 28),(R Z297 u78 78)⟩,⟨Z1038,(R (R Z4978 u23 23) u87 87),Z1038,Z1038⟩,⟨Z1870,(R (R Z5545 u23 23) u87 87),Z1870,Z1870⟩,⟨(R Z2678 u124 124),(R (R Z6844 u28 28) u118 118),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4260 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1286,(R Z5116 u78 78),Z1286,Z1286⟩,⟨Z2051,Z5711,Z2051,Z2051⟩,⟨(R u107 Z3045 107),(R (R Z6999 u28 28) u122 122),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7315 u16 16),(R u65 Z32 65)⟩,⟨(R u45 Z622 45),(R Z4733 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1494 94),Z5268,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6240 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z187,Z3716,(R (R Z7451 u28 28) u122 122),Z187⟩,⟨Z932,Z4860,Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5426 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z348,(R Z4052 u78 78),(R Z7680 u122 122),Z348⟩,⟨Z1096,Z5014,Z1096,Z1096⟩,⟨(R u109 Z1918 109),(R (R Z5580 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2750 56),Z6904,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z478,(R (R Z4376 u23 23) u87 87),Z478,Z478⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5138 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨Z2067,Z5760,Z2067,Z2067⟩,⟨Z3237,(R Z7097 u28 28),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R (R Z7339 u16 16) u118 118),(R u65 Z65 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4759 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1573,(R (R Z5327 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R (R Z6288 u16 16) u122 122),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3765,(R Z7528 u28 28),(R u65 Z231 65)⟩,⟨Z989,(R Z4911 u78 78),Z989,Z989⟩,⟨Z1779,Z5476,Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6732 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7744 u28 28) u118 118),(R Z374 u16 16)⟩,⟨Z1133,(R Z5064 u78 78),Z1133,Z1133⟩,⟨Z1969,Z5616,Z1969,Z1969⟩,⟨(R u56 Z2846 56),Z6933,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4420 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1371,(R Z5160 u78 78),Z1371,Z1371⟩,⟨(R Z2099 u120 120),Z5797,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3326,(R Z7182 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7378 u16 16),(R u65 Z126 65)⟩,⟨Z776,Z4794,Z776,Z776⟩,⟨Z1614,Z5356,Z1614,Z1614⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z6386 u118 118),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨Z268,Z3847,(R Z7592 u28 28),Z268⟩,⟨Z1022,Z4947,Z1022,Z1022⟩,⟨Z1838,(R (R Z5522 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R Z6796 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z391,(R Z4186 u78 78),(R Z7810 u122 122),Z391⟩,⟨Z1244,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1244,Z1244⟩,⟨Z2025,Z5665,Z2025,Z2025⟩,⟨(R u60 Z2949 60),Z6971,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4516,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,Z5203,Z1397,Z1397⟩,⟨(R (R Z2202 u110 110) u122 122),(R Z5990 u28 28),(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,⟨Z3388,Z7232,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7295 u16 16),(R u65 Z19 65)⟩,⟨Z606,Z4604,Z606,Z606⟩,⟨(R Z1462 u124 124),Z5246,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2232 107),Z6118,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z174,Z3682,Z7427,Z174⟩,⟨(R u113 (R u65 Z875 65) 113),Z4837,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1662 94),Z5392,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6496 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z304,Z3976,(R (R Z7648 u28 28) u118 118),Z304⟩,⟨Z1042,Z4992,Z1042,Z1042⟩,⟨Z1877,(R (R Z5553 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4279,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1296,(R Z5120 u78 78),Z1296,Z1296⟩,⟨(R u56 Z2055 56),Z5718,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7023 u118 118),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R (R Z7322 u16 16) u28 28),(R u1 Z37 1)⟩,⟨(R u109 Z657 109),Z4743,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1500 94),Z5272,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2249 43),(R Z6252 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z192,Z3733,(R Z7475 u118 118),Z192⟩,⟨(R Z957 u23 23),Z4868,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1743,Z5438,Z1743,Z1743⟩,⟨(R u113 Z2516 113),Z6662,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4076,(R Z7690 u28 28),(R Z352 u87 87)⟩,⟨Z1102,Z5021,Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z5593,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2790 56),(R Z6913 u118 118),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z488,(R (R Z4382 u23 23) u87 87),Z488,Z488⟩,⟨(R u94 Z1334 94),(R Z5142 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨Z2076,Z5767,Z2076,Z2076⟩,⟨(R Z3263 u125 125),(R Z7114 u118 118),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R Z7345 u16 16),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),(R (R Z4770 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,(R (R Z5331 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u45 Z2307 45),Z6304,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7554,(R u65 Z239 65)⟩,⟨Z995,(R Z4915 u78 78),Z995,Z995⟩,⟨Z1784,Z5498,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z6758,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4146 u78 78),(R (R Z7752 u28 28) u122 122),(R Z379 u16 16)⟩,⟨Z1201,(R Z5068 u78 78),Z1201,Z1201⟩,⟨Z1982,Z5626,Z1982,Z1982⟩,⟨(R u56 Z2853 56),Z6946,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4465,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1381 u28 28),(R Z5167 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5818,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3339,(R (R Z7186 u16 16) u122 122),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R (R Z7388 u16 16) u118 118),Z139⟩,⟨Z811,Z4801,Z811,Z811⟩,⟨Z1621,Z5364,Z1621,Z1621⟩,⟨(R u45 Z2334 45),Z6418,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z272,Z3859,Z7612,Z272⟩,⟨Z1026,Z4955,Z1026,Z1026⟩,⟨Z1850,(R (R Z5527 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨Z395,Z4202,(R Z7833 u118 118),Z395⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5101 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2032,Z5672,Z2032,Z2032⟩,⟨(R u60 Z2962 60),Z6977,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,Z4553,Z567,Z567⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨(R (R Z2206 u110 110) u122 122),Z6012,(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,⟨Z3394,Z7242,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7300 u16 16),(R u65 Z23 65)⟩,⟨Z610,Z4631,Z610,Z610⟩,⟨Z1477,Z5250,Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6176,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z178,Z3688,(R Z7434 u28 28),Z178⟩,⟨Z905,Z4844,Z905,Z905⟩,⟨(R u128 (R u94 Z1666 94) 128),(R (R Z5418 u23 23) u87 87),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u49 Z2495 49),(R Z6542 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z328,Z4004,(R Z7665 u122 122),Z328⟩,⟨Z1067,Z5002,Z1067,Z1067⟩,⟨Z1885,(R (R Z5560 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R Z6872 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z460,(R (R Z4316 u23 23) u87 87),Z460,Z460⟩,⟨Z1304,(R Z5127 u78 78),Z1304,Z1304⟩,⟨(R u56 Z2059 56),Z5731,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u45 Z3119 45),(R Z7053 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R (R Z7328 u16 16) u118 118),(R u1 Z41 1)⟩,⟨(R u109 Z664 109),(R Z4751 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u126 (R u94 Z1552 94) 126),Z5280,(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,⟨(R u107 Z2269 107),(R Z6266 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7491 u28 28),(R u1 Z200 1)⟩,⟨Z970,Z4882,Z970,Z970⟩,⟨Z1768,Z5449,Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (R Z6694 u118 118) u122 122),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z4104,(R (R Z7695 u28 28) u122 122),Z357⟩,⟨Z1111,Z5035,Z1111,Z1111⟩,⟨Z1955,Z5601,Z1955,Z1955⟩,⟨(R Z2834 u120 120),(R Z6920 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z500,(R (R Z4396 u23 23) u87 87),Z500,Z500⟩,⟨(R u94 Z1339 94),(R Z5149 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2082,Z5774,Z2082,Z2082⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7158,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3579,(R (R Z7355 u16 16) u28 28),Z88⟩,⟨Z753,Z4774,Z753,Z753⟩,⟨Z1588,(R (R Z5339 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2311 45),(R Z6312 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z255,Z3817,Z7573,Z255⟩,⟨Z1002,Z4926,Z1002,Z1002⟩,⟨(R u107 Z1815 107),(R (R Z5511 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R Z6766 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z383,(R Z4156 u78 78),(R (R Z7759 u28 28) u118 118),Z383⟩,⟨(R u56 Z1216 56),(R Z5076 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z1994 u110 110) u118 118),Z5642,(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6959,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4477,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1385 u28 28),(R Z5177 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5903,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3357,Z7196,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3637,(R (R (R Z7393 u16 16) u118 118) u122 122),Z158⟩,⟨Z821,(R (R Z4814 u23 23) u87 87),Z821,Z821⟩,⟨Z1625,Z5373,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6434 u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z283,Z3863,(R Z7623 u118 118),Z283⟩,⟨Z1030,(R (R Z4967 u23 23) u87 87),Z1030,Z1030⟩,⟨Z1859,(R (R Z5534 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6825 u118 118),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z399,Z4214,(R (R Z7844 u118 118) u122 122),Z399⟩,⟨Z1255,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1255,Z1255⟩,⟨Z2041,Z5687,Z2041,Z2041⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z6982 u28 28),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z589 u28 28),Z4558,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1411,(R (R Z5224 u23 23) u87 87),Z1411,Z1411⟩,⟨(R u43 Z2216 43),(R Z6038 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3417,(R Z7251 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R (R Z7305 u16 16) u122 122),(R u65 Z27 65)⟩,⟨Z615,Z4676,Z615,Z615⟩,⟨(R Z1489 u30 30),Z5259,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2241 107),Z6206,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z183,Z3710,(R Z7446 u28 28),Z183⟩,⟨Z920,Z4851,Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5422 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6554 u28 28) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z335,Z4020,Z7675,Z335⟩,⟨(R Z1091 u87 87),Z5007,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1889,(R (R Z5567 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u56 Z2737 56),Z6889,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z472,(R (R Z4371 u23 23) u87 87),Z472,Z472⟩,⟨Z1315,(R Z5131 u78 78),Z1315,Z1315⟩,⟨(R u56 Z2063 56),Z5753,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z3232 u64 64),(R Z7063 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R Z7335 u16 16),(R u1 Z45 1)⟩,⟨(R Z693 u16 16),(R Z4755 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 (R u94 Z1560 94) 126),Z5297,(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u107 Z2275 107),(R (R Z6278 u16 16) u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R Z7512 u28 28),(R u65 Z221 65)⟩,⟨(R Z984 u87 87),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1772,Z5458,Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6719,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,(R Z4126 u78 78),(R Z7721 u122 122),Z365⟩,⟨(R u94 Z1126 94),(R Z5060 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1964,Z5609,Z1964,Z1964⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6926 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4401 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1347,(R Z5156 u78 78),Z1347,Z1347⟩,⟨Z2090,Z5790,Z2090,Z2090⟩,⟨Z3321,(R Z7176 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3609,(R (R (R Z7360 u16 16) u28 28) u122 122),(R u65 Z115 65)⟩,⟨Z772,Z4783,Z772,Z772⟩,⟨Z1601,Z5346,Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R Z6342 u122 122),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z262,Z3829,(R Z7584 u118 118),Z262⟩,⟨Z1017,(R (R Z4938 u23 23) u87 87),Z1017,Z1017⟩,⟨(R u107 Z1828 107),(R (R Z5515 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R Z6773 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z387,(R Z4168 u78 78),(R (R (R Z7764 u28 28) u118 118) u122 122),Z387⟩,⟨(R u56 Z1220 56),(R Z5080 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2018,Z5658,Z2018,Z2018⟩,⟨Z2893,Z6966,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z547 107),Z4496,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1390,(R (R Z5194 u23 23) u87 87),Z1390,Z1390⟩,⟨Z2176,(R Z5968 u16 16),Z2176,Z2176⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z162,Z3653,Z7412,Z162⟩,⟨(R Z827 u78 78),(R (R Z4819 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5377,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6450,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z292,Z3875,Z7637,Z292⟩,⟨Z1034,(R (R Z4971 u23 23) u87 87),Z1034,Z1034⟩,⟨Z1864,(R (R Z5541 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2670,(R Z6835 u118 118),Z2670,Z2670⟩⟩,⟨⟨Z403,Z4249,Z403,Z403⟩,⟨Z1279,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1279,Z1279⟩,⟨Z2047,Z5701,Z2047,Z2047⟩,⟨(R u107 Z3037 107),(R Z6995 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z593,Z4565,Z593,Z593⟩,⟨Z1442,(R (R Z5229 u23 23) u87 87),Z1442,Z1442⟩,⟨(R u43 Z2223 43),Z6054,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3434,(R Z7274 u118 118),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R (R Z7288 u118 118) u122 122),(R u1 Z8 1)⟩,⟨Z603,Z4588,Z603,Z603⟩,⟨Z1456,Z5238,Z1456,Z1456⟩,⟨(R u107 Z2228 107),Z6082,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z167,Z3675,(R Z7421 u122 122),Z167⟩,⟨(R u49 (R u1 Z850 1) 49),Z4828,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1656,Z5385,Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R Z6478 u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z298 u78 78),Z3884,(R Z7645 u28 28),(R Z298 u78 78)⟩,⟨Z1039,Z4980,Z1039,Z1039⟩,⟨Z1873,(R (R Z5546 u23 23) u87 87),Z1873,Z1873⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6846 u28 28) u122 122),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4274,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R Z5117 u78 78),Z1287,Z1287⟩,⟨(R u56 Z2052 56),Z5712,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z3047 u124 124),Z7016,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R Z7316 u16 16) u118 118),(R u65 Z34 65)⟩,⟨(R u45 Z627 45),(R (R Z4737 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u94 Z1495 94),Z5269,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2246 43),(R Z6242 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z188,Z3718,Z7462,Z188⟩,⟨Z933,Z4861,Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5430 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6638 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4068 u23 23) u87 87),(R Z7682 u118 118),(R Z349 u87 87)⟩,⟨Z1098,Z5015,Z1098,Z1098⟩,⟨(R u109 Z1924 109),Z5587,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2759 u62 62),Z6905,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z483,(R (R Z4377 u23 23) u87 87),Z483,Z483⟩,⟨(R (R Z1329 u28 28) u30 30),(R Z5139 u78 78),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u56 Z2068 56),Z5761,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u128 Z3242 128),Z7101,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R Z7340 u16 16),(R u65 Z66 65)⟩,⟨Z724,(R Z4761 u78 78),Z724,Z724⟩,⟨Z1575,(R (R Z5328 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z6298,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R (R Z7529 u28 28) u122 122),(R u65 Z232 65)⟩,⟨Z990,(R Z4912 u78 78),Z990,Z990⟩,⟨Z1780,Z5480,Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z6736,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z376,(R Z4138 u78 78),(R (R Z7746 u28 28) u122 122),Z376⟩,⟨(R u94 Z1135 94),(R Z5065 u78 78),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1970,Z5618,Z1970,Z1970⟩,⟨(R u56 Z2847 56),Z6934,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨Z1372,(R Z5164 u78 78),Z1372,Z1372⟩,⟨(R Z2100 u120 120),Z5801,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3327,(R Z7183 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R Z7379 u16 16) u118 118),(R u65 Z127 65)⟩,⟨Z808,Z4798,Z808,Z808⟩,⟨Z1617,Z5358,Z1617,Z1617⟩,⟨(R u45 Z2330 45),Z6402,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z269,Z3848,(R (R Z7593 u28 28) u118 118),Z269⟩,⟨Z1023,(R (R Z4952 u23 23) u87 87),Z1023,Z1023⟩,⟨Z1841,(R (R Z5523 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z392,(R Z4187 u78 78),Z7818,Z392⟩,⟨(R Z1248 u87 87),(R Z5091 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2026,Z5666,Z2026,Z2026⟩,⟨(R u60 Z2950 60),(R Z6972 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4526,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,Z5207,Z1398,Z1398⟩,⟨(R Z2203 u110 110),(R Z5992 u28 28),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3390,(R Z7234 u118 118),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7296 u16 16),(R u65 Z20 65)⟩,⟨Z607,Z4618,Z607,Z607⟩,⟨(R Z1464 u124 124),Z5247,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2233 107),(R Z6170 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z175,Z3683,Z7428,Z175⟩,⟨(R u113 (R u65 Z876 65) 113),Z4838,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1663 94),Z5396,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u128 Z2480 128),Z6506,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z309,(R Z3980 u78 78),(R (R Z7650 u28 28) u122 122),Z309⟩,⟨(R Z1063 u23 23),Z4993,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1879,(R (R Z5554 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6869,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4313 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1299,(R Z5121 u78 78),Z1299,Z1299⟩,⟨Z2056,Z5724,Z2056,Z2056⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7027 u118 118),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7325 u16 16),(R u1 Z38 1)⟩,⟨(R u109 Z659 109),Z4745,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1518 u125 125),Z5276,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6253 u16 16) u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z193,Z3735,(R Z7477 u122 122),Z193⟩,⟨(R Z958 u23 23),Z4870,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1754,Z5443,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z6674 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z4082,(R Z7691 u28 28),Z353⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨(R u109 Z1936 109),Z5597,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2795 56),(R Z6917 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z489,(R (R Z4384 u23 23) u87 87),Z489,Z489⟩,⟨Z1335,(R Z5143 u78 78),Z1335,Z1335⟩,⟨Z2077,Z5768,Z2077,Z2077⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7118 u28 28),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R (R Z7349 u16 16) u118 118),(R u65 Z70 65)⟩,⟨(R Z749 u16 16),Z4771,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,(R (R Z5333 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z6306,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z244,Z3810,Z7567,Z244⟩,⟨Z996,(R Z4916 u78 78),Z996,Z996⟩,⟨(R u43 Z1789 43),Z5502,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z6760 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,(R Z4150 u78 78),(R Z7754 u28 28),Z380⟩,⟨Z1212,(R Z5072 u78 78),Z1212,Z1212⟩,⟨(R (R Z1990 u110 110) u118 118),Z5631,(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨(R u56 Z2856 56),Z6947,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4468,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1382 u28 28),(R Z5171 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5827,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3351,Z7189,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7389 u16 16),Z141⟩,⟨Z812,Z4802,Z812,Z812⟩,⟨(R Z1622 u87 87),Z5367,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2336 45),Z6422,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z273,Z3860,(R Z7614 u118 118),Z273⟩,⟨Z1027,Z4960,Z1027,Z1027⟩,⟨Z1853,(R (R Z5531 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6814 u118 118),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z396,Z4206,Z7834,Z396⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z5102 u23 23) u78 78) u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2034,Z5679,Z2034,Z2034⟩,⟨(R Z2971 u62 62),(R Z6978 u118 118),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4554,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1408,Z5221,Z1408,Z1408⟩,⟨(R u43 Z2212 43),(R Z6014 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3395,(R Z7244 u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R Z7301 u16 16),(R u65 Z24 65)⟩,⟨Z612,Z4632,Z612,Z612⟩,⟨Z1484,Z5251,Z1484,Z1484⟩,⟨(R u107 Z2238 107),Z6182,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z179,Z3696,Z7438,Z179⟩,⟨Z906,Z4848,Z906,Z906⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R Z5419 u23 23) u87 87),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u49 Z2505 49),(R Z6549 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z330,Z4010,(R Z7669 u118 118),Z330⟩,⟨Z1078,Z5003,Z1078,Z1078⟩,⟨Z1886,(R (R Z5561 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z6874 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z466,Z4320,Z466,Z466⟩,⟨Z1305,(R Z5128 u78 78),Z1305,Z1305⟩,⟨Z2060,Z5737,Z2060,Z2060⟩,⟨(R u45 Z3121 45),(R Z7056 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R (R Z7330 u16 16) u122 122),(R u1 Z42 1)⟩,⟨(R Z665 u78 78),(R Z4752 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u126 (R u94 Z1554 94) 126),Z5284,(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,⟨(R u107 Z2270 107),(R Z6270 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R Z7497 u118 118),(R u1 Z206 1)⟩,⟨Z971,Z4888,Z971,Z971⟩,⟨Z1769,Z5453,Z1769,Z1769⟩,⟨Z2522,Z6713,Z2522,Z2522⟩⟩,⟨⟨Z359,Z4120,Z7706,Z359⟩,⟨Z1114,Z5042,Z1114,Z1114⟩,⟨Z1956,Z5603,Z1956,Z1956⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6921 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z501,(R (R Z4397 u23 23) u87 87),Z501,Z501⟩,⟨Z1341,(R Z5150 u78 78),Z1341,Z1341⟩,⟨Z2084,Z5778,Z2084,Z2084⟩,⟨Z3317,Z7160,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R (R Z7356 u16 16) u28 28),(R u1 Z89 1)⟩,⟨Z758,Z4775,Z758,Z758⟩,⟨Z1591,Z5342,Z1591,Z1591⟩,⟨(R u45 Z2312 45),Z6332,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z256,Z3823,(R Z7574 u118 118),Z256⟩,⟨Z1005,Z4927,Z1005,Z1005⟩,⟨(R u107 Z1818 107),(R (R Z5512 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6767 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z384,(R Z4158 u78 78),(R Z7760 u28 28),Z384⟩,⟨(R u56 Z1217 56),(R Z5077 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z1995 u110 110) u118 118),Z5653,(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6960,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4479,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1387,(R Z5178 u78 78),Z1387,Z1387⟩,⟨Z2155,Z5954,Z2155,Z2155⟩,⟨Z3359,(R Z7198 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3639,(R Z7401 u28 28),Z159⟩,⟨Z822,(R (R Z4815 u23 23) u87 87),Z822,Z822⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5374,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6436 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z285,Z3864,(R (R Z7628 u118 118) u122 122),Z285⟩,⟨Z1031,(R (R Z4968 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1861,(R (R Z5535 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u56 Z2647 56),Z6826,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z400,Z4215,Z400,Z400⟩,⟨Z1258,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1258,Z1258⟩,⟨Z2043,Z5692,Z2043,Z2043⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z6988 u118 118),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4561,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1412,(R (R Z5225 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2218 43),Z6042,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3418,(R (R Z7253 u28 28) u118 118),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7307 u16 16),(R u65 Z28 65)⟩,⟨Z616,Z4690,Z616,Z616⟩,⟨(R Z1490 u30 30),Z5260,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2242,(R Z6218 u118 118),Z2242,Z2242⟩⟩,⟨⟨Z184,Z3712,(R Z7447 u28 28),Z184⟩,⟨Z921,Z4852,Z921,Z921⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5423 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6556 u28 28) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z4032,(R Z7676 u122 122),Z341⟩,⟨Z1093,Z5011,Z1093,Z1093⟩,⟨Z1890,(R (R Z5571 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u56 Z2738 56),Z6895,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z475,(R (R Z4372 u23 23) u87 87),Z475,Z475⟩,⟨Z1316,(R Z5132 u78 78),Z1316,Z1316⟩,⟨Z2064,Z5754,Z2064,Z2064⟩,⟨(R Z3234 u64 64),(R Z7065 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7336 u16 16),(R u65 Z62 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4756 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u126 (R u94 Z1563 94) 126),Z5298,(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,⟨(R u107 Z2277 107),(R (R Z6280 u16 16) u118 118),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R Z7520 u122 122),(R u65 Z225 65)⟩,⟨(R Z985 u87 87),(R Z4908 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1774,Z5459,Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R Z6721 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,(R Z4132 u78 78),(R (R Z7728 u118 118) u122 122),Z366⟩,⟨Z1127,(R Z5061 u78 78),Z1127,Z1127⟩,⟨Z1965,Z5610,Z1965,Z1965⟩,⟨(R u56 Z2841 56),(R Z6927 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4403 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1350 94),(R Z5157 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2093,Z5791,Z2093,Z2093⟩,⟨Z3322,(R Z7177 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R Z7370 u16 16),(R u65 Z117 65)⟩,⟨Z773,(R (R Z4785 u23 23) u87 87),Z773,Z773⟩,⟨Z1604,Z5351,Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R Z6344 u122 122),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3830,(R Z7589 u28 28),Z263⟩,⟨Z1019,Z4941,Z1019,Z1019⟩,⟨(R u107 Z1830 107),(R (R Z5516 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),(R (R Z6775 u16 16) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z388,(R Z4170 u78 78),(R (R Z7766 u28 28) u122 122),Z388⟩,⟨(R u56 Z1221 56),(R Z5082 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2020,Z5662,Z2020,Z2020⟩,⟨(R u49 Z2902 49),(R Z6967 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4509,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1391,Z5198,Z1391,Z1391⟩,⟨Z2177,Z5972,Z2177,Z2177⟩,⟨Z3378,(R Z7223 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3654,(R Z7413 u28 28),Z163⟩,⟨(R Z829 u78 78),(R (R Z4820 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5381,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6454 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3880,Z7638,(R Z294 u78 78)⟩,⟨Z1035,(R (R Z4972 u23 23) u87 87),Z1035,Z1035⟩,⟨Z1866,(R (R Z5542 u23 23) u87 87),Z1866,Z1866⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6837 u122 122),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z404,Z4250,Z404,Z404⟩,⟨Z1281,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1281,Z1281⟩,⟨Z2048,Z5708,Z2048,Z2048⟩,⟨(R u107 Z3041 107),(R Z6996 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z594,Z4567,Z594,Z594⟩,⟨Z1445,(R (R Z5230 u23 23) u87 87),Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z6058,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3436,Z7278,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R Z7293 u16 16),(R u1 Z9 1)⟩,⟨Z604,Z4592,Z604,Z604⟩,⟨Z1460,Z5240,Z1460,Z1460⟩,⟨(R u107 Z2229 107),(R Z6086 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z172,Z3677,Z7423,Z172⟩,⟨(R u113 (R u65 Z866 65) 113),Z4829,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5389,Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6486 u122 122),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z3885,(R Z7646 u28 28),(R Z299 u78 78)⟩,⟨Z1040,Z4981,Z1040,Z1040⟩,⟨Z1875,(R (R Z5550 u23 23) u87 87),Z1875,Z1875⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6859 u118 118),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4276,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,(R Z5118 u78 78),Z1292,Z1292⟩,⟨Z2053,Z5716,Z2053,Z2053⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7018 u118 118),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z7320 u16 16),Z35⟩,⟨(R u45 Z628 45),Z4739,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 Z1497 94),Z5270,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2247 43),(R Z6246 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z189,Z3719,(R Z7470 u118 118),Z189⟩,⟨Z934,Z4863,Z934,Z934⟩,⟨Z1731,Z5431,Z1731,Z1731⟩,⟨(R u113 Z2514 113),(R Z6646 u122 122),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4069,(R (R Z7683 u118 118) u122 122),(R Z350 u87 87)⟩,⟨Z1099,Z5016,Z1099,Z1099⟩,⟨(R u109 Z1925 109),Z5588,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,(R Z6907 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z484,(R (R Z4378 u23 23) u87 87),Z484,Z484⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5140 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u56 Z2069 56),Z5762,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u128 Z3244 128),Z7112,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R (R Z7341 u16 16) u122 122),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),(R Z4763 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,(R (R Z5329 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z6300,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3771,Z7552,(R u65 Z233 65)⟩,⟨Z992,(R Z4913 u78 78),Z992,Z992⟩,⟨Z1781,Z5487,Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6742,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4142 u78 78),(R Z7749 u28 28),(R Z377 u16 16)⟩,⟨(R u94 Z1138 94),(R Z5066 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1973,Z5619,Z1973,Z1973⟩,⟨(R u56 Z2850 56),(R Z6936 u28 28),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4432,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1374,(R Z5165 u78 78),Z1374,Z1374⟩,⟨(R Z2101 u120 120),Z5802,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3328,(R (R Z7184 u16 16) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R Z7383 u16 16),(R u65 Z128 65)⟩,⟨Z809,(R (R Z4799 u23 23) u87 87),Z809,Z809⟩,⟨(R Z1619 u87 87),Z5362,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z270,Z3854,(R Z7594 u28 28),Z270⟩,⟨Z1024,Z4953,Z1024,Z1024⟩,⟨Z1847,(R (R Z5524 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6806,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z393,(R Z4188 u78 78),(R Z7823 u118 118),Z393⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5096 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2028,Z5667,Z2028,Z2028⟩,⟨(R u60 Z2960 60),Z6975,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z558 107),Z4534,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,(R (R Z5208 u23 23) u87 87),Z1403,Z1403⟩,⟨(R (R Z2204 u110 110) u122 122),Z6006,(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,⟨Z3392,(R Z7236 u122 122),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R Z7297 u16 16) u28 28),(R u65 Z21 65)⟩,⟨Z608,Z4620,Z608,Z608⟩,⟨(R Z1465 u124 124),Z5248,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2234 107),(R Z6172 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z176,Z3684,(R Z7430 u118 118),Z176⟩,⟨Z883,Z4839,Z883,Z883⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5402,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u128 Z2481 128),Z6514,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z3995 u23 23) u87 87),Z7661,(R Z321 u23 23)⟩,⟨(R Z1064 u23 23),Z4997,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1880,(R (R Z5558 u23 23) u87 87),Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R Z6870 u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,(R (R Z4314 u23 23) u87 87),Z455,Z455⟩,⟨Z1301,(R Z5122 u78 78),Z1301,Z1301⟩,⟨(R u56 Z2057 56),Z5725,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7031 u118 118),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R Z7326 u16 16),(R u1 Z39 1)⟩,⟨(R u109 Z660 109),Z4746,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u126 (R u94 Z1549 94) 126),Z5277,(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨(R u43 Z2251 43),(R (R Z6254 u16 16) u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z194,Z3739,(R (R Z7484 u118 118) u122 122),Z194⟩,⟨(R Z959 u23 23),Z4871,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1755,Z5446,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6677,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z354,Z4088,(R (R Z7693 u28 28) u118 118),Z354⟩,⟨Z1107,Z5028,Z1107,Z1107⟩,⟨Z1939,Z5598,Z1939,Z1939⟩,⟨Z2827,(R Z6918 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z495,(R (R Z4388 u23 23) u87 87),Z495,Z495⟩,⟨Z1336,(R Z5147 u78 78),Z1336,Z1336⟩,⟨Z2079,Z5769,Z2079,Z2079⟩,⟨(R u128 (R u126 Z3294 126) 128),(R Z7131 u28 28),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R (R Z7351 u16 16) u122 122),(R u65 Z71 65)⟩,⟨Z750,Z4772,Z750,Z750⟩,⟨Z1584,(R (R Z5334 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z6308,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z247,Z3813,(R Z7568 u28 28),Z247⟩,⟨Z999,(R Z4920 u78 78),Z999,Z999⟩,⟨(R u43 Z1792 43),(R (R Z5509 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2558 113),(R Z6764 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z381,(R Z4152 u78 78),(R (R Z7755 u28 28) u118 118),Z381⟩,⟨(R u56 Z1214 56),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z1991 u110 110),Z5632,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u56 Z2859 56),(R Z6949 u28 28),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4474,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1383 u28 28),(R Z5172 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5842,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3352,Z7190,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3633,(R (R Z7390 u16 16) u122 122),Z146⟩,⟨Z813,Z4812,Z813,Z813⟩,⟨(R Z1623 u87 87),Z5368,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2338 45),Z6426,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z276,Z3861,Z7618,Z276⟩,⟨Z1028,Z4965,Z1028,Z1028⟩,⟨Z1856,(R (R Z5532 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6819 u28 28),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z397,Z4208,(R Z7837 u118 118),Z397⟩,⟨(R Z1253 u120 120),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2035,Z5682,Z2035,Z2035⟩,⟨Z2999,Z6979,Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4555,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1409,(R (R Z5222 u23 23) u87 87),Z1409,Z1409⟩,⟨(R u43 Z2213 43),(R Z6016 u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3397,(R Z7249 u28 28),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7302 u16 16),(R u65 Z25 65)⟩,⟨Z613,Z4648,Z613,Z613⟩,⟨(R Z1487 u30 30),Z5257,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2239 107),Z6186,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z181,Z3707,(R Z7440 u118 118),Z181⟩,⟨Z907,Z4849,Z907,Z907⟩,⟨Z1668,(R (R Z5420 u23 23) u87 87),Z1668,Z1668⟩,⟨(R u113 Z2506 113),(R Z6550 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z4012,Z7673,Z331⟩,⟨(R Z1089 u87 87),Z5004,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1887,(R (R Z5565 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R (R Z6879 u118 118) u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z470,Z4352,Z470,Z470⟩,⟨Z1306,(R Z5129 u78 78),Z1306,Z1306⟩,⟨(R u56 Z2061 56),Z5738,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u45 Z3125 45),(R (R Z7058 u16 16) u28 28),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R Z7332 u16 16),(R u1 Z43 1)⟩,⟨Z676,(R Z4753 u78 78),Z676,Z676⟩,⟨(R u94 Z1556 94),Z5287,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u107 Z2272 107),(R Z6274 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z207 1),Z3759,(R Z7502 u28 28),(R u1 Z207 1)⟩,⟨Z982,(R Z4904 u78 78),Z982,Z982⟩,⟨Z1770,Z5455,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R Z6715 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z360,(R Z4122 u78 78),Z7707,Z360⟩,⟨(R u94 Z1123 94),(R Z5057 u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1959,Z5607,Z1959,Z1959⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6922 u16 16) u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z505,(R (R Z4399 u23 23) u87 87),Z505,Z505⟩,⟨(R u94 Z1344 94),(R Z5151 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2086,Z5782,Z2086,Z2086⟩,⟨Z3318,(R Z7173 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7357 u16 16) u28 28),(R u1 Z91 1)⟩,⟨Z762,Z4776,Z762,Z762⟩,⟨(R Z1598 u23 23),Z5343,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2318 109),(R Z6334 u118 118),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z258,Z3826,(R Z7576 u122 122),Z258⟩,⟨Z1008,Z4928,Z1008,Z1008⟩,⟨(R u107 Z1819 107),(R (R Z5513 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R (R Z6769 u16 16) u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z385,(R Z4160 u78 78),(R (R Z7761 u28 28) u122 122),Z385⟩,⟨Z1218,(R Z5078 u78 78),Z1218,Z1218⟩,⟨Z2012,Z5654,Z2012,Z2012⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6961 u28 28),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4480,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1388,(R Z5182 u78 78),Z1388,Z1388⟩,⟨Z2173,Z5956,Z2173,Z2173⟩,⟨Z3372,(R Z7205 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z160,Z3641,Z7405,Z160⟩,⟨(R Z824 u78 78),(R (R Z4816 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5375,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6438,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z286,Z3866,(R Z7633 u28 28),Z286⟩,⟨Z1032,(R (R Z4969 u23 23) u87 87),Z1032,Z1032⟩,⟨Z1862,(R (R Z5536 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u60 Z2648 60),(R Z6829 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z401,Z4216,Z401,Z401⟩,⟨Z1267,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1267,Z1267⟩,⟨Z2044,Z5693,Z2044,Z2044⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z6993 u28 28),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4562,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1440,(R (R Z5226 u23 23) u87 87),Z1440,Z1440⟩,⟨(R u43 Z2221 43),Z6046,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3432,(R (R Z7255 u28 28) u122 122),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7308 u16 16),(R u65 Z30 65)⟩,⟨Z617,Z4692,Z617,Z617⟩,⟨Z1492,Z5261,Z1492,Z1492⟩,⟨(R u43 Z2243 43),(R Z6234 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z185,Z3713,(R Z7448 u28 28),Z185⟩,⟨Z930,Z4858,Z930,Z930⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5424 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6562 u28 28) u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z344,Z4046,(R Z7678 u118 118),Z344⟩,⟨(R Z1094 u87 87),Z5012,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z5572 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2746 56),(R Z6897 u118 118),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z476,(R (R Z4373 u23 23) u87 87),Z476,Z476⟩,⟨Z1317,(R Z5133 u78 78),Z1317,Z1317⟩,⟨(R u56 Z2065 56),Z5755,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3235 u64 64),(R Z7072 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R Z7337 u16 16),(R u65 Z63 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4757 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5306,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R Z2294 u124 124),(R Z6282 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R Z7526 u28 28),(R u65 Z226 65)⟩,⟨Z986,(R Z4909 u78 78),Z986,Z986⟩,⟨Z1775,Z5463,Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z6725,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z369,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7741 u28 28),Z369⟩,⟨(R u94 Z1129 94),(R Z5062 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1966,Z5611,Z1966,Z1966⟩,⟨(R u56 Z2843 56),(R (R Z6928 u16 16) u118 118),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z509,(R (R Z4404 u23 23) u87 87),Z509,Z509⟩,⟨(R Z1357 u122 122),(R Z5158 u78 78),(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R Z2096 u120 120),Z5795,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3324,(R (R Z7178 u16 16) u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7375 u16 16) u122 122),(R u65 Z118 65)⟩,⟨Z774,Z4789,Z774,Z774⟩,⟨Z1610,Z5353,Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z265,Z3831,(R Z7590 u28 28),Z265⟩,⟨Z1020,Z4942,Z1020,Z1020⟩,⟨Z1833,(R (R Z5520 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R Z6783 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z389,(R Z4172 u78 78),Z7803,Z389⟩,⟨(R Z1222 u23 23),(R Z5083 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2021,Z5663,Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z6968,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4512,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,Z5199,Z1394,Z1394⟩,⟨Z2178,Z5978,Z2178,Z2178⟩,⟨Z3380,Z7227,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,Z3656,Z7416,Z164⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4821 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u94 Z1652 94),Z5382,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6456 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z7639 u118 118),(R Z295 u78 78)⟩,⟨Z1036,(R (R Z4973 u23 23) u87 87),Z1036,Z1036⟩,⟨Z1867,(R (R Z5543 u23 23) u87 87),Z1867,Z1867⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6842 u28 28),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z405,Z4251,Z405,Z405⟩,⟨Z1283,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1283,Z1283⟩,⟨Z2049,Z5709,Z2049,Z2049⟩,⟨(R u107 Z3042 107),(R (R Z6997 u28 28) u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z596,Z4568,Z596,Z596⟩,⟨Z1447,(R (R Z5234 u23 23) u87 87),Z1447,Z1447⟩,⟨(R u43 Z2225 43),(R Z6062 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3437,(R Z7279 u118 118),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38133 ok38133)
